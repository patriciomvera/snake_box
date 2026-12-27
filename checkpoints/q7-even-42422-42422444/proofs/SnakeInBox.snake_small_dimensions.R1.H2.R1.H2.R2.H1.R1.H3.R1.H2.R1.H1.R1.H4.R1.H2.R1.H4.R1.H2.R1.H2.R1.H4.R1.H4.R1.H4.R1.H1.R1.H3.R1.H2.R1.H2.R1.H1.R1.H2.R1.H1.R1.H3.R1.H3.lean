import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25434 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125351037190184) (lf 155653) (lf 155653)) (node (lf 91882494582086001678942224) (lf 918839884616663104) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120901719) (lf 1130507971080994852) (lf 8120901719) (lf 8120901719)) (lf 3522869)) (node (node (lf 918828892453707908) (lf 8265105209906579554348) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1573055) (lf 1117004865827897420) (lf 1573055) (lf 1573055)) (node (lf 15504007331) (lf 1103492972534120516) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 10470252690) (lf 1026919679543509044) (lf 10470252690) (lf 10470252690)) (node (lf 48933703852101) (lf 1026943867859796064) (lf 48933703852101) (lf 48933703852101)) (node (lf 974931) (lf 7969759126551875895304) (lf 974931) (lf 974931)) (lf 125351439925259)) (node (node (lf 12215181474) (lf 9150620988537844842550) (lf 12215181474) (lf 12215181474)) (node (lf 53331750395977) (lf 1103496267310956556) (lf 53331750395977) (lf 53331750395977)) (node (lf 794689) (lf 8781623039076013375510) (lf 794689) (lf 794689)) (lf 900818886352863272))) (node (node (node (lf 2483101701) (lf 126451354222632) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 1035933475868033088) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 1103489671985922086) (lf 136904298930389) (lf 136904298930389)) (lf 3162439)) (node (node (lf 1812127763) (lf 1026915281496997932) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 9150611997831264501844) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 1130522267282505802) (lf 61029808365639) (lf 61029808365639)) (lf 3416479)) (node (node (lf 4228112407) (lf 100063074795574) (lf 4228112407) (lf 4228112407)) (node (lf 13490495625) (lf 1117019159479058534) (lf 13490495625) (lf 13490495625)) (node (lf 2056371) (lf 7674755336560062316552) (lf 2056371) (lf 2056371)) (lf 85770363011100)) (node (node (lf 90067113590792198824411146) (lf 105560632983610) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107586627) (lf 1103490770423824406) (lf 6107586627) (lf 6107586627)) (node (lf 3244301) (lf 7305658340891777351716) (lf 3244301) (lf 3244301)) (lf 1008906378532012072))) (node (node (node (lf 188423) (lf 9150395803058917769260) (lf 188423) (lf 188423)) (node (lf 12282388631) (lf 9150548940839411433544) (lf 12282388631) (lf 12282388631)) (node (lf 14832804045) (lf 1130511270018580522) (lf 14832804045) (lf 14832804045)) (lf 3490133)) (node (node (lf 116560313417874) (lf 864790092957876276) (lf 116560313417874) (lf 116560313417874)) (node (lf 117111747322053) (lf 8412724221582542372950) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023753) (lf 7453115184498247565320) (lf 15504023753) (lf 15504023753)) (lf 94565516541963)) (node (node (lf 11476983971) (lf 900819988549009462) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 1130494775062216712) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 7010555458514021908492) (lf 7986798647) (lf 7986798647)) (lf 9150503880653881835548)) (node (node (lf 97318390292645) (lf 1008923970718318650) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916741) (lf 1130512368456482842) (lf 14295916741) (lf 14295916741)) (node (lf 3490077) (lf 7674728331454972461094) (lf 3490077) (lf 3490077)) (lf 1026926274868150312))) (node (node (node (lf 614411) (lf 864785693971841068) (lf 614411) (lf 614411)) (node (lf 34638576050203) (lf 1117002666804641864) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 1130517867491098672) (lf 53332690018337) (lf 53332690018337)) (lf 3391845)) (node (node (lf 5972877321) (lf 9150539922645040398388) (lf 5972877321) (lf 5972877321)) (node (lf 98531217821732469624815622) (lf 1117010363788755030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307430383788) (lf 936823494652723208) (lf 130307430383788) (lf 130307430383788)) (lf 1026932871938015243)) (node (node (lf 125905692565637) (lf 963870383332311094) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707800064226900869260) (lf 1130525561388253192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941725) (lf 6125057705276382412822) (lf 1941725) (lf 1941725)) (lf 1116978477951549468)) (node (node (lf 7449485359) (lf 125352782102586) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 134703462531104) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195179) (lf 7305793463174249873470) (lf 3195179) (lf 3195179)) (lf 112157300195368)))) (node (node (node (node (lf 548883) (lf 136347495645224) (lf 548883) (lf 548883)) (node (lf 1450156) (lf 963875880890449984) (lf 1450156) (lf 1450156)) (node (lf 66526426865737) (lf 1103492970386636836) (lf 66526426865737) (lf 66526426865737)) (lf 3359035)) (node (node (lf 9961448981879765155846) (lf 963864885774172204) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 4362592305) (lf 8412679184486756958292) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542244) (lf 1130525565414785092) (lf 195719848542244) (lf 195719848542244)) (lf 3391859)) (node (node (lf 156132798865434) (lf 1116991671688364084) (lf 156132798865434) (lf 156132798865434)) (node (lf 12101460473106039095364) (lf 1117015860944175200) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 679987) (lf 7969786148149640167432) (lf 679987) (lf 679987)) (lf 126452293746699)) (node (node (lf 26940786663461) (lf 1116992771199991862) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632368042000) (lf 1130534357749841932) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3219847) (lf 747687700647411744) (lf 3219847) (lf 3219847)) (lf 98962086723624))) (node (node (node (lf 4630814725) (lf 8456585256) (lf 4630814725) (lf 4630814725)) (node (lf 169328347856932) (lf 105561572900928) (lf 169328347856932) (lf 169328347856932)) (node (lf 1117015867454570696) (lf 1103492970520854566) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3342663)) (node (node (lf 1728659) (lf 1035922480751755308) (lf 1728659) (lf 1728659)) (node (lf 15235342531) (lf 1035944470984310868) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 1130525566220091472) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 918820090991050763)) (node (node (lf 6509830173) (lf 7527136373262611120182) (lf 6509830173) (lf 6509830173)) (node (lf 14564270217) (lf 8456634474) (lf 14564270217) (lf 14564270217)) (node (lf 9224480056518695862450) (lf 8781623031379431981064) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7896026204447548293148)) (node (node (lf 11544125602) (lf 109958679560250) (lf 11544125602) (lf 11544125602)) (node (lf 14295916691) (lf 1130517865746268182) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 7305703376888051138596) (lf 3211535) (lf 3211535)) (lf 100063074762792))) (node (node (node (lf 2751602697) (lf 7896026213243641315372) (lf 2751602697) (lf 2751602697)) (node (lf 105015642742935) (lf 109959619231816) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 1130517867088445482) (lf 53332690034775) (lf 53332690034775)) (lf 3424599)) (node (node (lf 3691241495) (lf 8412616116499787612212) (lf 3691241495) (lf 3691241495)) (node (lf 125907840311429) (lf 8486529212276024311894) (lf 125907840311429) (lf 125907840311429)) (node (lf 15436906696) (lf 6051207670890045292552) (lf 15436906696) (lf 15436906696)) (lf 98962086723595)) (node (node (lf 15235113123) (lf 8486421108292781178934) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 1103486371437723656) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 7969885229540465754124) (lf 16712130743) (lf 16712130743)) (lf 9150548916650155622428)) (node (node (lf 130303739125901) (lf 123151745499194) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 1130525562596212762) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195173) (lf 8191327237512327004198) (lf 3195173) (lf 3195173)) (lf 918844280247222312))) (node (node (node (lf 42334217805837) (lf 900814490990870572) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 1130534360165761072) (lf 123709958095064) (lf 123709958095064)) (lf 3539301)) (node (node (lf 153937533730824) (lf 8486466143189543338036) (lf 153937533730824) (lf 153937533730824)) (node (lf 14430052551) (lf 125351842578522) (lf 14430052551) (lf 14430052551)) (node (lf 69826572574767) (lf 6493992579054663139336) (lf 69826572574767) (lf 69826572574767)) (lf 116555749425163)) (node (node (lf 1026915284114751620) (lf 8412724203990356328502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712331) (lf 137998104789004) (lf 1712331) (lf 1712331)) (node (lf 8523735103) (lf 7969732112650693017622) (lf 8523735103) (lf 8523735103)) (lf 864785690750451752)) (node (node (lf 4228243495) (lf 126452293746746) (lf 4228243495) (lf 4228243495)) (node (lf 9076770979996205891734) (lf 138002668584992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3440941) (lf 7674737355146901635140) (lf 3440941) (lf 3440941)) (lf 1008922871206674472)))) (node (node (node (node (lf 1335429) (lf 123152819290152) (lf 1335429) (lf 1335429)) (node (lf 3959857203) (lf 105561572720704) (lf 3959857203) (lf 3959857203)) (node (lf 8120967257) (lf 1103500666968145956) (lf 8120967257) (lf 8120967257)) (lf 3506491)) (node (node (lf 5435957261) (lf 94566456442924) (lf 5435957261) (lf 5435957261)) (node (lf 12953567408) (lf 963886876946251860) (lf 12953567408) (lf 12953567408)) (node (lf 15906676963) (lf 1103496271203270726) (lf 15906676963) (lf 15906676963)) (lf 3252619)) (node (node (lf 120956816408716) (lf 918834384642457654) (lf 120956816408716) (lf 120956816408716)) (node (lf 110514274869385) (lf 1035953267077333092) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007267) (lf 7969849198544423469064) (lf 2007267) (lf 2007267)) (lf 8456634379)) (node (node (lf 1333091880732508196) (lf 918839882200645690) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15101206733) (lf 1103472078725873686) (lf 15101206733) (lf 15101206733)) (node (lf 3514795) (lf 972868784883023904) (lf 3514795) (lf 3514795)) (lf 98963563118632))) (node (node (node (lf 13221568645) (lf 6715425585324827770924) (lf 13221568645) (lf 13221568645)) (node (lf 12148170917) (lf 7896161336625625464904) (lf 12148170917) (lf 12148170917)) (node (lf 50033349713947) (lf 1130522264866586662) (lf 50033349713947) (lf 50033349713947)) (lf 3490125)) (node (node (lf 14295474323) (lf 1116987274044571692) (lf 14295474323) (lf 14295474323)) (node (lf 55530505183301) (lf 116556689178708) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577847527) (lf 1103512765085892696) (lf 16577847527) (lf 16577847527)) (lf 125351036780555)) (node (node (lf 1335331) (lf 8412580088802280210486) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 1103464381204840456) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007221) (lf 7969669056758351577100) (lf 2007221) (lf 2007221)) (lf 864776894657544220)) (node (node (lf 1417261) (lf 112157300195386) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1103512760656707606) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 8781505953182282924068) (lf 3326223) (lf 3326223)) (lf 6040272936))) (node (node (node (lf 13422895236) (lf 819749698637578284) (lf 13422895236) (lf 13422895236)) (node (lf 16711688375) (lf 1008916276150272072) (lf 16711688375) (lf 16711688375)) (node (lf 69825364451359) (lf 1130507971886301232) (lf 69825364451359) (lf 69825364451359)) (lf 3440987)) (node (node (lf 118209782145171) (lf 7822338320538517733428) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412634141899923931268) (lf 1026938371241181270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 7305586267904576503816) (lf 61030076604459) (lf 61030076604459)) (lf 116553870163979)) (node (node (lf 55528357437477) (lf 8486457137089800208438) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886871693) (lf 1103490769484300296) (lf 130305886871693) (lf 130305886871693)) (node (lf 2039929) (lf 7010456384819777716246) (lf 2039929) (lf 2039929)) (lf 1035913683316555804)) (node (node (lf 792728653582860428) (lf 136347495645242) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 134701314785312) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 7969849220534656024624) (lf 3227943) (lf 3227943)) (lf 1026930672914726952))) (node (node (node (lf 81000834017453136398098442) (lf 8265060173910305767468) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 69823216705591) (lf 9150548943038434689100) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1130512370872401982) (lf 1859683) (lf 1859683)) (lf 3457383)) (node (node (lf 50029859659795) (lf 1008905279020679220) (lf 50029859659795) (lf 50029859659795)) (node (lf 1035945575462789314) (lf 1117019159478976602) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13503584177088541573166) (lf 7969732104954111623176) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 117655261069323)) (node (node (lf 1368103) (lf 9150593966940080570422) (lf 1368103) (lf 1368103)) (node (lf 1663175) (lf 1130496974353940492) (lf 1663175) (lf 1663175)) (node (lf 1040497) (lf 7969759134248457289750) (lf 1040497) (lf 1040497)) (lf 1026915279751708712)) (node (node (lf 35737416605737) (lf 136347495825466) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 138003608223776) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178801) (lf 8781623070961850581072) (lf 3178801) (lf 3178801)) (lf 1117009263874179112)))) (node (node (node (node (lf 1597603) (lf 125351439925288) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 8486529200181396406336) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043093) (lf 1130496976098770982) (lf 136903762043093) (lf 136903762043093)) (lf 3547567)) (node (node (lf 3288604689) (lf 8486529189186280128556) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 1008922872280514644) (lf 5033746499) (lf 5033746499)) (node (lf 15906676901) (lf 1103512763877933126) (lf 15906676901) (lf 15906676901)) (lf 3506553)) (node (node (lf 6375612447) (lf 1008906378532044854) (lf 6375612447) (lf 6375612447)) (node (lf 13490512009) (lf 125352782200932) (lf 13490512009) (lf 13490512009)) (node (lf 2023651) (lf 7969876220142187741192) (lf 2023651) (lf 2023651)) (lf 918820090991149084)) (node (node (lf 1400875) (lf 1008911876090232890) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1103478675795738646) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 1071964470836232224) (lf 3293449) (lf 3293449)) (lf 864791188308672552))) (node (node (node (lf 1351813) (lf 7896017206044386557996) (lf 1351813) (lf 1351813)) (node (lf 11437512784544503578662) (lf 954873080621727816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 1103478677137915946) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375445)) (node (node (lf 14295670941) (lf 819754096684089396) (lf 14295670941) (lf 14295670941)) (node (lf 117111478853827) (lf 117654858448982) (lf 117111478853827) (lf 117111478853827)) (node (lf 16577781927) (lf 6051162634893771505672) (lf 16577781927) (lf 16577781927)) (lf 918828887084204043)) (node (node (lf 11208532131) (lf 864791192469504054) (lf 11208532131) (lf 11208532131)) (node (lf 12175328519691862294538) (lf 137997836353544) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147447) (lf 8781388846397831544844) (lf 8121147447) (lf 8121147447)) (lf 85770363158556)) (node (node (lf 26941055082509) (lf 116555749425210) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922882998340) (lf 1130494776270176282) (lf 186922882998340) (lf 186922882998340)) (node (lf 3490073) (lf 8781623046772594769956) (lf 3490073) (lf 3490073)) (lf 136347495383080))) (node (node (node (lf 13422895236) (lf 94565114003500) (lf 13422895236) (lf 13422895236)) (node (lf 16644489396) (lf 1035937872975020104) (lf 16644489396) (lf 16644489396)) (node (lf 12913288357382577635358) (lf 1130512369932877872) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3277151)) (node (node (lf 14362787991) (lf 8265096207105371308084) (lf 14362787991) (lf 14362787991)) (node (lf 1630279) (lf 1035945570495938646) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 747672307484590088) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 105560632983563)) (node (node (lf 88255274378863047984037892) (lf 8265105215404137693238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 1103496267042521096) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 855766396733489174) (lf 2056429) (lf 2056429)) (lf 1116978477548781596)) (node (node (lf 1062946280693858444) (lf 123153758814266) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 138000520839200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375401) (lf 7969876242132420296752) (lf 3375401) (lf 3375401)) (lf 112156226453544))) (node (node (node (lf 94568470126724) (lf 7896161321232462676012) (lf 94568470126724) (lf 94568470126724)) (node (lf 96114251527134608588390430) (lf 1026932873683042380) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 85232590831888008332066826) (lf 9150593965840568942644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 40136939708425) (lf 136347495825498) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210993) (lf 7674593206973476683784) (lf 7584210993) (lf 7584210993)) (lf 7114276871)) (node (node (lf 88859811120682653817520134) (lf 1026920778115612726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1958087) (lf 1130507969470382092) (lf 1958087) (lf 1958087)) (node (lf 991329) (lf 8781532967083465801750) (lf 991329) (lf 991329)) (lf 1116987273641295912)) (node (node (lf 62125695672337) (lf 900825486107148352) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769431) (lf 1130494776941264932) (lf 66526963769431) (lf 66526963769431)) (lf 3391797) (lf 117655261069352))))) (node (node (node (node (node (lf 286725) (lf 126450683035688) (lf 286725) (lf 286725)) (node (lf 91882494649641645491191824) (lf 918839885556187200) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287332425) (lf 1103489671851704356) (lf 53332287332425) (lf 53332287332425)) (lf 3359031)) (node (node (lf 253969) (lf 8412679162496524402732) (lf 253969) (lf 253969)) (node (lf 1564854) (lf 112158642667596) (lf 1564854) (lf 1564854)) (node (lf 1035953273856082082) (lf 1103496271069052996) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342703)) (node (node (lf 1269906) (lf 1035926877858742324) (lf 1269906) (lf 1269906)) (node (lf 44535120437257) (lf 9150612004428334268512) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 7231916385199915925512) (lf 974899) (lf 974899)) (lf 125351842578443)) (node (node (lf 15436406946) (lf 1035927978309894198) (lf 15436406946) (lf 15436406946)) (node (lf 62127843418185) (lf 1130517865075179532) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 8781650060673777647638) (lf 3162371) (lf 3162371)) (lf 918833285130780712))) (node (node (node (lf 4630585349) (lf 126452293746728) (lf 4630585349) (lf 4630585349)) (node (lf 169328347856932) (lf 105560633327680) (lf 169328347856932) (lf 169328347856932)) (node (lf 136903762026697) (lf 1130511269750145062) (lf 136903762026697) (lf 136903762026697)) (lf 3211591)) (node (node (lf 1237139) (lf 1035922479409578028) (lf 1237139) (lf 1237139)) (node (lf 15235326147) (lf 1026937271729553492) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 1130525565817438282) (lf 65428391780423) (lf 65428391780423)) (lf 3383707)) (node (node (lf 6375596055) (lf 1116992771199549494) (lf 6375596055) (lf 6375596055)) (node (lf 14564335817) (lf 126452293828710) (lf 14564335817) (lf 14564335817)) (node (lf 1859795) (lf 7969903241739952013320) (lf 1859795) (lf 1859795)) (lf 9150359765465805717532)) (node (node (lf 90068884478223274941366282) (lf 105561572507706) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586579) (lf 1130512368188047382) (lf 6107586579) (lf 6107586579)) (node (lf 3260685) (lf 7969741127546529169444) (lf 3260685) (lf 3260685)) (lf 1026920777309929512))) (node (node (node (lf 319495) (lf 810742499382820908) (lf 319495) (lf 319495)) (node (lf 12819292327) (lf 963880279876485192) (lf 12819292327) (lf 12819292327)) (node (lf 14832803997) (lf 1103490771766001706) (lf 14832803997) (lf 14832803997)) (lf 3539285)) (node (node (lf 116560313335940) (lf 7527172400960118521908) (lf 116560313335940) (lf 116560313335940)) (node (lf 125907840344261) (lf 8486511197877514797142) (lf 125907840344261) (lf 125907840344261)) (node (lf 16711999689) (lf 7674476113383164837896) (lf 16711999689) (lf 16711999689)) (lf 94566456066059)) (node (node (lf 12013854883) (lf 900819989488533558) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1130496974085505032) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 7969786150348663422988) (lf 7986667575) (lf 7986667575)) (lf 9150539909450900865052)) (node (node (lf 97318390292621) (lf 1026938369496236090) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237829) (lf 1130514567479771162) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178785) (lf 7969876236634862157862) (lf 3178785) (lf 3178785)) (lf 105560230330408))) (node (node (node (lf 1155085) (lf 864785694911365164) (lf 1155085) (lf 1155085)) (node (lf 1414164371814629418) (lf 109959619412040) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338129) (lf 1103500667773452336) (lf 6510338129) (lf 6510338129)) (lf 3424613)) (node (node (lf 5972959241) (lf 963869282344288308) (lf 5972959241) (lf 5972959241)) (node (lf 12027736550504451858438) (lf 1026943867054456922) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129856929895) (lf 972852292208558088) (lf 62129856929895) (lf 62129856929895)) (lf 112157300195339)) (node (node (lf 125906229436549) (lf 9150548930943806783542) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898132620) (lf 1103512759717183496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 137455329968348) (lf 6272631657866327261206) (lf 137455329968348) (lf 137455329968348)) (lf 810742494416699432)) (node (node (lf 3154468903) (lf 126450951569466) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 138001997414432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309867) (lf 7969876249829001691198) (lf 3309867) (lf 3309867)) (lf 112157702848552)))) (node (node (node (node (lf 548899) (lf 8456454184) (lf 548899) (lf 548899)) (node (lf 1573041) (lf 963875881829974080) (lf 1573041) (lf 1573041)) (node (lf 5973385289) (lf 1130514568150859812) (lf 5973385289) (lf 5973385289)) (lf 3391803)) (node (node (lf 1140957193) (lf 9150548925446248644652) (lf 1140957193) (lf 1140957193)) (node (lf 4362592289) (lf 8486466160781729382484) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 1103512763743715396) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424627)) (node (node (lf 156132597514252) (lf 98964503134260) (lf 156132597514252) (lf 156132597514252)) (node (lf 12101460473106039078920) (lf 123153758945376) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1666396739890462770) (lf 8781442887394336833544) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 7517061131)) (node (node (lf 22542605918217) (lf 100064014762038) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716465226405969936) (lf 1130488178931875862) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3252619) (lf 792723697592205344) (lf 3252619) (lf 3252619)) (lf 1008905279020367912))) (node (node (node (lf 9463472261) (lf 136347495825448) (lf 9463472261) (lf 9463472261)) (node (lf 20669964324) (lf 1116998269160849472) (lf 20669964324) (lf 20669964324)) (node (lf 1117015867454554312) (lf 1130514568285077542) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3408201)) (node (node (lf 10403111059) (lf 94565517049900) (lf 10403111059) (lf 10403111059)) (node (lf 8338874188302428700867) (lf 116555749605460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 1103512764549021776) (lf 16040911075) (lf 16040911075)) (lf 85767946993675)) (node (node (lf 53330676293661) (lf 7822284278442500816950) (lf 53330676293661) (lf 53330676293661)) (node (lf 7969930299079227113608) (lf 136347898544234) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2040053) (lf 6051207673089068548108) (lf 2040053) (lf 2040053)) (lf 819740901605031964)) (node (node (lf 1409195) (lf 109959619084346) (lf 1409195) (lf 1409195)) (node (lf 14430134467) (lf 1103500666028621846) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 7969786163542802956324) (lf 3244303) (lf 3244303)) (lf 1116992771199516712))) (node (node (node (lf 4899282953) (lf 8412535047308448284716) (lf 4899282953) (lf 4899282953)) (node (lf 9076653868811560468630) (lf 8486511190180933402696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1130525563669954602) (lf 69825498701915) (lf 69825498701915)) (lf 3490135)) (node (node (lf 5838725143) (lf 8486403092794760036404) (lf 5838725143) (lf 5838725143)) (node (lf 125908377182341) (lf 1026938369899003990) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644882632) (lf 6124994647185017716744) (lf 16644882632) (lf 16644882632)) (lf 98963563118603)) (node (node (lf 8338730055520019054755) (lf 918834387058524214) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 1130507969201946632) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781975) (lf 8191327223218675843084) (lf 16577781975) (lf 16577781975)) (lf 1116978477548650524)) (node (node (lf 97318390243469) (lf 126450683035706) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 1130534358689366042) (lf 1761367) (lf 1761367)) (node (lf 3309861) (lf 8781623047872106397734) (lf 3309861) (lf 3309861)) (lf 954873077803057192))) (node (node (node (lf 80999653353768227677749252) (lf 9150485875051465343020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356244535) (lf 8265105227498765598796) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958095056) (lf 1103489673596534846) (lf 123709958095056) (lf 123709958095056)) (lf 3359079)) (node (node (lf 1269787) (lf 963869283820683316) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 125352782102618) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324327) (lf 7231862342004387381256) (lf 69826438324327) (lf 69826438324327)) (lf 116556688949259)) (node (node (lf 1026919682161262724) (lf 8486511180285328752694) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712327) (lf 1130493675819008012) (lf 1712327) (lf 1712327)) (node (lf 8523604031) (lf 6494001593950499291158) (lf 8523604031) (lf 8523604031)) (lf 900814488306286632)) (node (node (lf 7449468967) (lf 7517061178) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061472918) (lf 134704670638112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457325) (lf 7969885260326791331908) (lf 3457325) (lf 3457325)) (lf 1026937269984591912)))) (node (node (node (node (lf 1597573) (lf 1117015860944044072) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 8412724209487914467392) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 1130525563267301412) (lf 8120901705) (lf 8120901705)) (lf 3522875)) (node (node (lf 2214731785) (lf 8412724198492798189612) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 116555749474388) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 1130517868967493702) (lf 15369789637) (lf 15369789637)) (lf 3375481)) (node (node (lf 2214846491) (lf 954863182198292534) (lf 2214846491) (lf 2214846491)) (node (lf 14027399367) (lf 125351842627684) (lf 14027399367) (lf 14027399367)) (node (lf 2007251) (lf 7305793433487435923464) (lf 2007251) (lf 2007251)) (lf 136347898544135)) (node (node (lf 1333088032240467976) (lf 954868679756480570) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15101206729) (lf 1130493676490096662) (lf 15101206729) (lf 15101206729)) (node (lf 3178761) (lf 1071947978161569824) (lf 3178761) (lf 3178761)) (lf 1116991671687872552))) (node (node (node (lf 1155205) (lf 810742494819418156) (lf 1155205) (lf 1155205)) (node (lf 1482917) (lf 8265096218100487585864) (lf 1482917) (lf 1482917)) (node (lf 1558297154224275530) (lf 1130525563401519142) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178833)) (node (node (lf 14295670931) (lf 7896026217641687826484) (lf 14295670931) (lf 14295670931)) (node (lf 55531042054213) (lf 1117009264277127252) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 1130534362850115672) (lf 16040911047) (lf 16040911047)) (lf 126450682626059)) (node (node (lf 2617548835) (lf 8486367065097252634678) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1130485978969063432) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523817079) (lf 7453178237092054122508) (lf 8523817079) (lf 8523817079)) (lf 918820090991296540)) (node (node (lf 26941055131685) (lf 112157702848570) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522516036) (lf 1130534358420930582) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 7305793448880598712356) (lf 3227927) (lf 3227927)) (lf 126450682773544))) (node (node (node (lf 13422895236) (lf 864785690750566444) (lf 13422895236) (lf 13422895236)) (node (lf 16711688373) (lf 1026930673720262728) (lf 16711688373) (lf 16711688373)) (node (lf 12913153249393756520478) (lf 1103489672657010736) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3473755)) (node (node (lf 12215050386) (lf 8412634130898297126964) (lf 12215050386) (lf 12215050386)) (node (lf 8412670170696942895236) (lf 1035945569153761366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545429098570) (lf 7969669054559328321544) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 117653516009483)) (node (node (lf 55528894308389) (lf 954863184077553718) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323589) (lf 1130512367248523272) (lf 130306155323589) (lf 130306155323589)) (node (lf 206716307161176) (lf 7969687076654419230742) (lf 206716307161176) (lf 206716307161176)) (lf 1035913683719208988)) (node (node (lf 1062946280693907620) (lf 8456454202) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641470535) (lf 137999849668640) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260711) (lf 8781505959779352690736) (lf 3260711) (lf 3260711)) (lf 109958679560232))) (node (node (node (lf 95118293049477) (lf 918828889097732140) (lf 95118293049477) (lf 95118293049477)) (node (lf 69823216705583) (lf 112158642487372) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 1130514569895690302) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 50031738740763) (lf 98964502954036) (lf 50031738740763) (lf 50031738740763)) (node (lf 1646665) (lf 126452293746778) (lf 1646665) (lf 1646665)) (node (lf 13503584177088541540398) (lf 8781388844198808289288) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 117656200593419)) (node (node (lf 56628540153895) (lf 1008906380545622070) (lf 56628540153895) (lf 56628540153895)) (node (lf 1827019) (lf 1103478675124649996) (lf 1827019) (lf 1827019)) (node (lf 1040481) (lf 7969786155846221561878) (lf 1040481) (lf 1040481)) (lf 1035922479140667432)) (node (node (lf 26941055115281) (lf 8456634426) (lf 26941055115281) (lf 26941055115281)) (node (lf 48934106603593) (lf 134706147213344) (lf 48934106603593) (lf 48934106603593)) (lf 3211569) (lf 116556688949288)))) (node (node (node (node (lf 106663500726404) (lf 1117018059967332392) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388643) (lf 1026926275673751616) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509769) (lf 1103478676869480486) (lf 123709622509769) (lf 123709622509769)) (lf 3178821)) (node (node (lf 5436088337) (lf 1026915280154820652) (lf 5436088337) (lf 5436088337)) (node (lf 6644359235) (lf 9150593983432754987092) (lf 6644359235) (lf 6644359235)) (node (lf 15369543845) (lf 1130534361642156102) (lf 15369543845) (lf 15369543845)) (lf 3539321)) (node (node (lf 2080595991) (lf 1026920777309962294) (lf 2080595991) (lf 2080595991)) (node (lf 14027399365) (lf 1117018060370149476) (lf 14027399365) (lf 14027399365)) (node (lf 2023635) (lf 8781532959386884407304) (lf 2023635) (lf 2023635)) (lf 1008892084880736284)) (node (node (lf 58827831877675) (lf 1026926274868150330) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 1130500273559961622) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 972886377069330464) (lf 3326217) (lf 3326217)) (lf 918834384642424872))) (node (node (node (lf 1613957) (lf 8264952087519248678956) (lf 1613957) (lf 1613957)) (node (lf 11437512784544503578646) (lf 963880277460566088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 1130500274902138922) (lf 15101305045) (lf 15101305045)) (lf 3391829)) (node (node (lf 14295670917) (lf 8265006135112823734324) (lf 14295670917) (lf 14295670917)) (node (lf 117111747289283) (lf 117655261102166) (lf 117111747289283) (lf 117111747289283)) (node (lf 15503777959) (lf 6272523563778688778248) (lf 15503777959) (lf 15503777959)) (lf 963864884028997643)) (node (node (lf 11476967587) (lf 7527172402059630149686) (lf 11476967587) (lf 11476967587)) (node (lf 13691871426) (lf 1103472077786349576) (lf 13691871426) (lf 13691871426)) (node (lf 8523800679) (lf 7453232280287582666764) (lf 8523800679) (lf 8523800679)) (lf 864776896402423836)) (node (node (lf 1351106279510458404) (lf 1117009263874179130) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14564368595) (lf 1130496975293464602) (lf 14564368595) (lf 14564368595)) (node (lf 3522841) (lf 7305703377987562766374) (lf 3522841) (lf 3522841)) (lf 8456192040))) (node (node (node (lf 106507) (lf 1116987273641410604) (lf 106507) (lf 106507)) (node (lf 16644571318) (lf 1035937873914544200) (lf 16644571318) (lf 16644571318)) (node (lf 15101321431) (lf 1103492971191943216) (lf 15101321431) (lf 15101321431)) (lf 3318163)) (node (node (lf 117659959222418) (lf 8412670159695316156468) (lf 117659959222418) (lf 117659959222418)) (node (lf 56630687899719) (lf 1117010363385987158) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676941) (lf 792708304429383688) (lf 15906676941) (lf 15906676941)) (lf 105561572507659)) (node (node (lf 125905692565667) (lf 8412679167994082541622) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886822541) (lf 1130517864806744072) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056413) (lf 882787994900365334) (lf 2056413) (lf 2056413)) (lf 85770363551772)) (node (node (lf 3288719403) (lf 1035953265466703930) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881943) (lf 134702925594656) (lf 122610110881943) (lf 122610110881943)) (node (lf 3408169) (lf 7969885249331675054128) (lf 3408169) (lf 3408169)) (lf 1008918473160097832))) (node (node (node (lf 112160656171140) (lf 8412670155297269645356) (lf 112160656171140) (lf 112160656171140)) (node (lf 96114251522628260181950494) (lf 1035940071998275660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 1130534361105285182) (lf 15369789635) (lf 15369789635)) (lf 3506539)) (node (node (lf 85232590957989897477251082) (lf 1008905281033994292) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933703852103) (lf 8456634458) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856716849) (lf 7969741112153366380552) (lf 62129856716849) (lf 62129856716849)) (lf 7516930059)) (node (node (lf 88859811120685952419553286) (lf 1026920779055136822) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1958111) (lf 1103490769752735756) (lf 1958111) (lf 1958111)) (node (lf 991297) (lf 7969885235038023893014) (lf 991297) (lf 991297)) (lf 94566456066088)) (node (node (lf 62126769446953) (lf 900825487046672448) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288983) (lf 1103478676735262756) (lf 6510288983) (lf 6510288983)) (lf 3424565) (lf 1117010363385823272))))) (node (node (node (node (node (lf 548869) (lf 7114276904) (lf 548869) (lf 548869)) (node (lf 91882494649641645491159056) (lf 954868681635692608) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769429) (lf 1103490771363348516) (lf 66526963769429) (lf 66526963769429)) (lf 3408183)) (node (node (lf 253959) (lf 8486466138791496826924) (lf 253959) (lf 253959)) (node (lf 1581121) (lf 1117004866230616140) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1103500669115629636) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 1286173) (lf 98963563561012) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 1026943868799320160) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 7305703361494888349704) (lf 811091) (lf 811091)) (lf 125352782102539)) (node (node (lf 126456052375714) (lf 100063075188790) (lf 126456052375714) (lf 126456052375714)) (node (lf 62128917192781) (lf 1130525561656688652) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 855768595756744730) (lf 3187075) (lf 3187075)) (lf 954862082686615592))) (node (node (node (lf 2483134469) (lf 7517061160) (lf 2483134469) (lf 2483134469)) (node (lf 20669964338) (lf 105561572851776) (lf 20669964338) (lf 20669964338)) (node (lf 136904298930377) (lf 1103490771497566246) (lf 136904298930377) (lf 136904298930377)) (lf 3227975)) (node (node (lf 1269907) (lf 1035922479812231212) (lf 1269907) (lf 1269907)) (node (lf 13624729795) (lf 1035944470044786772) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1103512764146368586) (lf 61029808136231) (lf 61029808136231)) (lf 774704900767711243)) (node (node (lf 6375858207) (lf 100064014319670) (lf 6375858207) (lf 6375858207)) (node (lf 119311039013001) (lf 1117019159881777254) (lf 119311039013001) (lf 119311039013001)) (node (lf 1859763) (lf 7969930263337716285448) (lf 1859763) (lf 1859763)) (lf 819740897981153308)) (node (node (lf 90068884532267570048622602) (lf 918844280247222330) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430150867) (lf 1130514567211335702) (lf 14430150867) (lf 14430150867)) (node (lf 3326221) (lf 7969759141945038684196) (lf 3326221) (lf 3326221)) (lf 1035927976698888232))) (node (node (node (lf 581639) (lf 819749694074175532) (lf 581639) (lf 581639)) (node (lf 12819292311) (lf 1008916274136957000) (lf 12819292311) (lf 12819292311)) (node (lf 14832738461) (lf 1130512369530224682) (lf 14832738461) (lf 14832738461)) (lf 3359063)) (node (node (lf 116560313417860) (lf 7822320306140008218676) (lf 116560313417860) (lf 116560313417860)) (node (lf 125908377215173) (lf 1008923971389489238) (lf 125908377215173) (lf 125908377215173)) (node (lf 16711983305) (lf 7969624018563054534664) (lf 16711983305) (lf 16711983305)) (lf 954862082686615563)) (node (node (lf 15235080355) (lf 7822338321638029361206) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 1103478674856214536) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 8781442889593360089100) (lf 16712130791) (lf 16712130791)) (lf 8412679153700431380508)) (node (node (lf 130304007577771) (lf 1117010363385823290) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564368581) (lf 1130517866014703642) (lf 14564368581) (lf 14564368581)) (node (lf 3277089) (lf 7969885243834116915238) (lf 3277089) (lf 3277089)) (lf 105560632983592))) (node (node (node (lf 42333143965709) (lf 7822320301741961707564) (lf 42333143965709) (lf 42333143965709)) (node (lf 1414164371814629402) (lf 1117002667207360584) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 1130525564072607792) (lf 53332689952801) (lf 53332689952801)) (lf 3457381)) (node (node (lf 153937533730838) (lf 8265105214304626065460) (lf 153937533730838) (lf 153937533730838)) (node (lf 12027736550504384708614) (lf 123152416637018) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826572574827) (lf 6125057697579801018376) (lf 69826572574827) (lf 69826572574827)) (lf 112157702848523)) (node (node (lf 810742502000967812) (lf 963870384271835190) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854107422429315212) (lf 1130534357481406472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800671) (lf 6493992586751244533782) (lf 8523800671) (lf 8523800671)) (lf 819749693805658152)) (node (node (lf 4228243499) (lf 126451354222650) (lf 4228243499) (lf 4228243499)) (node (lf 8191327264458147414166) (lf 138002265882656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326251) (lf 7969885257028256448574) (lf 3326251) (lf 3326251)) (lf 1117004865827602472)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943867054456872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12886352044) (lf 1008911876090445888) (lf 12886352044) (lf 12886352044)) (node (lf 8120901717) (lf 1103496268921569316) (lf 8120901717) (lf 8120901717)) (lf 3440955)) (node (node (lf 2214731789) (lf 94565114265644) (lf 2214731789) (lf 2214731789)) (node (lf 4362477601) (lf 963886876006727764) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 1130534361507938372) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473779)) (node (node (lf 10537361549) (lf 1116991672091082804) (lf 10537361549) (lf 10537361549)) (node (lf 119310502125765) (lf 1117015861346893920) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023669) (lf 7231979435594699227144) (lf 2023669) (lf 2023669)) (lf 8456585227)) (node (node (lf 26940786663433) (lf 1116992771602710582) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078755344) (lf 134700240994326) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3318163) (lf 972867685371379744) (lf 3318163) (lf 3318163)) (lf 1035926877187244072))) (node (node (node (lf 1122437) (lf 8456634408) (lf 1122437) (lf 1122437)) (node (lf 12148170917) (lf 918844282663174216) (lf 12148170917) (lf 12148170917)) (node (lf 52232909905947) (lf 1103496269055787046) (lf 52232909905947) (lf 52232909905947)) (lf 3195211)) (node (node (lf 12013723795) (lf 1116987273641852972) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 1117009263874359380) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 1130534362313244752) (lf 15504007367) (lf 15504007367)) (lf 94560953106443)) (node (node (lf 6510092321) (lf 7896071254737473241142) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 136347898544240) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 6272568601973985820684) (lf 2007269) (lf 2007269)) (lf 9150404801462079504412)) (node (node (lf 11544125602) (lf 112156226453562) (lf 11544125602) (lf 11544125602)) (node (lf 14430134419) (lf 1130522263792844822) (lf 14430134419) (lf 14430134419)) (node (lf 3260687) (lf 8781442902787499622436) (lf 3260687) (lf 3260687)) (lf 100064014286888))) (node (node (node (lf 79791760605864921497911300) (lf 819749697698054188) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953510069) (lf 1008916274808094792) (lf 12953510069) (lf 12953510069)) (node (lf 69825498701911) (lf 1130534359763107882) (lf 69825498701911) (lf 69825498701911)) (lf 3359067)) (node (node (lf 5838921751) (lf 900818889037381684) (lf 5838921751) (lf 5838921751)) (node (lf 8412670172896167502018) (lf 1026938370301657174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16644866248) (lf 6493929528659879837704) (lf 16644866248) (lf 16644866248)) (lf 98964502642699)) (node (node (lf 1351717) (lf 9150503894947532996662) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 1103489669972656136) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781943) (lf 693636808134836246) (lf 16577781943) (lf 16577781943)) (lf 85770363420700)) (node (node (lf 130304007577741) (lf 7114276922) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775721031) (lf 134701180551200) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 7969786166841337839658) (lf 3162407) (lf 3162407)) (lf 963880277192015912))) (node (node (node (lf 81000833945388945089052676) (lf 900814491930394668) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 69823350956091) (lf 8486466156383682871372) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958062288) (lf 1130511271360757822) (lf 123709958062288) (lf 123709958062288)) (lf 3408231)) (node (node (lf 50029725442067) (lf 9150548929844295155764) (lf 50029725442067) (lf 50029725442067)) (node (lf 127008023044291) (lf 126450951569498) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324271) (lf 7305649318299359805448) (lf 69826438324271) (lf 69826438324271)) (lf 1008923970718318603)) (node (node (lf 8412526040113556504708) (lf 1008906379203444790) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1827025) (lf 1103473177566429196) (lf 1827025) (lf 1827025)) (node (lf 69826438225983) (lf 7969741119849947774998) (lf 69826438225983) (lf 69826438225983)) (lf 954857684640038952)) (node (node (lf 7449600047) (lf 136347495776314) (lf 7449600047) (lf 7449600047)) (node (lf 9076798001593970114710) (lf 138003205521440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3506477) (lf 7969930296323065118788) (lf 3506477) (lf 3506477)) (lf 1035944469373550632)))) (node (node (node (node (lf 1335443) (lf 123153758814248) (lf 1335443) (lf 1335443)) (node (lf 12282405043) (lf 1008911877164236864) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 1103512761596231716) (lf 123709622509781) (lf 123709622509781)) (lf 3277119)) (node (node (lf 3288473609) (lf 1008900881645305900) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 1117009263874228308) (lf 4765294659) (lf 4765294659)) (node (lf 15369789605) (lf 1103500669249847366) (lf 15369789605) (lf 15369789605)) (lf 3408249)) (node (node (lf 2214846487) (lf 963870381587251254) (lf 2214846487) (lf 2214846487)) (node (lf 114912455614601) (lf 125352782151780) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007219) (lf 7453367386077380771848) (lf 2007219) (lf 2007219)) (lf 136347898544139)) (node (node (lf 1333091880732508168) (lf 963875879145439290) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 123709085556937) (lf 1130494776001740822) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211529) (lf 972881979022753824) (lf 3211529) (lf 3211529)) (lf 98964502642728))) (node (node (node (lf 11074117765) (lf 7084360466799689891884) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 954873079682203720) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 1103512761730449446) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211601)) (node (node (lf 12147990661) (lf 8412535051706494795828) (lf 12147990661) (lf 12147990661)) (node (lf 55531042086981) (lf 1026938369496268886) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 1130534363252768862) (lf 16040911015) (lf 16040911015)) (lf 7516520459)) (node (node (lf 2885984291) (lf 864791191127326774) (lf 2885984291) (lf 2885984291)) (node (lf 12175256454401242972170) (lf 1130488177992351752) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8121147495) (lf 7010501415318493364236) (lf 8121147495) (lf 8121147495)) (lf 85767947239452)) (node (node (lf 26941055131661) (lf 1117004865827602490) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922882998354) (lf 137999044313114) (lf 186922882998354) (lf 186922882998354)) (node (lf 3277079) (lf 7969885242734605287460) (lf 3277079) (lf 3277079)) (lf 7114014760))) (node (node (node (lf 13422895236) (lf 94564040261676) (lf 13422895236) (lf 13422895236)) (node (lf 12886393012) (lf 1026930674659786824) (lf 12886393012) (lf 12886393012)) (node (lf 12913288357932669026334) (lf 1130511270421233712) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3490139)) (node (node (lf 14362534034) (lf 8486421107193269551156) (lf 14362534034) (lf 14362534034)) (node (lf 8412670172895966150788) (lf 1035945569556414550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098538) (lf 8781325793804024987656) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 6040272907)) (node (node (lf 55528894341157) (lf 954863185017077814) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 1103492968507588616) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040055) (lf 738672804677025814) (lf 2040055) (lf 2040055)) (lf 9150620974244193681436)) (node (node (lf 1062946280693907596) (lf 1026943867054456890) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 65427317907527) (lf 138000118136864) (lf 65427317907527) (lf 65427317907527)) (node (lf 3309863) (lf 7305793455477668479024) (lf 3309863) (lf 3309863)) (lf 109959619084328))) (node (node (node (lf 112711552835717) (lf 918828889500385324) (lf 112711552835717) (lf 112711552835717)) (node (lf 96111964126363120197550110) (lf 8486511192379956658252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 1103496270666399806) (lf 7181475939) (lf 7181475939)) (lf 3391851)) (node (node (lf 50031738707987) (lf 8412724202890844700724) (lf 50031738707987) (lf 50031738707987)) (node (lf 44535120453701) (lf 7517061210) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958118) (lf 7231871349203642138632) (lf 1958118) (lf 1958118)) (lf 123151745499147)) (node (node (lf 88858040197222780681601030) (lf 8486529194683838267446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1958091) (lf 1130500272888872972) (lf 1958091) (lf 1958091)) (node (lf 1040449) (lf 7969849206241004863510) (lf 1040449) (lf 1040449)) (lf 94565113888808)) (node (node (lf 62125695672361) (lf 136347898544186) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882133) (lf 138004682096672) (lf 66526426882133) (lf 66526426882133)) (lf 3309873) (lf 117653784674344)))) (node (node (node (node (lf 1089541) (lf 125352782102568) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 1026926276613275712) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 1130500274633703462) (lf 136904298930391) (lf 136904298930391)) (lf 3195205)) (node (node (lf 5436219409) (lf 1026915280557473836) (lf 5436219409) (lf 5436219409)) (node (lf 13356277955) (lf 1008922873220038740) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1103496271471706186) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3187075)) (node (node (lf 4228112411) (lf 1035927976698921014) (lf 4228112411) (lf 4228112411)) (node (lf 14564270277) (lf 126451354255462) (lf 14564270277) (lf 14564270277)) (node (lf 2056419) (lf 7674737322161552801800) (lf 2056419) (lf 2056419)) (lf 85769423487004)) (node (node (lf 58827831894059) (lf 1035933474257109050) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 1103486372377247766) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 972891874627551264) (lf 3178765) (lf 3178765)) (lf 954863182198259752))) (node (node (node (lf 13221798021) (lf 8412526040109193527340) (lf 13221798021) (lf 13221798021)) (node (lf 11437512780695877238806) (lf 8265105225299742343240) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305037) (lf 1130507971483648042) (lf 15101305037) (lf 15101305037)) (lf 3424597)) (node (node (lf 98966516678788) (lf 8412580087702768582708) (lf 98966516678788) (lf 98966516678788)) (node (lf 125907840311491) (lf 1117010363385856086) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 6493884492663606050824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026915279751708683)) (node (node (lf 12013838499) (lf 8265042165009354391606) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1130493675550572552) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 7969741114352389636108) (lf 8523800663) (lf 8523800663)) (lf 864776898818342940)) (node (node (lf 1351106279510458380) (lf 116556688949306) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510330785989) (lf 1130500273828397082) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195163) (lf 7969786164642314584102) (lf 3195163) (lf 3195163)) (lf 900825483422728232))) (node (node (node (lf 221195) (lf 94566456180780) (lf 221195) (lf 221195)) (node (lf 16644571316) (lf 109958679838792) (lf 16644571316) (lf 16644571316)) (node (lf 15034212566) (lf 1130514568956166192) (lf 15034212566) (lf 15034212566)) (lf 3514795)) (node (node (lf 2214780937) (lf 8486457135990288580660) (lf 2214780937) (lf 2214780937)) (node (lf 12027664485213765386246) (lf 1117010363386036310) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676909) (lf 855758700152094728) (lf 15906676909) (lf 15906676909)) (lf 109958679560203)) (node (node (lf 125906229436579) (lf 8486466144289054965814) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854109071898132676) (lf 1103500665089097736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007277) (lf 936831191234117654) (lf 2007277) (lf 2007277)) (lf 1116978477548830748)) (node (node (lf 3288719399) (lf 125351842578490) (lf 3288719399) (lf 3288719399)) (node (lf 119311441649815) (lf 138001460477984) (lf 119311441649815) (lf 119311441649815)) (node (lf 3457321) (lf 7969930285327948841008) (lf 3457321) (lf 3457321)) (lf 1026932871938015272))) (node (node (node (lf 112161729912964) (lf 954857686519414828) (lf 112161729912964) (lf 112161729912964)) (node (lf 12886466742) (lf 9150621000632472748108) (lf 12886466742) (lf 12886466742)) (node (lf 15369789603) (lf 1103490773510832196) (lf 15369789603) (lf 15369789603)) (lf 3539307)) (node (node (lf 85232590957989897410068490) (lf 1026919678603984948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120453641) (lf 136347898544218) (lf 44535120453641) (lf 44535120453641)) (node (lf 7583965233) (lf 8781397851398063046664) (lf 7583965233) (lf 7583965233)) (lf 123152819290123)) (node (node (lf 88859811120685952352403462) (lf 1035927976967716918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978771065159878) (lf 1130512367516958732) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 925793) (lf 7969903249436533407766) (lf 925793) (lf 925793)) (lf 819754091852234792)) (node (node (lf 62125695639569) (lf 8265060184905422045248) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526426882121) (lf 1130500274499485732) (lf 66526426882121) (lf 66526426882121)) (lf 3473717) (lf 117656200593448))))) (node (node (node (node (node (lf 286739) (lf 7516930088) (lf 286739) (lf 286739)) (node (lf 12886352044) (lf 954868682575216704) (lf 12886352044) (lf 12886352044)) (node (lf 6510288981) (lf 1130512369127571492) (lf 6510288981) (lf 6510288981)) (lf 3424567)) (node (node (lf 385055) (lf 963864885371519020) (lf 385055) (lf 385055)) (node (lf 35738356162593) (lf 8265105231896812109908) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542276) (lf 1103503967650562116) (lf 195719848542276) (lf 195719848542276)) (lf 3359091)) (node (node (lf 18143888236557) (lf 98964503085108) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852041) (lf 1035951066711900256) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 7674638242969750470664) (lf 811059) (lf 811059)) (lf 126451354222603)) (node (node (lf 15436529831) (lf 100064014712886) (lf 15436529831) (lf 15436529831)) (node (lf 62128917192777) (lf 1103512759985618956) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195139) (lf 7969903251635556663322) (lf 3195139) (lf 3195139)) (lf 963869282075574312))) (node (node (node (lf 4630618117) (lf 136347495776296) (lf 4630618117) (lf 4630618117)) (node (lf 169328347856932) (lf 1116998268758130752) (lf 169328347856932) (lf 169328347856932)) (node (lf 1117012018962530504) (lf 1130512369261789222) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293511)) (node (node (lf 1466515) (lf 9150620983040286703660) (lf 1466515) (lf 1466515)) (node (lf 14161600707) (lf 9150621005030519259220) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 1130534361910591562) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85765799510027)) (node (node (lf 4362346525) (lf 7379562420672666271798) (lf 4362346525) (lf 4362346525)) (node (lf 14027399305) (lf 136347495825514) (lf 14027399305) (lf 14027399305)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691)) (lf 7084369465202851627036)) (node (node (lf 90068884532267569981440010) (lf 109957203165242) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 1103496267982045206) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 7010555471708161441828) (lf 3162383) (lf 3162383)) (lf 100062672109608))) (node (node (node (lf 1122313) (lf 7084369473998944649260) (lf 1122313) (lf 1122313)) (node (lf 12282290327) (lf 109958277054536) (lf 12282290327) (lf 12282290327)) (node (lf 1826911) (lf 1130514568553513002) (lf 1826911) (lf 1826911)) (lf 3408215)) (node (node (lf 1237015) (lf 8265042163909842763828) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 9150593984532266614870) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644882660) (lf 8781280757807751200776) (lf 16644882660) (lf 16644882660)) (lf 963869282075574283)) (node (node (lf 12013887651) (lf 8412634131997808754742) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 1130500272620437512) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130775) (lf 8781505939988143390732) (lf 16712130775) (lf 16712130775)) (lf 8486466129995403804700)) (node (node (lf 95119232770189) (lf 117656200593466) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832804037) (lf 1130522264061280282) (lf 14832804037) (lf 14832804037)) (node (lf 3178789) (lf 7969930279830390702118) (lf 3178789) (lf 3178789)) (lf 105561572507688))) (node (node (node (lf 42333143932933) (lf 7896107278036934131756) (lf 42333143932933) (lf 42333143932933)) (node (lf 1414162721943142426) (lf 954875278705459276) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1013431976714764496) (lf 1103512762401538096) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506533)) (node (node (lf 153937533648904) (lf 8412679166894570913844) (lf 153937533648904) (lf 153937533648904)) (node (lf 118210990497987) (lf 123153758814298) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826572574823) (lf 6272631650169745866760) (lf 69826572574823) (lf 69826572574823)) (lf 112158642372619)) (node (node (lf 1026919682631049378) (lf 100064014581814) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707854109071898083468) (lf 1130488178260787212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735135) (lf 7231862349700968775702) (lf 8523735135) (lf 8523735135)) (lf 94561892663336)) (node (node (lf 7449468971) (lf 1117019159478976570) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 134704133701664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3375405) (lf 8191327250706466537534) (lf 3375405) (lf 3375405)) (lf 963886874261880872)))) (node (node (node (node (lf 1204357) (lf 1035951066443415592) (lf 1204357) (lf 1204357)) (node (lf 3691421747) (lf 105560633196608) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 1130517866685792292) (lf 6510288969) (lf 6510288969)) (lf 3473723)) (node (node (lf 3288473613) (lf 1116987273641672748) (lf 3288473613) (lf 3288473613)) (node (lf 12953575601) (lf 9150548947436481200212) (lf 12953575601) (lf 12953575601)) (node (lf 195719848296484) (lf 1130514570432561222) (lf 195719848296484) (lf 195719848296484)) (lf 3506547)) (node (node (lf 14832345229) (lf 900819985864540214) (lf 14832345229) (lf 14832345229)) (node (lf 13490512069) (lf 1035953266137808996) (lf 13490512069) (lf 13490512069)) (node (lf 2056437) (lf 7305766411889671651336) (lf 2056437) (lf 2056437)) (lf 136347495825419)) (node (node (lf 26940786647049) (lf 900825483422728250) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078722576) (lf 137998775877654) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 3350935) (lf 792724797103849504) (lf 3350935) (lf 3350935)) (lf 98963160465448))) (node (node (node (lf 11074084997) (lf 136347898544168) (lf 11074084997) (lf 11074084997)) (node (lf 1482931) (lf 9150503904843137646664) (lf 1482931) (lf 1482931)) (node (lf 52232909840411) (lf 1130517866820010022) (lf 52232909840411) (lf 52232909840411)) (lf 3375437)) (node (node (lf 12147990675) (lf 94566456623148) (lf 12147990675) (lf 12147990675)) (node (lf 46734412161093) (lf 1117009263874408532) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007335) (lf 1130525566756962392) (lf 15504007335) (lf 15504007335)) (lf 112155286634507)) (node (node (lf 87046201075363972919820304) (lf 8265006136212335362102) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50032947060803) (lf 1130480481410842632) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007253) (lf 6493929530858903093260) (lf 2007253) (lf 2007253)) (lf 819740902544556060)) (node (node (lf 1400994) (lf 1035940071326974010) (lf 1400994) (lf 1400994)) (node (lf 963886882651390098) (lf 1130525562327777302) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3293455) (lf 7969849213937586257956) (lf 3293455) (lf 3293455)) (lf 105557411708968))) (node (node (node (lf 1122436) (lf 9150404810258172526636) (lf 1122436) (lf 1122436)) (node (lf 16711606453) (lf 9150593976835685220424) (lf 16711606453) (lf 16711606453)) (node (lf 69825364451415) (lf 1103486374122078256) (lf 69825364451415) (lf 69825364451415)) (lf 3391835)) (node (node (lf 84023517546408279781031942) (lf 900818889976905780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7822338331541218279556) (lf 9150611998930776129622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076801099) (lf 7010438362724686807048) (lf 61030076801099) (lf 61030076801099)) (lf 100059450884107)) (node (node (lf 29140078370853) (lf 918834387998048310) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 1130511267736879112) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577650871) (lf 6051225692985136201750) (lf 16577650871) (lf 16577650871)) (lf 1008892086894460956)) (node (node (lf 130303739076749) (lf 7516930106) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 137999715434528) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211559) (lf 8781505956480817807402) (lf 3211559) (lf 3211559)) (lf 1008916274136809512))) (node (node (node (lf 81000834017446539126980612) (lf 7896125292435443646508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956087) (lf 963882477960216652) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709823844560) (lf 1103490773108179006) (lf 123709823844560) (lf 123709823844560)) (lf 3424615)) (node (node (lf 50031738724379) (lf 963869284760207412) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503909063) (lf 126451354222682) (lf 15503909063) (lf 15503909063)) (node (lf 13503521126143666995246) (lf 7674584199774221926408) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 117655261069319)) (node (node (lf 1026919682631049348) (lf 1008906379606097974) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1958097) (lf 1130494775330652172) (lf 1958097) (lf 1958097)) (node (lf 1040505) (lf 6494019608349008805910) (lf 1040505) (lf 1040505)) (lf 1008900880973791272)) (node (node (lf 1450033) (lf 8456585274) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 134705073340448) (lf 1777753) (lf 1777753)) (node (lf 3522861) (lf 7969930297422576746566) (lf 3522861) (lf 3522861)) (lf 116555749425192)))) (node (node (node (node (lf 1597587) (lf 1035953265466703912) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 1008911878103760960) (lf 12148170915) (lf 12148170915)) (node (lf 119311441764553) (lf 1130534359360454692) (lf 119311441764553) (lf 119311441764553)) (lf 3350935)) (node (node (lf 5435957257) (lf 1008900882047959084) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 8412724220483030745172) (lf 5033730115) (lf 5033730115)) (node (lf 15906676933) (lf 1130525565549002822) (lf 15906676933) (lf 15906676933)) (lf 3449251)) (node (node (lf 4228128799) (lf 100061598400566) (lf 4228128799) (lf 4228128799)) (node (lf 14564270279) (lf 1117018059967430756) (lf 14564270279) (lf 14564270279)) (node (lf 2056439) (lf 7674728314962298044424) (lf 2056439) (lf 2056439)) (lf 864776894657396764)) (node (node (lf 1333091880732491784) (lf 105559156588602) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 123159329734856) (lf 1130496975025029142) (lf 123159329734856) (lf 123159329734856)) (node (lf 3227913) (lf 972885277557686304) (lf 3227913) (lf 3227913)) (lf 100059450884136))) (node (node (node (lf 13221601413) (lf 7379508371979579588652) (lf 13221601413) (lf 13221601413)) (node (lf 34638307581975) (lf 9150539933640156676168) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 1130534359494672422) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244369)) (node (node (lf 14295474309) (lf 819754095744565300) (lf 14295474309) (lf 14295474309)) (node (lf 97926681079912863791333380) (lf 1035945568885227606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 5534653800828964536328) (lf 16577781959) (lf 16577781959)) (lf 8456044555)) (node (node (lf 2886000675) (lf 864791191529979958) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519691929477130) (lf 134699301470216) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8121147479) (lf 7969732107153134878732) (lf 8121147479) (lf 8121147479)) (lf 1116978477548388380)) (node (node (lf 24741897609229) (lf 112158642372666) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922681647172) (lf 1130493676758532122) (lf 186922681647172) (lf 186922681647172)) (node (lf 3408153) (lf 8191327236412815376420) (lf 3408153) (lf 3408153)) (lf 7516667944))) (node (node (node (lf 1638537) (lf 1026915279751823404) (lf 1638537) (lf 1638537)) (node (lf 136352328237236) (lf 1035937872572366920) (lf 136352328237236) (lf 136352328237236)) (node (lf 12913288357932668993566) (lf 1103490772168654896) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3539291)) (node (node (lf 117659959222418) (lf 7896161325630509187124) (lf 117659959222418) (lf 117659959222418)) (node (lf 8412670172896167501956) (lf 9150621006130030886998) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545428901930) (lf 738665108095631368) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 7516667915)) (node (node (lf 88253503491431971867082756) (lf 963870381855916086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301325) (lf 1130514566271811592) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040025) (lf 747680004065984534) (lf 2040025) (lf 2040025)) (lf 1035913684658733084)) (node (node (lf 1062944631225090188) (lf 123152819290170) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641372183) (lf 134701985955872) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 7674728336952530599984) (lf 3326247) (lf 3326247)) (lf 954875276826345512))) (node (node (node (lf 112711552966797) (lf 9150503889449974857772) (lf 112711552966797) (lf 112711552966797)) (node (lf 96114251527134608856825886) (lf 9150593979034708475980) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181492323) (lf 1130517868430622782) (lf 7181492323) (lf 7181492323)) (lf 3441003)) (node (node (lf 85231410240267290920763402) (lf 1008905280094470196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964805) (lf 8456585306) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211025) (lf 7305658325498614562824) (lf 7584211025) (lf 7584211025)) (lf 126450683035659)) (node (node (lf 88859811084653856798556166) (lf 1026920777712959542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1827015) (lf 1103486371706159116) (lf 1827015) (lf 1827015)) (node (lf 991345) (lf 7969876227838769135638) (lf 991345) (lf 991345)) (lf 94565516541992)) (node (node (lf 62126769446957) (lf 8265042170506912530496) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401685) (lf 1103473179177041956) (lf 5973401685) (lf 5973401685)) (lf 3375413) (lf 1008923970718318632)))) (node (node (node (node (lf 872488965) (lf 126450951569448) (lf 872488965) (lf 872488965)) (node (lf 819754100241744018) (lf 1035933474928508992) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709622493385) (lf 1130507971215212582) (lf 123709622493385) (lf 123709622493385)) (lf 3227973)) (node (node (lf 1204243) (lf 9150611975841031946284) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 1026937270790029396) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1130517869235929162) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 6375596059) (lf 100062672142390) (lf 6375596059) (lf 6375596059)) (node (lf 119310502109321) (lf 1117019159479009382) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056403) (lf 7969885227341442498568) (lf 2056403) (lf 2056403)) (lf 1116978477548240924)) (node (node (lf 58827831861283) (lf 105560230330426) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107619411) (lf 1130507970141470742) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 1071978764487606304) (lf 3195149) (lf 3195149)) (lf 100061598367784))) (node (node (node (lf 73735) (lf 810742498443296812) (lf 73735) (lf 73735)) (node (lf 12819292339) (lf 963880278936961096) (lf 12819292339) (lf 12819292339)) (node (lf 15101304989) (lf 1103489672254357546) (lf 15101304989) (lf 15101304989)) (lf 3473749)) (node (node (lf 116558702723204) (lf 864790092018352180) (lf 116558702723204) (lf 116558702723204)) (node (lf 125908377182403) (lf 117656200626262) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 7231754255613330292744) (lf 16711999717) (lf 16711999717)) (lf 94565113888779)) (node (node (lf 15235063971) (lf 8486403093894271664182) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1103473177297993736) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 7969759128750899150860) (lf 7986798679) (lf 7986798679)) (lf 918820093004709916)) (node (node (lf 1351104630041640972) (lf 117653784674362) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14832804051) (lf 1130507970409906202) (lf 14832804051) (lf 14832804051)) (node (lf 3440925) (lf 7305793449980110340134) (lf 3440925) (lf 3440925)) (lf 1008911876090232872))) (node (node (node (lf 352267) (lf 8412580083304722071596) (lf 352267) (lf 352267)) (node (lf 34638576115739) (lf 109959619362888) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843297) (lf 1103496269726875696) (lf 1843297) (lf 1843297)) (lf 3375461)) (node (node (lf 5972959255) (lf 954862084565925940) (lf 5972959255) (lf 5972959255)) (node (lf 12027736542807803314182) (lf 117656200806486) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906480301) (lf 882780298318970888) (lf 15906480301) (lf 15906480301)) (lf 963882476215304203)) (node (node (lf 125906229502117) (lf 963870382929657910) (lf 125906229502117) (lf 125906229502117)) (node (lf 8117504253868195217548) (lf 1130522262853320712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007261) (lf 972859988789952534) (lf 2007261) (lf 2007261)) (lf 85770363600924)) (node (node (lf 4228259887) (lf 1117018059967332410) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 134703328296992) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522857) (lf 8191327243009885143088) (lf 3522857) (lf 3522857)) (lf 1035940071326973992))) (node (node (node (lf 112161730035853) (lf 954857687458938924) (lf 112161730035853) (lf 112161730035853)) (node (lf 12886466742) (lf 1035940072937799756) (lf 12886466742) (lf 12886466742)) (node (lf 15504007363) (lf 1130512371275055172) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 1278107) (lf 9150611980239078457396) (lf 1278107) (lf 1278107)) (node (lf 48933166964745) (lf 8486529217773582450784) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 6494019600652427411464) (lf 974947) (lf 974947)) (lf 1117015860944044043)) (node (node (lf 127005875298467) (lf 1035927977370370102) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 1130514566540247052) (lf 1712209) (lf 1712209)) (node (lf 925761) (lf 7969930271034297679894) (lf 925761) (lf 925761)) (lf 864790088797028392)) (node (node (lf 91880723694654925561987088) (lf 8412634137495366893632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973401673) (lf 1103486373316771876) (lf 5973401673) (lf 5973401673)) (lf 3506485) (lf 123151745499176))))))
set_option maxRecDepth 524288 in
private def p25434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1344277849f02e612945a98ead12fa094406f84cb062e2d7a454c51d0a2e0cb41b88ef9097a129445448a3826e017c28e8517034613445ab8ef906e2129425e88a29d1b04dc02f804303c206c40d184d116ae3be41b484a51d4e3a340be4f0f835606bc0d88e83038e00540988efb02063a3c02e8b349e0f02640c68f07035e00540818f0500ba3c2606e8b8a9e0f3c247834f0d81ba2e925d1c0dd17453c2e623837118893c2602f87b29e0f063404c85850f6703745cb45858086078404485ab0b1617442d385850be204dc7618e591d1e127c11a87b304fe20a414284e704093c0e77b804319660784736851d0a2e3abc7778b39031a3c0c5f28371097a2f8c25286b3103e208c78284e517aa1ecc1004f038086078403080890b4e16ac2c2858b0be217447818bd51e0b06ac0d781b102623a3a781c04303c2134472c8ec3105208d4273827f050a0812780c137094a05f277fc0891dfb3aa472c4efb8312063459e45978d22165a77ccb5706e22d4a77bce611cda2e545e980dd01be2d046188329805a0ca2755c04101123aac0674ef5813a0222779c223028a0992778c6a30c113a6e1b48e9a9ddf026404a8b38930b045408d8bb492fb261c4c284e712f93bb661584a5191d394634f859e840339441004eeb846a3962774cbb9178612941b88bc09cd7142c735865e9dcf159c57b4ee5806a01e22e7c05f008604dc76181a30b9e3b0634f85e09d533aa42e84e1b80863b0a454cec1163922966158b571d86025470d48a3914622a427288a49dc7169c34e859c9dc300ac03c4edf93d213944f14edd95de279407787529db700b40284e9f803e173402681770b26002c2c2862105bd163e31480890b1e16c22e6c5cd0baa16142c685930c4e3a7a76cc58b1daf16ac0444ed59d36078474e8bbb188a31245a184fb15de27940798ed38112169c2d585850b16164c3128e9f9d3e0132768c08905be16ac767c6910c493b360e381aa9d97175432d86269d93010c0228c269d8f017c0f08ec709f62c7457789e5033608042f885850b4e17340448ec301e62ee2763cc2f19263b0c2ea858d0c4e0b7c14c8373193d3b1609881ae9d8704dc0bb4ec18336279275fc29907ae0b9275ec015035d3aee02181751cb204c40d78c3a915731741b88c58914b229445584eb115d3ae61b88c969d6f027c050810317753ad6412819b0f6d382e0178e0a9d4b02747524ea39d460222759c06b03fe167c758c69f0be53abe016804e9d5b28a451184eb143d3aae2d98ea98d2216aa753c1e11d362d6c752c08909f63a8e2d782030beb16342fa4ea18236047c5d74e9f800a0b7a74ec05d00be2eea74dc09d012a2d6a74ac3d7019d1ece0cd87bb09d61eca73ac7750ef613ac3b94cb38ab232cc73a8e5b1d2a074c74cc141035d3a5673c8e5a9d0b054c5604e79851e090c13f4e5b9cea305c7428c371cb6062c74a4e5b9cb639e2749c235050a386273cce931cf13a5e147827e9d2b399c5b24e939cea305c61b8133196606c42ac81ef03a606bc00a810317960174747809917e93a461f180d49d1f077402180891ca616ac142858b04fe174411a81749d1b0a1411a827e9d1704e412181809cdf39bc2e64e759cea2fd270cc1ff1c3205d2744c69d0b9939d673a8e849d0f00e40274e85850232cc1478e838ab20754740c1d91cfb04ec0d7434d867a0dc41a7834d19363234656829505ea39f41b98cb49cff1a743104e7d808a047c04485a70b5616142c586330c4a0e2422482dc9cf71a7c2d44cb3996639e66348e77851e0a02659c1ab189a32cc0d98c17036a2e245fa8e759ce22d9414182451ce703745d94e71806a013a2e9c0a301a516d62da867f0ba539be34e85929cdb090c1414e6b8d461a1a734c58d0ba9399e015804e8ceb1a8433a4e65814a040a731c0991ca539860518e5f848a034a72ec5d5011216342d7416782ce00440b74e5b97ea044c08a8bcb1cae2eca042c087010a396609b81749caf02ac0814e55813a394e0ff8e518be2393e2c285a70111393664d8371194d32ce65982829c9704e40c04e49878a030a659ce430aae32ca723c5590a3a143c0178031093932ce65982451766037c5fa4e45802600640b24e439c8222c42b888ac9c8315bc2bb88ae9c7f147c28b82f106ee0f9a71ec37708cd38de29782c108820f220a2ce370c11050e0a181450a51042607781089c771a542fcc6a10bf138e609e801a8c071a8c3014e378d4617da71ac39d076908ee066823a8d171a2c285463d8b7e16e634b863c8b2316442dc4e3380960ffc66946118caa19743084e318c721936351864c8c8b1a8c3224e2f8b7e17ee34b85fa9c5b15c44504e2b8a860fec714c0cd07b1389e1f9839b076538960078017059d0ca619480549c4708c405380bc9c43028c05e4e1f895a14a270ec0bd002a05aa70dc2011c33173434e85f09c2f12b425b8528827b04f409f85289c2b0dcc5b04e13846602f2192c32500a10ebe05483ae9c2310f41b14e0f8a32148c1f34e0d887a0d9a705c32700a50fae26f856286430c8402943e587d6146c1f24e0996ae10bc5b04e0782c6057400d4e0589be380e28f85131c0311142b14dff8d2a198635086609bfb147c28984df1bf710f42b14df9866210e26fbc3a70752006a6fac449073e10ca6f9c173032129de1c1838714ed) (q (ReplayFast.packedGroup 6 0x16ac34e869f0d2218cc2de85e10c4a03dc64f809706f2323c17e8f491dfe06827cbc36f1f2d3e7e5bf81d51ed706d47b54f9790b23aa40f283751f2d3e7604b803f05fa0e3c22482e29f2f01742178c9f012e047c01f80890b561a4431285a90d3e17842de85a70d3a18cc1bc8c8f05fa3d240d08eff01ee027c00482dd1f2b0f2c06a4f49807e04c4005813705be3d246154eff820a156c2ac81b11dfe01e403f803706b93bfe64f855b0ab20d8c5bf8069136e112c1c44ea9885e047c02e83751f263e5a42cc8591d520dd477f4f4b836605ba77fc42f10b23d2c7c2485981ea03cc7ca88591cc231e238cc05d0e32312c0f18efe8e3332a4196805d01d6156c2ac8f0518ca3ce45c2836302220d0438c485980ba09846258e9906ea06bc6198ca3026204ec0f48c13004221647cdc36f1951216601f8097011216a434f83790b0e216464b4f95885e3e541ba8f999cc231ca7cac42f1f2a0dd47cbc379191d3e5613080f306de10bc02e83751f2700fc5f28c47193e024c74c81af05fa30ac09d81e918163e46044818b0042165e2d5859700993e3e65a83d717653e361b48ca89f170da46564f6d98f231dc2178f6c9f13312c624842f06d2311a7c3cc791dce31ca2d8c5b101113dc61308f709f0b2ebc2178ba49efb3d3c7be4ea99d522eba786cf0d17c92e8e5d18be29f0731c463c8371085e31ca7c0cf0b085e312a7bfc4e5139d3df661e81e718f53c8e74e8f7d13a603f40508f229efb3cf41308b97189615b41eb84589ef70f142154275867a0e22103c187040e08d414282749e8300fc04485ad0cfe18542d586910c4a16a434f85e105f20a5416f849f0306061c098823503423d0413a4f798022060a7bbc51f088e145c16c83ed13a6271c21783d717493dd67848e9517953dce5bf8b89085e0ce626883388e9b15b4217874c9e9f07947a74e739ce62fd27b8c4d10ad227ba199c1e504c2002400580fd0666069a769c03f1da53dbe1eb8eaa9edb0da46394f6b850e09844294f699ea2077c61e4f679d3a2eec09b8e5c9ecb3d940f581ed183d3d9661b81e918f53ae675c8ca29ec70a1c5084f61987a311c2b6842f15e50a2e2b68261051609da7afc4d11399397672e81769dcf1344773458b8b16069a7aec26d0f2d3d6e09b8261036206827acc26b04de274a709c0391c253d5e13082749eab0f2c22f845c9ea731340e08c169ea307940ed8c509de700e47794f4f83da31327a6c28704093d2e06e8be49e93127c0c14f4788ca0e3a7a2c2791e870a141054ea981ba2fc20bdcea902f52f3e5ea81c1179d3d0614281b1040d39ee00680891cf6161a2f1c65b0bc52ff65fe8e7d18753cfe11982589e7b3cf45e541c18276070279ec2611899187e348861e9e77185c3144f39838606aa79bcee301113cd62d480889e6730ec1308c50838307040d64bed9e3a2fb2798c56f16313cbe2a882589e5b0e7c22484349e5711245824f2980be068278fcf1f01113c660f881f51445182e350860a9e1339943c7cf130f1e3c645de8bb51d5e2cd40c68bb9048e3c2278cceaf166a3c6410580a31e261e3c2ad8f29177209340c58bb7007202f408881cb04113ca61238f129e333c645c545a58c2e1692512c57114493c9e0e58ee49e4b090c1484f23975e15b45d94f218bfa177634285dc9e2739947894f1f8cfe16b278ecf1b171e038c5994f1b81c2037c59c4bed975a2fb406e8b5e9e27174c7898b8a9e3303745da460983123002132c21104ca182435185f704493c5e25a81868c9f1a8432749058ae22412783cf0716553c4e5da80dd1d5e2cd2753ce65177d1f0e2d780888f1f1ed4414878f04da09c43e187a704a23a9a3c7c8290aea1e3a31dc6a10c751e3e3c787c29d4f15bc413478f8f6a3a9c3048f130d46209c2fb82530f1e3c5610882249e2715bc4144f119d5e2d2a753c7b510523a9c13287a7042209343c74935933e24d41358271144924d64c3826d12693c3e2bf8b289e0f15dc5944f038422088a75bc0a5021a0402753c21304e2099274acbbb09a22f0a747ce0916691146079845117913a3625a84f49123076c0ee8c1890d701046258c451d6e048c74a4859853200320b7cef71d5e3a340d58eef02de003c0818e9d1cbe3c0c74780391df505be7538e5f03563a9c0818e9d10b23bbc7468f031d1e063477d8b3916662cd406f8b5f0466155c061816f078a2d3c27a886b0ade0dd41bd8e09112121ae26084b310d62d4c17a836f16b53c0e5a187b38f662f52747c1371d1d3bce11981649d4f00547778e8d03ba010c1418281050a09340b28efb0d5a394a746c283048a22a6732898490b30c5c42c8e65115139d65f28115174922a6027800f1cbe2612446c2111de5216618b88a9111a1dd442c818d01e6399459a48a9862e32cc0ee8171008606ac28e851712fa13447308985020600540078283050209340b28efb115126164c28b8b02262e3a4becbd5022604545dd8e57172d22a673a877b093e12f4272837111490c5e0f783169147068c2c5c0891cf6178218bc3170b16163618c80568b1739b428e8517097a013c14182811c8e09442634589864e015a18ac31500ad0c5e6598ef71cc23c0c7838b330132010c0f08e6d1e1e2d0c02f80890b0a16a42d585af0b12162c2c685e10ba21a0474681e1114607c40fa88a916ae) (ReplayFast.packedGroup 6 0x1c465a805d023a00fc0f680890b521a7c2f08c33040a312c2688261026e069a102c071186603c465a805d023a00fc0f68089051631940c684f903da02242d3869d04090a2e2d4869f0b0e169c34e859d00e2017401f8f39035606bc5c281b10262007c13bcfab00d60cbc076c0ed001901c6078828b00e221ac13b8751012e39b47b6475180e203c4145886b04ee31ec0f3811f00ba00fc04485a70b5616bc34e86910cb618cc31286810f7639b46288f831eda13c63a884fb094613c23ddc0f100ba047c038828b10d609dc63d81e7007e02242d586910c4a169c34e863306d21eec5bf836906e2156c7d689ef17c6128e01f82fd04ea138c251427585fa00fc13a47bb86d2017408f81e701de1eec5bfce7918ed1eee01f80890b4e1a742e183711db200fc04485a70d3a18cc2d586910c4a0bf427b84a3871e0e2c224833d05ba0a4c19d4277823e01741308277012e3e2c2b680490f7509de0f2803f0112169c2d585ad0d3a1a4433f86330c4a18542518b7f0ada09dc7c483691e8e31827c4c9ef06e200fc4f984e309f6316417e827590b20b8c149844904ea0cea5bfc1e5007e02242d6867f0c2a16ac34886250b4e1a743198371193631a47c5875116fd3d1e4f981fb0f75128e01f80890b5a19fc30a8f470ada128a7a3c369007e02242d6867f0c2a16ac34886250b4e1a743198371193632b43a884a290d70a2c4358edd8126025c1b48be890d701c4078886b18f6079c1458371023e017401f80890b561a442e88f471f123e741b48edc9f3b017408f8c7b03ce00fc04485ab0d2218942d3869d0c663e8425284f71f393e8677b8c1e9f1331ec6388c271f5231627a3c0f100ba047c038886b18f6079c01f80890b561a442e886250b4e1a74319851705160dc428e84bd0ab60da47d08fad1f1227a44f784e31e8e2f8e5f1846b1f453d1e17e84a51e8e2f4a7c4c05d023e079c01f808901de3e247cb4fad86e21d447d3ce7718e13e8676e8c929f13169c34e85c31f123b6676c846517c53e5e73b8c1e9f1316bc32d868103ce12947c44f43846a0a0a76ec1e7007e30bc63b8137094a0a0c11a817c9db331c41408285025e2f8a435c0f10a2e0a2c1b8851d097a01c408f805d04c221ac2b68fac90d721ac04b8f8a90d730dc0f2851706e2147425e803f0112169c2d585ad0d3a1a4433f86330c4a18541b88c9b10d63e2c3a8c03f05fa1d42435c9e904f605cc3dd4751889e112c16e838905260cf419d407180e21d443abce99187a0a0c12487b28ea321ac078807118f60a2c1a687511eca07840f58281051e30723a8c1af00320cec19e8369027606ac0d8851706e2147425e811f00ba00fc04485a70d3a16743198fab1f420d3c03b875708961d4476e838d185e1294649475189ca139c76f80ef0ea131ee6598c7a90d701c4145837101e2047c02e803f189a306461e81eb069a3b642d9c5b3050608d44358e61172d1d5e2ad855906ce01dc7d78756885b00fc61b8c9b18d232340c6802305f20132038c28b01e20d340388e991f020da4216842f09433a64624805d023e00fc7a780890b5a19fc30a8c4d0ada12843468fa718751a3674c8f4f09473d0c13b44a19d32312402e811f007e3d3c04485af0cb61a042d6867f0c2a31342b6825f1f12127c25084a30a161a3434286791f2e30ec27d84d916513e5e0c382351e893e2627b84f2869b025404580971f120da46308f39170501c607882691eca145c14583710a3a12f408f805d007e02242d3869d0b3a0d342b68f97035606bc00c813b06760da40388faf81de3eb64f789e909c627ca7d5c01f00dd01c619e81b1007e02242d3869d0b3a145c28e84bd00e23e8403b87578ebe1d6c27187569f432e0c5b78b7d16d60bf4252818b1da53e5e2b680f100ba047c1348f65007e02242d7865b0d023e0460c84a509e613dc7c4434d80ba31340d581af0362006409d833b182e0cf41a6802100de2e225bfc28904ed0a2e078842f194e2dfc62381e7023e017401f828b0112024c5f2428b81e210bc6538b7f188e079c2d586910ba20a2c7d08c72851716b433f8615194e079c08f828a96ff10bc7cb80950116317479c8b7e9f5306342c24fa5994e09842b68fa49f4f13ec4f94fa5993e156c2358be51f4711944ec4fa185060a0411a8f99048630aa7ccc03f1cb206341478c5c85170a2c5f24f9781e210bc653811f00ba00fc74c81af18560054098813b03d6302c044818b0b561a442e88175046a034c1418f85046e31ca078c37506de03c2102c5f104091c6601f82990e31216601f871985fa0b7a078c859194632a41bc8c9705320bf47cb8c7901e2312c38c8e611d413e4672c8f770b991c6614182fd10b2328c14c803f1f22025c02e803f0c4a1a442d5808903c630cc1248bf101ba3e12078c283046a32a404b805d007e3a640d78c33026204ec609818b004201342c9869d0b06003407880ed0e313e5e42c8379192e0bf414c809700ba00fc08e8eff1896079404485ab0d2218947c8c2df1eef127c27a4eff807e3a640d78c33027607a47c88c128b2f165c0444ea98c660e2a4e0c18d1cb90816144820490b30dbc42c8ea9085e156c28b851f06f20dd46478f9907da3e147bb83d7089611ac4e04ea986de0dd475481e51f2e10bc08f885900ba00fc7c28c9f0142025c04485a70b52))) (q (ReplayFast.packedGroup 6 0x15cc1c749af80e20dec1b681a5034e31ec03681e705fa0dcc1bb805d01d600fc28e8517097a1eec2688757011203cc4d747bb807e31746158eed031a3b1a3abc5ab0d2218942d3869d0c660bf401f82990e320b7425283cb183a117427d8ed8834b069c03883730eae27044d881a700e20dec63d806d03ce017426889ef0f76127c38c862304121a7c0d885e1034926c63ab807106e6069c4d889c198e60a0c1248f0c936301740d3807106f631ec03681e7007e03cc04485ab0d2218942d3869d0c660bf414c82dd0796117422f84f7071d1d5e0d3807100da0dcc3ab89b11cee31ca4d8c07106f6145c1bb851d097a069c63d84d1135f27bc3ddc7bb13c51d5e0d3807106f631ec03681e706e6017401f80f3011216ac34886250ba23e5c09b84a50e3205f47a18c7280db069c0368e991cda30f2036c07106f60db403682fd034e31ec1b9837701d6147428b84bd01da06ac0d8863501e6308c252868d183918d62cf805d007e270462e8c2b031a13ec100459f83c207ac60e40ed807e011c61d8c19031a129476a406d834e1d5c0d3807106f631ec1b9837706da017401f851d0a2e12f40368e490b3e03b479c8c1903d62f8c4be858e81db03b40898b688b3f156c2ac806306820d8c4d889b709d626ba036c1a700e2017407980ef0b3e01b40768f391cee30f2076c1a700e20dec63d837316e203b45b7459f834e01c41bd8c7b06e6311c61580ed83d603b2036c01f05320d0403685a10b3e1a4434f86250c6a2daa7a9c23709a2247a7a4c36d06ee324a0d3c07106e6069a3a8cc9f195a13443a84f4797aa3ce45b44f4597063ce462441a7834e025c045809500e20db45bf8c9f18c22e0c79c8f7118911d4616c851d0a2e1d4461741a780e20dcc0d3427b850e267a0d3c27b00e2069c7a28f7106ee323a7a2c1a71dbe01c2078c11d00ba03c276fc37706f6326a0d3c27b03ca017408e803f011216a434f85e1034e3dc42d586910c4a0984038836d193e0bf47a481a10362082462e84fb0ad227ca76cc45f071d39267768c239dbe27920d3c071034e308c13d81e500ba047401f80890b561a4431285a90d3e17842de85a70d3a18cc130807106662dfc38c8b6b093e0cf419883411ef206940d8837b00fa2e220d3c071034e308e1bd8ca6834f09ec0f2805d023a00fc04485ab0d2218942d4869f0bc216f42d3869d0c660984038833316fe2dac19881a7026e0dec61b4b7f86da0dec6564b6b807e0bf416e8f55071109ee038837316fe07b408e807100ba00fc04485a70b5616b434e86910cfe18cc312861504f63a646238c1305133a6401f829906da0a246248c3b09f60bf41c78f5505b90a2614c8e9903da00fc1b68c4905fa1c6416e849f0796117422f8187071e08d42738f4484f72dfc0f6811d00e23224076827b00e2047402e828906ee309a144c1ed007e02240d581b106ee169c34e85f103da31640c6828903fd09ee0f6805d023a00fc04485ab0d22174416c89c118563bb413d8c5c9383017401f808904ee30742c3c5a70d3a171c2c9803f035606bc0d88011002a04c409d8bf90042063c0ab804d04420bfc17c8c311c92308a13bc03f011216ac3488625094a1c641b681af18c204c44e040ed80ba00fc044807103823ce40d581af036204c40768377191e16a434f85870b4e1a742ce805d007e301c5be802104ed03b602e803f011216a434f85870b4e1a742ce8b6b00423b346158b6f053203b2766c03f094a062c72e4b6b8b521a7c2c385a70d3a167402e803f18162dac14c801f01db03b40354c8983da017408e803f011216ac3488625188e30645f18c1386ee31125f1c4a50e320db46244b7f80e20dec6268e99186e09a47b2811d00ba00fc04485a70d3a164c4148c69031a21ac1bb8c9a90d721ac17e836d195921ae01f804d003e00845c48ecd182d20a62d586910ba2313474c8c3704d23d9401f8f53031604cc0d78175002a08d411b80d317650d360ef81e918390a2e01f8c27188a316413dc1af031a04c40bb420586de3e4a078c0a1046e3aaa038c0f100e208141b88c97069a09ec0b48c790516161665a858503ce017401f81371cee12945bf8e5c82d309ec02e811d04c205a213dc0971f1905a665a81e710520dc464b803f011216ac34886250ba221ac13d8c6502d23e34346c4fb13e613ac4f54169807e02242d586910c4a16a434f85e11da60b7c0c7800b052a304c0d08c890272126c01e81b102d109ee1b88829196a325c0f3803f0112169c34e85ab0d2218942e8886b0b5a19fc30a85a90d3e1784319836919521a3442c849f0306061c0988235034e13ac13d468d83ce0a4c005833b034e0cf434684e5071521ae65a81e7192e00fc6198137094a05f41718235046e0f2c06c8bae869b03c40388cb5040a0174625834d065e31e408e886a869b0d341024b7f831a3192414c3711052325a435c371192e3bfc414c36905fa32a2102c071040a024c5f847bb89ce27aa3dacc33196a147428b8c970ea312f4228c4a513c508160788071196a328c1028c79065e312c26884510b0b39b4619445181e201c465a832f189601740758e7718ca0634414858508a21ed2197c05d007e3a6461981af050607ac098813b046a304c0c581750baa196c2d780890517044c5f8420581e201c465a82051d323dc4625420581e2) (q (ReplayFast.packedGroup 6 0xfb45cf83d715720b8c2758abe8943017401f80890b521a7c2de837f05b2111c1be82fd000a01b4250826113a63d044d380fb01fa15b46468105013e0a7c19d803b058202fa250c5ad0cfe1964196837f000a01b44148bcf07a612825c9c2470302061c00a849f01b60f2c1714b7d98e231145b58c9694e7047408f8c788e9b3a34002427386fe156c232846b13922b9c572819d04e630f20d3c5ab0d2218942d4869f0b7a1c6442c81a718e5001673b8004865f0cbc625417b82f602221e6c36d18f1001600283cd18ee307c036851d0a2e0dac1b78c71097a167463d43cd800a0f34036851d0a2e0db41bb837b16fe3d2461784bd0b39171e083874c8b3b12945768af309ca2bba1e6c11d000a01b402e803f14e63d9404485a70d3a16742e383cd180e0dac6548c2f195a15b44e9826118923d140e081af0356007c6078011002a04c40d8818b02ae01ac110810501790f3608e805d007e02242d6867f0cb201b428e851705b212f45be8c33185e30dc2b68bcf15e60f3416d8c31064629225bec11d00ba00fc04485ab0d2217440368b7d094a272c579826104e215b46258ec502f92df608e805d007e02240368cb510522dae130856b13a529ce08e800500ba00fc1ba836f06f2327c6548c2f19260a640f480890b561a443128f771d7e0b945d480f1879626ba002c005183e03c4036805d06ee0dec1b98c7118f631cc25282990e3203e431189eb8d3e18b2002c11d01e201b402e803f06ee0dec1b98f650112169c2d485ab0d3a1a7c34886330c5a18940028c27185630dc14c89eb16d5001602e811d007e02242d4869f0c5a17842d3869d0b3a0dcc1bb806d14e60bf476f8c8f17c60cdc19a84d1000a2df2539c05d023a00fc04485a90d3e18b42f085bd0b4e1a742c9851706f614741bb84bd06e601b45398c8f17c62e4c19a4a7380ba047401f80890b561a4431285a90d3e16f40368a7304c203f44e5809f0012028425282dd1f2a2eca539c05d023a00fc04485ab0d2218944148c89094a070476987190316302a2d2caf709c62bea102c03f0112169c34e8593009a000c72e40f1840a01b402e803f01e231e4638811f06e20de46398f6518f602242d385a90d3a1a7c2ce862d01f200142d28ee71879169679c81ab16f206c41a0806e81f30ce419a8c3d06823ce45bc40f1840a01b402e803f023a308c7b280890b5216b434f867f0c5a1964603837118fe03e476a80f10b4a098419c89d30ada328a2d2c37f0ab615642d2856d08aa0e0419a8a731e163ce41b145a59946312c19a8f3906822e12078c205007e01b4611805d023a3d940448ed5180e16a434f85bd0b5a19fc32c8c7f01f20c1c17985af0cb61a042d586910ba20dfc2ad82930012002c07e826101e20f2c178849f02fa09c4279838708d62b9a078c11d01e22f3c5d78c4b195e06bc1ee85a49dab16a434f85e10b7a047402e8e4d10520ccc76a4c7f823a30cc77f8c3681f30dc42d6867f0cb216a434f862d023a01b407c8ed518fe3bfe2b68ed988c6115263fc11d00da017463f4ed58b521a7c31685bd023a01b402e8e4d10520cd4130833d067e0d0407d8c8d17120414763c03700f531fe77f8ca30672312a5e7c56d08b103e62d4869f0b7a169c34e86330b260474036805d007e0014004804d01fa03e40c5826110520dfc2ad846b179e04a45738ae509ca0e3a603c06d192e309c64d856d13a6098462281c1180e062c4054c23823a01741ba8379191e309c0f480890b4e16a434e869f0b3a16f42f0862d17c60cd4002833316fb311479c81ab16fa06c40374be383d2017419e833f068231fc5be8f39006e31147ad807c9727047402e803f000a0ccc0268c450316070460349eb86720d0460c8f3916dd27062b68af2840b0bf416c806d00ba00fc28e8517040a31e460f811f138231ec7b284bd094a02245798aed0b4e16ac272869d0d2218cc312838f089a0b8a4e0c06d00ba00fc1ba8c7305320e24314cf770e310e2631186250d3e1a4431685ab066a02241a081e316f23ce461e420585fa0b641bf805d007e04741028f6506fa02241c483cb135e017408e803f011216b433f86590b521a7c2de806d01d63c8c7c78eff038206bc1eb8b9302623b345ca43898b561a4431285a90d3e16f42d3869d0c66047417e806d00ba00fc16e82e30526002419d80fd01f20cf41308389105204a42528bd2840b047402e803f040a0f2c4e0808903ca07a46198c1907ae06bc5ca85a5802a0352102c375023a0bf402e803f13d602240f281e9040a306414c8f3903560b745b781b10c520d042d28faa93d700fc2d485ab0d3e1a442de8625034e0b724e0c3750b5216ac34f86910b7a18940d38f7710b126be05180d4834f0474036805d00120a6407e8261040901b60d3806d012602545ee8e7717b1208628e8517184e316425e818d09f620820d2c0eb022626145ee807184920a0a036c1a700e2147428b837706f631ec0368c711e92069462c8e6d09f6309c25e818d1043208441284eb105906960d3807106ee3e9c036c1a700e20dec63d837706da147428b806d18ee06946308e6d185e12f4252818d103e20842728822834b069c038836d00da39dc63b406d834e01c41bd8c7b06e6017401f82fd00da079c0d289af1cda31cc62884d109f627ac59480f30112169c34e86331363) (ReplayFast.packedGroup 6 0x30f2199c06d01da0a2c2d28377066606bc0d5813103621d5c61b863518651d5e02e803f011216ac34885d100da06347298f5902e90cce02e803f011216a434f862d0bc216f42d3869d0b260a2c076806d01d6269c31a80019c9a313479e83330002273c1c183348c6b13ec2b68afa8b4b147428b8c9b097a18d2102c005051603b40368c5118b231a410280051d3230740cc81ed023a01b402e803f06ee06bc5fe8c650262062c2b685a51cb90a2e076828b0506090c0028757050608d402e803f06f60de46138c97031a077408f8f0501123bf4622428b81da01b41458e9906f60de45be428b81da1eec002805d007e0dec1bc8a73184e31c40f4818d011216ac34885d11eee309c01f8ec305151eee002875786f2316231ac4fb0c69069e16c85170a3a12f46288c1d18d2319407cc56d094a2bca076c00500da03b474c80f91cda08140d3811d14e631ec61e837309f60a2663984d115e9069e036800501da3a6407c8e6d040a3df417e805d007e02242d385a90b561a7434f86910b2618cc2de85e10c4a069c000826118f613ec4d88afa800301b402e803f01fa273c0008007009a07d40d042059e6631a44e68f7f13a5069e61e8c3b189a13ec57d8af50ada13ac625871906e6311a07cc0ed06f603e453980711d4103e60768e6d06ea001402e803f05120dd40768e99000a017401f8c3d1876077c0d340ed85fa0b641bf800500da03ac28e851701f212f42cf80ed023a047c63d863509f6314460e8c65040a12941b98aed09a21eea31acafb15ea13ac5774205807e30745fe8be3094a062c2e640ed800a03e42cf805d007e022407685ab0d22174410282831cb608d47808ef6840b001407c859f01da066402e803f01120b6428b851d097a0bf4036863510d608146198c1f186e0dcc13087571c9121ae16c85170a3a12f460e8f3318d212944e54635833200142cf806d0c42081460f89eb186d081602e803f011216a434f85bd0b4e1a742c9806d01d60634102804d094a000463d8f3d01f9188662889eb18d1167e7b2859f1cb503b62ac800501d60dfc17e80f901da06ac0d7813b03b206c400c82d900ba00fc04485a70d3a164c319862117f20df431a8c37031a21aa5fcc2fd05b20cec19e834f071613ec21640ed85b2145c28e84bd01da3132310cc1d17fa31a40998ecc81f30bf4002803f06f603e4043811f14e630cc6328281050606341428235034a3e4462541a5835e06ac09881b11c3103e61bd800500ba00fc0d28283046a03e46198c65031a07740448efd180d03e600280f903321884314c89103c63072310c0f9034a0a0c11a828106ea017401f80890b561a442e886211f3230aa310c05d007e02242d586910c4a18a207cc1a506ea0bf4002805d007e03e40d780150276301c60981dd18562fe4010818f009a164c34e86210c51304e002803f183a31745fe82990042062c02685930d3a188416e83cb07ae03545cd4c0785fa0a0414280f9035606c41ba803f011216ac34886250ba22f8c27a8e53093e063438c8c2a97c70a0c11a8c1d17fa062c75d40f9987630640ee80f8974709843d841a586ea0bf4002805d007e2e8c0d281af02762f8c60f8c51180207740c680210b2d2f8e002805d007e0d340d34ba386ea001402e803f05133d440d3c0891eee069a0d2c00500ba30ec61e8c1903be03e60c68f770409001600281a501f200141448be305060924603836b1745301e5f480dd17512f8e14480f9000a3a640368abf9e920f342768585157227ac4d34ab998ee0dac63849eb84c215b44e94585879a32b41b58c9a89db31241b58c44879b0dbc1bc8c9285130a240028283049208d407c8e9900da017401f83cd19662ae4276858506da0dcc6248c9f03ce27aa414c829011113b616c85170a3e111c1f684ec95730a240028283049203e474c806d00ba00fc5d48b9706d2079c5d289eb81121d34414c9eb0b5113b602e80a107ae2ae455f84ed1d550f3616c805d0ab6145c28f837b06de26fc23583ed18922ea425080a107ae2ae40ce8eaa851303e40028e9900ba00fc41489bf1efa022414483cd18ed0a262d4869f0c5a03e44df80051d3201b402e828902d20db41b98b7f0e9a327a4dfc37b1f3520a607c80051d3201b402e803f137e3df404485a90d3e18b44148c3d172731dc63d83690e9a31ca414c05d007e02240368b6b0b5a19fc32c806d105215b422a857d15f526fe1b78c7716d631224d3cc97189632d41b882611ebe328a0b4c06d00ba32d462581690e9a328a07cc0051cf203e23a6c299067116162c28c4a8943274c4e4844d137d03e607c84a1023a29cc1bb8c70894303e40028e990e9a01b42508c3d18e231ec1b883771f0d12860028e990e9a3df402e803f011216b433f865901f201b476a8eff040e09844e689d309a213ac4e584bb192e0dcc64742079826312a07cc00501f2069608e81a481f3001474c874d1efa01b402e803f011212842d4869f0c5a081c63c8c7b06e631cc14c80f8840f001474c874d1efa017401f80890b5a19fc30a85ab0d2218942d4869f0bc216f4250806d0512098407e8009000e21640d0849f0362081a144ce9918960dcc2d6867f0c2a16ac34886250b4e1a743198e9910520a2462344a185fa1d34002806d00ba00fc04485ab0d2218942508c7b1726111c16c85170a3e)))) (q (q (ReplayFast.packedGroup 6 0x134400a81af1891022e28b81690a3a0b6425e81a50002147c0458369195a2f146178ca9094a395c2b68ba907da0f5c56c408b800203ac0b48f651cca00047848bcb17722f0c74a806103823ce40d78bb716ce04c40458ecc834b05a4000828b034a03ac1e68e991e9e0cda1e6c0010516069407581691eca0cda0d2c0011e123b7c1bb8373034a134464743379cca025c0008f09007e2f045e583711d2a2f0c0e08f39035601845db8b670362022401083411dc601ba145c1691cca0a2a199c4d1172d0cbe62684a518310a2e04b80011e1200fc5e581ed05163a6474e8e9506e603ac5e480890ada169c2d585ad0d3a1a4433f86330c4a19642518ed8851700045e581ed05fa0b6404b8f090a3a145c25e8bb9094a0a2c74a8373179209d44e0428b800200fc0e08f39176e2d9c0c58e9e84eb00045e58bb9094a0b6428b851d097a07b404b837f007e03ac1be8bc90ada1c2404485a70b561a7434886330c4a09d213cc1e9183105a60b480011d4d05a61b78169040b024c04b8be882d300041bd80eb06f20dd40b481e506de09e41028e65178909e6000825f9cca2f02102c00100da39945e141a7846e3dba0b4c36f02d23a640008e65177505c673f859282d30814000837506f60de40b881a502d203ac0f481a6840b022c04b8f44834f0184000803f011216ac348862500da2f144df8f771cae3afc5d441a580022f0407e8c4482e300045dc80fd183105a60008bc3188e03f675e810281d704840928baf1cae2f22036cf77000f00fc030858f0e3100060008093012a2f6473b80010126001c5ee4009983e31ec28e8517097a31c42528aec800f01b40038001012a024c5ec80010116024c7a3400784c21ec40248000800b0a1c4cb4001800a01b40d3800701d632cc736859f0002081401f80470a3a145c3d8880b100a13ac0cd84d109ca200c45283710979000600081a7000e002400280eb1cda167c659805d007e0db407e8089023e0cba07ec007050608d414082850002069c004836b06da00140758e6d0b3e16ac34885b301da161c61340ed807e06340d240eb800e069c000828301d6076c076836f046a0174617824917520f344df80a102363dba076c1a701d6076c0038283046a000402e803f031a39642ea865b0b5e022408f89be81d7001c0d3800106de0026141823505020a1401f8c491d3206ac0d78c2f036204c40c681dd1c31001e000806d01da3a6455f80eb05160004199805d007e069c00280ed1d323da404485a90d3e18b40368b9301d60a2c000833300ba00fc0d3800501da3a647b480890b521a7c31685e10b7a01b413080fd01f600240038105034206c40da81b302e201b413089d300ba0db41b481691ee615b403c8039182d05c64e989cd1efe32b2075c00101da3a640368abf01da3a640008c49187a0a2c626833300ba00fc0d380051ed202242d6867f0cb218542d4869f0c5a16f40b8806d01d60db41b48f2302d2311c0638bcf0ada0f541e989d315ee115412f84cf0a161a242c086a104f2181411e428b80020ccc02e803f034e00140768e991ed202242d4869f0bc216f4145833706de31da19bc00100da017413080fd01f6001c08281a1036206d40d9836f17063b94607428b9d320dbc62440ed866e03b4036800103322afa076c33700022ae419b800101da309c1b58c2e81db0ccc0768f6505160cdc07681a7000a01b46268f0b065a32244d3856d05223d8c5ea428b8516069a19bc33300ba00fc0768f65011216ac34885d10b521a7c2f085bd0b4e1a742c981a705b20cdc2168261183e31ec0c684a51d8510b628b851d097a0014036805d139a274c07e80fb1396001c08284eb034210b40d881b5007601e45c443378a2e03b428e82d9097a3d9419981a700da017401f8337183e30f463d818d094a2bb472e8af30262139419cc1ad0362080219bc0ed0666017401f8f650112069c19b858718310cde036800101da0cdc28b851d05b212f4199805d007e3d9404485a90d3e18b40d3836d06d20ce4145c1af051606aa19ccc4d02d212947b043378a2e147416c84bd185e16746564333823a044c5ee40ed86660dbc0d3800100da30bc0768c7686670dbc0d38001185e312463b81e9035e06ac08e828b826206c43ab41a7800200140368c61034e0a2c1998e6d183a31a428e851705b2129425e8aed1006062c5fe84d106d231720d3c001000a31840d3833386d631620d3c00518a2047402e803f051631a40f680890b521a7c316800118c201b40d38e99187618841b68168834f31841b681a685170014000836f18c10a261308237122d03b60c68ba2800301b414580011cda396c07684fb100e08160c68ef681db03b4002828b000239b472d88210b3e017401f8c1d040a022408f837718c9081601f85a90b561a7c348862d0ba2081461d81af05062ff40988235031605d2102c37118ba01b402e84d106720cdc57a8297070631541878a468003081414580ed00da0ccc74c8f7d05120474000428998f631c461e84fb06e20a22000c05d007e02242d6867f0cb216a434f862d0bc216f42d3869d0b263a6414580ed00da03ac2d28377134e3bfc00045a59936311427d8261139d0cce102828b01da01b42d2837714e601b4076828b040a16941b88f6500ba00fc1998c7b183e31cc27d818d15ea080426881b10356) (q (ReplayFast.packedGroup 6 0x9840418c2b174a329c77682371239020e078806d1eea148428b80590496020c74e808b06da04620bdc72504de1cc208cc2610232273448b84d1034a30da08cc261023205ec0d281a79ee230da0d2cec9026e08dc5c78ba90666026c2c5417b8ab6156448f8331122205d61b1835d00560c8208cc00116822ccc7a98b648117046404540f180da3dd4290851700b2092c61e8c19172e313411b80f105b20ddc6258f810ada259a078cc4d0a3a145c62284bd065e15a44c1406d8a42145c02c824b00da2efc1bc8bb9171608dc28b851f06f62f041f68bc907ae15ac4b2406d80b201b41bc836f0a42145c12580831d3a147c764837b07da03c46398c1f18e231e45cf8c7705320f5c21789570fea05cc17280ed071103c61bd836f04c2147c28b83ed1d92156c235817b1f0a05d40508c2b191e328c07881a682f7245c2508c33046e2eba0bac42f1f0a30cc5f889bf014208dc04d8919011216a434f85bd025203da045c5210a2e092c0008b4116662d2c747828880db148428b824b187a311c60c8b97046e0de45cb85170a3e0dec62283ed18960f5c217895680b30164036808b1ee905a663c8bdd0ab611ac63b846515c9022e757808a8233098408c84d113de15b43da41198a2e147425e855b196a10bc08c846b02d232b2091c12305b20dac0ba8c731f4a328a0bac55b08d605d463c8f71196905d62178abf02d22f7463d846509a22b920b4c26113d627242328bf48247147428b84bd06fa046619384c91c8e014a045c0010a3a145c5a08b4b16ae2d9413084d1139a3a3c1bb84bd08a22d4a036c36f0106022c5e28bb5013601b2045c36f00b2020c1bd806d01da03c40458bf1013626fa078cc9f01362f92076cc7701362f72045c42f16d5021e0008b3901362d6a02cc08717763a745ea8c47189a306402180830a3a145c02c808901363124276836d06d60cbc62584bd1ec101666268c19008600045a185ab0d2218940458c4b040e0db414c832f18920b7c17982f5188200c60188058811716b433f8659187a15b421780f108b1021e1b78c491832010c0008b4301063a741bd8379010e02240488e6716e1021e6238c4505322eec625842f00022d0c74e85a90d3e18b419a833f18820216018804e8107020c0f281e3183d020e13c8c3c80db0de4764837b06de3a7404485ab0b5a1a4433f85d10c2a01b41058083046a174a041c28506f23b240428f5701062ee2042c3791d92307c041c1371eee05f2036c5ad0cfe19646238bbb1892312c5ea842f08ca03c4229400180da05d40008283049222a2000ce65011605d4041808700da00045dc8bbd010a2eec1408283050a08d40764085811600045de8bb9031a02141b88bc1065a05d4041808700da00fc1ba8cb31dd23b0c2e6836905fa2f12042c085020600540d780851cae01b408c8cb302ea0004784897d09a239d208cc37b1cae05d408c80dd02462fc208ccb8f02322eba042c08b02ea020c043806d000200fc5dc8bbd031a02140d581af03620a0414181311d2502160c68001178605d4036816917760a0c11a80850baa13d432d836f06f2127c3138bc50e322f020bac17500da3b747368e6502ea022c1b8806d000200fc28e851717722f045de818d03ba0dd465984bd094a3d9c3598f0482eb01b4736806d02ea39dc102417580da05d4140817b1cae040c00a828f035e18a43d9417b80da0a040008bb903ba0a3c5de41759cca022c0008bbd177206340008bc300c201b401f80891e0a16ac5dd86910ba23bac141408b9cee01b60008ea70116000403681751d3206941ba817b022e0cdc72b8bb482f70dc41968001007e145c28f817b1c9a22ac5e08f0b012a395c081805f002e0cec1b48373067a02246498eb907da169c27d86350ada1a7456f863308920e320bdce65000200fc5de8e9d012a02242d385ab0b5e1a74348865b0c661894340800117962ef404a836906e62f145e484f10c6905d6036800102ea0dcc075417580da0dc4000825f011601b4732834d06ea0cb4000803f17962ef45dc8ee9012a06347b3800117960cb47748bb906e2145c28e84bd06d20dcc1458bc504ea1bda036c06d079a09dc036808b1eca39940008bcb02d22ef45e18bc1177201840ba837701d505d60c6809500023c2401f80890b4e16ac2d6869d0d2219fc2c985d10cb20f4c5c5823702f605d4271813106710f4e0c6809500020ddc5e4856d014600041bb8bc9007e034c06a823507960f740ba8457178e000c207804c84ef01b413b83cd9d3239940b4433386662eca13bc08b00da3d9473282d90a2e147425e8001179605a45e18bb904ee045c5da4277894a01840008bbd031a025413b8bc90ada208a145c001007e06bc0988e5d02ee03ac2e682fd05150cde0908117171d0816049809517b101b60458e6500d906967a88f69187501b6000837b01d60dbc1028379177a2f0c5e28bc103be01b2045c00101163a9a0b4c0011ee9022e0b480011e12069414580eb01163a647a783370b0a13b426883cd191e0dac64f433782d23a6419b8e570206005404f828b030208d41e98369040a32a45d48c4907ae017c75543d380023c243d98e7309a23c3219bc0011e122f145e583691d29022e00081a50516022c7328336879b0dc41b48c92866f2f141b58bc085170004784836d16fe0dcc5e28c9f0206) (ReplayFast.packedGroup 6 0x45b28f71168501b61bd80091d323a740008a7300da2d2c6398c3d17ba31e421780ed18f63df426886f9024631c43a6862d0d3e16a4044808d1cce2de2076cc7900022d2c5ee8e9906de0de463b80ed18e209cc0228299011216a434f862d066a0cfc0428c6c80db01b40008eaf16ad01b6004806d010603c2036c0091d320dbc03680839d0e3a642ac82091cce075a036c00116860984036400981062ee40218bc300c200245df834d177a1e3c1488bb5022e0a1c04c811906f63dd45e580890b4e1a742f8816902ea394c7a681b109c606b40988e5c82d32f2c5de851d0a2e2f1427d80f71d5904660048083177e0a445de8bb5050e000459a816906de04647ba417580022cd40c48e0b176d05a65e48bb500022cd45e1878f0ab615645e2846b08ca2834198817513f9020e041800918e601745ee811301f631445ee8099183e010c0ee80890b521a7c2f08c7b00022d2c0b481a1023230f20d0c1dd00022d2c09b84d1034606cc0da8c011ce22de20b4cc5117ba026460f804303ba31ec1488c7709f605a40d581af036204ec304820082d3026402181dd011216a434f85e1187a04dc26881a31e32209208cc559064e382c0298011005607640d640fb86f603ea017c02f00a503ee1b78bdd18a231e421782910ab631dc2358465051a283207bc3770979020e004829101060d3408e805d01ee30ac62e8ca717ca010c1438099023205a465181a501f505a60008b5717ca329c08e805d0ada022450889a30b4e03bc34e85c3005a04bc2328461193e0c94650411998ba2f941438ca70522311c130899f1346041e27289a081ef0024148808301ee04640b480fb020e00047338b38820f0d3414381a1186e147428b836d06ee30bc25e810683430264143811d00ba06840d2c04306da06ac0d881c71d4a394c0c48c0e83430a1c08e805d00862dfc0d581b1038e39540c48c1682d30024148808301f6399c0008b6516723a3c5b082870ada284208cc11901f7156474081aa81ef00241488083069a047402e851d0a2e070407b820501f60db41bb8ec9097a05a413082071dea16a434f85e1034204dc0d341a18056156c2ac81a1036201f4190835c82d331345ea8c49050e041e27d8eac81f7002404182910382156c2ac81d5022203ec0b480f706da002404182910382156c08880fb01ee04dc0218261069a047402e8377020e1a7c2d481a5040f1d44649410784c201742f08f71034206d45c440fb869a30645ea8b7100860a1c08380fb0ae61cf2102c00116ca2d0c59c84d104c209ea0e0cc3b1ee231a2041c083035e04ec0d581b100120d3408e805d038230ac62e8c0b17ca010c0c482871cc507060048083035606bc09d801103620dec148834d023a01740e0804f00022d0459c8eef1df6010c1438e528383156c5ec8c65085e0dbc2358c6108ca28344e4826d15cd05a65e98f6b16dd020e0048083188e09840008b5718ba0a445f28287025600ac1bd8051932e268c0008b570ab6328c227844b132a266402884688257311c62e85591f3d020e1b78082823300047338b4681f7047402e8c3b16e22f54083808f050e04bc78f85c481ef002414880051cce156c2ac81d5022203dc13080fb023210bc5f88f6b170904664cb8855050e06d45b440fb97b22dd46328107085e1cd207bcc3b16e22f546258107050e10bc39d400580022d0c5a38b391d1e09840024083810630641308009183a0a445e98287132e10bc1bd8c328107002408c834d0522020c1bd80f680a3106c02840f78086047402e812b04c204dc0e085a90d3e16f42f081a103623b840b4810501f603dc0508f84838306946308be9013202220d2c089013a026c5ec41698056156c28b85590a3e01f476d835d01460c7c1888e908257156c2358c3b17aa312c6248287085e1194506408380120a442ad855906c604441bd855903aa156c235816904c2020c2178735135a27244cb885500d204ac5b441698ab611ac61d8b7117aa312c6248341050e11944fe411980022d0c130837b00d903e663b8c730ab615645bc836302220d04083873e81e300042ad8b651d1e2d8459c89eb16863ce408885c7165d020e5c28bf11952041c1a0873280db156c23580011d1e2d845ad8b3908ca2722004c009000203c459a4009801200040788b4a8013017400481ab03623ce40e0811d00da0dac078800101062d5a078c1190011020e0008b410086020a036c05d023a01b2045c57715f501b67648009035e06ac0d88f39038201b41b6808b01e101b60368009035e022c28b851d097a00045a08b6516a63a3c07c8b6080db00240d7800100da022c59a406d80120de40d7800100da022c5a5406d80ba01b41b78009035606c479c81c11d9203c408cc08b035d03c6000808316ad022e008804e810700045a08b5b167a2cbc0f480250682024402ccf3700dd002628e851700b201b47ba811d14e631cc60f8c3d18f60ddc26884bd18e2002425280f313c501b60368bbf06f603aa036c37b14e50166000805900da3dd40788083011604645a5412380022d2c16c8f83062a05a208cc3770245022e2908517049609840458c2b174a329c11b89250ada0ddc651408b8a42145c12582d90116069c11b8f711765022e1308917123e10bc2688edf1969020e0008f110a2e01b428e84bd01e23dd429080590496))) (q (ReplayFast.packedGroup 6 0x28ae2be86ca944f105c13a46cd8ae21b32506c151032618a44fec6610bb5127600a800f02d5000e04a800285c30a541704003800612724f5c9e314b6138c52f49e389ce139452b47c9856a0acc3e449d3809620ba02cc09100b1273e29482a11383120400d41a9828206a23e1c7c3031a27024e6c0a30482034a16ec3f707f6100454d40cb852a0d14013806f00b216840658ecf05b9272e223846893930e741d944ef826613ba332ce6902ed178e79485e30cc927060c58da8937f0bcc26649b1840e158a4d6c155134f08ac4d1c6a3091d267e0f18e1a87d70fac10445f3850e17ca277c18909dd1fd666487f519e1265e06f8cca92fb3d2c0ba49778a6214bc061495781060702492cd210686330a48fc52d09b6380248bc55304f61a4a455c5fd0bba064a454c5230a320fa2452c5311c0121ae26684cb08f209da42ac49b0b9d20962fc822a8b97125c2b1400b89be01dc1b340038016000c2e5482389ba158a410c3390771202e07080e31aad1fd606f8cd68faf0f446b047c39b42063c6dd47bb8312062c68447b58e0e18a23d9cd6919e203746c647b19ada03746c8478f81c2358234ecf150bfe0ce434345e58d023c52277c1dd0941127624e817688af148c293814a8623030c05e81fd888609d20fcc02b00a5033e08d80a1019d07ce03084d1026e07cc250817708ae175c0fc831109dd07ce0f981a30bca3b041888f3503fa13ba0f9c1f503e61a7427747579cca0442329c32f0ca51d461d2854f0a511d362118e368e7f141c113468588ea121a280c5010a061a1239dc43f08d51cd627a8cb28e6715840888731806601f2392c4e308ee134a036c00f00d91c2623a84890e0f187433446f9872a11ba37bc41f04e91ace24486a3864217f2350c20f044902362a5808c8d3f13cc34ec2e50f851a660db81b31a811a5e69a81b51b4d1a460a886708d1f0ed419c86990aa51a2e19884d28d130cc4219423b8a8608ea343c39b07ee0ed2342c3b50d070894340c3c90c8512ae25585288cff0cbc30746798642121a339c1510c5119c623a84888cdf14c42b1466b8ac204420a4c7eb0fae0ac43e54147828e0524294466580be076c3e146638272060a32ec18b0266055a32dc5770ade298a32cc6550cb215c42ba8a268cb32cb42bf8a2a8cab15dc2b7857b1451123623a848c8c9711cc23b89768b930bf42e482e2866b10bc19a4649860e0c0c6bb46418072030a31ac47f0c671534294408983b607fc0448f288c6309dc26d84dd010118b60e6807c8c5311cc244462587360fc41da4621862a197a062c43b04e90306062800f01810b5e31e810a859b0b3400982d68c3b0f2411146198e1215c438346178c7619842438505076518562a783ec8c270b1c13b4609828a3c52303c4e509ad180622584368be3017403085d5073a19442dc83b48bdf0ab424345eb88fa11ec00d45e18422099a2efc06100be11d426c45d5873a10e22e8c00f02c9173e119803902d5173672886228b970b7c2e4c1710099171e298852d02d517162e28ddb060a37522e2c2f905fe37622e0c4df06c901be0488027068a01ba276c32309d916f6010804c8b77120c29445b3888214bc2b142a98886158a153c2a9054e14a22d7c2a1059d16b61d282748b57005405e45a9882e0e9471b45a7852a0b722d2c2a105a5167600c82d08b1f14ac2b1458b9c9e3aa22c3c27b0bed0d3614a82de85030d34140458588be10aa2c1c35500f90a8615182a10a5115ae30185f68ad3073c2b1450b83ba062404780250372128a278c0a31c2513b62ab84ca899f3b2c16f44a380b63aca02cc05b00b112860218e5c893b01142e64461808a3c0222cc0391c39115e0f185ce88ab0004747445380023822026c03f009901be02d806e8347017c0d142e1808a0b8216fc04505bd01ae02d806a85bb011416e42e3808a0b8a0bcc04302f105f6021817c82ef010c0bb40cf8082033a19ac0610669114634b868a885b1a5c33743d78d2e19221eac6970c0d0f4e34b8662801b1a7400643cd8c32184a1e4c6190c010e3630c85ee871318642ef437d8c3216ea1b1c65d0ca90d3632e864a8673197432043378cba18c2199c65d0b810cbe3428678864b1a1433843218d0a199213dc6a304f50c7e3518672862b1a8c33543118c2e1a0a172c65b0d010a3632d85ca851719fc2e242898d3e1872143c69f0b910a06347850a84f71a1c285400d8b06003213cc0391c4509de296849c84eb14bc1e44083865a020a075c11d01d509ce0008ef884bf00045b2423780022d82103c00116bd08160008b5a838300045ab41a780022d4a0d2c001169d06860008b4682eb00045a1416980022d02095c0011679048e0008b3882330004599410780022cba07dc001166903e60008b4a81e31a142f540ed89be074a044ceb10bc1020e73b800480db005c16a40059cca0012028c04100862e52004c015020500160048e99000a3a347ba4005800200145a580511db600041938b4a80a3001463980091d3230f403680fb18f613445ee80011696399c07c400580da0a440048e99000200145ab8c5d17ca311c095828704c200ac4d1899f00a20dec0838ca6800b002403682911d5e3a640008b47000a0dec102406d801200040368083169501b6036800116ae020c004406d801201b40418088811b0bac1f440899d32) (q (ReplayFast.packedGroup 6 0x28fc2b88a42946f2a3c1ff8a369797268c1114bc981a60fa25e3c5330a6e2b7a5e1c5330a72262a2bdc551099913662bb857a8333066419684d8978305540a98778977f10fc2344bbb853a0bc25dcc33114e12ede2a8862e975f113c5d74b9582a22e542a94bb5873a0e6c55d4bb38d2a154a5d7c39f1c51241e20d86f8920b24144834ba994c615d44fc4a6594ca15c45304b9f973e2bf25d2c43f08dd2e8e0a8882e973f15c457c44359c6210d25cbc4250df1283e5078b2f8aea15fc57d4a0f942215c45074a89873a0e7c54746538ca637e2383c3f9151112360aa8707091927061b98b2e88ff11fc4e04af3855a2bca2f1c1db0bc5080604e84fb03c208025cacdff0ce117b62f68b938ae615f458c496f92e615c44b74b8f8d020eda5adcb5b0bed291e0aa8a46945b0ad41598a2c8c8f083c48443898cd20e246f943d9844a191c1ec4a47948e210a5c5c4430ca128360b98a0c8b6f17e42db4b8988ee15042718b8582e6129a2eac5d51707194c2694b7f876e1b0434243d7873e11241eb8f2c96fb1b042474b7987ce2dd61bb83e896e3004400a80c28d07083c157868296df04445b5c03301852da620783fb14612d9e20583f714792d962078a3696c3102c4634b5f870e012c6924aed95da37d25adc64d08692d5e1078af496a70e7c2248e2a969f0cc43924b4b8022006416746338a5a11e43194b47880e102c5274b4383ea06ea1efc54b07be0dec25e44039686100c20882dd151d2d0e5a58b4716852d2e5438a9b07fa28ca5a3c3f5081228f25a1ca4f07e62b1a5a0c5330a7214d44c14b3d870a0e1c46148f388ee138c26a48e391c623cc22488ee91c7113422588e2967303346be4b358802104c51e4b3388fa052a597c37101a60fb21b2c70b06c92c364b7857f125d2bd60a7822295e70e6413a4651874a106413a46478bf2191a1ebc65107ae38aa577c29f06752bb61eb86508e0b112c38248ed82aa23b2573c017002602f2240c54d090214a2074c04b01d12b962278ac0957f00ec1684ab98a9614a254ec6b3045513be04c84ee93fb27f40c847eb82aa053c3f54a73873a296e1cd8abc94af05540a987688c2f0ad430b48f791ee18fc1d948218a8e14a2341c6830771199e4108666948f054c3bd4a25856a121a502c5fd064218a24f1c20f0a8209ea486c20f0445242e351822a92131a0c34348f786421a122b3c56709a523b60a9876e91830fd42028ac091770dd425e47cf82a618a23a8c54509791c36058801a8e170da41b34705889a2ad2308c61104cd1c0e3e785810f791c06380857d0aee2a6a380ca990af22aba37ec6fb0ae215bc55746fb956215dc55946f78dee15c42b98a988def2ac42be8a9c8dd31ba437b85710ade2c2237bc6e9161615dc58646e98ae615f42bc8b2c8dcf1b9c47b857111f51b9e2b9857d12151b8e00b801301851b86009816a8af715ec51146dd8756006a36dc43d0b1d1b5e2a583e28d870edc360c3390ccd1afe34a86bd8bf218ec35cc2250a120ed235bc4e509d6296235ac0cd1c651ac61d685288b1702742c541458bc2051478146af8d5e281c2b88a048d5f15d42bf8ab088a3114433b84d88bcf1abc2bf85810bcd1abe35785730ae22852357ca290afa285a356c6ad0afe160447b46ad917615f445f4699897a132a33dc67b0aea3c3a34bc9e314b919ee5128a2288cf0e5421284668cbb0b240b0c16104ed18be78385710ade2c9a30cc6190ae215fc4604619921615d445f460f8ade15dc48546078bbe15c42bb890c8bdb2c142b88b008bcf2c2c2ba8a148bbf242c2b789088807100c20283f11481172648184eb121513f620283f111d9135e21f87568947023c25144638d321a5a230c0970b91001e04b8006886f14bc3a843d3804219721bfc1e708c10d8e21d86f6801711140054349800238521a3c05d00c22f0c1b88bc100be2eec74c8bb906ea2f2c28e851709f90cde02e805b021506fe36583d3086e017402f83370d821b5c0df82110c1e099a19bc70b0bce018402d84dd0e06177c33d833706920d1c15a82b106fe1ba436e84d70dfa018402d84dd0e06177c33d8337068e118c1b145e980ba017c2f044d78ac2135a21bc3d30e161b2c1e9843689fb129425e8618886f179c2238363067a158421b84e0837f016c02f80f1037e053c35a443780c2017c21b870f09fa18bc18f84d908ee12fc30c44fd886e1c3c030805b06920d1c1bf84fd0bd211bc37e45e9870217a227ec4fd0dd20abc2f4c4c50db913f621184210dba0e0437e44378ade1c421b1c05d00c2137438185df0cf60d8c21b86fa87a71b2c1e985710e1913e62b8857f0db5135e20f846687a7179c26b806100be0f4c2ef86070d86137438243d38bce135c33b83d30ae21b0c26e870508ea122435b44d780c2016c02f84f909ae19f433d838d066e13f40de44f980b6017c2f484f9037917a6030805b0bda0cdc27b83468bcf018402f85e709ba136c37186e50d7217a430386e68bd3016c02f867d071a06f40fa86ae8bcf17a402d805f0dc2137c35e87030e02179c0de81f50d61179e030805f0bce0c7c30387048913054c24445e98bd21ab426f86e30bbe11d433b83d30912054c35746ad8d7e177c23a867707a612240a986ac8bd3016c02f8155037e17a42fd83d30d9b1cfc24446cb8d9a1b2a27ec4fd068d) (ReplayFast.packedGroup 6 0x23120a4c1490f920abc3e84d89816a02bc23f45a5807616926a1c2330c811f263e481489a6b0dc41b4832a9a1709ac13889fa96ff00cc08846dd856a2dfa33fc0a90db9098e26a867f04c516de2f5815f133501ee019807a81cb03942db86a099b70a9c1784a9d82a62a7266bc43b0dd124b648a892c8917054c245822a993f327c66b8cdb0316363a66bc18f0312336264fcd8b19ae06346c44b478aae37b2245c6a309151c260a9870885bb0b745a3840d08222a1a5a3c2dd168e2b1a5dcc3951c192d1e16e8407151d208e2968822953724c41818d1e93d30e94654499b89ba09da258c19b193d0a361a78aee82b3062c099802109620564146859882f305e44ccc021133116d617a834c8b4f063462241a383ce068a2cbc2f50b4d05f604b8596819f05f42da80ce8b1713ec2c549999cde0132258c097009912ae25884aa9267130426e886a926324c468c82fd1bd924c617a82f91a49247654d8413168d246e49989e904d6260a42ec97b143a09ac4f0485390a624c4138899a90a709bc136891a90a324cc137826d1239211e428884710a609c4431485197722144135885c925f24bc138899896072c0c0db81b31a5d2c0e69581b51ac9281e1cf8432938f11ac2154919969a133c5aa483b8a5a14c409c816a899f00dc296852f053e34d21bfc37f094a133a3dfc52b0a5e14c441d87bf07e20fe447047bf907614ac29887bf1a8520ee296852b1076350c1fa8b0302a6204a41dc52d0a5614bc1f883f910751efe1fa88f88e3714ac298825c8e2f09b41378918825b1c6c09681290e2d1c6e3df81270e351ebe13787ae937b25544de826b140d1f064e3896504d6282a3bfc77f14ae1f024fbc9f713f6160452849f78aea15cc4fb468b88ee1a2a67fc3a5157133ce1cd83f507692e0e1628a2688670cc45c1843299d3137c70044a3803e128a65ec39f13c532ee65d8ce9197206cc65e4ce9836a06dc6744ce7874a10541f44cbb9976339c0dc8cfe998f331c68581b919e536864558226998711e4661416189ba0b2c0b04d6180f6075a6a5c52d0a62352a47ac52d0a561332476c097012a317a0bcc133031605e241dcaa102a61fc23c5c78b11ea054441d489391da224c0a7880c9aa33a143fb4d4b8396059a3f5c7eb0a5a14bc6a5876c8fd714b429787ea9a97054c43d4d438a5a14bc2988a970fd2054c46c4d419cd6121a332c627026607743324d3f83d607746334d37826607740bb461b9cfe186a69ac34f05a927564ea8b048497153412542678422066c1334d2185d613325c2c54117092fe67908bf899c30c542fb42a98a5e0aa2668c153041e1c22661c0d509791676008859c996b00cc0404caf8066006c0588080995b0c0c6ec4ca988820b1c13a45f3807e17ca624c0951891329e2ac81d315b5312604c809d19c117ce020804519a1055e04a81db026a00840d9818f03fe17cc0ab487388863122015c02b00f9215e1a181b710e520ce01a807c8ecf215c41981530ecd328e21d8415194300ec13a4c9f84e2084c1314c9b873e1a22513c3a5144d267656b83f7154d24ce510899d04e224ca64bc117013616c245ac01300a51e4e40d879302aa1de2425c14f02a223fa418c831116a053c425483182a605444184c9384661162647c3c5191b10ec644c46f06da11a263fcc7f01c603746b94c7f99123332340cc7f01c61a02644c0df1a1131fe67880df199131ee2b785770ebd31e618d846e98ef04f42e74c7387fa14dc2a98e3b15e931c608b8d5098db0b4400b80bc98d303fc07d4c6585320b7a62ec00f18b91dce3ef80690ee5022609a81b30111317600b82d081ab05040c040ab81560352628c02d018531361d283e68e9f1d3c50b81290e791d3e09681270e9d312e05180d693ab27541388968989337dc13a4c47875a0fa2001c1dd0005165e01f85968287050c0c2462b8c7618aa340c0dd1ad1189678a86810c49311604a804c9883084413d4be38a5e0eec2944467887a119a5cbc07717c5197621e8b968c27137c32e436189b6184a065c04101950d7e1b0856106bd30f601d8e25017d30ee06e8d7a859f00ec1674109821238bc78a4c37835e075a619c0d116f130c61d48102985f0cec0024c2b822202943204c278076030a611c21d02051e263c483310f05307e0cd81ba983300e40b2416f834205bc08346b18a961ac260bc1030221304e6098dcd1a8606dc6d54c13982606cc0dc8d3e982734dc0da8da4981f36dc6a581b91bbd2ee6137826d10892b6e0d0800512fa04aa0b7c1ab02de06d40ba4145833605122e8c0150ba12af655e8bb915b5302e14f801a980f0cec23d829f04ed25f60d5897c834713440d14c019c7e0fa25fec37106e60f8a5f8cbf11161296e5448a5b1529243e2a68b650a511ebe136890e8f331ebc7ae8798966b104459a4bf9829e06425fac14f1e052fc6595819b13e92da6057801a8433085c10c801a96cb086c5b24583806e160a5b2c21d00351ebe13782710f5d2d1e2068411146507ce0f581f295372d1c5b28a9a922b09b413789149327101c5b4492b932609c44954be9887e163a5f2c0a7015214a25f1c4450b812f764c5826b13e52f562b789f290db10fc2b1486990da15c44344bd3849e196251bca3708160fdc5204867955e0fdc56e486590ca10241fa886690cb21e41fe8864979f))))) (q (q (q (ReplayFast.packedGroup 6 0x140e11185030aa528de23c8a369c33084c6ec4a57816e02c42f5483594ae1dfc0a8883490e30e1c4384e15873234b23f4c7e906c12ef605980bb0b6d0e3e04e838e975f0f0470c4b9b8ab61d5a5cbc05d175d2a2e0898bbd022a395c5cd458b8a8e38521efc1e10b15032e29183de812302440654179831605e24ceca8b133906666db8199172d0d9603a803b06c9397615082d580760b525e4c54b05d60e9420b8bc89cb714a415083c1059d0ae615c8362928b0acc4a24e479c8e254a72cc3ef08de0b7215cc2b91a153956175854b1c7139361d38d0a9c9302cc1d38e069c8f2aac558887d096226e26f7c1cb00f92ed620b8dee91cb10042068a8c880b10141fa88e487672ed41d9493182e2319248dc20f1241230616083668e0b1c14498485190a2246a186c3e7061a0fb2383c8c10e0d14de29a85368d130e743444e3b881a2a8a71cc3a51bbd26de501826b136d114610984508a6f14dc29c895c8c23084c3084e3189be16ca717cb6713e538ae15f82171a1515e62bc89729c5315d450d4e2797ca02fa711c3ad18652a5e15f8a969533154437e4411881a104454c4e1d9d6a1dda70cc0a9184d369e2bb8da69a9b13746a647e988f611f468547278e4e1fa254bc47905962a5a0b7c16f00092de620b8b789867153c619443388ee10ca545c40d08022a2a571c2b90e1924c64988ae282df255c0b74e0f9942006a54bc52f1bee243a383c707152d1fa63f383f90fd1342e05d8d0a83ab074c49281d4947728c41688a3a946710045194d95872611ba6c6c0a50201342e059801a991f15c45884ab98aee3cc233fc67f1571307e20a8c8f14752e3e1ce8b8f1e2928f621d8a3c94cb105451d4a3d882a11a24c7c151183d112e226844b089e28f2493c077088a04423d7c43d1765196e32d8a648e7b1cf4493873d1a16263a39ec73d04d61ebc4a14cc19aea344406e8d9496b7084c0cd8610924b00d40b548c9828e06b2228c19b08a11ed610787b48c230cc41cf80ef0c2210e2072c12907f603923c0cf15073e03bc5ad476b8d021fd46c680e11aa90f660a7815111910d062a183d8867f0d04492833f068a33021c4c78102aa1daa0f8c1510ce607c41c44e0d8cea19b25d9c4df0cdd185e30b8bb29bd3137c2c74dc98d4619ca360c6c10d0d307e60f86709b6f137c03b81d6983f307c33440f581e603d473d4a9181de01a408544d39522134a6c2c4db1c1935ae12180d4997f0aec6964b69816a2da21a0c341197d35360af81d89a67136c21e866e9a4f36dc693818b1b9134760c48b3e9a2f136c70c4d13881a199a1ecc0cd041e0f6267fcc9f18fe038c06f8681194706246654b03831635aa4d9ccbb1826038458149a989ba0aa239fc6610bf21cfc24449a5831e33ea47dc8fb134a0e144d448fb87020e1c4d948f18a5e2f941e0834e8ad715ac11e478b91261e2a471c8e311f623c260fc38d183d31c62b78a608c370bd45724027868a009c17a82950b6a186c15b4baf80b601846994b61915e07c451444f383c213ec27945338a6e14ca4d0c27113412b9614a8ae4960b2c6c2b88b1695cb01147684a438ade15dc541473989be2ee2393c3f5080a1fda1c7c4fb071d17361e280c0823b03846c8411b823a046c08a81211b0904762e68113023a35622e6cc711a99165e2cb85cd00dd000e17e800282f705ec393873891f723ec22788e492632b94582444988961124521472f8e5e383a421c9310f2a05440a98842965f1d842b8875c963f2b7454dc57115c12a461e58b3507f6293a524cb1f1521290679081968ccf0ad43338a2489a72cd4520840f158d0fce1cf80ef09a50c261f98e270c560c221d4c3a90179291e654852306c1291616184ca918b23145b088d8918b103c20388c481d3103c074473d8f5e26aa397c377115105ee0bd87278e5e1cf4138872694770e940624a11965e28422f2c5e51c69217628085528e5f09b4135872e8e130844384424184820fa2429c85310b914ce29c853312c928de2978cfe82df3a0c0b74a31874a328a065c2f5019514f629e8bae9263088452341f3808607ca483ca31146d1a7e21e89068903086c240444d947629242268a44869f00e471c429f887a11ba0b6c039003602f4320816d057e21ca01bc037053e0d3c168456d824a15b434f42fb953624c417f82fb05ee345a54dca9b1a260c141808d1c9a2737a41838d1295372a6c6f54e1b816e02c423f4e1985860d7270ac419054538262218a269c0305fc0a54dff842608ea6f9c47906c137be175854b074a0f8a6b1c47317092a6e54d8dee8b9f04fc24a85ce96cf2bec077875e963f2c7c59084eb164d2c7e27284e7163d2a465928b2d09c62caa543c54b07d128ce2068a909463104c200840d1461264e4c98b6714660ffc5434d2d888209d2451c05f11452c0e6b18b031a59377e1f480a3179137660b980cd0479039606680e49bab00ec1e28e25018537360a98a05940a08aa6ddc4970991194e28f83bf0b1d134e198865309a527362398a2485470e9413a803b05a2005c151829f053a0fa472f80d3139a001421b4a3585b20fa2516ca2d146a0ac45334da78ade20b26c7c5771adf15c44174d158aa21ba23e4c21117950d0668b83411a2905263e481490fb90b4e01d86e305a5358e0318b031ac606e46b74d8b8022005405f47d1856a) (q (ReplayFast.packedGroup 6 0x208407180df199d208666e80e11ab11f8e47288668b5b2b84066898c8607365c6ce830319c5134e1f785ad09a50ae605d82b88c9320843f186489043378468682ff1bc51f8e18282f71a1d1f063e0827104de26423e0c91104da24a21d5c3ab104109ae4ec8a1704d625ca3d8c7c1125a09c448a89948e872abc2728ab28e6b15c47144733937a24ac136826f1225050653b8140857337dc15c46998afe15d453146979312033456e466f8a4a149c71582168c93344417c8de48c87123c31482b514f518467958aea8a971d0c54a89bb14d20fcc5474429933a10a228dca490e6912e60668d8289572a7c71a8ae888570ad4557442995e238d455340e79db6039a213c38712950f9e20a8a65053a28ea183c7a90afa1e82164c3770ba60f9a116c9eb109d05760ae822d060a0c1c6eb422d9a0e0c04681415d920e3422073c0e7049a057411682c9057a0a3c002836908b61cea1b3c113022a03ec72b8118859308b40ae8253059202e421542c981722474103422d845a057448f8426845b08b4213815d04a6039c05c8b4b1c4a14c405a822f0bd610a2116c15d084e02bc05a82330bd616dc13b821982061cca0aec253049a039c164828f02ba147c28b855b000a0dc410c8bfd099a08b41b9834b058e271a116c55b0a3a145c2ac82771e4e392c1b3836f0d3108664e080170675057612980e70a620864116815c8433109c12980e7045e12ac6c584b91a6610ac10c44b9884e039c12982c9045e12ac61e84cb12660822255ca37099512463d9818b0f6111362a58e1f1bbd0576213816302ba1254214c67f09950b2612682bd85060a4210cc5311cde0af416482190036028c39786b10995109e12984cc870b0e141c083870fc50e1640883830fb5085e13a856104ed039e76d825301ce085c05c8426842f094c10b437d9afe1924669421781ce085c5d286e8867f10a4226421781ce085c155c43f1911085e07380b90806081c1cb8445099a136c337414194c228bc1c28a4e81cf3b6c129865b0556094c073815d0999039e0738141078a0f1c12984cd092e0cfc2698216867f094c1be42178a6226c20a0c2ab00320044129824d01ce133426589330fd2020419f8217067612440a08f17041212ac209804b1a3234043218d23198a215c67844ab8956304c3ba86110ec91246129886b0ac2039c10b8275099a132c24884b906d6274c37444b98a360bec25bc36f0979085e12984cd01ce0aac265893310d61564248821717c612e4214c1ab02950aae07382ab04a61a5c26642ab84a6132c29880e7099a08cc4358561045e156424880bb1bee09d421480b3096e342c155836906e611aa19fc33f14bd112e225894289a72b1c2694cbb9bee34b234bc2bf1a1512ae20984aa8b8b171434b4ac7966a2b1a656cd19198a0d146924a71894a34a2528ccf705ee33d24f5c9eb19f20c146e049eb860e0c0467a49a59b4e251e6b7882a928b25144a347bb934a1eec678818d1b5526966de89a51b45241e6568ddc909f33ec6e183031b8d0ece4f58cfa817f005c00980be81cf039c2a88907049a14cc2a986950c76213c1198a51055a15442bb83b30df929462a8842710d6158464449eb9b860be46e2484f9a2a039a308c5771c3a1fe4403871d0f6e18443f144b7896e1136153801a889715c44a04449889611342248a508fab15c42be8a508d6f1f4c2b887d48c87340469484d11a4517164f586b6867f039c1298643067e0df41f7823301760314291851b09563b6c12684cb099a24cc31889d306d608242e2884f19760dbc66145c587de0c1417f85c5031e36ca4e9c0c50a46147c28d8edb13a60bea427c3ff111512ae1ff87fa86fb093421d84cd058e125c3378aef0506001219fc0e704a6190c19f8edb049a14c426584cd1ce208cc0598bbd1cde21ac06b807f0ab208bc73982090956146c1dd836906fa304c1b7836b19850df6445837d109d12ae03f84ab198e15c4417876115c2263445880cd03ea01a4697433f81ce094c76d84cb099a11e43218e71067e12dc4e98559046621aa4e9c43b045e2f8c71e433f867e253610281a505ea069a19fc2fb049a10ec2988d33104602cc06b80bb077608bc04084ab1ce611ac1b9833f0fca29c44a68a85009603342728cd4867f274c19f4cc78fca21dc542804b09ca331a739c75d15ba20ac45689891502012c03480cd196d39c621d84970cde0f141034e3395ba2be42278b2c8c87190c563c40f07fe2b1a321cedb0852190c26584cd08f238cc1cb8a771a4a274e2b889d29c6708cc1b045b389b616ca54dc39705f5190e584875d105604a40258ce281cf039c129890681cf094c32d8253084e039c12680d9153638cc06686431b1d38ce2b8898c86fb03346be837d0c87015c719437d8fca0cc440440e784a62b7455786870c860df412689891056033402580e68f3b1e7406687e6970b15c44bd46b78d6e298a236c37b06de11b2579c3811501297e33d890f84a618ba185c38306151a5e34b8a5e8ccf10ec21283a50a8e19441878dde8c5711cc333430b855e0c2c31583b886130abc16d830891b317ac5b2843691af18d423f890e8a0b14141db440588ee13ac5c243f9880a235c1fc88d8890f11d42438af304f539be26d886a9cd710ec5c14e49948e39246544e69858a2ef24fdc9f90ae227ea731c1531219) (ReplayFast.packedGroup 6 0xac27782ab042e1374435891d05960afc1de81c30e1a005403944ef8056085c2a884dd10d63b1c33783bd0c2d134e1d28c33047f0b2c15f88d8842f0824015c52d0aa2185c10b802b09ba074c0ec8e9903f2301c27784ca8057110c2f5866f0aa200ac59a84d305960afc05888d90ab2301c0188ada805700ac26542178aa2085c26e81d909963b1c49942178c2e17ac1f7866f0aa216b459a83a5099611e411f82168b5b17ac036866f0c2e1dbc2d646178c9e17aa039c07300361eac26543bd89ba21ac01883bd099517ae2a886e90c2e18cc221806d0a5a015c3dc84dd0ac617ac6ea82068c67154430b806d0c6613744358e250dd210fc0818b6e8c67082431946178c6619bc30b84790f7a266c76380310e6e0ef626e81d708f2266c2a6852d186e301c4ab8147077a158a3dec5510dd21ee639b866f0c2e11e40d587ab00da015c3f28a65082a081c54b46338a5a185c23c87bd0c6613740e981d9133607e43dc8e9915de13be221849f0ac6068409581c1024605a4030836709dd1ee65a581ae8c671ef433786170e6e00ac68a423f806211e45778adb152e06ac3d5402b8886153423c852d052208fc12181ab09ae00ac3dc8559029618cc6188b7e8f7b185c23c87bd09ba0764763899a8f7b154437486170e6e01b43de81ab0f9629943f2c5510ade15dc3038e410cb6369c56f89f3042231ca3e5c66f08f21eac2ac8a968f7b10ec23c827700621ee62968563180e2b6a3d5c21b1c011da61d28ca10ed11de660380048edf28c41d284150ed330cc05e473780da1c9e2a886070d7e1bf238fc31d18f117ae52b899a80e7137423e85eb00e630da1fec7cb07fa1f9a35fc5010d7e154a34bc383167a231a337c06d1e5d16b62bb8413080228fa23dc7b10e7a0b6c428405983d60162214c54f0a520fa4122800480db15bc03685ad177a11ec03685ad177a266c23c8655049a10a45a085530d2a18ec71a808a8b5b01b432a80e71cd216b4305c56f08f516b6156806d0caa039c12684c11682154c34a863b1cd215bc1dc842888f71034214441181ce19521f9cbbf06461cea10cc0e70cb101b6393841100da154423d83f304ee02bc10c447b88f611f45b4441b88362e92208c5ad00da02bc05c860b07de104421f8583974a160c60b460b80da2d0415680b90aa61a54305863b077215dc723464f8ade104c2068a388c2f1544265406d80da16b62a88519849a1962214c577156101b62a8806d0caa039c26083f30a3a34cc37443b588122722036c3b50aee15bc0368a83085215bc28c89551a26103427f86168a3314e403fc56f0dfa103403f44298ade25ec55185391c76154c34a863b1c6a2baa036c06d076a19640738913098d0ed632c85770ade262c2bb856f150601b41da8da70e46039c6c58185196a15dc2b786fd0dd22c8c457875f0836103432743b581ce0e9416280b3082e244c10b866f0a321c7a03fc5771562185c521406d845e10a434b83b5001e0204051825b00fe01b42d6407f81ce130400b801500fd0ed634b86590e6e039c26083b48d2f02cc21445ad8b5a15c44a38b17115a1a5c21581511acd1cde2b7853314661bf42bb8a430c2e3cc22d6c761150a22c42d687690f5510a606b8cb5020210a43b787790e6e15c44a38af9162e1d74456869701de05446a7473792461cdc4ef89c510b626d43dc80cd02a21eae0348d2a8ef327d43b08afd0b5a1da40778d4e8edf035c08084291b4e39042b78577163238bc56f898b02a203346a7442988521c8c12d476996362e8c458442988521ba238fc5310176096c2f580e7058a09dc2ac8529030e37dc29bc1ab08ad10a6263825b0ed2362c05f807f830a0cec1da890f08521c7c29b807f10cd1da612d80e703560ae40c38b328eb3100456f4755854216ea3a9c7bd0afe1f4a3a5c76f0b021da23a4c495086d052e0a5852887e7136c1f9414b829637da29bc53715591d062bf87688e5b1624237472b8f8633dc0c48d048b7704f42dd47278e461952392c0d51ad90a062a18280806b00d46f744118aee1042310c6211ac51c5e10987168c431884339468f873a1a3a2a5c3310a951c8e26080e68d2711d423b88168a971c947068b888a6f2a9c55784e30a95114631c860304790a061408b52885310a44b1853f130110a62a0854315ad0fce522827680ff01fc349872280ff01fc453885b1116223c43b847707e501fe53981f500fe066c29b863f0d0e10a44b18abd08a114de078832f037a23cc29b471f8e3e1de21f8c72710261fec1f887f08e3f2024413871f0ff61eac3dc8b5b0fc91a4e3a587410e921cdc3aa872d0eb22a24198853f08a101fe4f3892313a226d44f68173066201a403f8d3a8c9f01a40b98d3c8a97152c556445188ee114229bc06914f90ed61da85770fc50ed629b85530d2a1a4c31d864f0c0615dc1da89151c6a2aac1988a66876b14dc48a83b51c6a2a321dac39f076a10e4077871d0e5638643a94915957633cc549491381662f22488c47504f5241e2bf8b188c7b18f4343442b88562a02472c8e50afe1604580454b954e11dc2a548e5942615f450d4867964e2a044c48add115a1d7457c8b5b13e10fce27183f290af0e74361484f88e61b0a2f7c4710bdd0ed61da89b88e2f10341ce891684d709ac38b892e84df09b413789208d870ad43618a249043))) (q (ReplayFast.packedGroup 6 0x61c05d411b9042330205fc5710ff902ee67f87ba8103039c12d855701ce020413f8005065a312c76d811901f209cc10383d10f6102d6529857114a902ce3cc80af8f8e15fc416408181ce096c2ab80e704b6020405980b91db6312c119822f0a8a14c425f85a50176046c05780d509760bec155839719d20d7c45240af823602e42a28531097e169405a80af1db6039c05f89930f7604b467488a51b120cfc17d83590356304c3a5412d872e0e140a48b46817f14c42a28edb0172169421f812d06d602fa096ce3d05f5046e05c8edb01ce0aac4c987030e7a09fc6e88daf031e344205fc5451b1212da05dc0e7041502ce073825b0aae039c12d8081189608cc11785450a6202fc05980bb08fe14a40d6817b01ce3b6c2988545016602ec23f85290782194c105811b06d60e5c1ac8e3112360dbc06a87508237151405980bb08fe36340738edb0a6214a472683c1041604c424f82fb025a05741b884bb029608b413e811b053e38c40d5429f83ba312403d8b97122a12820bdc0e704b6020411780bf0a8a02cc05d847f0a6205ec29441ad9db6039c0bd844908ba1cf413f88211bcd05ee1df8c88817f039c12d8081189608cc11784bf0a8a14c42d28edb01ce02fc4c989f7025a0dac231827f0c9205ec094826a825b0bec18184bb025a082c3dd40bf897e151429885a51b163b6c07385af017e10f45d98563041a06b414f836b06bf0d6448d429f85f60a7c1b8835e817f14c42d28edb01ce322405f8d8b0a62158423d83af1c2e01ec3dc88c88b5f039c242c69913f511ee10685610f71020607380811db609fc002832d01f211ec13944639b2e366c17c8ce28103020426443578f4203343fb408186ae02e404080e704b600ec11785310aaa247c2d74357810200ec073825b0a620d5c2aa84931c4d0d5e29883c71b76158a040c0e704b614c411782331db6020405c891f015e02d42aa85570b6e336c106807d06ae09fc324884710a21ccc3d882db081635246da81b91bb50d5e10684f50b8a21a413f873d1ba636c40dc8d468103039c12d855701ce096c1198edb189614c423184850aaa0dac1cb87e909b6362c2b18357118e08344648080890b118c1198edb189608bc24280e704b614c42aa8cdb09ea0bec2e2808103622ef44538993030a37c46948db902b2372a040cedb01ce21a40408d8b132606143a9408181ce08342e284f51db602ec2d9808108ba112460788b51b3d118e6258233045e039c12d85310aaa245c231807b04163532231c531122e039c6468cdb1db6083465a8463119302fc1d788c9123709fc32489b3108d118e48b84f50b8a118c434491789b637ea231ccb508c50a7e14f8cb488c702fc1d788c904fe1cf42318dce8ea708343a987bb02591d4e1068752922b327c02580df0d02328c63f4753993e1d4a45ac0e301be1a0463f81b9196d225e3958da890eb22d4178487190e20e041c1889690e321c443a40f786f603da489cc7b165d243e02181e291f30b6c0348d4891e7229c447836291c313d412f41e3826e078c451483f80ee20fa463c4dd186d229e26e847d02b609da447c52302c237da433c41513d1216e0048b6e907f11143ab46e18dc204aa3e6c485098d10ae21585710f991f1641685750f891fce3f987ee904f054c0a888368ff715c42bf87c68fe715c43f94777904e1fea390c90502a61c8230bc83f0c2e1dda41fc15102aa1e4241ac57d0ae620b2390c90502aa1dd238ec71d0ae21c82413c57d0ae22052408c57115511f9620b80b70fc913f647c84fd11c11f3654282b5156505060a08b0915e62982204c1471ac10ff61fe83f508121f32404c48510691fee3f3882c8fcb2b8c43943a9875238da3dec5f91e291a3e03b84450d1e044238bc07f0ca90b061ca829e80ff0b043de8717017201fa38bc5510f7a0b0438b86e90eb701dc5cd87ae8e2f0b043de80e71a2a02e434f85330aa22044317435386a60d545cd886c8dc325f40d0468f814a309a305c579069d002e18e83230015028e0518b6e8af30064370453982ce0402160c6550fca15bc79780e7058214e42bc869f0a650b062a886e90fca182c26f8f2f01ce14c42b7843d0eb615dc34782c10ff51a3e23a868f13e62ac438b8afa8eb71d6c40489ee8c17345479780e70fca2edc409860b1021204e1ca843d083e11ba408c5510dfa39046d3840d17291a3e4aa8967081a1a3a404c5631e2603bc57b47fb9bfa0d8a3f3c57310211f963de82330edd1ef62b787bd0c1d1f2e108891a8f7b15dc2a88da71316334431747b980f630da3d5c44f140d17be53285ef086d0ede15a83b68edf154408086588eb315bc2bb87588e6f32846368274875714ac1d5466f858e32ea001c18d00050e9e1d38cbe8c9f156c6ca845c81eb017407a4633874a2de22b6c1ed0ad9100610782110f2d040608086330573369c2a8862f08ea2a72080cd150c1e093408080b900fe18ca080c60f01ce09342b7802b0aa2193c059841f020215dc521862f15f638bc15c833100320cec6c384c70802244c56f464f8c1e18cc126807f8aa215dc5e1807e8c6700ac55c461782a620fa305c577178517ae0a987b48b5b102437e44ef84da2792015c6551a2a00ac27783ef0b5a10ec6ca45ad8c1613be0158737077b10ec10bc41f1b2901ce1048290805717ac1f7866f0aa2) (q (ReplayFast.packedGroup 6 0x18c65c5830f1c71172624f84e30b91187e12881868693094c1a4461d8ae222e21f3c3e70f29186e066861385b60ffc00b8c4b1af5184624e8640860b0c143c543b382a6242a182c57306b90bfe1d98a51060a0bfc6df460d95b215c456a4431856a2df41db4349869223ba1ebc78912090a5e32784688503053c441417d9af2346c06e8d98823b0f5c25884310501044e4bc867312fd028608e8d568083044c02e80411afe05f466940418226017402080dd0142348c14b8e7a8bc3365c66f80e11ab5170676d8d248b6f088426289690b6e2c32113c2270a121b0a2dbc6e700fe25c43d084c302a628144b545b38ce22412249c2c70926291a246c1530456122c24685fe8b57291c01545a1804a16ca29ac40b0ded12463d6879b0f3e1e9432587a709d61eaa0adca470991031601d8ae7017a056c55f4031884210ec28f80c5194200c47108bec87f310fc41143e78ae20e8a1d3c4c50d6d0e8e416819d0fcd0e8616288f286a714d41d3427181fe156c0048c1903961d5a023c047092106760ce87c48477108423483771a3e366c4d78c3a833b20b40ce856f1055067611d8421084a1fbc073819d0f2108ee155819f0476094c3c8423b833e09443d486a10bee180c10783530ff208ec41682710f6d0d4e1108c1f018106760cf82510f52083c1d8822112121fe4060819d033d099621f852f082a28c453283f9009e174c1a9825917da151c333858f19ce125c1f3419f9b4e20aa0cec43f083a3222084c013185d019e0c38cd919f6037c7308cca80cb03bc08482651e2a045c2fb85ff0c9a3bc41998df90bc2042c1d083a3033a067c03380651cf5167e5b0882c83ef07d40fb87c68b1707d40a78a4115e915ae2628a4a8a93054c5e5452982a607ec0cb873f0bb514864ec857113ad141615884fd82a6268c73144ed9b92398a268c2c31b0912c65768b52894b0d8401544a1858a10ec20f84938072047a213cad3156e0cc453643b98d0e0ee41578bce87f310ec20a846e87c7009441143a78a7614fc570438590621df43b281550f450d76421881d1142053c4804355874e383a1a5c381084d0d262b888ea866b07e41af410d916e05cc3c840a58066029408680bc854f0a9c1f142ed9316260c271898685332684514421388ee13ac109411d823a3362131c30f177509863c38151107108c64b6889501e62c1a109c19b0426098a100cb27150210cc57c41a3826a068a0ebc3f909f9056e2498be4823f030405e80a904e9041e3ad807709be10f4118868f0e7103ce0fa815102e627f43394059914e13145a5402583ae00940ad81ae804b075c74c883f01fe0d1c290851d0a2e147c19e84dd03620bb40428c69025605a402180f303b2041c4ab802506960dd41a4820504be047c02c40f39d3205a4021833d03620a341aa81c3038208140d0809d03120774079825f06f20dec0d3823705320cd408f882881e713ec100880701e61eda0ebc51d0c2620fc26e826103ae18c4076828d010a255a130c55b09ba126c130870b0b81098628e861309a220fc26e851d0c2606c425084a50ab6126c1ae826106ea3a1c12f42619e4e156c24d835d06e20cb42588e87034a31a40ba80f9129a0814043827304c21a341c244b19d0e0682252c55b09360d741b88f2701fe0d1c1ba8cb31cda167c2588c5918c22f645458c55183a129404d861a896332cc25884d1809e12de1b381228963156c24d835d06e23b2407f8347067a013c4a683df0409128679383691c16001463481750342048c0e0836f0226026412f8e6d09a2243c0b4448d867214121eac213096209c430683d5047511fe334820f0c390ebe590857116490bb629682770ab214a216cc49d0072216c0b5413182621eea00bc2f310ea2eec178836b002e035c1be41f3802216aa0f5c093012e3572029c52d098d00663c9801910962f0442040199036212c44f401385b20bb40f9801300a6147428b8017003207ac4ab8083075d07ae009805305da05a412f81eb008607cc00c81a108fe00140e0827f035e039c0ba8ca702463bbc09b84d11c8a0d9c0d888a288ff147428b8013002e006419683af86e2302c13984bd129a069417b84ed040d0bb600c818083e7004c0298019030207cc16cc28306ea00120f9c1690a3a145c00b801904be171424f84bd05b20bb4152827312ae06bc08180db034205d44c281f28757298c638869913f2039c46683af12820eac5298a5d19a21f4a13dc47502aa08a424685f7055a385413d43c18886162a1d5c3ab097e29641e088cd1282298c3e986a10bfa0c942028a5c88f70e9420c854705930b246ef4463841e05cc2b58b568783039c5d443af8cb60eae34c825113f10e2e0af806c871307d40b98bf916ad098e138826284ab09542a4825c84b7096c0738258870b017c0f38ae485eb0d1417a85a10c3e3b3c14a85b5056e127c3e6435f82220294628433f90121dfc45e814f10bd0c0e413838882bb05743828ad0853f0dc41b58bbb06b909f6296891684630e54460422d9712338435041ad97ca190470382310755009e2da86231ca201bc0a8802682f70bd41c5415d8e0a18420a5c5311cb904c6098814b02ba062439583d11995057667683d11991052e3e1818f031a1f5a098c89707a235945818ccc8167312c11985570102094c757827f0986082c08d80b3025b) (ReplayFast.packedGroup 6 0x94c12881530063256c0188822806f094421d8bcf0096004c0b9820f0d42019c6d085fd029a054c2ee8325032a07bc02c80690a3e156428e8109000a09d40ec8361006d01a64118acb17122b3202cc20f179e012c0b98da1029e2224116888680272f3c007825304a21d1c474895d0d4217fc2c880c100b22b0c21d8edb0025016609480e880272f3c129800f0026030412988e9001e09444ae8a6d0a0a2b24107804b15ce016401d80bd00d2208c213833b038101a653688e90e8e32d444285d1029e01a465c4059809623a408f82750022223c0868ad48027094c00780c108823b6c009811f0072056a009c44104a623a415682c71592324c0a989ad025637a4442400f84a2016400982830a8e003c1768072814f15c41ae400f8a8e130c128852b0152032c00a800f188e12b40698109014e19fa069c00f002a094c2a3852b188e12b41d68bfd0986015425f849d051e06bc6538be4819709441298547098612fc1e080a9018600440c082ef1bbe032c1f240a99cc20a441288113098614ac14781090152034a0c9c1530bd9044e128852b0a461474292844c815b0bbc25e40a9815a1ac2024c1530fe9004e024805902260944009819308f602a41d5897f154a29ec20586828153012402c819304a211ec00980a90afa132453a856b072e0e0c02585350b81064e009811304a213142e481930462323a11ec57d032508c612885c902a608c44a88949056a10c42848548846309442e48811041e152415a857114fd064e4bf8b0f154a054c23f86428027044c1298251002613142e48231032625fc5878cd1163908c622282279cce0d7a009c4c90026147c48f41938a8e094c128852b098a19740c9857d15fd064e0a98227032633a2113c57d12d6334411841938a3e04ac5fe816700ee05ba089c253022609440c982530dce0e4c5d241939206232c264804b08f62374205861d123e0c2c46a411384a6130c25f8113075623f4025819307820b3446f8a2d081608e20c9c25311fa0eac128852b0326102c11e88de83273b6c30e8ce902ce185c6784113897e130c1298113016a012c0c9822704a6094420588db047b09943734227888a3b6c12980b5009614ac30e8ce9107a07d41f58d08832712fc26180b50782234c16688db0706102c1578d190b122d1a089c253044e064c05484bf09860f041668397118a1a5c08987d11bd9064e25f84c3044e0f0416682531186064c025840b056608e676d8d18844f130c12884451db606b45d285d309ae2fb41ac858e835b094c373419387822342089c4bf09860cf415883c1072e0b346f6405980b20124261860c821b162c4424059979e094c12880591db6043408984df09b6059c0258193081e33c40d6826111cd06b60a9828083271b9c4ac8ac519a22b02089c4451db6094c701858f0c3a11744c98237195209d4471815d055a103c0a987c90a41043602c844519110166155804900b212fc76d8397179e094c128804b021a1b9c5608a6b056213f44ac410d881e34941c3838114dd01661cb8bcf15aa29b4561804b0706064a024c49f0092044c5e784c9009604340248113179e127c128852b107e137430f82a900ae21b44c98059072e06146928cfb02e60d2c4ac410d855606b428f8049093e132448f8113179e0944086804b072e089c44088710325089e0a7822702e622ac5ab422792c215f44ac41ad8092044c5e78251021a012c0c88849041e05cc6d08153110606b448f8ca90c3a102c43c41ad855622245e7886f070622041cb8193881e17020c8c14f045617f42ee8193032e05cc0fa8960822709442a381130591004e009891e8227012424f85470992147c48f83ad0a4e148c128847b04a614ac0d68e5b16d609dc081c1030cd502a622d8bbe8093043412982510092155426280a90b92044c0c8884d113a05cc2398617121a089c2fb4191821a131402482510152172408981911c59089e10785410c060c544f1823d09520e640638a34832311cc0a984890bd619a41e48f031089044e128814f022608ac2fe83210ce60e245c24113829e127c0c8890b022506460a7854102e62d5c23185fd0bfe0c842ee83390ce6064c07084aa815302a40c8896109da2b320c8c3890ae22592054c8490bd6220a024c53b04a2012412985470b920c6462880a91bbd041e6e18dc71a7a165c6e24049821a094429582850aaa131429d85c9020e0c7c0248ce91c0a01dc5fe816e80930124064c1530f6a254a024c15308e601244a586290d46089a024c1b102e6083c2a0815308e620944868da10bb618142fe803f0092064411e82390642077c0648a250dca3a8a18fc25112f22c6458984050cda17e478a89dc820f131408681070bd615c41168b1485db14ac6748e0517fa0012083c10704a22e12083c49f04a211cc244865f063e15c43188107130e259c4a782ed0d1518c612886488a770a14128810d0362131431885710a76258437886ef159a083c0b98153104a36842ed86050092064411c823d03be0484751463184a218c44b246498afa25ba318c10d0bd62b4230fc2510c3a3b6c6258f1c80270944009851717fa00147308c008c3b3b6c10345c98a8e18c2086c253120a094c2e4849f09ea187c128861d021a372a30ec2530b92127c27a861f04a21b9c5d285890c92043608681730c3919266c980e319f9)))) (q (q (ReplayFast.packedGroup 6 0x8b444c404f9cce30c40884049801e0f2c1288c4b0f65005e2628253088238dc28f8de902ce003c1e582511896130c0098069002e012441883fb0f65012600783cb04a2312c12981f3030a0fec12981670026003c020c0cd008e334a00bc4c504a6059c128878b0b6e003c34080cd1aa9004e007825304a2005c00983fb07fe1adc26284c3009e010440986e700921e82020c25307ce0944007801307fe1adc261804f098a010410786a10bfa17dc190806b102e200c40f839f122101ae007801307fe1adc26284c300d6200440c8693197901ae00b800f00260fec1ff86b7098a130c128804f009210ec1078473197a121c4024049841e1ffc407880d0d420e7c239858680830944007801307fe1adc26184c50921004e00b8013001e0f2c129825100d6312c573807301120e641df83a306760264020804913960d0204cc77d07ae2ce2044c013002e022426284c304a62b9c0f9852b008210ec3968ca1040e120c05e855517c901060208253001e094404c40898082003c12982510112026618386e701ca1a843ff85f70c8a14f440a40899db6081c00b806b00e6004c129843b10461cda039ce310a3e081c3a68eda80d70944129800f002e01041e58c4b002607cc5738ef300d601cc0668d691abe04a4646878a80e70944007801700820f2c6258253002607cc5738ef300d61df43d18385045617f41908073098618a43d2407384a60944009800f002e01041e58c4b03e62b9c779806b070a3b6c3d9406b879612fc2628a470d6e0bc4657806b0f361d9447c87a480d70f2c066861b0ee634c2020c0130e39007e32386f6802f094c0608013801e004c1fb87f3001e004c1ff86b709860fec00b82ab101d005e00b8251001e004c1ff86b70986013c26283fb04a60aac373801f073e1ffa00fc80d041e11cc020801f1a810106239839913c617dc78a8520803f0ab40fe4017801e004c1fd825105561e82009c00f0796094400f84bf0026110c2628c4b1db61adc30e82a90746005c06687a505b615f411d87a0802f334c00b8d7b05f2125c6bb4013803e12fc009800f04a60944020806b0efa1e343c280cd098a0f2c35b82af002e0b6c6f58d7b1c4a035a035c251003e12fc03587ed001e0f2c3ce8613074d01ae007825108022422027c53f0a861e92020c01f097e004c00783cb04a21e6c3ef861b074d007e0528013003e1f743f0847504a61e0c107800f0fb2047415587da803f003c1e58251189602940208105001e09441428d5f003e09a41478d73013201ac0398d69014e399c669804f039235c404481571bfe1ef43024073850a0944020828f1ae606c40828e4b1d0e35b4669804f03ba073c03940a79a6235cc0a6850b0e4a0742035c04104a6059c6b4830500822eb4009852b09c221b200fc2910746082475780410522007c0d88d5f1aea045c082828519a6024c02781cd1a6201ac2d1828b0afa04ba027c041175a004c12982a90b1e1b8c16a810f1aee34c40a483431a6a35f200fc01d009e334c010801f1ad2072c69840a58082094400780a1106a1e8423687a70f5a0e8c2728d8081430f2c62540418556003c128804080e7128c6984041879620d41ab40138a56094c02c806719d2004c0b384450b1e094400783cb189606ac0398543019a35a46b880410ec61db43b8877508021a842fe85f70642121a020c1351abe094c0d981b71ae634c41478eaf06b202941ad83510236334c1be8d531aee07940f58021008101ce0b387a70f2e1d941c2819b1b49004e1d880730a56019c6748253001e0e8c02c816704a20f2c625801280e71114129822680cf3abc1034059923e131430e4037923e147c654400f801e0e8c00780bf0063094c12880370a8e00c2024c5710f5900de00782ab0eed004e05387b2801f004c01b800f04a2151412980c105de38e201bc3490026130c5e784bf001e094c1288ae701823b6c01b83c7157e012c024874512b62b34107858b110637a455a8c6901de270a024c251002612fc1a484c3179e003c0258c931db6312c0244037801e004c25f8c9309863b6c5e78059009600da02cc013069212fc0a98acd0ae22b4201bccf119d60bdc1808ced06d633ba009c07304a6004c00784588027094402c801312ba094c474807315923344569401380e601641288013006e37344ad40379d5e05cc1288253001e07cc0c2805918960284054899719f5004e1288253001e07cc0c2801300b200dc0398c4b116605cc03381b10152032c7578ccb01be0282065ccfb010a0c9c18c81068153202c023406791ce0984033878f1b4501ce262801280d3030401683a880cf22cc4748839141a239a01bc013001e094c033803700660ea2033c00f00f5016600980370a8e09441748e38806f003c12980c08027004c2a3800f04a60944018c0311c720302018c3770182174c6264013979e012c009800f04a609440188edb15ce0bc40f98185006e05cc3948959081e04a4671403783e603045e7852b05fe33ec0b4855510aa103c0628ce50dce291c6a840319db600c45e7804b04a2004c12988b302e6019c0078037107223ac0fa81950bb20c545c48904806f094c060843b04a213244118493021100c676d800f04a603045e7804b0026094401b803103222122018c43b001e094c128895f00b208ac2fe83210ce200c202cc43b001e) (q (ReplayFast.packedGroup 6 0xc3c214404980d6013c20c83a519420104127803301620ab4024854f0a5e0a8463b88d70e1a051c6db8073086e11c430c867b00ea17f478a808909161fec0ce40898e6a278203ac321065e17bc39a8a7915d62c645a78b1080e701040278419049e012421b8471055a01cc37385211e2a17f433c88e480e70ab42c0857d11ca22fc24583a2806700cc05e406b878e013a034c0110811013e20c8041074a19445c58d2d0ac2156c127843703e6173c3dc40418a4a085410e804f008205840348b8b017901a6027805994ca1ba2023c2230bbd0106023804f043a086c10a8059099a105c704804101790166023804f043a086c10a83a5083201041884047843a086c10a8047017a308c493404f8a9e0f141d2803b0436087400d829d0481011e26f8075007230da020c3a51942158422182790f7100ce068854f006601041878c4680830c74019c017003f03042e683c70ed1005e1278218802b0bd4037401382722492007c00f07960164024801f0986264c25f80170026094c12880c11db618743088041021e2dac019858f002a18b40c087ba808301041298049003e130c00783cb00b2264c30e854504a214ac2578be5018600440c0404184a6012400f84bf0c22130c76d800f07960944625801700b20e5c16689930026011c0208cad1a32251449d401f9d5e012402c80170026003c1298251009e1314373801f0dee1a1c31c860300d224f40358a4a80d30f2c37182cf0111007e129800f00b20124373801f04a2003c009801700b2012402784c5072e0f2c4c98069127e2d7c4bf4069802e012400782510afa0eac4a9894b06960c22027c253009e0164373404f801e004c03980a1009e094c007805900920944009801700d201cc050857d019102861288253001e004c00b805900922e4c034407384a2094c0078013002e0164024823d00d31b9c37b839b00d22bfc53a8153086101a629f804f12d21a1c10780cd02e61142027c6c10f9d0126027804900e6094400783cb1896016400b801304a601a426183971db61b9c1e5845d09861dac0a980a7016a029417d406980e601a402481fd016e21cc128818708ae147c15481ab038a0af2027c069009202dc0fe851f00e6094425f89a910e6061c29b404980d2094400783cb1896021402484bf092e098c02782a88093094402480a10986061a050c2510092005c2ce8180809301a40508017097e130c70d80850aaa094400783cb18960164129852b01520aa422e8048815331742ce821f0ab2396a050c08500e601a4128800f0796312c02c801304a6098c027813105520a3c24b876b09ea1b9c0a9811b13aa0fec02080471a3e33ec538897480e701a422180730142126c13a40a180e601a428f8499055101ce034844304a614ac24e816700e607f428f856900d207f428f8103055101ce129857904a2003c1e58c4b002e00f40b582d1027e1554042830f009e23c2034c0731d0e01cc034800f079609442958555014212546258e1300922f92050c25308b201ca044c4bf05e22a6a039ceaf00d2094c00783cb04a2312c0448ae700e6016400b80130ed6054c05080a701521314178839709ea0bec22485c50972112a054c00f07960944625801301121dac0a980590bd9029e1e584bf0986057405a83ff1a4d028612981f304a20602044c059035901ce02c82530026003c128808500e61314050876b03261b9a039c251002e01cc147810904a614ac57383c70b962afa039c08504a601a400b800f0a5601cc04480490aaa029c26180c4814f0944007804904a614ac5d78142814b12ec0c3408980e6021405d801280e7003c1e5825101b101a600783cb08ba01661298c89087610fc060401780d210f43968251001e0f2c03480d900b201cc1298017002619745f6876b04fa20c435a83d9106d01a612980170dcd016612980170dce137c00783cb04a210f436d80d900d1005e00783cb04a2005c21e80d900b237a4034c46f0b12013c1bb804880b3094400783cb002e036403980590cba3b6c009825300d10166128800f0796036400b84db087a131402b800f079612fc14f805880e710f400783cb04a609440b385d1097e131426d80d7053e00bc02cc27d009f081c08c83d1034d012611b8207079e046200bc253002e0304007801300b202940398049009e0944261808907f625ba052c52b19d2019e03b8b9a8093094c00b80c1088a026402c8013001e019c0248de900e5026611380c08093094c01b804880e7053c0a988930ece189443d404f802e094c0608059006e111400783cb04a2312c00989931db6081c6f480491db6013a02cc00f079601642628992806f0304320883f0ba1005e129803703e6005c3378039148d005e1298037001e0f2c1288c4b0882005c76d801319262fb46f480698ed6013e0a788310d6a21a201bc44104a2003c1e58c4b006e005c76d804f0a86083c03483ff016a03341fd8119149a37a413d886880d3013c128800f0796312c01b80171db6004c03986b504a6059c05a83030091013e01b80171db6004c007825304a2013c039816710620122027c3ff07f624f200bc4410026003c1298251098a130c71b851f1bd2059c00b804f00d2012404483fb0b6d022648685fd0bee0c84301806b011219c41fd8b0681130fec57f406b841e150c6ec4069829e054c418889d1136) (ReplayFast.packedGroup 6 0x24e2af852f0a6202ac0514061935e0322013c053093e0f2c296852b0a5e14c405e82350136029406880c5019603341ee83db099a0bcc18e8323014e024c0308179004230946108c2d08c2009c5b58b6c814f00fc5e88be117b62fbc5f38bdf03d2049404b82e11e76029a030c0cd0a5a02f404d850d018a14ac02980a507ba1334191831d05e6032c01f80d1093e0f2c28785310a2602a42bc806081532fdc6028bff180630340f480a905c1033604d850d00a6144428980cd00a614b42958d2081970294029855f0a5614bc06580cf05d60f8402b8469123a2d72067c0cb0136143402985110a26033607b86d68197026c06280a500a6127c1e5852d0a560f741948b3f166e2d445a4804303d21334179832305c62d64054cf3b01510316147871a814b026c05e871b00a61454147824a81371c6c1428053093e0f2c28984b50976031454383290be60a3c04d80a517c22fcc5c68bdb03da048447a82f3063a0c8c5ef8be7012e02da052c52b0a5e14c404980dd17422ec45ce80c103da045c08280a1014a3b3c2e182e3025e0bcc2c2409b80a6144c5438329093e14b42958b31166e2d8c5a88b49022a07b426682f3063a0c8c5a68b59013602da064c52d0a5e14c406e86111721031612380bd8a5614c412c40538a56014a05dc52b0a62177c0a983a281730eac3ea865b090a003c2d783ab0ae210742108bcf1356233c34e8a38808301042654035817e0fe414880350049023e04781b903fd011e2a986950bf215dc2a880470c1d01962b7835c8083010401786950bf20194015814d0455019603284c10082154405c80bb08060ff40a780bf10c902ee0208065017202ec05e85770fde053c43e80bf887a0f8a05ec5510176019438040bb8d7e010205cc041005e209434a4065808211e4252802f0d2a17e40a68f0300c9010630784c1002d00be32a85510dd215dc05c856f0aee02ec720824d0c1e02f42a980410a022ae45588867005620cc26b802e817b15dc2a8840d08262ac432d8e6b0b5214e205dc5770aa2093430780b900361bf4206885c81732f1c3ac85528083055402040658aee2f52027c04f00c902de0278ae4816b013c2b640ad809e0f7a054c04f192d0036027800c814f013c2d840a5809e393a050c04f1dad022e0278ea28113013c729408391f6148203dc59f03ee218c0fd877a806728c401940758a3a22ec0024073829e0512012c4dd004a1de2035c06b01162bf2035ca1100d3155c00740678aae3422030cd430a5e0d3a023c7cb008d017e4f8805f0bbe0fcc073405f977e0fbc02f8a3d155e179457c405f9e2a17dc3268add0e760e445408af91c66326c593405d80ba0e641df83bb1c92130452483af0dd2272c1008571150a2bf42198b2a80bb0b141b186e880b7053c5a1402f84660304250802f087607cc01c8ae702ca208c012833b00f605ba027c04f0ade15dc3884055829e0e8a027c055009e13e438840558aea013c36c84f9009f013c030800f084a10840738055087e0cd402f806b068e03f40ba4055809e018402a808900ce003c212841d07de016c03a808300e5016e02e805b0d4a01a435d408981fe0d1a041c05d00b617c41dc82d70d5501d621e8de880e7017402d86a90dbe01a631e810a80ab013c030800f08421094073805480cf003c21280e70842019c02ac6c500aa1b42033c00f084a039c365800f07de107421280e700ce06c421080550d4e10fc19a806900d706fc5f4406980be06ac0ba4067866e16fc2fd85b90d721a1c36340618e2a15c4387404f80ce013c129806900d628ac030805d00e637d430086f3001e106437540738cae0f342f4800f00e61b4c20c86d080e7018425882510d9d01ae00783ef0be101a636480550da9019e37f86f500ce1bb41cf805d00c2094c21c86e70cae0f342f4852080cf003c1f784190be21bda02ac6090bd1013e2b98714809315c450f40418aa6140c27f86b280370e94020804f0092015420b801b00d2153c0338b750619019e2a780d100cd01a602a8041009e012400d84170a9e0e942978755011a034403480b90c1501a6024852f0082013c02a801b0a9e0e9420b875509e2023200dc4170a9e0e942978a270ab600e409e801b0b760b9c153836d1d0e0caa00dc417074a14bc046863501a2006a024c069009e0124263406980aa105c02083a50a5e0bac5da80690a3a0dcc214406980aa105c1d2808d01a216a4020854f0a5e12043f288d719421584034406797fa019a034c0690f71019e72f800480ab013c02484cc809f013c02a806709ba01cc068823f00d501ce020804f086e1cbc03983c3104501ce02a806709ba01ae024886a80cf0104027874880ab153c1628e0900aa13c43194055858a38242d48041009e10dc23e84dd0f71013e027855b17060124265404f809e10542ad8b830a3a058401280490a9e0e941e5849f00aa019c19d82a506e60fb41ba82470159019e11a8005038209141218083023205a40d081dd1ef6399445380fb035e033c09b8174809f156c5c1851d004a01041d2852f04ea0afc577804f05de10a2027c3a50a5e001428e806a809301041d2852f0832013c02482c7057e0b14033851d097e2bbc002806b8852091471f40678092013c20c84d2809301ac20c83a51942013c020824f0066012428e80670a9e0e9429782a315de))) (q (q (ReplayFast.packedGroup 6 0xc5a28c39183623b44cf8e890b2626fc005852d0a5e14c42de804d17f6007424e80c28007004c005852d0aba14c4001816703aa004424e8976802b001c04d80148027004c09d80390b8d004e005800317f6001c60d8133168a008400688ed18be14ac00a819f00a6127c296852f099a004c17981b10b7a05e40ac85930b2a39fc744828702ee0f4c69f8577041e12cc3f88c5708c216d442c854307360a6c6a040038a56001c00a819f00a6127c006800b0a5a1574001801916b22cfc27d8d3716c6175c266801309663cec17981d916a231942da89188033014c2958007002a067c001849f001a002c296855d11da006461684fb186a133400984b305e6076461285bd0b2639fc38c85b51852133c610401980a614ac0038015033e000c010849f1a6e3a242c980270b4d000e24f8007001a2cec5fb8c0d000613ec60284b31829005600a8019167606345fb4019831e347200ac00b168a2fec0c58c1a8027014c24f852d0a5613341798013000e002c298819f002a2fec2bb8018802b127c27d801516762fdc60a80030966301200ac52d0a5614c40324013800e00340058b59185a317c60688ed031a266469b40078a5a14ac2638015001a14b429585310976001c0b3801316b22cec25a8b6309f6177c1d18617029e2272009c4bb004e001c00a800d0046004a013c52d0a5626fa011c4b5017214ac29685310cb20a140b3849f063a008c01384fb182a32c40c78021003200f464c83f508c100f629785310fd61e12013c50d0a5614c428983a3031e304401383e9048e0962013c52b0a5e1f8a011ccab192230340f0818f0042027c2c985991cfe17d4632808f193a133c5c040138a5614b429884bb000e059c00a849f001a12d4266801305e6018c64840138126127c296852b099a0bcc0098c99191630542da8171013d004e27d83a3031e301460185b50c4e3b3c172863709e615cc1c740078362005424f800d001614b4295855d0a26001c5ac84b5099a2d8c27d8013004e0c7459d81d316ba02ec06a8b17048e02343ac401396b213ec0f08b51013a2d342da86270bea0b94101857509e5001e00a800d0a5a14ac298803f000e324425a84cd19320bcc27d83a3031e301401380131d16028c63e8b7b18de2e841a281210159001e25a81b1002a127c006852d0a5614c426682f3007a018c0038c8b004616d43118f3b1ca2166c037809f170e004c60a4007801600344768015093e13ec1d1818f036214ac29882590486091c00380611721001e0f0852d0a62001c5ff8c6b002602445bb400789f6078401f8121016a02dc0038c8706e63202031c00b11da14ac2988cab1906078405b82590486091c63a8121174d00f6005855d004e07640e984cf007a303464e80211262027a01ec03d182a3294010809f02e21c6201ec0d503c213ec1d1818f1812001c6b5824717fe04845c84015893e0034005855d18be2d1425d84b5012e315c63382fd002a018c5b9807103a603546b58247189e2e640f68121016e001c01e8c5280e3002c006849f168a12ec62b84b518ce317c0318b73002a2fec296852b0a62196400c810106ba0cf4038809518a6133c62d87190352188c61c8ec10345025601f8097001614ac29885b51d9e18dc12c817b0486091c2748c4f17320484050407180162d14010800d18be315c17e80b9012e127c038831d18a60a542da86231e760a242cd82b702a20132038c00b168a02ac63140638016317c00a8bfb0a5a14ac2ae853100c607640324015801614b42958531004e20ec009816718a600745b981b1002900f62678c5a804f00f441d400d91ea0c8c47a809b0a5a14ac0068c11062602a4263400d804e23d404d8071014e0c6c049800d05e603142c98e7f1d120254179800b017a315c1a68c52817b0bcc0c78d3701920d34610400d813623d405e802700e2029c18d80931ad60032062c00b01c62f5c04f8bcc801b0bcc0068593018a0bcc055809f831e3112006c31b05e639fc04a800d187e0d34621409585e630141a68c02801b39fc01f82f3001604d404a8c5718a60a54170800d07960f4404f8b990492036a04ac2f30a56063c04a81db036601342cc85f503fe0a1432c4071893e014a013c52b0a5a009c24f84c6804f23d41898b5101362cec0058b45004e2cfc03881890cc901c61798c6506d22d52013c8f501362cec05e800b0a5a14ac2ae8531004e0e546b5824303a6095c29c8018804f02f4295852d098e23d404d8b3b16ba144c0138071011903260058c571a6e3092062c00b17f614ac29885a717ee038412c8247172102f6005852b05221962055c00b01c62f5a054c2f3093e002c5ae8c63192a0c6c010818f012a321402682950b2639fc16f40a78a5a14ac18984cc814b1d0c556409381262d340148b3a8147002c296855d0a6204e412380d503aa059a04dc52d0a6214bc308400b801623d2049c0230042300a032c0650031018601c883a804f14b4295852f0a62075c1f887bf02a61c1c567400b8abe14bc298809b044e026c051802700162cec0308bcc8017026c00585310a56009c04986070a56054c4d240938a5a14ac2978531159e2a8447f869d13bd002e01380a30a5614c412e852d0202002c295852f07de0b0416e400b80ca002c5f58b5d012603745d540a38abe14bc2988d4b1855026e29785310181) (ReplayFast.packedGroup 6 0xec32c86e90dfa01ac2ef805100ba002c260801f005d01462ef86590dd21bf4035806100a2141c11285f70bfe1934199802f00162a44489808f00bd014603085df00aa177c0288211005d014603586fd0bbe013411485f70c9a002c017839d18821594046403b802e013403586fd00620edc31f8639065e1934005862f08ea0cc42b3868880630e740054027872a134200fc009171d006e02e86e8801b024c0284007800e006c006825a8037003400d8e6b098e105c0038e5480371ba4006c47b000f001c20c8031001a29942f3400d800e106400684c51db6388c00d8031041a153c1d282cb057e126c5fe8adb11b1001e0068059058e009c003801b003e01f40588b9b047d009e51886e8801b00341268bd3001b0034013843b083200c42f3402799ae003604b800d004e106401888e4804f025c32882ad0036009c2838475120a08942fe83210e42123a013c00d012e106401886ad012e194401382ad0915009e32882ad083200c400d83a3135a1d02006c0970ca210642a7800d0e3e0a8a006c01b012e10640b3800d016219442a78085007600c41d2801d0992083415d807f16ca009c0bf8adb0dc20dc403a4097812e02c400d86e914ca10542c14097803e016204ac2670c5d024e2b9804c80bb131c265805d0742131c05f800f09ba362c3dc405d8996131c007815f00ba0302048c065005e1e04037408f888e0236344862e8117053c4d24089881602e2043c24f0165020e119861080bb017425040758a2e01d2040c55b052d0176262805c80630f2c018407f88820d5200bc0171609001e00b800680bf005c02f405d802e017203cc017075d01de00b8a4880e7005c5f84071802e1c4a037c01715b901b600b887680d7005c5404065802e1d72031c017105d018600b88ac80a7005c4584051802e2c22026c0171659010e00b8a848083005c4fa4037802e2632017c01713e100ae00b89888053005c3b04025802e222a00ccb1f002f34540128017046601b200bc0250056005c21e8029072a345c1b9873a802f02e40158025002e154400c802f0d2a18ec01b8e6f055a002c1da86fc806f00ac0128017006d00a6021802b004a15bc6d385510aee390431789f30052181c5b38072805310440148040808700ac05f8024805700942a8804307160964012802b00860534012802f0d2a17e41c58551008b08ac30340438aa201140218e42808b009401585511e7d010e6d380250ade00ac01786950bf215442bb89f317ea08cc2ef404189b60b0c03c8bb8802f010400e8016804b009455c4005800a00e2020c551003a219c020402982c601b2012c0250e2e00bc34a866100521dbc0a6867109b1009638b824d0e2e00bc34a866100521dbc0a685f9004900d600786e880530ae438b860f08220074014802f0d2a19d43308bb708ea1a1433882ad029a06646c581af049a082c07640299c82195403f802f0d2a19842b7857707461a4459440258d9a16ca00ac2350f8226da004c2af0171001600285590012076473380050ab200240e98e9903620a140d081690086077477d84b71dde0222004c0050012001400780771cce070c0ba8e6700c204ac75b8123046e04d400580fb08aa10bc1b4828d06ea0cec1398205010e069412f8293008a119401481e701ea1482004c55b0ab230dc0048110800b00142ad8e670ead0016142801501f20014012855b039604441198270804b0cb41398045036206840ef8e9b06d20dcc102837501d6022c27d825e802b00542ad800f03621d5c1478e8b1cc212dc0e381a102d222440ba83171dde0dec11b813700a2147c142828306f2093430a808903c6178c0ae870911c500560a6883f02be00540128005051e12dc0d08317098213d2012c2f3065a0cec1ba827309820a4c12f8e7d0cc6131412c817502d208d41bf4015801e0e5c10286e701063c0c1e4869b002a0424128802f028100560058269051e223425b81a1062e0dec1ba8452801f10fc00a8823001e135c01a81f902460d9c01281cb00c5009621f80151046147426e8277107e003c26b81f9006a039c7308dd517d9003e00a883f087e208c007804d098200ac28d8024809b00541d0843f1046057c6158e670396019200aceaf009a00541de806b02020e4c029406b887e08cc16c405380d6013420d800f087e014c14883bd1cb21c7c1bd80151cc22c1452d842b02fa029447b862e80d70fcc02640658522048c1b3806383420c5c1bd836f0e75014e026805307e601861b9828f0009014e21f8023039a135a007c425001d013603484cc802b1d6c00a404b89be10f40114047809602e201fca090ae2282a001c0031c4d00f600185a48073000c6744033800621b2013c003139d008e0018562803b0074211800f0046119c2f34023803a108c22085a90df21172010c00f0bcd007640986e88033005c2a880b90b5a005c00c85771786154c34a86bd15310066208860e802f005c208857b1a2a053424d8a650eb214cc02340178af600ac2088551002e16ac6f983ef1682154c34a85f90ade15dc30386a11315005e20880b90aa216b43934015887e137c03b892706ca00240b58c368017283c034800a8027005c0404011856602e2006c43b00661942005cb9f0ade01aa003c05d002d000e001855f0a5e14c404c4003800e0034005852d0a56014c24f8013002a)) (q (ReplayFast.packedGroup 6 0x1f403f884f0029003e007800d000a001c06f80c700d600741f7869f1e3608bc02b801b00fe005415a85e0801f031c00e800d07de00d408d400d805200ac0028007001a002400e801f030e01d4003800d001208cc3dd400d801a34440078283000a001c00f801d004200dc025805919e1003e01581fb00ea3422006c005000e00ac00f800d003a008401b800f0a52276c1368b10801f13bc591400d8afe016a003c03b000b005c00e805d0056003c00d8007001a07ec0024007800e1322006c00d002e0074007807d00ba00ac023801b011200a476d84f500ce138c6944007802e3b6c014801d001e006c04482070056011c009800d0032001c020400f802e003c76d802900560094047405d811e005c0078edb003a00ac02d8092808300a468c4017806e005c006806300820172031c017001a00dc2bf8062802f010c015808f002e008201ec5750011001e003803c8033001c00c405f800e362a02cc0070105015e003814a8007001c001401b800e01da008c00715610026010800900560044003801b003e005a008c011006e0172008c02b000e002400d80570022007c01b806280af00240108153134d0026003803700be006c014801f00560224023805700120b3411c4057806e017c00f802b00523b6c00380470036022410380c10c2200e403c8cf0806f00dc04c8042806f015c003803b006d015e003802900b200ec0118057040e023202cc007013600ac04c805900f60274450887f0076022476d8090813b02640218021013600ac03d814f013a17f4115409d8076011c2ee81968137026c01540058112001204dc09b011e001c01480590076127c04e814d01123abc3dd8b71030502760038029007602240238eaf19e22dc42e8816c8137021404cc02100561f3c01083b300550016023807500ae001204bc01d0ba5016e02d826f17b902460238004811f001c00d404b8746054c5874043812202140254007808600a4003836d08d2008a021c0230876010c237405b811e016a04ac5710aea016a028c57300a1024e023808900523442030c57509d6139c0304025808e0092007c01d001d02462ba8906811b0fe40604049809202062bf8b2280c715c40244015802a02044a7401380d6004c046403d85a608bc01e401980ee004403f4009803600440048062802b006400a4067803224d2002c0670009023e00c829880f7006403d408d80320952043c0870009022e00c826a810b006439a408180321f0203fc01910a501f600c885080f3006419f407780321cca03ac019041501ce00c874e80e31974002406f884a0012036c555000901ae2a3800480d30064501403f803200fa032c0191401018e00c89fe80c30064511405f8032286202ec019143d016e00c893680b3006410640558032218a029c01910c1014600c8a14809f006449c404d803228a2025c0191439012600c8a20808b006450b404388420012020c575164500ee2628004806f022400d4035803209fa017c019009100ae1d18571004d00a62ab8004804f0064057402581123442011c0190bcd008600c8618803f130c002401d849e001200dc6af003301a4002401780221232007c0e704fd003625f8004800f10ec01080058cb2002c374801f000a001c00c800d0c0e003c00b844f0ae2024200bc6e9001a003c002862f003e181c038802900c60104384804f002e1684021400d801a007c12c400d800a1ba421d8c89083e133400286e90876322420f801b041200342a684791e4a03da00dc0050dd20824006854d087611ac266836b06de11e479284bc803300140038018801b006c03b84f509960014006801d0e61003601280050996131c24c86e9087600340114025800a132c00e8079000e18bc23b802700a6009403687ab0015009e03c80050c5e11dc0038353003e009c26a86770cfa10b41c684a7005600bc303808b037500be317807908ee135433b85fb003e06e4022402b8c5e135433e838d1a7200ac6a28189134900ae0f781bc804f009c69c81b304123512013c1b7036a08246d6401f8dd2001421d821701cd003620f80070101001600f802b006a00dc0318659001a1ba40028079098e009c021862f0a96002a002c659001a007c002802b00a6018c02081f501ce13040178016806b1964126801e805f263c317401f803e181a002c00d0ae200bc00286fb0086196400f86070e46005c01886dd0c5d00be00d8658805715c40064005801a15c4002802b0cb2007c3038041000a00a4073832d0dd2137c025800b072a03fc0778e111cce03ea015c62f0df600a432c801f0c0e0104073800d0dd2009c025800b072a005c07f80ef08ea2f1427b85d4800b001432c401f803e0884060401f8cb200d40068d8f0ae2390c0a7822b0bfa03c4039805a801b003400f86fd0cb200ac2ef803b005e013402f869d08b601ba026c02b0bbe019401780bf00c23c542fb800b1de203bc04a403b803e00ac37e803b005e01bc34e85de8077005c01585df0dfa00bc0058b8f0d3e0042015c65901ce1a7c32c862f009a1bf4037839b0056003c032800b005e1a1c077844f086900ae037865900760934015403b80c201341ea802e804f039c69980270982399c03b88e0803f1964374803b003e0144017805500f2018402685190056084c31740558cb2007c07384c100750146391805c803f) (ReplayFast.packedGroup 4 0x40368007004600a40028009000600fa004c0070796021a000c58d0001001e002800700110016002801f00460014000800d00de0c9c237843d001615d4047839d0022023c239857f0d862a0a001c001003a174c396802d1152156c21f8002801b15d40404001800a007c000800f005e15d40074001801e000401b801d01290006007800d002600dc0158575011e01840008d630c4219b433089cd0ae2014c03287af00a1004e0038085001f003c008c0070085003e009804d0026012401b8011003a017c0c2898b004e11cc0b9875f000a023c0938015080e2c2c038800e802b00a46c840138022012400680010afe001401b808f08e6007402f81850026101c02280710016215c0344013806e009c00e804f01e601540b98029011e18ac03487af00e63642008c049001a0044000808f004600dc0138473003a00cc01886c30afe01a402784df01e60152008c049006e009c239801d001a00040268011131607c44578039001f002c42b8a82801b001c002801f001a008401b8009001e001c0158b110a522c8a007c00700790036006845f0045003604b801d006a00341f7800f003a022c08d400f810e003c04b8005000e007400683ef0056007c02c812c801f001400e8e97001e007c34f800b0026174c6674013803a006c1ce8007003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25434 : (runProg 6 (evenMask 217) (s25434,get4 s25434 0) p25434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h92 h93 h94 h103 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u10 := (R u74 Z440 74)
  have u28 := (R u92 Z1394 92)
  have u39 := (R u103 Z1977 103)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s25434 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5166 u84 84) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1205,(R Z5605 u120 120),Z1205,Z1205⟩,⟨(R u12 Z2252 12),Z6368,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3570⟩,⟨⟨(R Z298 u69 69),Z5278,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5750 u120 120),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6606,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5407 u127 127),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1829,(R Z5840 u120 120),Z1829,Z1829⟩,⟨(R u57 Z2940 57),Z6825,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4679 u117 117)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5501,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2041,Z6082,Z2041,Z2041⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7289,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R Z5076 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5184 u84 84) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1288,(R Z5646 u127 127),Z1288,Z1288⟩,⟨Z2280,Z6418,Z2280,Z2280⟩,Z3642⟩,⟨⟨(R u1 Z398 1),(R Z5302 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),Z5777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,Z6660,Z2625,Z2625⟩,Z3875⟩,⟨⟨(R u7 Z722 7),(R (R Z5428 u93 93) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1860 116),(R Z5866 u120 120),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2960 121),Z6869,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z1044,(R (R Z5518 u93 93) u120 120),Z1044,Z1044⟩,⟨(R u57 Z2100 57),Z6206,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3375,Z7494,Z3375,Z3375⟩,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5206,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 Z1370 92),Z5678,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u126 Z2391 126),Z6464,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3713⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z5351 u127 127),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨Z1749,Z5796,Z1749,Z1749⟩,⟨(R u116 Z2695 116),Z6725,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4243 u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5451 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z5980,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z6983,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z5010⟩,⟨⟨Z1103,(R Z5552 u93 93),Z1103,Z1103⟩,⟨(R u74 Z2171 74),Z6268,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3456,Z7607,Z3456,Z3456⟩,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5244 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,(R Z5705 u120 120),Z1461,Z1461⟩,⟨Z2461,Z6516,Z2461,Z2461⟩,Z3776⟩,⟨⟨(R u12 Z555 12),Z5380,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1789,(R Z5816 u127 127),Z1789,Z1789⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6788 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4531⟩,⟨⟨Z909,(R Z5478 u120 120),Z909,Z909⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨(R u126 Z3207 126),Z7202,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z5056 u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5576 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2233,(R Z6322 u80 80),Z2233,Z2233⟩,⟨Z3519,Z7769,Z3519,Z3519⟩,(R (R Z5144 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5170 u84 84) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5622 u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2256,Z6378,Z2256,Z2256⟩,Z3589⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5282 u120 120),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u64 Z1615 64),Z5755,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6620,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z5415 u120 120),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R Z1839 u52 52),(R Z5850 u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2947 57),Z6835,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4707 u127 127)⟩,⟨⟨Z971,(R Z5506 u120 120),Z971,Z971⟩,⟨(R Z2052 u39 39),Z6100,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3320,(R Z7398 u80 80),Z3320,Z3320⟩,(R (R Z5080 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z5651 u120 120) u127 127),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R Z2293 u76 76),Z6426,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3651⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5306 u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u65 Z1701 65),(R Z5782 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),Z6680,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4079⟩,⟨⟨(R u12 Z771 12),Z5432,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u116 Z1864 116),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2964 121),Z6880,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4957⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5529 u93 93) u120 120),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2119 121),Z6216,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z7515,Z3384,Z3384⟩,(R (R Z5099 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5213,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1384,(R (R Z5686 u109 109) u127 127),Z1384,Z1384⟩,⟨Z2402,Z6476,Z2402,Z2402⟩,Z3719⟩,⟨⟨(R u12 Z499 12),Z5357,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1757,Z5802,Z1757,Z1757⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6750,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,(R Z4283 u109 109)⟩,⟨⟨(R u65 Z856 65),Z5459,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5994,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z7018,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z5027⟩,⟨⟨Z1112,(R (R Z5559 u93 93) u109 109),Z1112,Z1112⟩,⟨Z2183,Z6284,Z2183,Z2183⟩,⟨Z3489,Z7627,Z3489,Z3489⟩,(R Z5127 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5255 u120 120),Z267,Z267⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨(R (R Z2503 u80 80) u128 128),Z6532,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3783⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z5385,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R u103 Z1796 103),(R (R Z5825 u109 109) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2834,Z6795,Z2834,Z2834⟩,(R Z4579 u120 120)⟩,⟨⟨(R Z913 u84 84),Z5488,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z6044 u80 80),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u64 Z3220 64),Z7211,(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R Z5060 u84 84)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2239,(R Z6332 u80 80),Z2239,Z2239⟩,⟨Z3530,Z7798,Z3530,Z3530⟩,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5175 u84 84) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1242 57),(R (R Z5631 u109 109) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2261 12),Z6386,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3595⟩,⟨⟨(R u7 Z338 7),(R (R Z5291 u109 109) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5760 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2587 116),Z6634,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3854⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5420 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1848,(R Z5856 u127 127),Z1848,Z1848⟩,⟨(R u121 Z2951 121),Z6852,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4727 u120 120) u127 127)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5510 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u103 Z2058 103),Z6178,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3337,(R Z7419 u80 80),Z3337,Z3337⟩,(R (R Z5085 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5193,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u74 Z1322 74),Z5663,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2313,Z6436,Z2313,Z2313⟩,Z3677⟩,⟨⟨(R u74 Z473 74),(R Z5312 u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1724,(R (R Z5787 u120 120) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2644 116),Z6698,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4167 u84 84)⟩,⟨⟨Z811,Z5437,Z811,Z811⟩,⟨Z1879,Z5962,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6913,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4966 u93 93)⟩,⟨⟨Z1076,(R (R Z5538 u93 93) u117 117),Z1076,Z1076⟩,⟨Z2136,Z6230,Z2136,Z2136⟩,⟨Z3390,Z7538,Z3390,Z3390⟩,(R (R (R Z5107 u84 84) u93 93) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5221 u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u92 Z1427 92),(R Z5692 u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2417,Z6500,Z2417,Z2417⟩,Z3737⟩,⟨⟨Z535,Z5363,Z535,Z535⟩,⟨Z1761,(R Z5806 u127 127),Z1761,Z1761⟩,⟨Z2735,Z6757,Z2735,Z2735⟩,(R Z4383 u93 93)⟩,⟨⟨Z877,Z5468,Z877,Z877⟩,⟨Z1960,Z6002,Z1960,Z1960⟩,⟨Z3071,Z7179,Z3071,Z3071⟩,(R Z5047 u117 117)⟩,⟨⟨(R Z1123 u94 94),(R (R Z5564 u93 93) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,(R Z6298 u80 80),Z2198,Z2198⟩,⟨Z3501,Z7701,Z3501,Z3501⟩,(R Z5132 u84 84)⟩⟩,⟨⟨⟨Z271,Z5261,Z271,Z271⟩,⟨Z1566,Z5723,Z1566,Z1566⟩,⟨Z2507,Z6576,Z2507,Z2507⟩,Z3789⟩,⟨⟨Z612,(R Z5390 u109 109),Z612,Z612⟩,⟨(R Z1815 u67 67),(R Z5830 u109 109),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2849 u39 39),Z6802,(R Z2849 u39 39),(R Z2849 u39 39)⟩,(R Z4611 u120 120)⟩,⟨⟨Z917,Z5492,Z917,Z917⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6056,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7234,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,(R Z5067 u84 84)⟩,⟨⟨Z1193,(R (R Z5584 u93 93) u120 120),Z1193,Z1193⟩,⟨Z2243,(R Z6340 u80 80),Z2243,Z2243⟩,⟨Z3545,Z7845,Z3545,Z3545⟩,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5179 u84 84) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),Z5638,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2271,Z6404,Z2271,Z2271⟩,Z3620⟩,⟨⟨(R u7 Z342 7),Z5298,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),(R Z5771 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2599 116),Z6650,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3863⟩,⟨⟨(R u7 Z714 7),(R Z5424 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 Z1854 116),(R (R Z5861 u120 120) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2955 121),Z6859,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4910 u84 84)⟩,⟨⟨Z1023,(R Z5514 u93 93),Z1023,Z1023⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨Z3357,(R Z7467 u80 80),Z3357,Z3357⟩,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5199,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1363 u28 28),(R Z5671 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6450,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R u74 Z485 74),(R Z5326 u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1740,(R (R Z5792 u109 109) u117 117),Z1740,Z1740⟩,⟨(R u116 Z2648 116),Z6717,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z4211⟩,⟨⟨(R u65 Z840 65),(R Z5442 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1897 u39 39),(R Z5972 u80 80),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z3022 57),Z6958,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z1088,(R (R Z5548 u93 93) u120 120),Z1088,Z1088⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6244,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3437,Z7563,Z3437,Z3437⟩,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5231 u93 93) u117 117),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),(R Z5699 u120 120),(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩,⟨(R Z2427 u39 39),Z6508,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3754⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5375,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1765,(R Z5810 u127 127),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6780 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4459 u120 120)⟩,⟨⟨Z887,Z5474,Z887,Z887⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨(R u126 Z3197 126),(R Z7193 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z5052 u117 117)⟩,⟨⟨(R Z1128 u94 94),(R (R Z5571 u93 93) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,(R Z6308 u80 80),Z2212,Z2212⟩,⟨Z3508,Z7708,Z3508,Z3508⟩,(R (R Z5140 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5268,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1578,(R Z5742 u127 127),Z1578,Z1578⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨Z621,Z5401,Z621,Z621⟩,⟨Z1822,(R (R Z5835 u109 109) u120 120),Z1822,Z1822⟩,⟨(R u64 Z2887 64),Z6813,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨Z941,(R Z5496 u120 120),Z941,Z941⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6068,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7271,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z5071 u84 84)⟩,⟨⟨Z1198,(R Z5595 u120 120),Z1198,Z1198⟩,⟨Z2248,Z6352,Z2248,Z2248⟩,Z3564,(R (R Z5162 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5167 u84 84) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1206,(R Z5607 u127 127),Z1206,Z1206⟩,⟨Z2253,Z6370,Z2253,Z2253⟩,Z3572⟩,⟨⟨(R u7 Z304 7),Z5279,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R Z5751 u120 120) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z6610,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3825⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R Z5409 u120 120),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1831,Z5841,Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z6831,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4683 u120 120)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5502 u127 127),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2042,Z6084,Z2042,Z2042⟩,⟨Z3317,Z7291,Z3317,Z3317⟩,(R Z5077 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5186 u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5647 u117 117) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2282,Z6420,Z2282,Z2282⟩,Z3644⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5303 u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u65 Z1695 65),(R Z5778 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,Z6664,Z2630,Z2630⟩,Z3881⟩,⟨⟨(R u7 Z723 7),(R Z5429 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1861 116),(R (R Z5867 u120 120) u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2961 121),Z6870,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4935⟩,⟨⟨Z1046,(R (R Z5520 u93 93) u127 127),Z1046,Z1046⟩,⟨(R u57 Z2102 57),Z6208,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3376,Z7497,Z3376,Z3376⟩,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5207 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 Z1372 92),(R Z5679 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u126 Z2393 126),Z6466,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3715⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z5352,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1750,Z5797,Z1750,Z1750⟩,⟨(R u116 Z2700 116),Z6726,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z5453 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z5984,Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z6988,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z5019⟩,⟨⟨Z1105,(R Z5553 u93 93),Z1105,Z1105⟩,⟨Z2173,Z6272,Z2173,Z2173⟩,⟨Z3469,Z7608,Z3469,Z3469⟩,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5246 u127 127),Z247,Z247⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5706 u120 120) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u64 Z2462 64),Z6518,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3778⟩,⟨⟨(R u12 Z564 12),(R Z5382 u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1790 u39 39),(R Z5817 u109 109),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2826,(R Z6789 u80 80),Z2826,Z2826⟩,(R Z4539 u117 117)⟩,⟨⟨Z910,Z5479,Z910,Z910⟩,⟨Z1974,Z6026,Z1974,Z1974⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7203,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z5057 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2236,(R Z6324 u80 80),Z2236,Z2236⟩,⟨Z3524,Z7772,Z3524,Z3524⟩,(R (R Z5145 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R Z5624 u127 127),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u12 Z2257 12),Z6380,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3591⟩,⟨⟨(R u7 Z335 7),Z5283,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u64 Z1616 64),Z5756,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6626,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3837⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z5416 u120 120) u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R Z1844 u52 52),(R (R Z5851 u120 120) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6838,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4711 u117 117) u120 120)⟩,⟨⟨Z973,(R (R Z5507 u120 120) u127 127),Z973,Z973⟩,⟨(R Z2053 u39 39),Z6172,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z3322,(R Z7400 u80 80),Z3322,Z3322⟩,(R Z5081 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5190 u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5652 u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R Z2294 u76 76),Z6428,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3653⟩,⟨⟨(R u65 Z424 65),(R (R Z5307 u117 117) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1706,(R (R Z5783 u117 117) u120 120),Z1706,Z1706⟩,⟨(R u116 Z2640 116),Z6686,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4091 u109 109)⟩,⟨⟨Z774,Z5433,Z774,Z774⟩,⟨Z1866,(R (R Z5871 u117 117) u127 127),Z1866,Z1866⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6903,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4963 u120 120)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5531 u93 93) u127 127),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z6218,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,Z7518,Z3385,Z3385⟩,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5216,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1393,Z5688,Z1393,Z1393⟩,⟨Z2404,Z6484,Z2404,Z2404⟩,Z3722⟩,⟨⟨(R u12 Z500 12),Z5358,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1758,(R Z5803 u117 117),Z1758,Z1758⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6751,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R Z4303 u120 120)⟩,⟨⟨Z859,(R Z5461 u120 120),Z859,Z859⟩,⟨Z1951,Z5996,Z1951,Z1951⟩,⟨(R u121 Z3058 121),Z7031,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z5034 u109 109)⟩,⟨⟨Z1114,(R (R Z5561 u93 93) u109 109),Z1114,Z1114⟩,⟨Z2189,Z6292,Z2189,Z2189⟩,⟨Z3495,Z7629,Z3495,Z3495⟩,(R Z5128 u84 84)⟩⟩,⟨⟨⟨Z268,Z5256,Z268,Z268⟩,⟨Z1554,Z5718,Z1554,Z1554⟩,⟨(R (R Z2504 u80 80) u128 128),Z6570,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3784⟩,⟨⟨Z599,(R Z5387 u120 120),Z599,Z599⟩,⟨Z1799,(R (R Z5827 u109 109) u127 127),Z1799,Z1799⟩,⟨Z2836,Z6798,Z2836,Z2836⟩,(R Z4587 u127 127)⟩,⟨⟨(R Z914 u84 84),Z5489,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6048,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u64 Z3221 64),Z7216,(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R Z5061 u84 84)⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2240,(R Z6334 u80 80),Z2240,Z2240⟩,⟨Z3531,Z7799,Z3531,Z3531⟩,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5176 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),Z5632,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2262 12),Z6392,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3596⟩,⟨⟨(R u7 Z339 7),Z5292,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,(R (R Z5765 u109 109) u120 120),Z1659,Z1659⟩,⟨(R u116 Z2589 116),Z6636,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3858⟩,⟨⟨(R u7 Z707 7),(R Z5421 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 Z1850 116),(R (R Z5857 u117 117) u120 120),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2952 121),Z6856,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4729 u127 127)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5511 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u103 Z2061 103),Z6180,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3351,(R Z7422 u80 80),Z3351,Z3351⟩,(R Z5086 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5194 u93 93),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u92 (R u74 Z1328 74) 92),Z5665,(R u92 (R u74 Z1328 74) 92),(R u92 (R u74 Z1328 74) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6440,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u74 Z476 74),Z5318,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1726,(R Z5788 u127 127),Z1726,Z1726⟩,⟨(R u116 Z2645 116),Z6700,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5438,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z5964,Z1888,Z1888⟩,⟨(R u57 Z3019 57),Z6926,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4968 u93 93)⟩,⟨⟨Z1077,(R (R Z5539 u93 93) u120 120),Z1077,Z1077⟩,⟨(R (R Z2157 u46 46) u58 58),Z6232,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,Z7539,Z3425,Z3425⟩,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5222 u93 93),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u92 Z1433 92),(R Z5695 u120 120),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R Z2423 u39 39),Z6502,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3738⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5367,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1762,(R Z5807 u117 117),Z1762,Z1762⟩,⟨(R (R Z2740 u54 54) u61 61),Z6760,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4387 u93 93)⟩,⟨⟨Z879,(R Z5470 u120 120),Z879,Z879⟩,⟨Z1962,Z6004,Z1962,Z1962⟩,⟨(R (R (R Z3095 u28 28) u52 52) u58 58),Z7184,(R (R (R Z3095 u28 28) u52 52) u58 58),(R (R (R Z3095 u28 28) u52 52) u58 58)⟩,(R Z5048 u120 120)⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2200,(R Z6300 u80 80),Z2200,Z2200⟩,⟨Z3503,Z7704,Z3503,Z3503⟩,(R (R Z5135 u84 84) u120 120)⟩⟩,⟨⟨⟨Z290,(R Z5264 u117 117),Z290,Z290⟩,⟨Z1568,(R (R Z5731 u109 109) u127 127),Z1568,Z1568⟩,⟨(R u57 Z2509 57),Z6580,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨Z615,(R (R Z5396 u109 109) u127 127),Z615,Z615⟩,⟨Z1818,(R (R Z5831 u109 109) u127 127),Z1818,Z1818⟩,⟨(R Z2850 u39 39),Z6805,(R Z2850 u39 39),(R Z2850 u39 39)⟩,(R Z4619 u127 127)⟩,⟨⟨Z926,(R Z5493 u127 127),Z926,Z926⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6058,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7244,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z5068 u84 84)⟩,⟨⟨Z1194,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1194,Z1194⟩,⟨Z2244,(R Z6346 u80 80),Z2244,Z2244⟩,Z3546,(R (R Z5156 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5181 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1276 121),(R Z5640 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2273,Z6406,Z2273,Z2273⟩,Z3632⟩,⟨⟨(R u7 Z343 7),(R Z5299 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1675 1),Z5772,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2602 116),Z6652,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3864⟩,⟨⟨(R u7 Z716 7),(R Z5425 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1856 116),(R Z5862 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2956 121),Z6862,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4914 u84 84)⟩,⟨⟨Z1032,(R Z5515 u93 93),Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z6192,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,(R Z7470 u80 80),Z3359,Z3359⟩,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5201,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1364 u28 28),(R Z5672 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),Z6452,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3708⟩,⟨⟨(R u74 Z486 74),Z5345,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1743,(R (R Z5793 u109 109) u120 120),Z1743,Z1743⟩,⟨(R u116 Z2649 116),Z6719,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4219⟩,⟨⟨(R u65 Z843 65),Z5443,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5974,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),Z6965,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4983 u109 109)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5549 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u74 Z2166 74),Z6248,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3439,Z7581,Z3439,Z3439⟩,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z5701 u127 127),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨(R u103 Z2432 103),Z6510,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3756⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5376,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1773,(R Z5812 u117 117),Z1773,Z1773⟩,⟨(R u126 Z2815 126),(R Z6782 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4467 u127 127)⟩,⟨⟨Z897,Z5475,Z897,Z897⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨(R u126 Z3198 126),(R Z7194 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z5572 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2222,(R Z6314 u80 80),Z2222,Z2222⟩,⟨Z3509,Z7714,Z3509,Z3509⟩,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5271,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1579,(R Z5744 u120 120),Z1579,Z1579⟩,⟨(R u121 Z2541 121),Z6600,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3808⟩,⟨⟨Z623,(R Z5402 u127 127),Z623,Z623⟩,⟨Z1823,(R (R (R Z5836 u109 109) u120 120) u127 127),Z1823,Z1823⟩,⟨Z2888,Z6814,Z2888,Z2888⟩,(R (R Z4639 u109 109) u120 120)⟩,⟨⟨Z942,(R Z5498 u127 127),Z942,Z942⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6074,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7274,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R (R Z5072 u84 84) u127 127)⟩,⟨⟨Z1200,(R Z5597 u127 127),Z1200,Z1200⟩,⟨(R u12 Z2249 12),Z6358,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3566,(R Z5163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1207,(R Z5614 u120 120),Z1207,Z1207⟩,⟨Z2254,Z6374,Z2254,Z2254⟩,Z3574⟩,⟨⟨(R u7 Z311 7),Z5280,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1606,(R Z5752 u127 127),Z1606,Z1606⟩,⟨Z2560,Z6614,Z2560,Z2560⟩,Z3830⟩,⟨⟨Z652,(R (R Z5412 u117 117) u120 120),Z652,Z652⟩,⟨Z1833,(R Z5842 u127 127),Z1833,Z1833⟩,⟨(R u57 Z2945 57),Z6832,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4691 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5503 u117 117) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2044,Z6092,Z2044,Z2044⟩,⟨Z3318,(R Z7298 u80 80),Z3318,Z3318⟩,(R Z5078 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5187 u84 84) u117 117) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z5649 u117 117) u127 127),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2285,Z6422,Z2285,Z2285⟩,Z3645⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5304 u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u65 Z1698 65),(R Z5780 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6670,Z2632,Z2632⟩,Z4055⟩,⟨⟨(R u7 Z725 7),(R (R Z5430 u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1862,(R Z5868 u127 127),Z1862,Z1862⟩,⟨(R u121 Z2962 121),Z6874,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4952 u93 93)⟩,⟨⟨Z1047,(R Z5521 u93 93),Z1047,Z1047⟩,⟨(R u121 Z2112 121),Z6212,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3380,Z7508,Z3380,Z3380⟩,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5208 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 Z1373 92),(R Z5680 u109 109),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u126 Z2394 126),Z6468,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3716⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5353,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1752,(R Z5798 u117 117),Z1752,Z1752⟩,⟨(R u116 Z2706 116),Z6727,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4275⟩,⟨⟨(R u65 Z853 65),Z5454,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z5986,Z1937,Z1937⟩,⟨(R u121 Z3046 121),Z6991,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z5023⟩,⟨⟨Z1106,(R Z5557 u93 93),Z1106,Z1106⟩,⟨(R u74 Z2177 74),Z6276,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3472,Z7614,Z3472,Z3472⟩,(R (R Z5124 u84 84) u120 120)⟩⟩,⟨⟨⟨Z262,Z5248,Z262,Z262⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5707 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,Z6524,Z2463,Z2463⟩,Z3780⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z5383,(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R Z1791 u39 39),(R (R Z5819 u109 109) u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2827,Z6793,Z2827,Z2827⟩,(R Z4543 u120 120)⟩,⟨⟨(R Z911 u84 84),(R Z5480 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1975,Z6028,Z1975,Z1975⟩,⟨(R u64 Z3217 64),Z7204,(R u64 Z3217 64),(R u64 Z3217 64)⟩,(R Z5058 u84 84)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5578 u93 93) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2237,(R Z6328 u80 80),Z2237,Z2237⟩,⟨Z3525,Z7778,Z3525,Z3525⟩,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5172 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5625 u109 109),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u12 Z2258 12),Z6382,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3593⟩,⟨⟨(R u7 Z336 7),(R (R Z5288 u109 109) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u64 Z1626 64),(R Z5758 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6628,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3839⟩,⟨⟨(R u74 Z683 74),(R Z5417 u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1846,(R Z5852 u127 127),Z1846,Z1846⟩,⟨(R u121 Z2949 121),Z6848,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z976,(R Z5508 u127 127),Z976,Z976⟩,⟨(R Z2054 u39 39),(R Z6174 u80 80),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3326,(R Z7407 u80 80),Z3326,Z3326⟩,(R Z5083 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u92 Z1316 92),(R Z5660 u120 120),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2308,Z6430,Z2308,Z2308⟩,Z3663⟩,⟨⟨(R u65 Z427 65),(R Z5310 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,(R Z5784 u117 117),Z1712,Z1712⟩,⟨(R u116 Z2642 116),Z6688,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u12 Z777 12),Z5434,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1871,(R (R Z5872 u120 120) u127 127),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6905,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4964⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5534 u93 93) u109 109),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2125 121),Z6220,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3386,Z7521,Z3386,Z3386⟩,(R (R Z5101 u84 84) u127 127)⟩⟩,⟨⟨⟨Z164,(R Z5219 u120 120),Z164,Z164⟩,⟨(R u92 Z1421 92),(R Z5689 u117 117),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2407,Z6492,Z2407,Z2407⟩,Z3733⟩,⟨⟨(R u12 Z503 12),(R Z5360 u120 120),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1759,(R Z5804 u120 120),Z1759,Z1759⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6753,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R Z4311 u127 127)⟩,⟨⟨Z864,Z5462,Z864,Z864⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨(R u121 Z3059 121),(R Z7173 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨Z1118,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1118,Z1118⟩,⟨Z2194,(R Z6294 u80 80),Z2194,Z2194⟩,⟨Z3498,Z7639,Z3498,Z3498⟩,(R Z5129 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5257 u127 127),Z269,Z269⟩,⟨Z1557,Z5720,Z1557,Z1557⟩,⟨(R (R Z2505 u80 80) u128 128),Z6572,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3786⟩,⟨⟨Z606,Z5388,Z606,Z606⟩,⟨Z1805,(R (R Z5828 u109 109) u117 117),Z1805,Z1805⟩,⟨Z2840,Z6799,Z2840,Z2840⟩,Z4595⟩,⟨⟨Z915,(R Z5490 u117 117),Z915,Z915⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6050,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z3231,Z7223,Z3231,Z3231⟩,(R Z5063 u84 84)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2241,(R Z6336 u80 80),Z2241,Z2241⟩,⟨Z3533,Z7808,Z3533,Z3533⟩,(R Z5152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5177 u84 84) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1265 121),(R Z5635 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2269,Z6398,Z2269,Z2269⟩,Z3610⟩,⟨⟨(R u7 Z340 7),(R Z5294 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z5766 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2590 116),Z6638,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3859⟩,⟨⟨(R u7 Z710 7),(R Z5422 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1851,(R (R Z5859 u117 117) u127 127),Z1851,Z1851⟩,⟨(R u121 Z2953 121),Z6857,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4731 u127 127)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5512 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2067,Z6184,Z2067,Z2067⟩,⟨Z3352,(R Z7457 u80 80),Z3352,Z3352⟩,(R (R Z5087 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5195,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,(R Z5669 u120 120),Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z6446,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3690⟩,⟨⟨(R u74 Z483 74),Z5321,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1729,(R Z5790 u109 109),Z1729,Z1729⟩,⟨(R u116 Z2646 116),Z6708,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4179 u84 84) u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z5439 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u39 39),Z5968,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z3020 57),Z6950,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨Z1079,(R Z5540 u93 93),Z1079,Z1079⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z6236 u80 80),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3427,Z7548,Z3427,Z3427⟩,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5227 u93 93) u109 109),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u92 (R (R Z1441 u76 76) u84 84) 92),(R Z5697 u127 127),(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u92 (R (R Z1441 u76 76) u84 84) 92)⟩,⟨(R Z2425 u39 39),Z6504,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3739⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5368,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1763,(R Z5808 u120 120),Z1763,Z1763⟩,⟨(R (R Z2741 u54 54) u61 61),Z6763,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨Z882,(R Z5472 u127 127),Z882,Z882⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨(R u116 (R u92 Z3106 92) 116),(R Z7188 u80 80),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,Z5049⟩,⟨⟨(R Z1126 u94 94),(R Z5566 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2206,(R Z6304 u80 80),Z2206,Z2206⟩,⟨Z3505,Z7705,Z3505,Z3505⟩,(R (R Z5137 u84 84) u127 127)⟩⟩,⟨⟨⟨Z292,(R Z5265 u120 120),Z292,Z292⟩,⟨Z1574,Z5733,Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z6582,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3803⟩,⟨⟨Z618,Z5397,Z618,Z618⟩,⟨Z1819,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1819,Z1819⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6810,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4623 u109 109)⟩,⟨⟨Z938,Z5494,Z938,Z938⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6060,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7261,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z1195,(R (R Z5586 u93 93) u127 127),Z1195,Z1195⟩,⟨Z2245,(R Z6348 u80 80),Z2245,Z2245⟩,Z3550,(R (R Z5157 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5182 u84 84) u127 127),Z35,Z35⟩,⟨(R u121 Z1277 121),(R Z5642 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,Z6408,Z2274,Z2274⟩,Z3633⟩,⟨⟨(R u7 Z344 7),(R Z5300 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1689 65),(R Z5773 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6654,Z2611,Z2611⟩,Z3866⟩,⟨⟨(R u7 Z719 7),(R Z5426 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1858 116),(R (R Z5863 u117 117) u120 120),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2958 121),Z6864,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4918 u84 84) u120 120)⟩,⟨⟨Z1038,(R Z5516 u93 93),Z1038,Z1038⟩,⟨(R u57 Z2089 57),Z6198,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R Z7479 u80 80),Z3372,Z3372⟩,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5202,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1365 u28 28),Z5673,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2388 126),Z6460,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3710⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z5346,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1744,(R Z5794 u109 109),Z1744,Z1744⟩,⟨Z2665,Z6720,Z2665,Z2665⟩,Z4231⟩,⟨⟨(R u65 Z845 65),Z5447,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z5976,Z1924,Z1924⟩,⟨(R u57 Z3030 57),Z6967,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4990 u127 127)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5550 u93 93) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2167,Z6252,Z2167,Z2167⟩,⟨Z3443,Z7584,Z3443,Z3443⟩,(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5234 u93 93) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R (R Z1446 u76 76) u84 84) 92),(R (R Z5702 u117 117) u120 120),(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u92 (R (R Z1446 u76 76) u84 84) 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6512,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3763⟩,⟨⟨(R u12 Z551 12),Z5377,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1787 u39 39),(R Z5814 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u126 Z2816 126),(R Z6784 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4503 u120 120)⟩,⟨⟨Z899,Z5476,Z899,Z899⟩,⟨Z1971,Z6014,Z1971,Z1971⟩,⟨(R u126 Z3204 126),(R Z7197 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z5054 u120 120)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5574 u93 93) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2224,(R Z6316 u80 80),Z2224,Z2224⟩,⟨Z3512,Z7723,Z3512,Z3512⟩,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5274 u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z5745,(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R u121 Z2542 121),Z6602,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3809⟩,⟨⟨Z625,(R Z5405 u120 120),Z625,Z625⟩,⟨Z1825,(R (R Z5837 u109 109) u127 127),Z1825,Z1825⟩,⟨(R u64 Z2898 64),Z6817,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4663 u120 120)⟩,⟨⟨Z943,(R Z5499 u117 117),Z943,Z943⟩,⟨(R u103 Z2024 103),Z6076,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7279,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,(R Z5073 u84 84)⟩,⟨⟨Z1201,Z5601,Z1201,Z1201⟩,⟨Z2250,Z6360,Z2250,Z2250⟩,Z3568,(R (R Z5164 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5169 u84 84) u109 109) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5616 u127 127),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u12 Z2255 12),Z6376,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3575⟩,⟨⟨(R u7 Z314 7),(R Z5281 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1614,Z5754,Z1614,Z1614⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6618,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3833⟩,⟨⟨Z654,(R (R Z5414 u117 117) u127 127),Z654,Z654⟩,⟨Z1836,(R Z5843 u117 117),Z1836,Z1836⟩,⟨(R u57 Z2946 57),Z6834,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4699 u120 120)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5505 u117 117) u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2047,Z6098,Z2047,Z2047⟩,⟨Z3319,Z7384,Z3319,Z3319⟩,(R Z5079 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5188 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5650 u120 120),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R Z2292 u76 76),Z6424,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3649⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5305,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u65 Z1700 65),Z5781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z6672,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u12 Z770 12),Z5431,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u116 Z1863 116),(R (R Z5869 u117 117) u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4953⟩,⟨⟨Z1049,(R (R Z5524 u93 93) u109 109),Z1049,Z1049⟩,⟨(R u121 Z2117 121),Z6214,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7513,Z3382,Z3382⟩,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨Z141,Z5209,Z141,Z141⟩,⟨(R u92 Z1375 92),(R (R Z5683 u109 109) u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,Z3718⟩,⟨⟨Z493,Z5356,Z493,Z493⟩,⟨Z1755,Z5800,Z1755,Z1755⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6730,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z4279⟩,⟨⟨(R u65 Z854 65),Z5458,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5988,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3047 121),Z7008,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z5024⟩,⟨⟨Z1108,(R (R Z5558 u93 93) u127 127),Z1108,Z1108⟩,⟨(R u74 Z2180 74),Z6280,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3488,Z7623,Z3488,Z3488⟩,(R (R Z5126 u84 84) u127 127)⟩⟩,⟨⟨⟨Z265,Z5249,Z265,Z265⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5714 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2501 u128 128),Z6530,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3782⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),Z5384,(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨Z1793,(R (R Z5822 u109 109) u127 127),Z1793,Z1793⟩,⟨Z2830,Z6794,Z2830,Z2830⟩,(R Z4551 u127 127)⟩,⟨⟨(R Z912 u84 84),(R (R Z5487 u109 109) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1976,Z6040,Z1976,Z1976⟩,⟨(R u64 Z3219 64),Z7207,(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R u7 Z1145 7),(R Z5579 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,(R Z6330 u80 80),Z2238,Z2238⟩,⟨Z3527,Z7791,Z3527,Z3527⟩,(R Z5148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5173 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1239 57),(R (R Z5629 u109 109) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2260 12),Z6384,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3594⟩,⟨⟨(R u7 Z337 7),(R Z5290 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 Z1637 92),Z5759,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6632,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3840⟩,⟨⟨(R u74 Z696 74),(R Z5419 u93 93),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u116 Z1847 116),(R Z5854 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2950 121),Z6849,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4723 u120 120)⟩,⟨⟨Z982,(R Z5509 u93 93),Z982,Z982⟩,⟨(R Z2055 u39 39),(R Z6176 u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z3328,(R Z7412 u80 80),Z3328,Z3328⟩,(R (R Z5084 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5192 u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u74 Z1317 74) 92),Z5661,(R u92 (R u74 Z1317 74) 92),(R u92 (R u74 Z1317 74) 92)⟩,⟨Z2310,Z6432,Z2310,Z2310⟩,Z3671⟩,⟨⟨(R u74 Z472 74),(R (R Z5311 u120 120) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1723,(R Z5786 u120 120),Z1723,Z1723⟩,⟨(R u116 Z2643 116),Z6692,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4147 u84 84)⟩,⟨⟨Z782,Z5436,Z782,Z782⟩,⟨Z1876,Z5956,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6906,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4965 u127 127)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5537 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z2131 u109 109),Z6224,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3388,Z7535,Z3388,Z3388⟩,(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z5220,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u92 Z1424 92),Z5691,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2413,Z6498,Z2413,Z2413⟩,Z3735⟩,⟨⟨Z519,(R Z5362 u127 127),Z519,Z519⟩,⟨Z1760,Z5805,Z1760,Z1760⟩,⟨Z2731,Z6755,Z2731,Z2731⟩,(R Z4315 u93 93)⟩,⟨⟨Z875,(R Z5463 u127 127),Z875,Z875⟩,⟨Z1957,Z6000,Z1957,Z1957⟩,⟨(R u121 Z3060 121),Z7174,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z5041 u127 127)⟩,⟨⟨Z1121,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1121,Z1121⟩,⟨Z2196,(R Z6296 u80 80),Z2196,Z2196⟩,⟨Z3500,Z7659,Z3500,Z3500⟩,(R Z5131 u84 84)⟩⟩,⟨⟨⟨Z270,Z5259,Z270,Z270⟩,⟨Z1560,(R Z5722 u120 120),Z1560,Z1560⟩,⟨(R (R Z2506 u80 80) u128 128),Z6574,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3787⟩,⟨⟨Z609,(R Z5389 u127 127),Z609,Z609⟩,⟨(R u103 Z1808 103),(R (R Z5829 u109 109) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2848 u39 39),Z6801,(R Z2848 u39 39),(R Z2848 u39 39)⟩,(R Z4609 u120 120)⟩,⟨⟨(R Z916 u84 84),(R Z5491 u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6052,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7227,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R Z5066 u84 84)⟩,⟨⟨Z1182,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1182,Z1182⟩,⟨Z2242,(R Z6338 u80 80),Z2242,Z2242⟩,⟨Z3534,Z7823,Z3534,Z3534⟩,(R (R Z5154 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5178 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),(R Z5637 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2270,Z6400,Z2270,Z2270⟩,Z3613⟩,⟨⟨(R u7 Z341 7),(R Z5295 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),Z5768,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2598 116),Z6644,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3861⟩,⟨⟨(R u7 Z713 7),(R (R Z5423 u93 93) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 Z1852 116),(R Z5860 u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2954 121),Z6858,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4908 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5513 u93 93) u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6188,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3353,(R Z7464 u80 80),Z3353,Z3353⟩,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,Z5670,Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z6448,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3691⟩,⟨⟨(R u74 Z484 74),(R Z5324 u120 120),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1735,(R Z5791 u109 109),Z1735,Z1735⟩,⟨(R u116 Z2647 116),Z6714,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5440 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1895 u39 39),(R Z5970 u80 80),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u57 Z3021 57),Z6955,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4977 u93 93)⟩,⟨⟨Z1082,(R (R Z5541 u93 93) u127 127),Z1082,Z1082⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6240,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3433,Z7561,Z3433,Z3433⟩,(R (R (R Z5112 u84 84) u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5229 u93 93),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R Z5698 u117 117),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R Z2426 u39 39),Z6506,(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3741⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5373,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1764,Z5809,Z1764,Z1764⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6779 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4411 u93 93) u120 120)⟩,⟨⟨Z885,(R Z5473 u109 109),Z885,Z885⟩,⟨Z1965,Z6008,Z1965,Z1965⟩,⟨(R u116 (R u92 Z3117 92) 116),(R Z7189 u80 80),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩,(R Z5050 u127 127)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5569 u93 93) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2207,(R Z6306 u80 80),Z2207,Z2207⟩,⟨Z3506,Z7707,Z3506,Z3506⟩,(R Z5138 u84 84)⟩⟩,⟨⟨⟨Z293,Z5266,Z293,Z293⟩,⟨Z1577,Z5736,Z1577,Z1577⟩,⟨(R u57 Z2518 57),Z6584,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805⟩,⟨⟨Z620,(R Z5400 u120 120),Z620,Z620⟩,⟨Z1820,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1820,Z1820⟩,⟨(R u64 Z2886 64),Z6811,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R Z4631 u109 109)⟩,⟨⟨Z940,(R Z5495 u117 117),Z940,Z940⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6066,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7268,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨Z1197,Z5591,Z1197,Z1197⟩,⟨(R u12 Z2246 12),Z6350,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3563,(R Z5158 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5183 u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1282 u93 93),(R Z5644 u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2279,Z6416,Z2279,Z2279⟩,Z3635⟩,⟨⟨Z387,Z5301,Z387,Z387⟩,⟨(R u65 Z1692 65),(R Z5776 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6656,Z2613,Z2613⟩,Z3868⟩,⟨⟨(R u7 Z720 7),(R (R Z5427 u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1859,(R Z5864 u117 117),Z1859,Z1859⟩,⟨(R u121 Z2959 121),Z6865,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4919 u84 84)⟩,⟨⟨Z1041,(R (R Z5517 u93 93) u117 117),Z1041,Z1041⟩,⟨(R u57 Z2095 57),Z6200,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,(R Z7487 u80 80),Z3373,Z3373⟩,(R (R Z5094 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5205 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 Z1368 92),(R Z5677 u120 120),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u126 Z2390 126),Z6462,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3712⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5349 u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1746,(R (R Z5795 u109 109) u127 127),Z1746,Z1746⟩,⟨(R u116 Z2694 116),Z6723,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5449,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,Z5978,Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z6978,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z5008 u117 117)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5551 u93 93) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u74 Z2169 74),Z6260,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3454,Z7605,Z3454,Z3454⟩,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5241,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1459,(R (R Z5704 u117 117) u127 127),Z1459,Z1459⟩,⟨Z2454,Z6514,Z2454,Z2454⟩,Z3775⟩,⟨⟨(R u12 Z553 12),(R Z5379 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1788 u39 39),(R (R Z5815 u120 120) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u126 Z2818 126),(R Z6785 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4519⟩,⟨⟨Z908,(R Z5477 u117 117),Z908,Z908⟩,⟨Z1972,Z6016,Z1972,Z1972⟩,⟨(R u126 Z3205 126),(R Z7198 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z5055 u120 120) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R Z5575 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2226,(R Z6318 u80 80),Z2226,Z2226⟩,⟨Z3515,Z7727,Z3515,Z3515⟩,(R Z5143 u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5276 u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5746 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6604,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),Z5406,(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1827,Z5838,Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z6818,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4667⟩,⟨⟨Z958,(R Z5500 u120 120),Z958,Z958⟩,⟨Z2030,Z6080,Z2030,Z2030⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7283,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,(R Z5075 u84 84)⟩,⟨⟨Z1203,Z5602,Z1203,Z1203⟩,⟨(R u12 Z2251 12),Z6366,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3569,(R (R Z5165 u84 84) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25434 ok25434)
