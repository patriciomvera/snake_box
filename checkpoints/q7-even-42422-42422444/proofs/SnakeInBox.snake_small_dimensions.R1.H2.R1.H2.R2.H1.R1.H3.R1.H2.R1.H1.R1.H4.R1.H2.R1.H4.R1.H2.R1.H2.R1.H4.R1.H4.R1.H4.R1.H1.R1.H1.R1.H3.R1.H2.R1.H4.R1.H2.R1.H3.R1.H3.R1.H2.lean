import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s26259 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 7084360458003596869660) (lf 286731) (lf 286731)) (node (lf 11437260579116744491030) (lf 9150593966940080570422) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6913024067) (lf 1044957166320730134) (lf 6913024067) (lf 6913024067)) (lf 3293511)) (node (node (lf 1269787) (lf 9371954881531346681884) (lf 1269787) (lf 1269787)) (node (lf 6644342851) (lf 8486457142587358347328) (lf 6644342851) (lf 6644342851)) (node (lf 827437) (lf 122058542137406) (lf 827437) (lf 827437)) (lf 3219847)) (node (node (lf 15235113123) (lf 981879282807259180) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (lf 17114783975) (lf 981883680853491723)) (node (node (lf 103915460010125) (lf 1035926877187522612) (lf 103915460010125) (lf 103915460010125)) (node (lf 1558297154224275530) (lf 7305604284502109274124) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326223) (lf 136348770959432))) (node (node (node (lf 2483200005) (lf 8264961085922410414108) (lf 2483200005) (lf 2483200005)) (node (lf 12953559213) (lf 1144019866924613690) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 11006148640) (lf 6778560549) (lf 6778560549)) (lf 3424597)) (node (node (lf 15944730714125) (lf 8486313016404165951532) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 9150593972437638709312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911055) (lf 7305793463174249873470) (lf 16040911055) (lf 16040911055)) (lf 85771235688476)) (node (node (lf 15369412773) (lf 9150611975841031946284) (lf 15369412773) (lf 15369412773)) (node (lf 14966972619) (lf 1117018059967332438) (lf 14966972619) (lf 14966972619)) (lf 140753864720572) (lf 1026920777309929483)) (node (node (lf 7449600047) (lf 9371981916323250487348) (lf 7449600047) (lf 7449600047)) (node (lf 14832853149) (lf 8560054939110678544396) (lf 14832853149) (lf 14832853149)) (lf 3490077) (lf 125353654517846))) (node (node (node (lf 1206980094170578948) (lf 864776896133988380) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 69823216705567) (lf 119852807929914) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777095) (lf 8560081973902582349860) (lf 131407277777095) (lf 131407277777095)) (lf 3408225)) (node (node (lf 2214846487) (lf 954857684640153644) (lf 2214846487) (lf 2214846487)) (node (lf 15436726471) (lf 123151745466440) (lf 15436726471) (lf 15436726471)) (lf 811091) (lf 810742494416699403)) (node (node (lf 1368229) (lf 98960878813236) (lf 1368229) (lf 1368229)) (node (lf 1728595) (lf 9150612004428334268512) (lf 1728595) (lf 1728595)) (lf 17249067257) (lf 123154631229498)) (node (node (lf 11879702701) (lf 8265006136212335362102) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701855) (lf 8781695091172493295628) (lf 69825498701855) (lf 69825498701855)) (lf 3457325) (lf 1026943867054456843))) (node (node (node (lf 1812111379) (lf 9150539909450900865052) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1144039658134208570) (lf 1581121) (lf 1581121)) (node (lf 15638257893) (lf 96768432144426) (lf 15638257893) (lf 15638257893)) (lf 3482023)) (node (node (lf 1297071879269629980) (lf 9371810775139363586092) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 14698537163) (lf 1117019159478976584) (lf 14698537163) (lf 14698537163)) (lf 2007253) (lf 1008900883859898412)) (node (node (lf 26941055131685) (lf 9371810779537410097204) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 16443113520) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293443) (lf 1026926274868150279)) (node (node (lf 12148170915) (lf 8412670160794827784246) (lf 12148170915) (lf 12148170915)) (node (lf 9371954918371161129118) (lf 12751192084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440955) (lf 1144050653250650123)))) (node (node (node (node (lf 548899) (lf 8043591149838238384156) (lf 548899) (lf 548899)) (node (lf 11437512784544503480342) (lf 9371972910223507357750) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15369789635) (lf 882790193923620890) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 9150620974244193681436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1008911876090413120) (lf 13624713411) (lf 13624713411)) (node (lf 69826438291503) (lf 130855037943876) (lf 69826438291503) (lf 69826438291503)) (lf 3408255)) (node (node (lf 55528894275619) (lf 1116987273641639980) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449747535) (lf 9150621005030519259220) (lf 7449747535) (lf 7449747535)) (lf 2039929) (lf 1026919677798285319)) (node (node (lf 846771849111306380) (lf 8412697181293080428596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12765570287405265141786) (lf 855760899175350284) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211543) (lf 1008922871206674439))) (node (node (node (lf 581639) (lf 9371765730346996776988) (lf 581639) (lf 581639)) (node (lf 12684992669) (lf 123151745351738) (lf 12684992669) (lf 12684992669)) (node (lf 1099004218327990436) (lf 13288128544) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359063)) (node (node (lf 1279038238836817932) (lf 7084369473998944649260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125358554259650) (lf 9371972915721065496640) (lf 125358554259650) (lf 125358554259650)) (node (lf 17248936145) (lf 7674737351848366751806) (lf 17248936145) (lf 17248936145)) (lf 981870486713761799)) (node (node (lf 56628540137507) (lf 9372062976718496792620) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040845519) (lf 1144050653250650198) (lf 16040845519) (lf 16040845519)) (lf 1720444884563640382) (lf 1116992772475125814)) (node (node (lf 11745452199) (lf 954863182198292534) (lf 11745452199) (lf 11745452199)) (node (lf 1810645) (lf 114358605185036) (lf 1810645) (lf 1810645)) (lf 3277089) (lf 139647305891926))) (node (node (node (lf 385035) (lf 9150449837458353291292) (lf 385035) (lf 385035)) (node (lf 106115691372703) (lf 136347495612474) (lf 106115691372703) (lf 106115691372703)) (node (lf 8781695141208057757862) (lf 93469628776486) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3514795)) (node (node (lf 4228112411) (lf 1026915279751823404) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 139646433149000) (lf 57729796874311) (lf 57729796874311)) (lf 2023669) (lf 94567328596012)) (node (node (lf 1450149) (lf 1026919677798334516) (lf 1450149) (lf 1450149)) (node (lf 5839151171) (lf 9372063005305799114848) (lf 5839151171) (lf 5839151171)) (lf 2105593) (lf 126450682773515)) (node (node (lf 1450157) (lf 9371810780636921724982) (lf 1450157) (lf 1450157)) (node (lf 69825364418591) (lf 891797393312530452) (lf 69825364418591) (lf 69825364418591)) (lf 3375413) (lf 1144037459110920203))) (node (node (node (lf 12013756563) (lf 1026906483659030556) (lf 12013756563) (lf 12013756563)) (node (lf 175926222913568) (lf 954868679756546112) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712016101) (lf 127554758180906) (lf 16712016101) (lf 16712016101)) (lf 3473779)) (node (node (lf 2617548835) (lf 1008900880974020652) (lf 2617548835) (lf 2617548835)) (node (lf 14027415693) (lf 1008922871206690900) (lf 14027415693) (lf 14027415693)) (lf 8121147495) (lf 1116987274916986924)) (node (node (lf 3020251173) (lf 1026919677798449204) (lf 3020251173) (lf 3020251173)) (node (lf 52232641470487) (lf 16443293766) (lf 52232641470487) (lf 52232641470487)) (lf 3547567) (lf 1116998268757737483)) (node (node (lf 1482805) (lf 1008906378532274230) (lf 1482805) (lf 1482805)) (node (lf 53332689952801) (lf 14898937876) (lf 53332689952801) (lf 53332689952801)) (lf 3350935) (lf 7084324429206577840156)))) (node (node (node (node (lf 1597579) (lf 9150395794262824747036) (lf 1597579) (lf 1597579)) (node (lf 135252212596902) (lf 105557948629050) (lf 135252212596902) (lf 135252212596902)) (node (lf 1859779) (lf 93468823470106) (lf 1859779) (lf 1859779)) (lf 3178833)) (node (node (lf 120407194820755) (lf 810742494819418156) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 1144019866924793920) (lf 14161600707) (lf 14161600707)) (node (lf 1958119) (lf 130855172161606) (lf 1958119) (lf 1958119)) (lf 774704900767711239)) (node (node (lf 10773348923200854310916) (lf 8486484153190006341676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 1026940568519524438) (lf 6375989319) (lf 6375989319)) (lf 25233924200) (lf 1116991671687872523)) (node (node (lf 3288719399) (lf 8412724202890844700724) (lf 3288719399) (lf 3288719399)) (node (lf 999920078253867210) (lf 90169349013516) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195163) (lf 1026937269984591883))) (node (node (node (lf 352267) (lf 85767678803996) (lf 352267) (lf 352267)) (node (lf 35738356244527) (lf 139646433034298) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 891817184522125344) (lf 61029942616135) (lf 61029942616135)) (lf 3359067)) (node (node (lf 103364630364300) (lf 8043600165833586163756) (lf 103364630364300) (lf 103364630364300)) (node (lf 47834058006599) (lf 116554004594760) (lf 47834058006599) (lf 47834058006599)) (node (lf 140753462165712) (lf 8560289153779092930622) (lf 140753462165712) (lf 140753462165712)) (lf 1026906483658555399)) (node (node (lf 10847144912192639614982) (lf 7822239241346715402292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513262256791076936) (lf 9371954915616207143002) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 140204310388959) (lf 4832313355)) (node (node (lf 16040452263) (lf 1026920777309962294) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034775) (lf 7305766414088694906892) (lf 53332690034775) (lf 53332690034775)) (lf 3227943) (lf 1026940571136852058))) (node (node (node (lf 1433739) (lf 981870486714122268) (lf 1433739) (lf 1433739)) (node (lf 140200551833775) (lf 1117012562409111610) (lf 140200551833775) (lf 140200551833775)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841)) (lf 3408231)) (node (node (lf 6375858207) (lf 864785691287486508) (lf 6375858207) (lf 6375858207)) (node (lf 1477237857281687620) (lf 1117012562409111624) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 2023635) (lf 94562832187399)) (node (node (lf 127555161342116) (lf 864790089333997620) (lf 127555161342116) (lf 127555161342116)) (node (lf 14295916739) (lf 9372063008604333998182) (lf 14295916739) (lf 14295916739)) (lf 2105537) (lf 139646432919563)) (node (node (lf 3959857203) (lf 1008906378532159542) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195679) (lf 107756703186964) (lf 123710025195679) (lf 123710025195679)) (lf 3506485) (lf 1117018059967332359))) (node (node (node (lf 46732801122323) (lf 8265123215508996046876) (lf 46732801122323) (lf 46732801122323)) (node (lf 1153027620231151792) (lf 1026926274868215872) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040878283) (lf 108863462883376) (lf 16040878283) (lf 16040878283)) (lf 3375481)) (node (node (lf 3422871587) (lf 1144008871808401452) (lf 3422871587) (lf 3422871587)) (node (lf 14832771269) (lf 1144030862041071700) (lf 14832771269) (lf 14832771269)) (lf 8523800663) (lf 819754091852234763)) (node (node (lf 11068262641749675245580) (lf 954862082821095476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12618104419007622332438) (lf 855760899175251980) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244301) (lf 5771952139)) (node (node (lf 1387137825643986964) (lf 1144014369366655030) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321425) (lf 1044939574134423572) (lf 15101321425) (lf 15101321425)) (lf 3506497) (lf 8043555121041219354652)))) (node (node (node (node (lf 106663500726410) (lf 819740898920677404) (lf 106663500726410) (lf 106663500726410)) (node (lf 1414164371814629402) (lf 1008911876090232890) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806341) (lf 111061009776666) (lf 6778806341) (lf 6778806341)) (lf 3293521)) (node (node (lf 981871590588432522) (lf 810742496698466348) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530236715075) (lf 9150566950839874437184) (lf 55530236715075) (lf 55530236715075)) (node (lf 17114718439) (lf 127557308317776) (lf 17114718439) (lf 17114718439)) (lf 819740897712504843)) (node (node (lf 99517413499043) (lf 8486511174787770613804) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027448519) (lf 1026943867054456918) (lf 14027448519) (lf 14027448519)) (lf 2105565) (lf 100059450884107)) (node (node (lf 4228243499) (lf 8486529193584326639668) (lf 4228243499) (lf 4228243499)) (node (lf 999919527894007962) (lf 7453232280287582666764) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326235) (lf 119852807929867))) (node (node (node (lf 1400971) (lf 1116978477548388380) (lf 1400971) (lf 1400971)) (node (lf 35738356211743) (lf 1026937269984591930) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029808136231) (lf 91270471270436) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 990895282651873420) (lf 9150404810258172526636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217785703672605851654) (lf 1035944469373550664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753059315888) (lf 1116978477548142599)) (node (node (lf 12282355879) (lf 8412535051706494795828) (lf 12282355879) (lf 12282355879)) (node (lf 15101206735) (lf 9150621008329054142554) (lf 15101206735) (lf 15101206735)) (lf 1153061708850118846) (lf 5771837451)) (node (node (lf 1369129474381430828) (lf 864791188845625398) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53332690001999) (lf 8560181039900245147660) (lf 53332690001999) (lf 53332690001999)) (lf 3244331) (lf 1144034160575987719))) (node (node (node (lf 1695919) (lf 1116978477548503068) (lf 1695919) (lf 1695919)) (node (lf 1144019871287656606) (lf 1117015860944044090) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 66527500738633) (lf 127554489745446) (lf 66527500738633) (lf 66527500738633)) (lf 3342701)) (node (node (lf 35736342749213) (lf 8265006130714777223212) (lf 35736342749213) (lf 35736342749213)) (node (lf 12175256455500754599946) (lf 1117015860944044104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1728691) (lf 94567328825388)) (node (node (lf 11745468587) (lf 8265006135112823734324) (lf 11745468587) (lf 11745468587)) (node (lf 981901281160872082) (lf 2007072) (lf 981901281160872082) (lf 981901281160872082)) (lf 3219847) (lf 954868683447631936)) (node (node (lf 3691405347) (lf 1144014369366540342) (lf 3691405347) (lf 3691405347)) (node (lf 140202699612319) (lf 792723697592205332) (lf 140202699612319) (lf 140202699612319)) (lf 3424567) (lf 1144039659006836836))) (node (node (node (lf 10182981046450943836164) (lf 9371927859933582409756) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140750441906352) (lf 954868679890862144) (lf 140750441906352) (lf 140750441906352)) (node (lf 15973761194) (lf 8560145030894435418160) (lf 15973761194) (lf 15973761194)) (lf 3473785)) (node (node (lf 12013838499) (lf 8412670155297269645356) (lf 12013838499) (lf 12013838499)) (node (lf 120960239354052) (lf 9371927890719907987540) (lf 120960239354052) (lf 120960239354052)) (lf 7986667575) (lf 864790093830291508)) (node (node (lf 103915460059301) (lf 9371900851529957670964) (lf 103915460059301) (lf 103915460059301)) (node (lf 2040033) (lf 6272586616372495335436) (lf 2040033) (lf 2040033)) (lf 3211535) (lf 125353654517832)) (node (node (lf 134152566751396) (lf 9150566945342316298294) (lf 134152566751396) (lf 134152566751396)) (node (lf 1153045214564942032) (lf 13959299094) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227973) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 548875) (lf 810733699665920028) (lf 548875) (lf 548875)) (node (lf 11437512784544503578662) (lf 9371954895824997842998) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913024035) (lf 765696601867157530) (lf 6913024035) (lf 6913024035)) (lf 3424585)) (node (node (lf 32437539397651) (lf 8486529180390187106332) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033746499) (lf 9150539929242110165056) (lf 5033746499) (lf 5033746499)) (node (lf 24428445740) (lf 127556100358206) (lf 24428445740) (lf 24428445740)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 1008900880974135340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 8486529211176512684116) (lf 5436465227) (lf 5436465227)) (lf 17114783927) (lf 1008905279020367879)) (node (node (lf 846773498580123812) (lf 1116991671688151092) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1558297154224275482) (lf 8559982881516640485388) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157) (lf 139646433034247))) (node (node (node (lf 4630683653) (lf 8412535038512355262492) (lf 4630683653) (lf 4630683653)) (node (lf 12953559197) (lf 116553870278714) (lf 12953559197) (lf 12953559197)) (node (lf 13134550210374361710628) (lf 11140382752) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473749)) (node (node (lf 18143888187405) (lf 9150395803058917769260) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295802051) (lf 9371954901322555981888) (lf 14295802051) (lf 14295802051)) (node (lf 17114718415) (lf 7674728344649111994430) (lf 17114718415) (lf 17114718415)) (lf 954848888546885643)) (node (node (lf 1026919682631049378) (lf 9371972904725949218860) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16040714443) (lf 1144039658134208598) (lf 16040714443) (lf 16040714443)) (lf 2089087) (lf 1026920779927552054)) (node (node (lf 11879702699) (lf 9372062981116543303732) (lf 11879702699) (lf 11879702699)) (node (lf 15101305045) (lf 96766418878476) (lf 15101305045) (lf 15101305045)) (lf 3522845) (lf 126450683002887))) (node (node (node (lf 1206988890263601156) (lf 8043645193033766928412) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 69823216672799) (lf 123151745466426) (lf 69823216672799) (lf 69823216672799)) (node (lf 135805726941351) (lf 114360215797796) (lf 135805726941351) (lf 135805726941351)) (lf 3440993)) (node (node (lf 4228128799) (lf 94563771826220) (lf 4228128799) (lf 4228128799)) (node (lf 126457663250626) (lf 125351037157448) (lf 126457663250626) (lf 126457663250626)) (lf 811059) (lf 819749693805658123)) (node (node (lf 15637733541) (lf 98961818337332) (lf 15637733541) (lf 15637733541)) (node (lf 5839167571) (lf 9371972933313251541088) (lf 5839167571) (lf 5839167571)) (lf 2105599) (lf 125351036928007)) (node (node (lf 1450159) (lf 8412580088802280210486) (lf 1450159) (lf 1450159)) (node (lf 52232909938767) (lf 10334978068) (lf 52232909938767) (lf 52232909938767)) (lf 3178801) (lf 1026943869671735392))) (node (node (node (lf 5570207763) (lf 9371900838335818137628) (lf 5570207763) (lf 5570207763)) (node (lf 35738356162593) (lf 1117019159478976570) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712016103) (lf 8560081977201117233194) (lf 16712016103) (lf 16712016103)) (lf 3359091)) (node (node (lf 1297089471455674396) (lf 954857684640268332) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 14698504387) (lf 1144040757645852744) (lf 14698504387) (lf 14698504387)) (lf 2007221) (lf 1026915282369413164)) (node (node (lf 26941055131661) (lf 98961818452020) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922681532436) (lf 1103512762401538096) (lf 186922681532436) (lf 186922681532436)) (lf 3318163) (lf 1026926274868150283)) (node (node (lf 12148170899) (lf 9150539923744552026166) (lf 12148170899) (lf 12148170899)) (node (lf 1144037465621381278) (lf 13288128532) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3506491) (lf 6641602571436743295004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264952078723155656732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 104465887019174) (lf 9150620988537844842550) (lf 104465887019174) (lf 104465887019174)) (node (lf 15369789603) (lf 891797393312579610) (lf 15369789603) (lf 15369789603)) (lf 3260747)) (node (node (lf 87421711769747) (lf 9371981903129110954012) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161584323) (lf 1026926274868330560) (lf 14161584323) (lf 14161584323)) (node (lf 1648386740300070990) (lf 114362497499206) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3441023)) (node (node (lf 29140078338053) (lf 1144008871808516140) (lf 29140078338053) (lf 29140078338053)) (node (lf 5302214727) (lf 9371981933915436531796) (lf 5302214727) (lf 5302214727)) (lf 206716307161192) (lf 1026919677798285323)) (node (node (lf 846773498580074636) (lf 8486484157588052852788) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122610245066955) (lf 882782497342226444) (lf 122610245066955) (lf 122610245066955)) (lf 3227927) (lf 1008922871206674443))) (node (node (node (lf 1138699) (lf 864776894657544220) (lf 1138699) (lf 1138699)) (node (lf 864795044384964764) (lf 125351037042746) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1099005867796758692) (lf 13959299104) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3408215)) (node (node (lf 1279039888305586188) (lf 819749695013699628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1630279) (lf 9150620994035402981440) (lf 1630279) (lf 1630279)) (node (lf 16040730801) (lf 8191246185913173721150) (lf 16040730801) (lf 16040730801)) (lf 981870486713761803)) (node (node (lf 56628540203047) (lf 819754092120686644) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 8412724223781565628506) (lf 1712209) (lf 1712209)) (lf 1720444884563509310) (lf 1144014369366392843)) (node (node (lf 12819226795) (lf 100061329965110) (lf 12819226795) (lf 12819226795)) (node (lf 14832803997) (lf 122055186694156) (lf 14832803997) (lf 14832803997)) (lf 3227941) (lf 1008926169741606923))) (node (node (node (lf 385055) (lf 9371810766343270563868) (lf 385055) (lf 385055)) (node (lf 140200686117047) (lf 139646433148986) (lf 140200686117047) (lf 140200686117047)) (node (lf 9076843046387410583718) (lf 96768163708966) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539297)) (node (node (lf 6375596059) (lf 1035922479140782124) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874309) (lf 1008926169741606984) (lf 57729796874309) (lf 57729796874309)) (lf 2007267) (lf 864785690750451719)) (node (node (lf 15637815461) (lf 1035926877187293236) (lf 15637815461) (lf 15637815461)) (node (lf 5839151123) (lf 9150621013826612281444) (lf 5839151123) (lf 5839151123)) (lf 17249018081) (lf 126453166161978)) (node (node (lf 12953460909) (lf 954863182198407222) (lf 12953460909) (lf 12953460909)) (node (lf 105784551419033653416149022) (lf 1044919782924828692) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797) (lf 1144037459983581280))) (node (node (node (lf 14161240211) (lf 1035913683047989276) (lf 14161240211) (lf 14161240211)) (node (lf 106115691421873) (lf 105558888218688) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908965) (lf 8191210146121038413866) (lf 1908965) (lf 1908965)) (lf 3506547)) (node (node (lf 2885984291) (lf 1026915279751938092) (lf 2885984291) (lf 2885984291)) (node (lf 14832722117) (lf 1026937269984608340) (lf 14832722117) (lf 14832722117)) (lf 8121147479) (lf 1144008871808172039)) (node (node (lf 26941055082509) (lf 1035926877187407924) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834326425623) (lf 16443375696) (lf 47834326425623) (lf 47834326425623)) (lf 3383707) (lf 1116998270033264704)) (node (node (lf 29140480991253) (lf 1026920777310191670) (lf 29140480991253) (lf 29140480991253)) (node (lf 193520556818512) (lf 15570108436) (lf 193520556818512) (lf 193520556818512)) (lf 3375425) (lf 774704902646890524)))) (node (node (node (node (lf 1335443) (lf 9371756723147742019612) (lf 1335443) (lf 1335443)) (node (lf 135252682399910) (lf 954868679756480570) (lf 135252682399910) (lf 135252682399910)) (node (lf 1859747) (lf 7674611231267590848538) (lf 1859747) (lf 1859747)) (lf 3211601)) (node (node (lf 711654513434574986) (lf 7084360466799689891884) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235342531) (lf 8265123235300205346880) (lf 15235342531) (lf 15235342531)) (node (lf 2089199) (lf 114362765934666) (lf 2089199) (lf 2089199)) (lf 774704900767711243)) (node (node (lf 11611185315) (lf 9150566939844758159404) (lf 11611185315) (lf 11611185315)) (node (lf 7449731143) (lf 1035947767908483158) (lf 7449731143) (lf 7449731143)) (lf 16712130793) (lf 1144013269854748679)) (node (node (lf 4228259887) (lf 8486511179185817124916) (lf 4228259887) (lf 4228259887)) (node (lf 999920078253867162) (lf 8560027917512914272268) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244315) (lf 1035944469373550603))) (node (node (node (lf 614411) (lf 981870486714007580) (lf 614411) (lf 614411)) (node (lf 35738356244511) (lf 116554004594746) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029942616103) (lf 999903577189629984) (lf 61029942616103) (lf 61029942616103)) (lf 3391835)) (node (node (lf 120956816408716) (lf 8264961094718503436332) (lf 120956816408716) (lf 120956816408716)) (node (lf 56630687899719) (lf 981901273039798344) (lf 56630687899719) (lf 56630687899719)) (lf 140753462165680) (lf 1026906483658555403)) (node (node (lf 10847144912193109417990) (lf 819754093999734836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 184723389923400) (lf 8486529214475047567450) (lf 184723389923400) (lf 184723389923400)) (lf 140204310388927) (lf 9328721978)) (node (node (lf 16040583343) (lf 1035927976698921014) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034767) (lf 8191210129628363997196) (lf 53332690034767) (lf 53332690034767)) (lf 3260711) (lf 1035947767908483083))) (node (node (node (lf 1695883) (lf 1008892084880998428) (lf 1695883) (lf 1695883)) (node (lf 140200551833759) (lf 1144034160575987770) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500755045) (lf 111061815083046) (lf 66527500755045) (lf 66527500755045)) (lf 3424615)) (node (node (lf 12819095707) (lf 7822284272944942678060) (lf 12819095707) (lf 12819095707)) (node (lf 1477237857751474244) (lf 1144034160575987784) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 2023603) (lf 954857684640038919)) (node (node (lf 1400875) (lf 7822284277342989189172) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 16442818572) (lf 14295916691) (lf 14295916691)) (lf 17248821441) (lf 105557948628999)) (node (node (lf 3557187619) (lf 1026920777310076982) (lf 3557187619) (lf 3557187619)) (node (lf 140202833862863) (lf 108856349032468) (lf 140202833862863) (lf 140202833862863)) (lf 3522869) (lf 1117018059967332363))) (node (node (node (lf 29139004465157) (lf 8412697168098940895260) (lf 29139004465157) (lf 29139004465157)) (node (lf 140750441922748) (lf 1035933474257174592) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040878251) (lf 114361021104176) (lf 16040878251) (lf 16040878251)) (lf 3408249)) (node (node (lf 3422904355) (lf 954857684774584364) (lf 3422904355) (lf 3422904355)) (node (lf 14027366541) (lf 8265123246295321624660) (lf 14027366541) (lf 14027366541)) (lf 8523800631) (lf 98959939239947)) (node (node (lf 97318390292645) (lf 8043735278220454035508) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711950549) (lf 891789696731086860) (lf 16711950549) (lf 16711950549)) (lf 3260685) (lf 119852807815179)) (node (node (lf 169328347742228) (lf 8265123229802647207990) (lf 169328347742228) (lf 169328347742228)) (node (lf 17248821471) (lf 1044957166320730132) (lf 17248821471) (lf 17248821471)) (lf 3522881) (lf 8264916049926136627228)))) (node (node (node (node (lf 1409392645) (lf 7822239228152575868956) (lf 1409392645) (lf 1409392645)) (node (lf 1414164371814563866) (lf 1026926274868150330) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6778806309) (lf 122056126218266) (lf 6778806309) (lf 6778806309)) (lf 3342673)) (node (node (lf 1286173) (lf 8043591158634331406380) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 9371927879724791709760) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114718415) (lf 130855843250256) (lf 17114718415) (lf 17114718415)) (lf 85765799510027)) (node (node (lf 125906229436579) (lf 9150593961442522431532) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966989007) (lf 1035951066443415638) (lf 14966989007) (lf 14966989007)) (lf 2105533) (lf 864791188308672523)) (node (node (lf 7449468971) (lf 9150611980239078457396) (lf 7449468971) (lf 7449468971)) (node (lf 15101305051) (lf 8560036924712169029644) (lf 15101305051) (lf 15101305051)) (lf 3375389) (lf 119856096297046))) (node (node (node (lf 1663115) (lf 1144000075715264540) (lf 1663115) (lf 1663115)) (node (lf 69823350956087) (lf 1035944469373550650) (lf 69823350956087) (lf 69823350956087)) (node (lf 108203214782563847118798918) (lf 93469494558756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 120958896808076) (lf 9371765739143089799212) (lf 120958896808076) (lf 120958896808076)) (node (lf 98531217821735768159698950) (lf 1117009263874179144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974947) (lf 1116978477548142603)) (node (node (lf 15503646887) (lf 9150404814656219037748) (lf 15503646887) (lf 15503646887)) (node (lf 1712335) (lf 9371981937213971415130) (lf 1712335) (lf 1712335)) (lf 1153061708849987774) (lf 119852807700491)) (node (node (lf 167129056133164) (lf 7822284278442500816950) (lf 167129056133164) (lf 167129056133164)) (node (lf 69825498701911) (lf 8560199054298754662412) (lf 69825498701911) (lf 69825498701911)) (lf 3260715) (lf 1144034160575987723))) (node (node (node (lf 113261375897738) (lf 1144000075715379228) (lf 113261375897738) (lf 113261375897738)) (node (lf 1144019871287591070) (lf 1144037459110920250) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1621361843598311496) (lf 130853024677926) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3285391)) (node (node (lf 53328528793629) (lf 8412580083304722071596) (lf 53328528793629) (lf 53328528793629)) (node (lf 1695947) (lf 1144037459110920264) (lf 1695947) (lf 1695947)) (lf 1108019663920054450) (lf 981879282806915079)) (node (node (lf 11611234467) (lf 8412580087702768582708) (lf 11611234467) (lf 11611234467)) (node (lf 1744981) (lf 16443015204) (lf 1744981) (lf 1744981)) (lf 3227907) (lf 105562445103168)) (node (node (lf 3959840803) (lf 954863182332723254) (lf 3959840803) (lf 3959840803)) (node (lf 1144037465621479630) (lf 11140382740) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522871) (lf 1117019159478976523))) (node (node (node (lf 47832447049751) (lf 8412724189696705167388) (lf 47832447049751) (lf 47832447049751)) (node (lf 1597507) (lf 8043735284817523802176) (lf 1597507) (lf 1597507)) (node (lf 15973564586) (lf 107764890763326) (lf 15973564586) (lf 15973564586)) (lf 3506553)) (node (node (lf 15235063971) (lf 8486457131592242069548) (lf 15235063971) (lf 15235063971)) (node (lf 120960239353996) (lf 8412724220483030745172) (lf 120960239353996) (lf 120960239353996)) (lf 17114800375) (lf 98960878764043)) (node (node (lf 95119232770189) (lf 981883680853770292) (lf 95119232770189) (lf 95119232770189)) (node (lf 16644833492) (lf 84671790792716) (lf 16644833492) (lf 16644833492)) (lf 3244303) (lf 126450682888203)) (node (node (lf 134153036538020) (lf 9371927874227233570870) (lf 134153036538020) (lf 134153036538020)) (node (lf 1859683) (lf 14898937878) (lf 1859683) (lf 1859683)) (lf 3162439) (lf 9371720694350722990108))))) (node (node (node (node (node (lf 286739) (lf 7822230220953321111580) (lf 286739) (lf 286739)) (node (lf 11437512784544503578646) (lf 8486529194683838267446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 10335027226) (lf 15504023779) (lf 15504023779)) (lf 3457353)) (node (node (lf 50031738724379) (lf 9150611967044938924060) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570617411) (lf 9371900858127027437632) (lf 5570617411) (lf 5570617411)) (node (lf 1957999) (lf 114362363281476) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 1351717) (lf 1026915279752052780) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 9150611997831264501844) (lf 5436465223) (lf 5436465223)) (lf 16577781943) (lf 1008905279020367883)) (node (node (lf 792728653582860428) (lf 1144013269855027252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1558297154224209946) (lf 8781343810401557757964) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227925) (lf 116554004594699))) (node (node (node (lf 188423) (lf 8486322014807327686684) (lf 188423) (lf 188423)) (node (lf 12685058221) (lf 5771952186) (lf 12685058221) (lf 12685058221)) (node (lf 1099005867797004484) (lf 11811553312) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490133)) (node (node (lf 1279039888305635348) (lf 9371756731943835041836) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369543875) (lf 8486529200181396406336) (lf 15369543875) (lf 15369543875)) (node (lf 17248936169) (lf 8191237178713918963774) (lf 17248936169) (lf 17248936169)) (lf 85767678558219)) (node (node (lf 1368103) (lf 9150620983040286703660) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 1117019159478976598) (lf 14966972615) (lf 14966972615)) (lf 69826438225983) (lf 1035927976698888203)) (node (node (lf 12819243183) (lf 864791188308705334) (lf 12819243183) (lf 12819243183)) (node (lf 1843421) (lf 8560081960708442816524) (lf 1843421) (lf 1843421)) (lf 3178785) (lf 126450683002891))) (node (node (node (lf 11611119757) (lf 8265006121918684200988) (lf 11611119757) (lf 11611119757)) (node (lf 96111964126363120197550110) (lf 125351037157434) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870068535266394310) (lf 122056797306916) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473761)) (node (node (lf 6375612447) (lf 981879282807029804) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 126450683002952) (lf 44535120453701) (lf 44535120453701)) (lf 679987) (lf 819749699509993516)) (node (node (lf 1450151) (lf 981883680853540916) (lf 1450151) (lf 1450151)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (lf 17249067233) (lf 125351036928011)) (node (node (lf 12953460911) (lf 8486367065097252634678) (lf 12953460911) (lf 12953460911)) (node (lf 69825364451415) (lf 855768595756695572) (lf 69825364451415) (lf 69825364451415)) (lf 3211569) (lf 1035951066443415563))) (node (node (node (lf 1812127763) (lf 981870486714236956) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028272) (lf 1144040757645852730) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908967) (lf 114360618450986) (lf 1908967) (lf 1908967)) (lf 3391859)) (node (node (lf 1297089473536073758) (lf 94563771940908) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 14027415749) (lf 1144050653250650184) (lf 14027415749) (lf 14027415749)) (lf 2023543) (lf 1035922479140667403)) (node (node (lf 3288703019) (lf 981883680853655604) (lf 3288703019) (lf 3288703019)) (node (lf 14295916741) (lf 16443228222) (lf 14295916741) (lf 14295916741)) (lf 3449251) (lf 1026926277485690944)) (node (node (lf 12282388643) (lf 9371900852629469298742) (lf 12282388643) (lf 12282388643)) (node (lf 1144036915530023070) (lf 13556596756) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522875) (lf 6715389547731715719196)))) (node (node (node (node (lf 1204363) (lf 8412526031313100505116) (lf 1204363) (lf 1204363)) (node (lf 1107989974220161190) (lf 9371981917422762115126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892579) (lf 1044919782924877850) (lf 1892579) (lf 1892579)) (lf 3293515)) (node (node (lf 120407194837147) (lf 9372062967922403770396) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 1035933474257289280) (lf 15235326147) (lf 15235326147)) (node (lf 1648378493358686254) (lf 122059079008326) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3506559)) (node (node (lf 55528894341157) (lf 8265123224305089069100) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (lf 206716307161192) (lf 1026919680415924276)) (node (node (lf 1433647) (lf 9150566944242804670516) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 891789696731185164) (lf 122610245066907) (lf 122610245066907)) (lf 3277079) (lf 1008922874092453972))) (node (node (node (lf 106507) (lf 85766739279900) (lf 106507) (lf 106507)) (node (lf 1564735) (lf 126450682888250) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 14898937888) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 103914386186381) (lf 7822239236948668891180) (lf 103914386186381) (lf 103914386186381)) (node (lf 47833655337027) (lf 9371981922920320254016) (lf 47833655337027) (lf 47833655337027)) (node (lf 17248886993) (lf 8560181067388035842110) (lf 17248886993) (lf 17248886993)) (lf 981870490002604060)) (node (node (lf 10846928735012479320070) (lf 7084369478396991160372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750412361) (lf 8486511200076538052698) (lf 53331750412361) (lf 53331750412361)) (lf 1720444884026638398) (lf 105557411708935)) (node (node (lf 16040452267) (lf 981884780365168694) (lf 16040452267) (lf 16040452267)) (node (lf 1810589) (lf 127552744914956) (lf 1810589) (lf 1810589)) (lf 3162407) (lf 1008926172627337306))) (node (node (node (lf 9961593105864873558022) (lf 954848888547246108) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 140200686117039) (lf 1008926169741606970) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076870068535266164902) (lf 104464745218086) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391845)) (node (node (lf 4228112407) (lf 1116987273641410604) (lf 4228112407) (lf 4228112407)) (node (lf 12101532530700077023300) (lf 1026940568519524424) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2007251) (lf 864785690750451723)) (node (node (lf 1908901) (lf 1116991671687921716) (lf 1908901) (lf 1908901)) (node (lf 6107586627) (lf 9371981942711529554020) (lf 6107586627) (lf 6107586627)) (lf 17249018049) (lf 136347495383051)) (node (node (lf 1581233) (lf 100061330079798) (lf 1581233) (lf 1581233)) (node (lf 123710025195727) (lf 262164) (lf 123710025195727) (lf 123710025195727)) (lf 3424565) (lf 1035953265466703883))) (node (node (node (lf 115460667555987) (lf 1116978477548617756) (lf 115460667555987) (lf 115460667555987)) (node (lf 141300197744817) (lf 981890277923422272) (lf 141300197744817) (lf 141300197744817)) (node (lf 16712016101) (lf 8560145027595900534826) (lf 16712016101) (lf 16712016101)) (lf 3539315)) (node (node (lf 6644080675) (lf 1035922479140896812) (lf 6644080675) (lf 6644080675)) (node (lf 13624713357) (lf 1035944469373567060) (lf 13624713357) (lf 13624713357)) (lf 8121147447) (lf 1144008871808172043)) (node (node (lf 3288703013) (lf 1116991671688036404) (lf 3288703013) (lf 3288703013)) (node (lf 52232641372183) (lf 16443572328) (lf 52232641372183) (lf 52232641372183)) (lf 3178765) (lf 1144019866924613643)) (node (node (lf 169328347856932) (lf 1035927976699150390) (lf 169328347856932) (lf 169328347856932)) (node (lf 193520556818464) (lf 891817184522125332) (lf 193520556818464) (lf 193520556818464)) (lf 3408193) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597587) (lf 819740897981153308) (lf 1597587) (lf 1597587)) (node (lf 34638576050203) (lf 105558888153146) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 8191120065332397817882) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 981871590655615114) (lf 810742495758942252) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 8412697187890150195264) (lf 1613893) (lf 1613893)) (node (lf 1958095) (lf 122059347443786) (lf 1958095) (lf 1958095)) (lf 774704907143184412)) (node (node (lf 12148056227) (lf 9371927868729675431980) (lf 12148056227) (lf 12148056227)) (node (lf 7449862223) (lf 1117012562409111638) (lf 7449862223) (lf 7449862223)) (lf 1153058410315284712) (lf 1144013269854748683)) (node (node (lf 7449485359) (lf 9150593965840568942644) (lf 7449485359) (lf 7449485359)) (node (lf 999920078253801626) (lf 91268860657676) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277083) (lf 1117009263874179083))) (node (node (node (lf 1155211) (lf 1008892084880883740) (lf 1155211) (lf 1155211)) (node (lf 69823350956091) (lf 981901273039798330) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273252903) (lf 1044939574134423584) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 120958896808090) (lf 8412535047308448284716) (lf 120958896808090) (lf 120958896808090)) (node (lf 56630687883331) (lf 1008922871206674504) (lf 56630687883331) (lf 56630687883331)) (lf 130857454665904) (lf 1026906486276390940)) (node (node (lf 88859811120685952352403462) (lf 8043600170231632674868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 184724396580942) (lf 9150612001129799385178) (lf 184724396580942) (lf 184724396580942)) (lf 140203773386943) (lf 116553870163975)) (node (node (lf 1450033) (lf 1116992771199549494) (lf 1450033) (lf 1450033)) (node (lf 69825498701915) (lf 8560145011103226118156) (lf 69825498701915) (lf 69825498701915)) (lf 3309863) (lf 1117012562409111563))) (node (node (node (lf 1433759) (lf 1026906483658915868) (lf 1433759) (lf 1433759)) (node (lf 864796144030826654) (lf 1026943867054456890) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273498697) (lf 114360350015526) (lf 57731273498697) (lf 57731273498697)) (lf 3457383)) (node (node (lf 14966579355) (lf 864785692227010604) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1026943867054456904) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 954857684640038923)) (node (node (lf 10994466657705893576714) (lf 864790090273521716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569923) (lf 1103492968776024076) (lf 14698569923) (lf 14698569923)) (lf 3187075) (lf 954868679756480519)) (node (node (lf 3557187603) (lf 1035927976699035702) (lf 3557187603) (lf 3557187603)) (node (lf 140202833862815) (lf 127550328406036) (lf 140202833862815) (lf 140202833862815)) (lf 3359031) (lf 1117018061242564708))) (node (node (node (lf 46732801187861) (lf 8486484144393913319452) (lf 46732801187861) (lf 46732801187861)) (node (lf 1153027620231151792) (lf 1116998268757803072) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040681643) (lf 122057602613296) (lf 16040681643) (lf 16040681643)) (lf 3424633)) (node (node (lf 11208532131) (lf 8043735273822407524396) (lf 11208532131) (lf 11208532131)) (node (lf 14832771213) (lf 8412697198885266473044) (lf 14832771213) (lf 14832771213)) (lf 7986798679) (lf 98965375107124)) (node (node (lf 103915728511147) (lf 8265096207105371308084) (lf 103915728511147) (lf 103915728511147)) (node (lf 1843413) (lf 1044912086343385100) (lf 1843413) (lf 1843413)) (lf 3326221) (lf 125351037042695)) (node (node (lf 1098981675319574692) (lf 8412697182392592056374) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101305041) (lf 11140382742) (lf 15101305041) (lf 15101305041)) (lf 3547567) (lf 8412490002516081475612)))) (node (node (node (node (lf 2483134469) (lf 819740899860201500) (lf 2483134469) (lf 2483134469)) (node (lf 1414162721943142426) (lf 1035933474257109050) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7047258181) (lf 127553684439066) (lf 7047258181) (lf 7047258181)) (lf 3375445)) (node (node (lf 18143888236565) (lf 8264952087519248678956) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530236715013) (lf 8412724209487914467392) (lf 55530236715013) (lf 55530236715013)) (node (lf 17114718383) (lf 127558247841886) (lf 17114718383) (lf 17114718383)) (lf 864776894657298443)) (node (node (lf 12148121765) (lf 9371954890327439704108) (lf 12148121765) (lf 12148121765)) (node (lf 16040730831) (lf 1117015860944044118) (lf 16040730831) (lf 16040730831)) (lf 2007261) (lf 981884783653765174)) (node (node (lf 4228243495) (lf 9371972909123995729972) (lf 4228243495) (lf 4228243495)) (node (lf 14832853205) (lf 93467883945996) (lf 14832853205) (lf 14832853205)) (lf 3391773) (lf 123151745466379))) (node (node (node (lf 1155085) (lf 864776895194464284) (lf 1155085) (lf 1155085)) (node (lf 69823216705591) (lf 1117009263874179130) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 8560054952304818077732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342687)) (node (node (lf 1302559) (lf 864785690750566444) (lf 1302559) (lf 1302559)) (node (lf 13826056386) (lf 1144030862041055304) (lf 13826056386) (lf 13826056386)) (lf 974931) (lf 1116978478823964700)) (node (node (lf 1035927981531652258) (lf 9371765743541136310324) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15101206735) (lf 9372063002007264231514) (lf 15101206735) (lf 15101206735)) (lf 1153061708313116862) (lf 123151745236999)) (node (node (lf 167130062790702) (lf 864791189785149494) (lf 167130062790702) (lf 167130062790702)) (node (lf 53332690001951) (lf 8781559983183671934988) (lf 53332690001951) (lf 53332690001951)) (lf 3309867) (lf 1144034161448697946))) (node (node (node (lf 1204243) (lf 954848888681562140) (lf 1204243) (lf 1204243)) (node (lf 9371810785588483047582) (lf 1035953265466703930) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638257893) (lf 8191210143922015158310) (lf 15638257893) (lf 15638257893)) (lf 3309935)) (node (node (lf 53330676293663) (lf 8486367059599694495788) (lf 53330676293663) (lf 53330676293663)) (node (lf 1663171) (lf 1117018059967332424) (lf 1663171) (lf 1663171)) (lf 2040053) (lf 981879286095626284)) (node (node (lf 783720904639398026) (lf 8486367063997741006900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 186922681647172) (lf 16443031590) (lf 186922681647172) (lf 186922681647172)) (lf 3252619) (lf 981890277923356679)) (node (node (lf 3959840787) (lf 8043735279319965663286) (lf 3959840787) (lf 3959840787)) (node (lf 1008928926708908190) (lf 792726996127137812) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359035) (lf 1117019160754192486))) (node (node (node (lf 10256632915856606773254) (lf 8486511165991677591580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 8265096213702441074752) (lf 4765294659) (lf 4765294659)) (node (lf 15168258218) (lf 108864402407486) (lf 15168258218) (lf 15168258218)) (lf 3539321)) (node (node (lf 11476983971) (lf 9150539918246993887276) (lf 11476983971) (lf 11476983971)) (node (lf 120959836651660) (lf 8486511196778003169364) (lf 120959836651660) (lf 120959836651660)) (lf 16712130791) (lf 954862082686615563)) (node (node (lf 103915460059277) (lf 1008905279020646452) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794139) (lf 7010456379322219577356) (lf 1794139) (lf 1794139)) (lf 3260687) (lf 126453166161992)) (node (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 15570108438) (lf 6913040483) (lf 6913040483)) (lf 3211591) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 548883) (lf 810733700605444124) (lf 548883) (lf 548883)) (node (lf 11437512780695877238806) (lf 9150611981338590085174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876195) (lf 855768595756744730) (lf 1876195) (lf 1876195)) (lf 3162443)) (node (node (lf 85231410240267290920763402) (lf 9371972895929856196636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 981890277923536960) (lf 13356277955) (lf 13356277955)) (node (lf 69826438291535) (lf 122058944790596) (lf 69826438291535) (lf 69826438291535)) (lf 3383707)) (node (node (lf 29140078338083) (lf 1035922479141011500) (lf 29140078338083) (lf 29140078338083)) (node (lf 6376005711) (lf 9371972926716181774420) (lf 6376005711) (lf 6376005711)) (lf 1144050661371723958) (lf 1008905281906409524)) (node (node (lf 846773498580123788) (lf 8265123228703135580212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1558295504352788506) (lf 9395503116) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162391) (lf 981901273039798283))) (node (node (node (lf 319495) (lf 9150404801462079504412) (lf 319495) (lf 319495)) (node (lf 12685058205) (lf 119852807815226) (lf 12685058205) (lf 12685058205)) (node (lf 1099005867797004452) (lf 12751192096) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539285)) (node (node (lf 1279039888305635340) (lf 819749694074175532) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369674949) (lf 9150611986836148224064) (lf 15369674949) (lf 15369674949)) (node (lf 16040927441) (lf 8560172060188781084734) (lf 16040927441) (lf 16040927441)) (lf 85771235803164)) (node (node (lf 30239724199971) (lf 9371981911925203976236) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714439) (lf 1144040757645852758) (lf 16040714439) (lf 16040714439)) (lf 1720444884563640414) (lf 1116992771199516683)) (node (node (lf 16040468655) (lf 100060390441014) (lf 16040468655) (lf 16040468655)) (node (lf 15101304989) (lf 111060070252556) (lf 15101304989) (lf 15101304989)) (lf 3211553) (lf 136347495612427))) (node (node (node (lf 94568470126730) (lf 8412580074508629049372) (lf 94568470126730) (lf 94568470126730)) (node (lf 106115691372719) (lf 126450683002938) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870068535266394278) (lf 127554355527716) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490145)) (node (node (lf 2080595991) (lf 1008900880973905964) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 136347495612488) (lf 57729259987013) (lf 57729259987013)) (lf 1666396739890462770) (lf 94561892663307)) (node (node (lf 1908903) (lf 1008905279020417076) (lf 1908903) (lf 1908903)) (node (lf 6107619411) (lf 9371981940512506298464) (lf 6107619411) (lf 6107619411)) (lf 17249067201) (lf 125353654517818)) (node (node (lf 12953460909) (lf 9150449851752004452406) (lf 12953460909) (lf 12953460909)) (node (lf 69825364418639) (lf 882790193923571732) (lf 69825364418639) (lf 69825364418639)) (lf 3309873) (lf 1117015860944044043))) (node (node (node (lf 5570224147) (lf 1008892084881113116) (lf 5570224147) (lf 5570224147)) (node (lf 175926223028256) (lf 1144050653250650170) (lf 175926223028256) (lf 175926223028256)) (node (lf 16712016103) (lf 122057199960106) (lf 16712016103) (lf 16712016103)) (lf 3424627)) (node (node (lf 1335331) (lf 981879282807144492) (lf 1335331) (lf 1335331)) (node (lf 14832771275) (lf 981901273039814740) (lf 14832771275) (lf 14832771275)) (lf 8523817079) (lf 1116987273641295883)) (node (node (lf 24741897609229) (lf 1008905279020531764) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364932) (lf 16443277380) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3514795) (lf 1035933474257109003)) (node (node (lf 12282388627) (lf 981884780365398070) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 13959299092) (lf 1843297) (lf 1843297)) (lf 3309887) (lf 774704901707366428)))) (node (node (node (node (lf 1335435) (lf 8486313007608072929308) (lf 1335435) (lf 1335435)) (node (lf 135252682399922) (lf 9372062982216054931510) (lf 135252682399922) (lf 135252682399922)) (node (lf 15504007363) (lf 91269800181786) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 120407060603027) (lf 6715425585324827770924) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 1116998268757917760) (lf 13624729795) (lf 13624729795)) (node (lf 13503584176538181550126) (lf 127556637229126) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539327)) (node (node (lf 55528894275589) (lf 8412697176895033917484) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731147) (lf 1008926169741606998) (lf 7449731147) (lf 7449731147)) (lf 25233924214) (lf 1035926877187244043)) (node (node (lf 3288719403) (lf 9371927873127721943092) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 1044912086343483404) (lf 122610245001371) (lf 122610245001371)) (lf 3162395) (lf 1026937269984591879))) (node (node (node (lf 221195) (lf 954848888547131420) (lf 221195) (lf 221195)) (node (lf 35738356244535) (lf 136347495497786) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273482311) (lf 15570108448) (lf 57731273482311) (lf 57731273482311)) (lf 3490135)) (node (node (lf 121506572230797) (lf 819749695953223724) (lf 121506572230797) (lf 121506572230797)) (node (lf 56629748359235) (lf 9372062987713613070400) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638077617) (lf 8560226103384309628990) (lf 15638077617) (lf 15638077617)) (lf 1008892084880637963)) (node (node (lf 10847144907794593103878) (lf 819754093060210740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513262256791076936) (lf 9150593986731289870426) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 14093884494345342271550) (lf 105557411708939)) (node (node (lf 12819226791) (lf 1008906378532044854) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 130851279847436) (lf 1826911) (lf 1826911)) (lf 3211559) (lf 1026940568519524363))) (node (node (node (lf 1302667) (lf 85767678918684) (lf 1302667) (lf 1302667)) (node (lf 140200686117023) (lf 1026940568519524410) (lf 140200686117023) (lf 140200686117023)) (node (lf 9076870067985174806694) (lf 107763280150566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)) (node (node (lf 6375596055) (lf 1144008871808286764) (lf 6375596055) (lf 6375596055)) (node (lf 1477224663142154308) (lf 1035947767908483144) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 2023651) (lf 864785695783780396)) (node (node (lf 1908913) (lf 1144013269854797876) (lf 1908913) (lf 1908913)) (node (lf 14698586323) (lf 9372063007504822370404) (lf 14698586323) (lf 14698586323)) (lf 2105569) (lf 136348770959418)) (node (node (lf 3691421747) (lf 981884780365283382) (lf 3691421747) (lf 3691421747)) (node (lf 140202833862875) (lf 104457765650452) (lf 140202833862875) (lf 140202833862875)) (lf 3473717) (lf 1035953267949748324))) (node (node (node (lf 29139004465171) (lf 1144000075715493916) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115624304816) (lf 1008911876090298432) (lf 106115624304816) (lf 106115624304816)) (node (lf 2040041) (lf 8560289142783976652842) (lf 2040041) (lf 2040041)) (lf 3252619)) (node (node (lf 2886000675) (lf 1116987273641525292) (lf 2886000675) (lf 2886000675)) (node (lf 14832722061) (lf 1117009263874195540) (lf 14832722061) (lf 14832722061)) (lf 8523800679) (lf 1144008872681259052)) (node (node (lf 3288702989) (lf 1144013269854912564) (lf 3288702989) (lf 3288702989)) (node (lf 12618104422856248672326) (lf 9395404812) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195149) (lf 5771952135)) (node (node (lf 169328347856916) (lf 1116992771199778870) (lf 169328347856916) (lf 169328347856916)) (node (lf 193520556703776) (lf 999903577189629972) (lf 193520556703776) (lf 193520556703776)) (lf 3440961) (lf 774704903586414620)))) (node (node (node (node (lf 1597603) (lf 7084369465202851627036) (lf 1597603) (lf 1597603)) (node (lf 1414164371814629418) (lf 981890277923356730) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7047258211) (lf 104463939911706) (lf 7047258211) (lf 7047258211)) (lf 3260753)) (node (node (lf 981870491076804746) (lf 7822230229749414133804) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734143692867) (lf 8486484164185122619456) (lf 46734143692867) (lf 46734143692867)) (node (lf 1958063) (lf 122059750096976) (lf 1958063) (lf 1958063)) (lf 810733698323546123)) (node (node (lf 15369281699) (lf 8412724198492798189612) (lf 15369281699) (lf 15369281699)) (node (lf 14027448523) (lf 1144034160575987798) (lf 14027448523) (lf 14027448523)) (lf 2105589) (lf 1144013270727770164)) (node (node (lf 3154468903) (lf 9371954894725486215220) (lf 3154468903) (lf 3154468903)) (node (lf 990912328639266970) (lf 7305658327697637818380) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293467) (lf 1144030862041055243))) (node (node (node (lf 1269899) (lf 1026906483658801180) (lf 1269899) (lf 1269899)) (node (lf 35738356211759) (lf 1008922871206674490) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808365607) (lf 1044957166320730144) (lf 61029808365607) (lf 61029808365607)) (lf 3490139)) (node (node (lf 990895282651873420) (lf 8486322023603420708908) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98530627489893313900199942) (lf 1026937269984591944) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140753461969072) (lf 1035913683047514123)) (node (node (lf 12282290339) (lf 8264961099116549947444) (lf 12282290339) (lf 12282290339)) (node (lf 1513262256791076936) (lf 9371972930014716657754) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1153061708850118878) (lf 116553870163979)) (node (node (lf 35737416622125) (lf 1144014369366425654) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332690034719) (lf 7453376395475658784780) (lf 53332690034719) (lf 53332690034719)) (lf 3195179) (lf 1117012563684425818))) (node (node (node (lf 1695903) (lf 1035913683047874588) (lf 1695903) (lf 1695903)) (node (lf 1144019871287656622) (lf 1035951066443415610) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 66527500755017) (lf 122056931524646) (lf 66527500755017) (lf 66527500755017)) (lf 3309929)) (node (node (lf 14966841503) (lf 8043645201829859950636) (lf 14966841503) (lf 14966841503)) (node (lf 1486230763019452426) (lf 1035951066443415624) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1859763) (lf 954857688331354156)) (node (node (lf 10994520702000933650442) (lf 8043645206227906461748) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 134703730999316) (lf 14698569875) (lf 14698569875)) (lf 3195139) (lf 954868679756480523)) (node (node (lf 3959873587) (lf 1116992771199664182) (lf 3959873587) (lf 3959873587)) (node (lf 140202699612367) (lf 765702099425329172) (lf 140202699612367) (lf 140202699612367)) (lf 3408183) (lf 1144039658134208523))) (node (node (node (lf 46732801122309) (lf 9150566931048665137180) (lf 46732801122309) (lf 46732801122309)) (node (lf 140750441922736) (lf 1144019866924679232) (lf 140750441922736) (lf 140750441922736)) (node (lf 15973761226) (lf 127555160834096) (lf 15973761226) (lf 15973761226)) (lf 3449251)) (node (node (lf 11476967587) (lf 8265096202707324796972) (lf 11476967587) (lf 11476967587)) (node (lf 14832672909) (lf 9150566961834990714964) (lf 14832672909) (lf 14832672909)) (lf 7986798647) (lf 864790088797028363)) (node (node (lf 97318390292621) (lf 8412670159695316156468) (lf 97318390292621) (lf 97318390292621)) (node (lf 2040021) (lf 6125012663782550487052) (lf 2040021) (lf 2040021)) (lf 3162383) (lf 125351037042699)) (node (node (lf 134153036538034) (lf 8486484158687564480566) (lf 134153036538034) (lf 134153036538034)) (node (lf 17248821457) (lf 1044926379994693654) (lf 17248821457) (lf 17248821457)) (lf 3195205) (lf 8486276978811053899804)))) (node (node (node (node (lf 4630618117) (lf 8043600157037493141532) (lf 4630618117) (lf 4630618117)) (node (lf 12953559221) (lf 1116998268757737530) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 8560289133987883630618) (lf 7047258149) (lf 7047258149)) (lf 3391829)) (node (node (lf 18143888236557) (lf 8412526040109193527340) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953868501719538221060) (lf 8486511185782886891584) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17114718439) (lf 130857453863016) (lf 17114718439) (lf 17114718439)) (lf 85766739034119)) (node (node (lf 15369347237) (lf 8486529189186280128556) (lf 15369347237) (lf 15369347237)) (node (lf 13893198023) (lf 1035953265466703958) (lf 13893198023) (lf 13893198023)) (lf 1810621) (lf 1008906378532012043)) (node (node (lf 7449468967) (lf 9150620987438333214772) (lf 7449468967) (lf 7449468967)) (node (lf 1810651) (lf 7453250294686092181516) (lf 1810651) (lf 1810651)) (lf 3440925) (lf 123154631229526))) (node (node (node (lf 9887652997285959254020) (lf 7822284264148849655836) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 69823216705583) (lf 1144030862041055290) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214755541699262988326) (lf 96768029491236) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375457)) (node (node (lf 2214846491) (lf 94562832302124) (lf 2214846491) (lf 2214846491)) (node (lf 15436669122) (lf 119852807929928) (lf 15436669122) (lf 15436669122)) (lf 974899) (lf 1144000076588236828)) (node (node (lf 11879637157) (lf 864790088797077556) (lf 11879637157) (lf 11879637157)) (node (lf 1843409) (lf 8486529217773582450784) (lf 1843409) (lf 1843409)) (lf 1148553160883421374) (lf 123151745237003)) (node (node (lf 11879702701) (lf 8043645207327418089526) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701903) (lf 8560289126291302236172) (lf 69825498701903) (lf 69825498701903)) (lf 3326251) (lf 1026943867054456839))) (node (node (node (lf 1543675923) (lf 8265096193911231774748) (lf 1543675923) (lf 1543675923)) (node (lf 1144019320927797406) (lf 1117018059967332410) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 136904835916005) (lf 8560289140584953397286) (lf 136904835916005) (lf 136904835916005)) (lf 3342703)) (node (node (lf 53330676293661) (lf 9150449846254446313516) (lf 53330676293661) (lf 53330676293661)) (node (lf 1794251) (lf 1144039658134208584) (lf 1794251) (lf 1794251)) (lf 2007269) (lf 1008900880973791243)) (node (node (lf 1417261) (lf 9150449850652492824628) (lf 1417261) (lf 1417261)) (node (lf 186922681647124) (lf 1103512761730449446) (lf 186922681647124) (lf 186922681647124)) (lf 3260675) (lf 1008911876090232843)) (node (node (lf 12282405043) (lf 8265096208204882935862) (lf 12282405043) (lf 12282405043)) (node (lf 1144037465621479582) (lf 11811553300) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391803) (lf 1144040757645852683))) (node (node (node (lf 10256777031044682629126) (lf 9150593952646429409308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033730115) (lf 8412670166292385923136) (lf 5033730115) (lf 5033730115)) (node (lf 130857051963562) (lf 114361960628286) (lf 130857051963562) (lf 130857051963562)) (lf 3187075)) (node (node (lf 12013887651) (lf 9371900847131911159852) (lf 12013887651) (lf 12013887651)) (node (lf 120960239304844) (lf 9150593983432754987092) (lf 120960239304844) (lf 120960239304844)) (lf 16712130743) (lf 98961818288139)) (node (node (lf 103915728511117) (lf 1026919677798563892) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232909840411) (lf 7231817308207136849932) (lf 52232909840411) (lf 52232909840411)) (lf 3293455) (lf 136347495497739)) (node (node (lf 34638307581975) (lf 8486511180285328752694) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806339) (lf 891817184522125334) (lf 6778806339) (lf 6778806339)) (lf 3227975) (lf 810733698726395932))))))
set_option maxRecDepth 524288 in
private def p26259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181e33f8dd08beb19fc30345f38bea17ca2f2c5f50bc9174e2fa85d28b4717d42d146478c92191a31bc6490c6d18be324862e8c4b192431245a18c921682327c6610ca9181633086048ac31a1c2b045e98d0e193a241c5e90905196e2f4865e8c7b17a431e461b8bd2186a31dc63b0cb9195e31d86568b53196c2d445578d02155a2fbc6810bed131e33684c68cc719ac26346598cd2131a2b0c663098d120e32c848280171584005455f8abe002a2adc55b0015155e2ab800a99cb009c6ac4cdd80ca00946b245c1807233d22dbc4dd19d5162e01c8ce4884f137c21341f989c607e20aec03902b903f601c80fc8857137c215442989be10a21b3c4e106cd07de27181f683f7138c0fd41f589c607d228ac4dd0a29024e01b8092812f00dc04b4579851e337210ac411003102ce2e786610b8102c6059851f0161055e0178215033a03bc0ab85b90cde162c064802703fe37121e1c611066901362dc85b70cde1a042c5857900fe0f0c0264dbb8926179e2a1853c8b2b36ec2ca42778c76179a137c2770a3609ba6efc3bb1201183e2f4860e8b1f19fc2c74db5825a16d60058db50b69377602f807c9bb703546be412f804e04ba6ecc31b096d15f62be804c9afb0c6c02d4d399afa010a415c815047620aa2bbc04d1a7215da6ebc1c300b5375614182d89ad735ac0264d59832e35626e9c5fd0c131a043044d6d809a35b403f457f84c620f2247c04d0afe18ec32e848e8abb157402645818b020132070c22f01c137462bb804c9ab7356c09746658d0619942634dcf84c606f26b5cd6b026537366b785929abf002c0268d5f0aad16f631d85bc8bf319bc2fc4d7d9afa01326e5c5790099358e10a804d1ac6021a6e4c1a70961371e6db82689b8b019403e4dc3868e0ec41c14dc187622d0a6dfc23504c936f634485df8d06177a6ddc65b0b7536e630d85e90ae936de33a85ee9b6b18ec2b045678ace18926d9cced07d936c6273850c9b5f1a24319c6830c65345e6b785b88bbb345c2ee46758cee19d26d6c57f009936ae31786490d19187e341861e9b5307440f74da784ca349669285dc9b4b34fc0f64da3867e12da6d0c4f1077614aa6cfc1d103d93676069825e9b37174c2fa8d998cfa32fa6cbc1cd04e136560eb823d04311a1634386851a85364e0e882190bba1a1c338850c9b170ca41f045b383a2362a09ac0270afa16cc0268487026936460aa804d1abe16da6c7c0d700b516c633785b09b1b02740704d8b83da343c10c4d898d0e17726c3c1ed1b0b34fc28645c58b6e17140dd4d419a8214322b7c6810add360e23784b29b0316bc34085b69ad735ac2d84d7f817e027c02680411afb15dc33f856c9af705ac0dd4047806a011a2bdc57b009935e602682b90af617fe33785fe9aef16d431d86009aeb0c841f24555809a15dc2aa85c3037506e601f81b91ae715bc2e2c6810b8935c601d831700b5171e2e3804c9adf19bc2c54d6d8b1635ae337857a8b8f15f466f807c8ac7158c2e34d69828612ca2c3c67f0b0d156601285589acf196c2ca4d65818e01f22c8c6810b2117ee33f85fa9ac716446afc6810af116962d280e28abb357c2bf4095806e02522acc065009a15dc2bc857b0aaa15642ae85a50b22162c0718089076201fa2c6c58d0cb616ca2c1c5a70d02160a6b0c1cd04f1357e0968d5d8ac616d26adc5b5009a158c2bf4d5981de04b26abccc50a15332619582f8813300dc04c425989ce332212bc25900aa095a2edc543093214e22b4c5690bb5343e68785dc9aab0d7c6a9c6250a1e159e2b3867a9aa315ac68c4d4f89ce350c2b5c56b0d0935360e685510971352e10c84c50705352627484570a15351e04280a49a8b18940e885670ba207ba6a1c4e70a55341668285dc9a8307bc69fc6730b971a0c2e54d3d8ce6143a698c4e31a61159633a85650bde0992314c6290ad715ac338850e9a7706d41324d398aaa18441994d3786860d7a69ac2270a4134ce27a82b306dd34c60ef81f69a5f035c12d805907c534b626e854908de1452695c4c503dd34a6273850e9a4f037c1f64d258ad617aa691c3ed0686190c690c62106bd347e1d78d150be2159c32383ec9a3b191c2b385f104cd346e1a283829a3313cc2954d178ad617ac13345d58d0e175268ac0df04cd344e1a383828b9b173413385650bdd34463428d0f8d0e1722686c1cf03dd342e1cf85208ccf199c26346218cee1882318c6310d0e166a684c4fb0a71341e30e86870c61341634386709a0715942ec82049a030e0c26386350cee199a67fc36f0c3a33f6343862899f719dc2e64cf9838a016a667c4cb199d33de111852099eb06ac0ae4cf3873e0b7c17c4cf18a1633be1f58ced8cea19dc321442589be1092675c5410a2933a6279823b0405339e1a1835c99cb03dc0bc815c8b5b06ec2d6867f0b85338e2a38ce18442148266fc65b0b1903ee029801881f303e407d84da99bb0c7c15e4cdb89f60f6a66cc4b10972069c66bc32900b50f7e1d282fe87b70f7c02b83da99ab0c6415e411b82360062669c3ad04521482668c4cd199f088c666c3ad0a4103f607e815c8c9b1a0c3264ccb874a1482664c50d198f14a4662c67119871a1c3424cc189d6143a65fc4ed0a1d32f61a88353003132ee0eb822f042d32e607e81a9027932de1d88cb5868e0e02659c2b30599) (q (ReplayFast.packedGroup 6 0x2a43b380750a9a1c3c10f82730f4a08b46d04e6987121f7c2cf85a30c4218b4325877b8f4a0eec1a18ce70ef60faa726c38506ee1f6a3d9c59d0c811b9637287b3070a1f6c3e687c51c9a0ddc3c94e4d87121f7c1da8033005e3904319864107d618d43168621068a0d743d2877b87121f7c278836f058a1dea3e6c38506f21f6a372ce6904521b941c287db09021f3416f8b571aee39340d6858a9cd30e841c287db177713745dd4e53851e0b0a721c045031538ee23684269c43047c5ab4bbb8a9214825abc4691c3d2d5631381cf0ba607b23a4c3b507d90e161c487df070a1c963398d28870b18cc1c487df005e00cc1c28e21073e390c3e243858bbe0e143e684810dca1c943198033005a38ec3d982df17761e4c3a4852109c62d5c5aa870f008a01d435b47498bbe0e243ef802f006215443a4876697770e143e686330bbe120437287251c761ecc16f859d006600b427085210a9e15443e287670ef6385c22c86b7008a0bec2568bba9c770e243ef802f0066382c72087931ca61f12717c3430c3e0d721c2ce2f0f8a153c71d86730c6638bc3e28e2109be148471d86730bbe18cc71787c51c4219c466183890fbe139c01780330e4a1b9419f83f9075e149c1c284850f660b7c7264e67869e0d9a3a4c7491c6308d410d4e2f9c620a540198e3b0ce618cc0178e2f0f26382c3d9840719e60b7c2128e65894e11da718ce3b0ce618cc0178e2f0f26187c2ef80311c620d72717c3890fbe00bc0198e2f1c821ecc1ce82a706cd398e2a881cd096539860e6826e9cbf0eec1f64e5d839e08ec1024e5b843e148272cc1df03f1395e15384289cab178467d8da89ca713847274e51875e0e4a727c54f0a41393624087cd1c97101c23b4e49873e0b7c1c84e478c820faa722c40b0031390e3d98e41876a0e12717c02f00660d041a78e2e9c7f00bc0198e0b1c7b0d14690cd210c6938c62628e309c770e2469487de9ac315446b04e39854217dc3094e378aa214821c4c543071138d62058409003138ce19583ea9c370d3c1c84e1189be1482392c02f0062089470d4389892638443e287250f4a0f4c1ea833f09620e2425b41c18382016a1c4c02b071218d433a8e330fb634240d2805a9c671144275850c8e4b124c1c486350cea1c9429b4e31843a1d22717c3870f6538b624e849b8936016a392c50309f61c9465f87da9c5736dc13343899c221f1471083891c530cfc1fc4e278cea32fa1c4c02f00660ebc1e787b30f4a0d1c1c44e2380ea02a2710c02f00660e6c1d187b31c161e4a70ec4930a7138467108e11005e00cc1cf83a909261ecc3c985391c1618e42f28e1c9c43384401780330062388435b87491c461f3424086e5092614dc29c83af045a086c2f185a10c6e385c1c287670f66338c16f84cb08ed388e71187489c4b36242cd4e239c2200bc0198031080e124c23b85371c4614e2710c7491c2200bc019802d006238843e684810dca124c11480450a6e14e42908b551c470ebc11682df04361ecc2f18637070938867108793005e00cc01884df0a42089c38781d1043a178c20384930c6e11dc70582df0f65388670884e10a4208a437284810f9a0a9c2038493085214e423c81ab0b15387e20384269c3b00bc018822d04361d2270dc7490e1e38660e8821c84e3071c1384e17805e00b470ac0df014d384627d87db0a0613947084e139b86383431a4e118e4a1d24017803103ae0874707c5e11c1b19d42874e0b868a0e1a704c0270c0217fc6ae857b000204ba703c3ad0446016c01a80b69c0b0e7c1cb4e03850e0af232cc64f0cb100fe00d8025007e1954700c5870ad900fe051803e84ef103423b42458326098c6d68277048937fe00f866a977b0e9c05d4bb7977a10e45db4dfd80d2024a6fdc0cd03fe01f26fcc093012a01ac1c8455d805e009c0ce80c90ab9085620982149bef0eac290429385260a4426d4d63806206646b14df5874a0be26f9c319058537c61e985451bd137be1a283809bdb0ec40714deb899e14526f4c4a30a6d379e20384249bcb124c23d4de381ae09526f0c3a90a41377611481889bab06946bec0d71af916ae06b8cd6822303ac0aa85ab02213746206847c9b9f09f415b4dcd892a016a6e2c0e3008215bc2d3428d851a0aa266bc1b319ad364e19282c09aef101c23e4d6b8b0a15c26b2c1d1042d356e0f685cb0bda09926acc07f19be157a256c4ad0a4134e628d84b88b5b16b409745a58c0e169267ac07f1b9a0222675c0d707b91a1e07c81228d0715842e443c38c0e0f0a2e2c18f0b891a0631786628cff0a1c154428d851a0a2c26d467786120cca337c5d50b9119b60c7816101d617162e281548b5716ac2dc42138c8e0faa0dcc01d02d606e2105c20b09a6084a2accd7705710136067804c8197032c2ac41b9805a06e2335c02d1a7119a60138d5a8ccf009c6b5466189da364a09ac19f0269197e0c98dce8cbb00cc6ea465581823772043c02f010d04b6013812c808700b4021415580620552044c02f01110ae601482b8807f00b401f42d780660b5a15bc029056d0aee01482ba8263009c0984133804e04ca03fc02500fd01f6012807c808300b402042d980660b62329c6770ccd192633b86528c5b19dc31646038cee180a2ecc6770bb11676341859c8ab719bc2ad45ab8cde16aa2c2c66f0b09) (ReplayFast.packedGroup 6 0x3d6611d8d188cab009432a4f4f8a8e3d3a035c0d500d534262a18ec68353150468440fd835203f27abc7451eab00bc0188e189ea70ca40d6805a9ea30c9470145678ace33027a7c24b1da53d3626c82109e97151429d4f4986860dc27a3c4f509d613c45a84f458a0a0afa7a1c969156e01d442a438d80ea1dea035c06b07193d06074819d02593cfe1a783929aaf139c6ab85269e7b0a1c66a4f3b8aa212da79cc27f05b13cde190838f07c13cd620882dd08ed3cce1d382291c9d03d607a813c9e630ff42298f069daf10e476b4f2f81861a12796c3a906cd3cae1a2835c9e53187c32083ee8ad715ac2934dc580363712793c5af025904be2d7812e9e4b15942884f23818235b2790c5430a6d3c7e2b685f505ad049e00d802d00be030478a85710ada35bc2ad8607024e01f278ec0cf06da01fa78dc0cf00f93c661cf82fa8c5313ac314836e9e2f138426e837a87ef0e941fb4f158146010276cc03101de155a704c5850b2537160518dc4971b006c5c642bb884a002626a8366800710d40c88e090576000c0048ed887ef0fdc290404382d6010a789c54f07f13c4630482d69e1f03a4096466981de19a2786c15319751a163428db09e1713b46c28d0c9e1319cc2e58d0c9e0f142c2b086709e0b159c2854edd880a109a6bfc4e31db935ae0178d7e9817084c293444d8b9607ca224c44d099e11225c6c0a31ad52e065c08c0b01422e325c0c0a3013a2e02781c5111e03159c6734eff8a86148277ec5431c213bee27385269df30b7c23b4ef78aa233da17fc04505fd3bd60748ed89de736cc2884ef1846a350a777c5cb03d935ae0208d6b00f116de27d85b69ddb0d0c6994eeb85662f8a774c39f1cb53b9e27f87229ab7073c6ad4ee58a56084e109868c9dc708ec68c82651dc317cc3474edf84521f7a76ec22719993b6e27d846f0b6d1a0627a86811a653b660c886689daf067c09740fb81f60b0a76ac327058537a62a18de89da7140c29c438d871a0262306c2d7091a18ec3064ed1804a033c6d64cf5818e019404e8cf49d9f38ac2884bbd84522ef2766c081043134060eb80851a013b2e1c18ec98c62029a763c4991d8b140429b4ec189d2142a75bc55319c13a8e25e84bf1d453ace1d383f89d2b0b7c17e4e07876a0e020c3c229008a061a6e8c23b04cd306e01d80391ba11ea61dd8c808f3f13f4391c54d0a291c7612f80350072071c08e81848d8b04740fd425f84be3acc36446bf807600e4267847c84bf3aac362825f0d7e1ba22edc5010bb51afe01d80391aee1a5624087d4873305ac5ce425f8a9a097c11184dd1999097e35f825f07323a6c38e86a687330e64391869487331afc12f83990e3b014c02780370f360f7476043998a9a0e6235fc03b006e0ebc35f839f07291afe2a6825f1d7a13ec3cd879f076a1ea212fc25f00a6014402780371c0d097e74a805300a2013c01b8eb707ba3afc27d825f0f96306c640823d0e3a021435f47cb8f961eb41dd87bc8f970ec41e287ca9d870a0c6af4ec1810a306a75fc54d1d7b11bc28a4eb78a9a3a6c1ccc3990a2a0e7c01d8035002211a475b439980a6013c01d803709a213ec1f183989d570e947554ebb8cc618941ae4eb989021f0a75ac6250cc53a661d582231d693a3e1d682fa8e4700ec01c8e988d8b1b1401d80390dae3a3c276850f0ce2330c2408bcf08f61f643918d03890a14a236cc49109651b5e01d80391aed1b1636286d90dae075c2768d0297872f345e1809f16dd3aa61cd8ea89a0700ec01c850f0ce6340c01d803706820d1470286dc8db31b141d48035006e1b6434a822301711b6674d86dd010a32fc339863306ea1b846e186d89d6f0aa417e4eb589c238da759c03b007212046bb87469b37366c0f7448f861e123a758c23d04b11c8e391823d0fb13abe3398ead8b96367a755c03b006a0cfc17d4ea9807600dc1e783949d4f0d141af4e9b807600dc1ce8e9a9d4b17443128d369d470d7c750c1ef1d3f174c3134e9d806a00e40c34e9b869e0e5a5bec22116f91c763de823d0e393a4e1028e930a193a666bb84810d692df601a803916f93a5674786c4979f00ec01c8de496fb071c0c34b71806a00dc5b88b7c971313b474a4b7196e22f3c0508b889a0719941fd847c980f340c3454b7d96fa301a74bce9304093a56102850f1d2715a433e4e5b89c6396a747c03b007212047474e91876a0e0a747cd770e453a36329868a9d1708843874e898a3e09e25e2c493096d2df65e280a316f92dc604e809f16e103fe07f810109b53a1e1d88e858c6619041f64e8389de14a2740c327058105ce0d181731cff03dc0ae4e7d9696120449246858d0a19c273dce2b197d08266d783828403080425f82089cf30dfc16c4e778cb616fa73acd670ae60102739c1a504a939c601c8e6f8356016a6b6c0251ad939b62a285369ca70c4c21882b8863f0c7c7294e6b83be089c0fb4e6981a606ac12a4e4d99f617ba6a8c23d1aa11f7e1d687db808a02ea3bdc3430ef51f361dd87c59b421e961f687938c8e1a323bdcda106be1d9e310868a8e1f071c13c46e58a9a148235bc3a30a410e2627f8469070b152428a40a98152191c3178625070a1f6c1c487df0f9a1f141bb877b0f2502a672687930d1a0e143ed80a906f21f12054c6e50d6e0e143ed83890fbe00bc0168e691c2e))) (q (ReplayFast.packedGroup 6 0x62663c4e7198d14b6293852d09de298c11a8aaa8ad7139c2b550c9943e08f44e350c787762c52579cae715e5431611a852b1b7a086a861c3db07c6023405a50c1811602c285fc347078a34ca85dc5292176149a85ec3af1aad42ee7d48235135e0ed44d650b9947e367c4bc4e8f808a3a3a85bc4d904193d7e11a8f5f043526ae11a823b135542d611a821695e72ba41e28af2a167284c11e89baa16308ec11a89b4a15f0e840468396a15b176434550ab875a0bf2687cd9f046a343a854c1d1039e26ba853ceaf1b6142961ab8392a14713a459350a1868e0e1a84fc3a71d6d0d860f58360a13b13bc592509b924a04344cf5099850e0afa84bd0430a15396e2a98e5aa12b0ebc759509384760992848c34506862a1a847c33f0aa6073425b508d9dc214a2104c4f1078a0d1c1048526a1170ebc7895013868a404a844c345068e2bba843c481122542162408896a1070f14481508185460d9a83fc61f1fe1365e2a88d969f7b36847de868aa0fb045400c4daf876a3a446d78d18a0f7073c69e841b082e3e5283cc5430932342425990779baa12c282bc5f50ad934f62768d3c99930ec47238cc920ad41d667e8670a0e73a7c1b04eb59d6a0d82838c4f1068e0f14104852aa0df073c27c8652a0db020405a47a58f4a14aa835c3fd0cc93a167428cb69bbf0ed46ef50699eb2419e6888fe6a0670ed4819506585363caa831ce4d03dd418619083dc86b3005c1ac5057a0ae346a82fc3b107d9331e663850e9c2713ac7094cc9852a332282ec059035a416e2a383dd0a79416628085389fe319043448ff0a0af18d482ac6211e553fc627883bb1fe1414e2778ac4a0a311b4391504f875a2eea826c6790c9e10f2825c1cf0409412604080b099df33bc2874e91868a3a42823c1cf09da080a822c32107c5410e27384ed09d22832723cdc30762391a191c32106463fca7bbcf770c85410681f898f0762261281fc3bb076a25ea7d6cdb11f5940f627684eb137940ee1a389e8a07301641ee458380f2160c07150378762391c65b503586820d9a819c3bb150d40c61e28efaa05f0c9c15e502d8776355a815c081070d3f0e1a38fc288cf119c28a502982da3f9a813c36f204b18b431a4ff38a823fca811c3b51a4d102e2058fd4a04304344884fc1876a3f0280fc23b1b4140761e283b516393e0606f8f80a0370f1458c50198c9210ea08bc40b022e109a7c9c4051f25405e06f8dd09fcb15247f2501588de07340a85013868e23ca2b2c5650a19404624281b5096d403e6778db09ab708ec6ad500d86862c52093c027024d3f267e4850a9fe3149c7f883ea9d430a6c1ae4d3d839e199469e46579d420d8a300c6570c01402e1dd8526a00b0acc22b9004a0130a547ea5005a00a143a803c5e90ce1401633c864f0875400e0e784f70ac1391672284269a7708b469d500194fe12044694dc99b9212e27ffc46b09713e2e323862f0c4a13c47c54ffd89e20eec7ac86890d161a3430f862d0c8e3e2e1a183bb1f153fee28282109f2f0d0c7cb8d0c9fb714147ed4ff9821a36966d28cbe9d7b152475e4ff7839a3cea7fac33f09613af627f8ebc9fe713ec29b4ff1865612142584fef86563fb624284b69fd711447314fe9821a3f9e0e781ec9fcb11bc2584fd7839e3f5a7f1c3150aa93f860da81829fbf114c7604fdd80ea3e6a7edc13b08953e6e7518f9a9fb313ac5484fd7820a07b27eac46b08493db62028f6c862f0c5c19184b69fa7118c3cf4d2b9a560d827c8c4631f213f460e484b89a470eec6914da5839e36927e7c1b3096d3f3625385369f971a6c71187369c4b388c7128f549c7f01d471f4fc98ce618cc65b4fc79b5207bc0e789b09ee708847b94fc5810a21520bac175096d3f0e1e2838084bb015c12e4ced87da33b42854fc187762c427dfc0df1d093ef62738e0c9f7708843724fb9845e39ea7b1c5411ec53ede06f8fb5847639ea7d9c0851c313ec60d58faf81a6096a723c6331c8d3eb676089a09b8f371c2874fab8392062a7d4c4f3047614a27d3c08101713b162a28ec49f4b0cfc2a78f8e9f47151c29b4d0f9a1e35927d0c2351b6234146b24d3f9b5234fc6d84683839e1a0c6864f9f9a2214a27cec29508493e6e2878f998ce6172c7a4c61f1e913e5e74f835e9a0f32dc6838d369f2b36942884f9388c21092055c0df01553e4627e844495cf0ed41dd8ae69f1f072425b4f8d868a381a7c5c35d06de0b141f54f87868a3e1c7054f89868a381c7c3cd0706b93e161e28b1a9f070ed47714f8184d236dc2864f7186863dc26aac3431aa91b9626e86e49eff0fbc67685109efb38646878d9e9ef713d43294f79846a297a7bbc62d06dd1f161dd823501be1f127bac29b19cd3dce0e3818a9e5301d406f8f291a6d3dc603a8d549edf088471b4f6d88c2109a6aac4eb1aa93c267848cbe9b37073c03a8d9a9ed7037c73d4f6983963cea707c4e71c1d16ce11a85b28857047c2154f67823e109a052c0df01493d9603a80df17993d8e27d853a9ec311ac2134f5f9b7a14a27aec46b08553d26695835e8c1b139c276893c861f0c3c3064d5189e635426b1c0c91ac5335e2758f48808700d466b401d803a010a76cc0271db13a561cf8e948cbb0c2c32e4f3986063ce279bc0d51e6d3c5600d8f1485ff0eb417f4e8b8aa23a2a7adc21f03ed) (q (ReplayFast.packedGroup 6 0x423487141d583aa01bc0f751c3846a453c871417782ee011a8e0cb7d04bd3bbe3268eef0986108a078c0e901e207b26c2c4ed1b0a3f9a2e7c5cf11012d8e0cf819116c515be2b78f14a37f2ad403a8852a37b0ff480151bb80ea21628dcc4ed1c5546de43f807515fd46d601c803b08f919fe26f84e10cfd46ce24e84b2a363103423c51af87521b925fecc5917fa07fc64151ad881a127c23c4fe1845e32ec13281531fc146ae0d58de29bef13841148df6a353151c110824b04e144a62a1849908ba44a425851a789fe14528d2c329064209da8d1c501093e111a0dcc263032606e28d0c24b04dd44e62709138a1f70ed477d4cf189d60ec4678458380be03042c14cff99ce0d0c67f4c05847a075c10b4bcb881a43ea5bdcc0517962dea8cfc3ab06cd42de19f8df49813124413b4c0581462dea5eacc7d086a3132099c19d0265287626890b6938b2ab450e823d13892f4e18c82c097a332ec1178da6979304ec0a84b8b8a8e448429d4b7f9dc23742050cb7f014202745c54b7f96fe028c6044b7397922dca5e3cbc7013e2f425e4cbd3013e2f225bdcb87013a2dea5e5c0a118092dd65ea8b75013e2f2a606c0a3014230328cec06500fd466e0328088a33303fc0ae519781fe170215cc28306160ae28cac1d70431464e06a809296f300c40178b78825f065c09751918a6a3cea8c7cc5103fe31f28c6c85b10a60ed44284405880a117c2134fe3831e3f8a76cc31506120faa103c025004e081a097ced9025d462e11081c703054626229843ea30f35bc2ad834921cd461616f8e04a3070e6c1e783928acf159c673518186060cca8bfc12122fe07d428d8deb084d45fe26b8426a2fb433c0fb517b824207e2746ce8d0a5545e621282e521a9196632c843aa2ef1034223517582a635928b9c317092a11da8b7c24904dd173e2e7883498d315440e6846b0965173e634887b108a173c33985cb10420414090917498d331a4422516b85c60e42634c4811d161fca2e7c5cf08a211bc6d8887e8b9f173c410887b039a45ac634885308aa116443e8fd310fd31a63f98db110fe3b9c0238c68904311ac70f45cfa2e621f42e7887f1b62115c42945cf839a154443e810508de3af439184b909662084267832b090a219c8b7887b024210944058295039e214c0f682b30b9e1814167516f89de0ff48b7821f106a202c0e8823d1b3e172466185d50ac214bc1b48204a2eb367c40551739fa621fc6d8845122e315440e686d8a2d708840e3916b10f645bc43f8db11fbe114443e85510db145be2a68278a03340643454ee79fa63b9a8b5c1c70442047c0c1916b10fe36c48b6c4511c3d45ae7e9846d1dcf3b9c8b4ccb902a1459e11081cb0aa209d2861c51b0a32430a780cf011a5119be279866e980f13cc6038d18a2cb018405f80888203057408084769c033c547008654a2c7101c23c5161892612ca8a7d14f0bd9457e24984789e7f0e7479f515d8a8e456e11184e11bed45667528da8a2af0ebc1f64db39b6633028aac5430a753b360eb8ecca2a711e40a98e188ab30c4c0748558a2a30b5423b514f8bbe45128a6c32b1fed452e0428dc2a29301d46865147874233da8a2c1d10431450e1a1836ea28336cc6a4513f80ea0d8a89ec4d7099e084289dc1d10ac144e61ce8520a26f150c769513583ae08bc10151338aa2072c2594f41844a34c22dac0e90b6a3d02879c3a121e542ae02290aaa263087c6b0512f8aa63aca021c0d7008542961d090a4891f00cc24745c7804a171a122c0c304890136012804c819700bc0654ed782f2162c09181ad1c95156621c85591dad44b606090e69b8f05b46e3511f8a8a0e6c88f440f881e0af2895c11d031544a668484990bb611746ea84b2a24f01d46d45125844a1482891c3d507f138ae715850c9f9f06947e75121849e093402d511f879e0fe2831d06321c544761da8d18a23711e407e844ea18343047d5c229008a047c7d55119806a00ec17e5117806e00ec1cb511589a2134c03650e9854e1092860c46b022e101c212842721c20bb417282db222a00ec87490c100b544560e1849709693bde26f8ef6a227047c70f511184463582887cfaf0415443626b84cf041d442e09b8102a13b139c84e5109869e0d4c04c50c7a03a431c59750e5a1ca2aba851c23b12553d1e7a390a2a20f25d479589869f3f08d47cf8d9ea20b125c0d184b698d3311c5d6816718d1440e1598b28a2030cac65950ff9e56235a87ec16104c943ee2488478a1f312fc2954c899b3e31860b08d64987703f4878439998c20e6461d4c8798f6321c2928c88a1d300ec87448a7847608d445350f7846a086287ac31b07c543ce113808f017143c62bc8448a14b023c85241a787c60e520d1c1a3034e11e2877c4071eda12440b98478a1db068c0ae50eb81a60262874c2890031439e02f807ea07740ec4f945cd8b9a07b284ecf472139411682283968117022c05a4e5d89e63972872ca67045e283a871c23504cd43862038e4b08fa03dc86a5089937e0ed44e0500da112403457b466f9fce19bc72e50df811a0e4a74bc4e71d2e34a2864c5052196136a858d0b12191437611a89a6a1b729641dd8a48a1b3435472550d7950608d451e50d588fa434e24b815ca1a33cac48650cf83c2078c00c50cb83ca432a866c91d122a0ec448550cb83ce) (ReplayFast.packedGroup 6 0x41d627583470762142c83a836ea3df13b427389f0a3db431c59e51c9817e4722374c46f0dd1468e06b91eea01713c4805518989d2462283cd0790bb5417602a905c8527132c149519d8aa24852300c3050c0138762a18e1ca1030ea4840517f881a468a8b2c09d22c94276291909c9e8f14247a34e1b873a386a5bcc02d16f13bee236917e8a5b3bec296500589d64012798c4e91e613b5e07b8ed6a0bb093482e4f4789ce3d1a830c28705220d9a55fcabf15a60eec5654dfb871e41822d8c0c7233909b66b785b123da37ea135c26b04da14827a6c4d11e990a4e26784d7052547668718db71a510e061f5838106560b548ec4ee587763b9291fc2350f9948f623485b68f270eec80f87931a4d3d3e33a8fde9bd312647a743d787ae37a291dc3b51dc919163028644a47302041cb4273844609ca5bfc0df16fd302e242832b18153b8627882351b7e3b84295523781a60252782cf051e551ade27086b69c53153c1d28e28a46b0a9c7c9523387fa115421d4f2f818a3cba7d1c3d91f460e541c880d309a214fa6fcc05b07ae128c6fc8fa38a3247ca6fccdf907292e2e7d1805b07b22e2a7d1c3d709463e8a918c49f04ed3d9e2358f669b2300c46c84d47824a06d40a841af835e04f2097c0ef025d1ece6a387b320bd48be0429194a45b02747534ba1845a2e82915c1d70cc90d8630f83610cc948a620d86649a0722bc75e890889770fec25d8d0308f133d690084d52309301e60386890d1e172c2ef85f31b52438c67a90f6a44f3abc6945225846a3682911ccf90aa209d2910c21508f9487e06080e28dd31524374521d87fa13d42634e95865a0efc807417b880e48047ae8e9502f6011a6c3c45309d2361a90dc6891a97177c3198d4a812f024c04b80d50721058e01e81630731391600980171c8a0aa290cc4931e9d485e117823d14ed39e61868e78970300cc5c0470f8a9e08943875215844244e2149c293057d484e4d589bca16342c450750dfa18e2d221e8c3d121bd39d600b815d035a3cd2256c2df1bc9027e17a84ac803f007c04f8e75011148461ed80d70bb5332e2a78cca8d6f153c35b51b38a86070c8d94d119fce34447d44dcd892e37325d2c21f03f52e860a982168f371e6c2758b0e8f372e945d084eb09da279c27285450a7214dc1ea879b07a6094402d4c3d845202d25d2c4e709d62c5a5d0c4e909ce124c2488b3a972730f45d28b9302c22e82596cb1307762cb2907c51f04e5418606a9060a41b134426c820ea41700b40c781630aa919a60cb866886c701d46a2836282e30e7c89240b382e202cc0f6512589c64492904c22703e9481e0a98d0e8b2b1654044520589022472901c0d707c5480616f847c98c7135c267820c9883047c7b641b9814606e232ac05f03fe16d2099c1ff0caa16340994275844609d261ecc3d18c6059c6204c3d82d6058c61e51ff843e34c28fec2db04ed47ee190805aa3f3182416c51f786360fc41ee51f5863a016a8f9c537099e11da6e7c309034215ea300c2c51b9d06f60ca81bc88b7180422d51eb831e47aa8f8c0c30326181a8f7c31d0a6a0fc41f1428f851e33528f6c005025947ae0b081ba9cef066c0aa8e77091919a60188668a3d339548a24dd98a86016c7168dd91bd1401e7ef900723112f0e5bd8bc2a3cf3de455351e394fe08d451c4a65914e478c24091e4938b2714532822f141947965048aa9045e29828f1c48123c347844e1823d1435478611d8235136103864e2823b01c1229e45388a9117a08f447048a7914e22ec11788cea1cb42c487251df997e28228eec9c1047a28628c4c3fd2311476e541884900ea257a86fc3a121bd47661d682f886670ccc78886129bdb031c66f8d670b5201fc6f68088a3af034c0364db99b720cca8bbc28905510ade2489176800f001c15b51d5820211ea690c3451a420e0287fc481053643fa8e9c235047626ba4d9c9b307093b0e24088d0936726cc2db83f11d85437611d90dca39f279451f822f150941fe52589f1045e2a420d1c1a320a7125c2594ec389a20c6c66d83e301aa46124d9c379136616dc67983da9b9313c482949b38a9212c424a8dc91d8626cc06a805a8ecf1d9c7954cdd890222aa4d9c5b723a20e7c2a485b7239e47422c7c34320fe0d72070c2351365021e03285710ada15cc6b7858f0b52337407080869d87004436b8ec3055147461bc83daa39f0b7c1cb84d10a291df600b82a881f71b5c01c8bcb01f61df43bc84570f9d473665f8d0519751c76698871ca38f0ea415391189bbb00d401c8ddc8efb03ec22c84530ef92dfe5bf8f588e9f00ec01a82fa81f71d3c008800d001e46d420680fa834f13548da405380a6013c01d8037034d471601a80390a3606225ecc16702c62f62374c1c909651a5634a86e8a0c707448314ec380a6013c74d837307b92e061858ec296e7172c7f3476b97022dca3a7c6d700a2003c8e391c50e52306c3ee813d239a47043b5874f17a94736028804f04aa2df48e5474f845e1d3a8e5c051009e097c12a51c79d7a1f5401c8bcb238e1f728e4c09f01c5112e282844a84e30884138444b8276112c26b820c888b140424c840d0889471e22a8780a38b114435f838482eb146c249817522bd37ce18f8df305f5464e09d81c908ca0542004c3a9054e002472b508d9c0a464c1c841ef846a)))) (q (q (ReplayFast.packedGroup 6 0x120447147b38e66288c6ea884d1566021455d9293156a384c55847338e664a5c3d98d071d3a42ac76184810fd623a40428c0d07622392895c2d5181142ae538929915a9341e3d98d071d3b2b3424088e69a0f1ecc94b8e9d090223bc4748d0711c940ae210841d1f293a7656e8ad51586341e1a28cc1076219cc33d861f0c66191c664cf2b052a0e023d9d2970e664a6c04f8dd50f662b444b28fdd10a11ece2a18493179e1ecc0e484b705ce379423b91f302b2133c6ec80d71c391ece3d9895114de20f45358075010a332416a8d068f673a744b68ad92376216456380df0f653a7674e808520563f7460683b112c540ae4b391bf1f353a761a28803109e07442758cc10ce6187c94686649cdf2f3c24985430992132c0e48e1d0a6e457c8b980d71cdd3756114854319a6072474e8187099613242498e1d22e605646c78536817308a402290ab01720b54815409f844a150c89284e3092637540e484b7013e44aa6eac4930a86375417384b0a5372b3456e8a7115aa4a6c4b48fdd1dbe215294dc5431afe4a6642a8085181a0ec456152979d564a561d2833f0a86124c25b929507aa0f4c6eb511b881a446a94ac54307f14a4e19f92918a86124c7c74733945628bc61b873312823f7476f882c8e671ccc11284931e6a45f25dec04517791b9611183ad0dc94a3e915928d88323caa0c4c04503114a2e0e88f30a50f194494384b09bab124c2a184b10ca22f3c8f984771baa4a262678e1ca50f140c7698dd50a6d0d66009835888ff103424f847ea50b0aa4679528381be34728b5c41322d60062238c39b079e1354267839108e239b28ddd1bb157539b61e78e6ca503124c6344093873e0b7c724839519a20d5c0494d1d9a3a0fba93fc4931fe548262a88de083eb48240fa527186863aea92ec39b1c9d399e1ce8e66a41313641b3411d823a482287ec22f21fa32ea919c2290305463e0828da49c8708a472150598a8a416288bc22d1b7541368c78bfe8f9b037c3e64f5b87fa4132783c3431e0d2e9677c84d51c911c767ad8ba50e3a078c83e8f5b09b2445c14483670a32073474451178d8a3d6c26c84d709a61384820471d843e1c72820c47708fa06b48cc4c37890222fa15dc2a707520aea5f9c87110ce0f144404bbfa082445c4c34bad975a028c617403f980230dc5df803f17e52e460b08b90a27f44fc03a81f08ef72d045908b050ef62d3a8f7c08520e1096e027825aa34b13ac8f74d79997a0d9a189c029062635e28bac34714f5104e1ab83550031056e209815b08f11b1611286c49ea700e47a9516193a227fc15989e8905720ac92e883aa22f265c1e2897ca037406c5a1510b876a0ec45644eaf9d5e142a6f0c4e11bc1331665f8cc51f512fde012802717ed069e0d3911686130c242bb4bd997b22dba82ac25518fd1af6018818f0af51ae61d2833f0b2519462a191608b27011c17d404b8452216411486511112492c442804b10c20a6c35c8c0909220b7c2c9887720aa178235cc229249622140258861053621b4328888906860894408883903a21af475d84f11a362232328c22924962214436804b10c20d0c11288111072074427a83fd0ac218747ba88588c5746941ee4593845220e41108849044a2044938888d236208d48ba434b82b6104c885404b845210ac442862b044a204441c81d10d721aec110884910da146c0af81c9067e12e425b885908ca121444484f507fa0acc91986510b96177c33281ed068e0d241a58109021e156c93f85930b7245146b2808900960552215c2a7085549fe41c822d045e08d4413888d24fb140c70e4681868e0ec43405271844a08a4408883903a2088442483fb24e2127c23c8f0d104d3a9e0f3806c8c5718ac1148221109221fc35e883910da146c23281c920f212e4446832b09e208d477246458826040a315c229111221fc41c8225102221b4315822910fe147c42c8ea7069e147c32282951ccd3a9e44282a71ccd191611486bd10da115416f8e49230a0ebc06a8ea71e320cac1f5864519653a9e0be8dcd08f518ae43b8347076221640e886811a660fec1fe862b110a172c6cf81051cad3a7e74f8ea6a4f7037c04285dca4f3021492f493f82a6086a400c9571002021449f527788de26ca04ac0d5012935ee2f086211d4d1b6623286d88bbb08bc2ee925e9ae70214565401d803a35cc6bd5275a1ba28c27dfc3af1a4d346e2329078981b3efc68d4b8f981a2e3c04e8b82a4e708d46db52718a36127c7698ba1236149361da924ca29f453c133526f892605d41728476a4db065c0778154a4d700d40c24fcf9f9e096a6dbc2671b6e36c2930c15324c13b760828edca4d3499c0f9492b9256205403a89a8a4cf253c41d8075147d499603a8d449057497441552638226006292ed25d109608f440b4d459a8a3a9a496c93f1b2a24b2930c1b5030943e611a90f921ed401e2749006a4bf08bc8ca525d846a08bc414525b81be438a92cc29b06c5495e4c8880d01be256a92ac33f0971494e24286e8980f08bc0eb8c071eb1492603a9248a4a328e48a48836833306740cc8c488b6704142d9442b88d610aa927c09d21c507c674f81f0a49b08d46a7524b880e3d9a924c0df20c5491e58391e59fba221a8f0d1e123c939460408e50a48b08d48a25243868e0f141b75241847a368290ac23d1a31) (q (ReplayFast.packedGroup 6 0x19cc2e5861f229225bc7748ad313970d149474155819630dc10f89d913a605544e5821f19ba27624e5cc370196087c4ec89d302aa0e8c27089d309023adc45541559032269c2a889cb02aa34a48df86730902172c45591271d39055640c89cb134e154469486730902172c4559127074a449449740cb986e087c42880cb02aa345c1ba8d291a9e284433986710cfa177c7e285f3232a46340428a6d24b62b2a68bc21f06ea48a20aac21f13b2269c40c89b923b2037c1ba89d0819730dc10f8851242e13b486e850f0ce619c433e85df0c3e17542f992291a9e331c18a8a1103ae36546028e97040e080c01780c700ca03bc0cb926f02aa3ed4065925b013a3c8c69b8ab482ab29a42408ec302aa345c2d84a11942220b47db8a28a453216c53b8f6b15b5437690b821f10a24374914526f9a5219f42f98d4f198e0c54538826502ca3642914c21f14622b7c55e8ec31591485e10f885113b2269c40c89b91a9e47641d780df1c5227428fdc23d1a5219cc2ef8965244e3fe46b2810522b6239a66ec9d3237e467466e51bf93a234a43388cc309ce273c1da90fb090233bc24288ab06563da28adc153231530de8888c3684eb073413a4ac1957e0ed41e28ac0a1bb423c6a74c37a1ba087c428915b186e47ec8df8a6f1f7a29aa8fdcc37043e214486e915b211e35428dfc09b0197075c65f8d51198a47645c486730cfa0c542ef85f3180a43dc6df818f019546461d78c06986f28ac76f8c36a2b7087c5188adf197e19cc2ef8481232a23c40408229016f01141d680b6a1bb274c2408edf1155423e1d78e289f8b08f46618d891a320ebc8ca80811e7d3dee1d18eb684eb154c13a4f4f8aa609e2757cdb10ce6177c6b9cd95180a34d6040815319e919a611e81d709ce331465f8fb90ce619c46a880c50bbe175418a8c050cd2080a566c3a5224902e61d680b895633f14566485190a226e442892171421214693a822f21ba2762426d1fb04ed09ae70e824d049e13841d4826b1bb1087e76d821e8703124c4268ff2843f087c56e8d731819087e1c08543043e21442408ab11a6a49944734ab187022144240821f0a86456c5588d73117e021475788e91c262392757c493211d35ce1c0821f0a8634d61108de084e308b41384ab18f661faa428c3810a86087c51592a922b621546fc929887030e0456e8543043e28bc9548ad910a225b40e8848111de37dc6fc885915a22b1c315834722962b8431a83fd1ef521461c08add0902027c47743818a86087c1c08a71142212046f088d104524a4c6fc883d14d629bc3158a6d229629cc7a7863487032ac410f838109024aa44288895117e49940e888e711ca18ac1a38f3111d921462a18df71a6a46fc4288df90a8637841d48d730c562b5c56792af158918ae68492110c5535ce7ef928b0ce619f41a085df0be60d9c93784cf1c3a08b468a8d73228921460e885431bee1a846fc919110a2213c2758cc1068e3abc9148672a37f150c6fb882d1452037c6fc8a271c1a289269ac5431bee25044018df912ca0214951484d87a621321c0cab1043e150c515896903a234d494b8de10926499456a822b159a2b0c94e84eb19820d1c1d880810ce619ec33286330c8e0fec058838105da11da69ac543043e37dc954885515aa037c95383af237d2ac62a1821f1a6a29c42408ab11bc134d669a92a92556087c956848111d222fc93288e711ca4abe0428e12a55b150c1d49124a55734d49548ad51456037c9558a2b24ca4a66566808525314aae10f8543044a44e456680851e8217744e952a986ea087a953cad51b662b0a764c493096135fe76483869a6b087c69a8855090235fa69ac5431a694a961a391bc83eb01b400c4119844a0d9c0fa835306a2046400c453f8a02127c29f51cb8496472c89052a392ce258c7098964a543172c20f81eca53f432c10841898452062294ed29915b94a6e06980b49a6b0eac2708d34a5332b545618e1315994a363f58fdd11294646228845320f2215a6bfc5431afe027c3f5414b829612da706d05f0c8613ac706421f9db6087a7d1c34309ea0ff475d421f843e46446fcc493179e0b7c25692651f4605646fc52899baa499624982df095a3be408084cf244706ac70e51fb8af2113a8c8c21f23220f5e11183a10a862f3c29084c907ae448470e51bf8926150c6dd8537045a140c73d89d29aab2b745618f431aa9464610f847106f5460e2718d3488e3124c1e78e6d08e236ec268850322be39a48c1512f85be0e52761c4eb0686075c7618417083a3aea761c4eb0686142c339861f245610646734e9d82e224ba558c22511a12136755833f0a860f540e08bc4843f3b6c10f477987fa074411784f72006194c2e485eb0bc23f9c132866d042d1cce75e89d2843f2ac410f884d156d087e5588e9d0e662ac46838779043e3b0c82e92652157120444a421f843e07dc83dc4d309ae078470e85c122bd417624087ea9d8725a47a18d448ef32ac474e873315621de4737cadd181b12044774779868a150c6bf87790902225490c907b11551de62a183ad044614842648ccf0ef23034249915f1c3a14dc23b905d049e47ea683cc37145530362a18223075a1484264833f1be244bc1ea8cf92322488a558c7330f672df40e584931cde3cec671833b05ce448494484768e671ccc55b87b3109b) (ReplayFast.packedGroup 6 0x45fe4f0893922673f744114fc189d613b44f54cd79f82335a83cc4ed09d228124e2cd9f1fce26c2070c0e113893e162749078965b2cb41da8f84a2570d7c50484531419444e400892ca1e7120445350dd9446121466250c3915a12044f050b789021f9283cc4eb09da27b2839c0750cad046e1a9811a93a712144e9505d89ce14a281cc9791b4a27927facda511293fae17284b49f1b104c0488e049d4b01d47524f718a9e4952774c45901053b0e271822719953ade22890789d5f32fc33e85f3198a0c547da90931d3b03142aa4e5b880622d271ac055207118a61a386289c2308a4708420f84a6083a6aac6b909710946128849d226d33de1d3855319ed1e0611586b686bf0d7c228911306be1e0486084510a9e137c92a83a5039a387c727812104552c0e4a3823512b128b600c8e35054b0a9421247818a120d7c3c0837a8f9b0eec693478188a20aea35cc33b00b50d7e516835e8a77140c12983d50a75100e694867d0be619cc2ef8235244e31846df435f86be0dd43e6435f8f9a153c3c084031e8e2c0c22b8ab715861ae41d391830686115c3ba877703fa25a4660867119fa3e6c03b807106be44ec51546b988062c0c22b8ab70f9a142435c8d5496071e0420187cd08a22d3458f8b03198219c46618e5a96072c0c4418f7113321ae67a086b89cb7139c2a78a23067e121484a85269a2f2a9422b8a7088071e0422984591572100c56246b9867e1ae416e804705520f7a3e6c7cd145b150c07d845109264a1a3e6ca2d1d5e28b43e68e5b08ae2b7a3e6cd171cb6115c51687cd1cd63a744b447cd8f9a345a74ece9d1455345e72d8457145a345c5384eaf9cb6115c56a47cd9cb6115c5168eaf046a21543e68ac29d5f396c22b8a2d14553a76694867d0be619cc2ef8235244e36fc3368d649cb728b43c08a5d145a1e0468b8b4d167e2a9411a8fbd163d39361dd80df0f492b5e2408906945b1e04229845915c61e0422c845315ae345c5398a2d046a3ef45624daf8736148268bcfeb0aa2114473082470492073425c80fb23e93386284837a99bb115c5a64cd7a0362caa61bc49109613036270834f09b52b862708cbd21912b3671786889567145c25c444787c603541cb440f8892111c192840e95630aa485b4a238a9e3fd2508c4e7076a33ba4e9c1b50965213624087c08f031144282813b056d10be24088e0883b0f147784403998219cc30f841d19cd079e0f382108803367c7268dbe86bf0d0c274842f0806100466b836f0abe033c66f807c83e30d0c03a81f106bd1de61dd856a8e1f45fc297c0fd23590e8e7d4901121250e3619f8e8f22ee0bfa1b1c1950aa9055624281051a21032e10f808315ca2b744eb8a2f0232055442c80cb15b20d8c2978369847a44741da808524350d8e041821f15ca2b744eb8a2f0232055442c80cb15b22aec1b1896d043e2b9411e8abb071a2b1a1b1c23d03ae0da4568855103d20e8c2a881708197087c5728add145e032c42c83630a5f2b448ce8c0c86c708f40429071158d032e42c8abb181a0d8c568839b0442154429084cb09921334065896d03ae08f427991490b92174c66185d51b12080c6ca812501020e4c56383af068648742978ae1090a2132065c55101950d8e0eb84f3010a0d146ca85e10bc6194c31b83fd06c6382a1b4c4f3223a0ed41a286891d1a18cc1fe8f8d06c744ac5704155a222046208ec34520e636a208cc08313ae087c5728a7502aa2b6408c885916fe0eec56341198106055456c821f15ca29d451789d715ba04644b6811d157612044778df706c62b441a782df1c923a3c18d90c286c708f488e83b50d123b8c83485df0cda32ea08ec23d090223bc1d68229008a0d8c56882df18122b843bc83410686464472441198106055456c821f15ca28bc56e89d70f020da455d83ab090223bc08c82a3219e04721b4c227047a1e0424088ef075a460c022836315a20b7c8798e8f0952056c79a801886c73e9c6d74155810605544b68369145e0dd442c8abb23760d8c6a2829515a20b7c85b43698106087c5728a2f04ae275c56e823d090223bc5b28f3282ab020c56e854f0197120456688ee810730dc065815513a60da404143a389020e8a31ec3b5039e447434292a10d110e8e774889486d3087c69486730ce2177c1b483a3047a46547e2808515621c748fd43a39a5219c46618a2b074628a424088bf233a289c88e83cb845a459a1d1c3a309c215442408ce1117d0da66948671105a35441ba8fc52319020e4e9815509da032c61b8d290ce619c42ef8cc30baa2844387823d03ae35446638b89040636546028083079616fc0778315019e13b4240926d1cee16e41fe8d6f24560da403f45bf95aa490456143cb9a5219cc2ef8c0502a63654042808103ae19c42ea84ed047a080c6a88cc7062a2e2406783af19860f9c51183cb07360e4c1a084bb24550f2e55984811d8649b41e5863d0b7d288e2e58ab7156245241cd8e5b12d11c3e61b80cb02aa274c5088d290cf6191c33986330c3e172c2a88a2b144645244a08481117e1c3c5148ee9144e2b2e748922d0e91284610f8855105a08f46a88cc7090a41748998a1108a23abc8c64a11867e3da24e9c155019630dc10f8a3115be28444e94a6d890223c2508c4e10aa2120447883a919c1274e10f885b15be13b42a88abd0a1e))) (q (q (ReplayFast.packedGroup 6 0x23da5dac0751d463e642854bb38926458a5c4c295220123ee6fe8c008223065c088431d863a164a47cc39b07251f2e594886d14920da44f746c599ca360493644e391f223d447d901309c51a562498f3a8bbb13b40eb8e92893f054c8e642e381be177212ac9bd229626920efc34720d505660ac89ef09ea282a0acc4f709f22c9209fcb41110a037c55341219a4e037c1d7911704cd046e2498de508ee133c36241199f7e3cfa08ac13b1ff5027e2a2849f23623b1c82c815904a901b60368ebd00da3b6c08c406d80da027c735811880db01b404f81191e82396409087ca80db027c08c8f411cb20454171809f0232396408a811b1e82077c09f806d0d2a1afa036c14100d907e68818ae4813f027c0fc4b2d8a86124c5e786b922e9083e281820e8d8b488c0f343d5a3ce2d3a0f3c5430926079c70e40a181422f1c5b7425587aa095224bc5431f9a3c4a21ec49321010cee1748476813343ac04c80d50a7904fe362813e84b7124c2a18e1d22be46ac29b41e79bc614da09fc121027d07865ec8bd6827f329c09f414b8d720be2036cf4d00da48dc105413f83c204540fc833b06be44c47358f4717120dd41d48d31186a146c171850b0ce619e4338864d0c9e330c09f814b092e079c35f825b2369079e0f3910f2229052e0a582e518de11ec2e08c62827f0a5428d8105024a04fc0a18aa31a7212141728b2d18de0fec211843d16992e2619d81e10a121f2e08a8b890f95096e12d8c628f9734c428f87cb0d7e079c88a820b099e034c2e08bb19b9a11e25c4c13f02863dc41bd4b71812201b2551c13f1ad11f2e00882a922311afe10a8c1f003116ae2d5820a867704640fcc543092641ec0fc8115029649942a18493067e0cec35f915f099e387467585368d7f39fc2e0805507ba36ea297c33f06f50b8e74d834f05c600641ce8375194511fe27584e9163d113e280849f081a3b1482c852f07aa113c12a8579035611fa353d25f1a6a32ea13bc501093e09dc2bc911a8b17075c1178b8889c70ff491544d7890222e21efcaa323a647721a9c6df0aa90c7e3478e8283df438c0f785ed090a177c7869162851b023c10a427d875e12145d24227890223fa0fbc059027904be2bc8276823304840fb812f0a3e089c1128119008e0cfc1ef91770b25078e7408bd3096104be18f8d2d09a607e408a913103ee089c112851b23b23bec08c8a65099e11bc12b84e3058626cc35f8c6f03460a342c5813d08f2078c9008c1f157e00646528bef195631746358cb100ba008c13e8435025d078e6508047095635c405e81e306a60b1c63d435397da30c45ff8bb1209a38020f1ccad18da2ed463c8bf721aa32c20f0c1f909ae07840f18c1f236a006218fc11906f50b0e18f82c302af005c6d7411986ee0dd40fb81212262095c11282270a3632bc0fc814d0292050425984b9063a046401b8039009e03ec74d83dd14ca055c5b887cb0d4d04660fb851f194e146c8988227195e07e40a681490966121408a8225008e048408c835106b6095c1a9907d00ba29945f88ca307b6345c8638bef18662e345d94caf89ae46d48674ca990d20acc4414ca783ee089461d4c35a23232a25f8cbf1176a2e3461a428d994e0a32654c35306cd329e15484cf183d328e16f8e491f1a43d42c9425d80b20972650cca7194632841658ca8994f32b46538cae9ceb104460fce75183d2a8e52d8aa3045e280a4d5c9ab20fd4356188920a9357484c11e89ab142942ce5718ae508a614ea822d1ed21bd2cb62938abf19ae2cb422a83fd0845345e22b84591a2e2d346628a0483ef1b140fb4daf882231ba4d4c4e31b5d07ee8e790b3046a08ec4d4414b829612c20fbc1f709ae07ec08a917d18dd3b5627e8d2c9b832d445a283bb1649329e1628ca699470b241638ca285870b0c76a831f00b2475261dc465179630242488c3a98df435423b42e3802a0e74171908c98bf370459b4c1f85ba11f2600d0450725055e6588c0118be307c0ab8c6ea3db2cb459d83b1164d437e5968b46a18f431c86f91ed07622ca290dc91309022cd290bcbf918fe07fc62a51d7897212cc19d81b323ae016a8bec03b05ba45f2648d217086610d4648521798a210c462d4c67988a059c633510b88f211ec01d8214958311bc1bd4abf95822afc8858adaa3f72c8459a83c5169d17a62f4861ca3b313f42335155843e25ba24cc50322a9103e281813b1a121264232840ea38f49149278da8a07b26ec81e88170a1601d4339861f137634dc4de51bf9b3e26b28ddc16f04d1046e8e3811a9397187c4e54e51820a002205cc0b91e5537766ee805a8cd7349c72880a4840b3cfc33580a680f708e403d8204a30f08bc92f809d237145ee1a48d5ea2eb375c25b5091a12245d2090d17b0242135c7b0411b854e00241a8811b1e5935d61c780d51ae92c0e5818996a103150c25b4fed843e2af26fbc5431bed391619f8fec9bdb13c4921400f801e391256fc33f07bd14ee10f8ade8813151429d42a588120a921a8c3512101019e03391868cab009c32a45b5804e16d25c0c02917010c260328dec8193065418440878192021a0b1c1b502c53b762308edd1b490d4e26c835306a241f40fc425b80a2096a867c4d92102433a8bad17514f102e614a80b8a323146c0c1518d83ae0872053c081014d460e11081c71e9d) (ReplayFast.packedGroup 6 0x43c0848e1901c2288441d8e1514b50386821850d0ce233f4339859d0d0a355c1ef80e1135620ac0d08e1519da34cc397872d018645ea366c6cd132e258469388128d9b1a1449683df1c2a20aa31ec50902fe0dea2b0cfa904fa3d620bfc37502fd10464d58a4b245e21ba1b0c3fd200905fe11c8353208608e41a9817e86ab1434338867304be42441aa903d1b0a108420d83608747444c4b04353867e153c2488f8e82ff097c2a7833f04720244286817f0cfa17cc3388cfd198619cc30f83a5082a020c1a9906503f628cc1a3835504ca06d425b83f9090a0ebc8188d3316150d5654091bd13750d4e286867d0be619c466186730bbe172c12f835306aa0e8c3ff8af886ab27ec4d691c7103d0d4e53d89bf2292210a0bfc67d0be619c466186730c3e05fc1a9906512de24bc1d1895086a719f42f98671198625e44a983a3126105fe33e85f30ce2330c4c789350746255a048ceab067e153c1d282df09c60bec0bf817d096e33d491080911b9908e612f82390a86228411c8df9082a087c24085110ce6187c1a98d811b0a105410f85110ce6187c1a98421083634f45f7901311e90d4e44b9065113508e612f87f70f021434339867b0cfa172c32385f306a6120448e87fb11c2229445d86eb0dda3e0468a81d51e1636140e781930472008420d81090cca242c69383490772357a1a9c35504be1fdc3c08481100e097c286867d0be6104433d86470ce2175466186730b961f943f68f0b1b0a073c0ea8021083604242b082070c7a39747ac909304763ea469880cf062a06541a9463d91ae234436688d921f61d241a68e950c7a06847978d5e8fcb22cc3f288a9204622c2208c88f08221f8a403c34f1c920ebc45386848fdb1fa43f987f10fc608ec31e44119126405c44e4355900e097c3fb87810a1a19f42f9867b0c8e19cc319861f09020d54565841111a623dc80b87ec88234a34208823b21fd104614d906521fe2f1c69887f086ab105445b8cf3055210441aa8d68916f097c20a822b14ca34e434284a9075e2e923fbc4e709da36ba3c0c7f704be1e02450c22b1bc1203e450880f1155228645083a311ae237485f88d4914322c445b90bf115d22662328c36901f0e8c46847f7900e1fdc69a8a22900f120445088a48fef34d419f854f0f67053c25b425f84be09ae22c84150105097e036826b09c2097c1d48f6e84d7097c13587b3044215445be84e30fee203c2768806901f20a45da89e4900f1fdc2868673100e1ffe5da87fe900f177c2e590b9147e04148ad47ff9076218c41489cb10f1138e1cf82df1a16133426583911c0a3be406a8dcc84d7097c11087f70aa21ecc306893d12f21434339894f0bbe075c4e5898f1a1613342659185240202040a9821c83bf1ffc3fe8809101e201c0eb81de84bf138c12f889904d6124c26884cf08ee3fdc1728f2c923324644598903254a243244cc7f7082a36bc27684810a1a361433c84210c0a31ec041892712161a5615982d084bf097c34a8df909021f8c448889b010a226234ac7f71b75097e12f87f70d2922866f187fa8d2b1a546dd44e38fee33e445087f7082a373c2768dfd0902378c13b8bb50a16230427186729bfb1fdc6fc84811bc73f7447f4dcf890236026d7c481117522863fb8daf09da36ec13b8481114136ee24088a49b5f12044474cf9a16e36bc27684810a1a1f9c3f687f1139619ca34ace29067e0e9434a81ff07a633e26dbc33f250936be2408df90ff52ffe87d8bff1c0d1fde03687f695971f9445988ad159622c23fbcc7b0fed36063f28bb511591fde74587f69a73342c26684cb1ad11fde24085511a7236c43388cc30ce6139c0e687f71b0236dc6c281cf083619941a08daf1b7630d41a389029b7724344629241120136be2a88523230a36bc7244db78aa2148c4598fdd115a30d445882df069e386c8c28daf81aa2fb26c0c1cd0aa236c43388cc30ce6187c447889d112a30d444d8d8106820d3c75088969b0336c433985df230a02046ca88908fef07342a88d391b6219c466186730bbe1fcc3fb87e50fc60ff48018c3506821fc48c280811b2a1f9a6bdc34f1ad33be47248485217934e619f8ff71a6b12148478d569a63037c6db4d2b8776219268bc2d51c0d33ae1d78ce5845a126224fc49f17953376339867d0b96177c2f991c69963094c6eb4caf9a0a3f7a2adc55b1b9d32b603a81f3084234aa655c40d2191329e0a990b48a7f0ebc116853e994b01b44b54ca387f645425d8c05503562ec2650ca4d1cce28da63dc46522e131e614d8f02979307342328bc8867b3cec19e91ca98df1424859845919b907fe2a29122833b07fc0ce4c6d894e45e20fac35103e9019e01280668d0f01b4343465580421952027c04f1f1909ae5e7826a983f307c8b54c6b80ea35ea136c4f11dc906760ce826c803f02fc00f4317862e475244cc89d1132384c44d48a1911e22444508899112e075c1fe8f0698bb13847bd4c35a1f63fbc5084c33890a3ac2618c1950785307e01b803b072930365df8ef0879b0f341708e1a97ff12148a84a33946629e25fbd1c710bd28ce33e85f30ce6177c2e58af112e221748e38a3297e30d1c89d4bef9e56339c4bd8bb510c928fe51f897915f23ecc4314279844609e247dc34f073a23ec6064bed87c643d419484b697af0e8477b4bc7a1a2)) (q (ReplayFast.packedGroup 6 0x282c39481bb138e42c441289ee89c7026c2718551138e220443e44e381361ca443e804b09c5228604888a110fb21f445c46cd869e278c4f783bb20161b3434682950c8e38cc67948a185be0e7c19f80910b2512ee2618ca7097522064138dd51102283a447c68f2449220603681c91276390c0c38105240e26d243ec4812182281a425c4850e9121162bc8bd321320be22fdc6730ce218cc6618bfe8b0f110474043118a060f92003c5870bf60db418880071e3920ee66b8c5e85cf0b9c29048318a323a22415c013024520a61af825888bf117c28a482589de39320cbc0ef032e364240bc51f03020bf240ac3b51a55203e1cf8fba900f13742a08cd290031fc43f783c50ff50ade22e82b68fff11ac08b8a2c8ffb0e7c16f908c8fef11ac3f6c117039a154463487811ffd1f9623582ba83bf01d471e81de8f03101c636447388e611d486c440b854e0ea42058d788e93101c77c429385264264212472d910e267403a8b068ddb0dd41c646538d1e3682104c1d109e202141a382092296121431a86390ca617941fd91528c8b2c2403a8888856f14145e580fd056d0bfe17f8e8f052a0b547c4434b843e29da0b5cb6f17b205ac5ee431d85b60c748ea431780b6373418b41e5a13a14aa07fc1e5069503e60f2813701f203fc32246cd959a402a146c50502760a32331c34309ea3aea31ec4ef05660eec67f460d81020e7c8974607810a31ac8a245bd8a32483a1a5c113069516567248ef92402461406a8f528ab707e45a84507813a370a26ac2db23a910be2738fd8851b119415b427d84a61ae2135c01917623ebc75341a78a86124c5e28e1d1afa14da041c03924d501760298edf082a3ba402e833f0a12014c1d68083034e0b7c1358dcd215e0d3c1bd426b85be0eb40d38ef909aa0a34702408380ba30ec135833f0a2201b4041426b8472096c02e811b05ca0cfc0298509233e0dea12dc4d109aa096a041c23904ae19c41ed827d0b2a320202ec053082a141c2a7805d08a211642298a230b7a30dc2428eb3075e15ac89589271ff2329202ecc3b0a0e014c11c83ad0a9e3acc2ad87f70a1619f42f9867119fa330c339861f06ea0f9c04d84151cea020c942848104d6203c217805d1175156e2a78bc503fe0f4c0e18b2c8a0f10547748ce100da156c2de8c3b0a12144433880530a0e181c1ed827d193916f62a18ec88ab711942848ce100a6156c283806d0c0e16f213ecbbf090209f4866460789c20eb40d382df069e42bc820828d180116f61ed82390a2219c412b8595184e320463f8bbf07d2120448c4595847243ca2adc543029e2f1212fc5df04bd149623b8f5308f910e66e982b88823044c6bc43a389c20d3c16f91851c92023c10a8ef90a6241021aac3a1214a307a13ecddf123109ae46090651189097e836914484ab093c1268551224237642679172848712044604239a222014a0efc0851d2106ee2a8822109c505fe12c827d0d09014e036805281c30214720407b973610e45dc405384d6014a02ec4ed0a1a19c42ea86730bbe08bc89a8cbb0bba46e493685bb0b52487a029c0531bf2150c249823902be4a4c3158f8500ba038428686730cf619f42e586470be606ec0bf81cf1a1a361408781090242143433885d5040e19cc2ef807b083619940318347069a20c4352800b197644d42de926c80f720cc4328cbb24be44d403d926d00c216520bfcdf90c563e14249854301c2143433e85f30cf6191c3388121102a207440f8825068e05fa0ddc25f1bf24a4c3158f850926150c070850d0cf6191c339863306aa0ea40dd81cf1b0a106c33281c9206a2f1419582e507d60ebc8f941bb937e095440b40e19f0a097c85480e10a1a350433986710bbe06ec0ef9187149a290c9528a5683bf21c443e92a510cd06ee4d789ff207605fe1fe913a81c328644e0884515262a7c544808507fa0d1c3318d010c6e0ebc1c382d523e5017612f80531bf208e4949862b1f0a0174070850d0ce619ec33e81df0c8e17cc09040e192ae2004709895480bb261c49b880b12b2251c27680850a1a341492f405384be08e40bf805300ba03840dd82430746037c29284ed1b0a073c8dc850d083608bc339866514a6177c1a384108a4b037c4fd89b71c1a02144d5914e8747097c4158829107613b46c285650cda4732121ca9b1392212c51080851c2626ac33041bb94060f7c4408a5b07462cc2070c25f02be139c6d886710cf6330c32381bb048642ec070882b0d0a3ef41da8864848736c433885d5198619cc2e584e704be14940ea86071e1636140e7820700e6042420d86650c1a43ec88e8369069a2844121872f0ab5183650b9241150d181e6d886730c6642244df89a50d0a452c4d545259056210c88e8816837736c433e85f30ce6172c12f83df21521a1412c81ed062a14941328267032a031433681bb1f42170c39f873d0c0d149650c89c1108a2a4c1d1c0850cc10176306850d0cfa17cc3388cc30ce6177c1d1852500ba263c4a7881324f224f202ec05d24b6428c6984525930e0f7c49b880b245e251a070cd310a4a349a02ec82b0ffa4474404405384be14240bf8415073e014c16f8c0920861434339867b0c9a16742ef86470c7a0d3c7338e1b230a42340418295075e020406a805d0a0e0f8c47d90f51b9a0c041fd82fb08f6108c01e81530d9a) (ReplayFast.packedGroup 6 0xc140148576812b0f4c1778b5d012a02b429083f31bf502561e9838f01290f4e1748c550082313c16283051846315c1f483310c2a17fc1e9400785d231540208c4f058a0c14611832118ae0fa41988611000e2fd21e9c9a50c0106660d0819908ea316a043c57918a101065ed82ed172a0b9418180a31845006e0128bdb003601046b58087031a363c626430398aa2f6c00d83d318a215e46298303008215b42ba85f50c360cd42b98f5108c115ce1f3857918a631546278f3906fa116c230cc5707d2308a22dcd93064a48441ee43d398aa0c145ed801b18462fd402f80c112ee37145c682c907ce0d6c5608c58865f2f6c051801b06562fd402f80c1051e0cbc2c2807906b63c546e2856d07ce17d41bd8e470cba314476a8bd2865f2f6c2b88f14851f2f6c896856f0b11007e16a82e505d20cbc6278b950ae215cc6b785a9003e303c14783d2803f2f6c19580612392007c81b85b117e90f4e1e980d5071e47da224d12d17e90f4e6288bdb18ae0cde06289a521ce2fd2197cbdb05d23c545ca427b98aa09ec0a7814d050e314408b89a518ae0cbc1f383051872312c19b86190c2e158c2d491eb139a3d4c624432f8a9e12da13dc29518aa0a1c6288c590592045c230827b065e269462b832907a63244224845b15723c0457149a586da2fd2197cc55060a316416484610512316407d83e718aa0e947b8832f05f607246eb8617008e308c05e85a90136038a230cc5905523dc40a4916c850f269414382a9213240bc2308a22939b2f6c06a8bf51846303c04e921e934b15e46fa467781f6185441d818d00b60ca433b8c5a933f11a44d949779b72010222dcc5118b6324422d8e528aff312c6118c4d04de15fa16bc2d718a5258e0608bf4927f08bc6d386a6925b356c4e98d10830f137c66640b7845236c411a86730cfa177c2f980b704ca06d4040893f030d2496036897683130744114818902a6087404080b691130d7c342408f811e0d5c8c247dd820a45b2341c34500ea1a0a322c46b1bcd05961d48d788233298c3ee8edf134a2aac0b28a0b045e01b44cf8889124a2d1406f82e304ce020404285ed0be22ce42e586471b5204643224925939a1f720b2c9250fba05946ea8b50924b2494116816516a2140c3ee89a5155622244e6854309262d1429b80df1a3d24960b2927d16a11f76492892d02ca2d443ee87ff08d6004c8d9815d176505960b2896294070d3c3fe45b3877e39da200c3b5010a352a0b2c9a5155610042d98d9f1a1e172c2f6816514422d122d9c1e9140616cc84d8a248b67269455582350b6635942ef85ed02ca27345a245b3820a16ca501c1e9140510064d28aab046a099420085ed020a177c6b285b382a605a449281e90312280a0b2c9a5155636fc92d888902ca343c0b685b2944b43045a54165934a2aac6df81650b67249411485b2940726945558235133e222447d868f140636a483185c90b96037c6c485ed168a35946df8a2182ca27344924a038a4619140f283751b8127be11a80450b6617b42ef8fa7228916ce6df81b5016e390c04085b2939b153c4e683a71c221bb24e6c37516122224036899f14c601d489385d10c4a34dc59249cb820a20824e3c4df19ed1d9e3b3911c934b44444d249b5890a45324d2c06d14c6267c4d28221136a2ce42a88de1161219146a249b5934a1f740dd49a587ca39f24b1c06d133d24b62408b4a84270eec109900a92330d9415441e189d23d6c7ef416b82d607822acc2ab029e05140a48c91188e31642ac8c9e91cb0df41ed43e5a4961fda125ceab2306398412482470496154c47281cd1062475448c837507f20ca41f28fff02ae36da48cd1f523a923967308249039a20c42a98247049635c41fc832105be0f92427c22309be151c6664781820a351a3b8c16d04d11dbe630856488bf13f422f420389e6080c8568d1889c7187c2e58cac822f24642718a6b0ede2b0c2a88771039a31a42358fff022e1e023b8c76f24962b0a271c7711592124c3b78ac322c6101c3b88ac90a863d9c3b78ac308d6138c4104771944a04bc6e481d1046a1dc47cf8529020a1a2434785df0be623ec85a8dbf109e054c0da8161246623923b8c76f15861214203916302a6343c08284271c7611447d08ac68edf04bc56287710ede105410f8ac91b922894496893b158e15244b1810d1f3e100424281b51b05258e472876f0ee204bc5628415043e2b246e48a25125a24ec5638ebd0dd227342428d111f520414344868f0bbe17cc47d8fe10452213a49dc23508a649cc7d0848104b21a142b280c51fc524b64968a6a926308846cb8ba1231524b62408e8b11c905560aa86e8923301b44b1412f892204bc6208c3a825f04bc14680ca825f10340978f9091f717cc2e985e5238d22ee4b78d9f146122de2e5863303da367c2628a29144e381c51848a78a1a36c445348a995ca29d411a8a2e914f13a457148a180be3c6a440c3bb1dc121f60b984b29097460413f8e38907700a4019830b0af5209648b80df11b51ca62528520882310348da849118120eac2328c3b039212d472182e508211b3641d8cd71645135e86084d689c703dc0ae817320a5135e07b806d024511ce39488a11402138c6fc8a0f05be135c50387491aee11cc42580130d9a1ff226bc4d70e53138c6fc8a0f104e228450082df1812))))) (q (q (q (ReplayFast.packedGroup 6 0x32400f846f017d007e05f801f11ee14542db80228193152405fc0bf15f6007c92588f6817f2bfc01d805c80fb08d4414403b95fe00ec53e801f11ee1e3403e8b01012f140c12880878392069a03ec35f146e49cc11a8889018a20a46d8867d0be609943c4801f062a1e2c1b1403b946e2bfc1af801f11ee46a45808db10ce601f42ef85cb003e23dc0e88d9f020a24c200fc03b13be021c53e8c7b15fa025c57f823915f6101c00f4097810e29f463d8afd039a15440af878d1d7e11bc26781a322e62ba41608ab5062e0acc888826f01a6217c023876a810f00ec4ef815f09022bec0438aff08d22d5c2a485b71bce438458082e509e612e40da8096810f120457d803b13be14242768097036a11ac04386511601025e4ef8a37045e2f44132893f02a617ac5d9916319862c0424290ba810f01b44ba803b15fe277c2408afb080e208400f810515fa356c2488087181100ee01d8a36810f06d42358feb1fa900ee75e8aff007601f6036897480770d7c0af81d109022bec15b8afd09d2143433985cb139607b2011ce8b09fe277c0368975160229f437484851f521a2434785cb0bbe17cc51b8edf17ed007e03689751ec204146c284571569006e07a81b1154500561e78e6d03663d2a008cbd51905001e611803b0036004462a83e9000e314c18680c500660f0c5fa8bdb00be00546278011003631541f4800718a60c3406283350c2a186430b8d6f0c7616a403e8f1d01ca07f46288261046e380c84c8c4d064e09742168c5b0a46122a00ac011003631541f4800718a60c34062803317b609fc00a82cb058a3164628814f17ea312c0128c310b0e316a00ac06d00460a5419886150c2e17e42d4829f01c601d46fa89668023006c0628bdb010e00445ca8f151b8a15c41d88d6f08910046008801b018a001c6298bdb002a314441d8d6f066d005605f801f06b60052043c0bf003e0d6c0038c53010e313c13f8bdb00360c3404b8b95002a31448fc80c8802b001c5ae8014812f09fc78a905705b1005666a8291002a0bd407680ad012d03b61fb85210a920dea064c011000e314c00d830d018a00cc0148dca817f001c6298087189e09fc00d8bdb181e0dfc8b285990c1e39e200fcbdb010e313c011801b000e314c00f8c0f00c202741bf8095812a01e200fcbf5003e0fd41f3801117b6021c6278023000e314c00d830d018a00cc02f85831ada026c1b68c5119aa00541488096803f007c02b8bf517b6017c0128011000e314c0438c4f04fe006c18680c5075e00cc6b68dcb06da182462882d919aa0b041d883c506a23424580401f806e02fc00f8b950022001c629801b061a031401980470d722fd40af81bf004a1554625401f8022001c629801b061a03140198bdb0076007a05fc087017e44248cf40bf810e001c1d682fd015a413c1bd40959c124592008c0950192314466a818d0632004402d80ed181e034c6268193034202fc62540ed80362fd40038c53010e313c13f8bdb013a0c243058e788193269400d4095812a2fd205fc4ab18b502560038c53010e313c13f8bdb00360c3489685890c12001c16b408797ea006c04a828f010d02561b68f3d18a1021e1798b94803f15bc6e5401b98ae001c629803317b6007c628802906160a0c00d808718aa02541648b9512c631640a7814d189630e45fa802100be02fc626804318b606542e38f231abe13e4159836b03b203b4746848e817f001c62980330147197c8f885c2810f006c62b800718a6007c6288283061600a40198087189e0b1c4b18c59095e129c6258c5b032a3c446e5408798ae001c629801f18a20a0c1858bdb05e62e5478f8f148037315c043801f18a22f6c4b1801b18aa02545ca80c9017e026c04e8047181e0354051924b043d028e0038c5307b60f8c1be83290cba028c21c40c986ea09ea05fc01b012a2e5462a808712c6001c629801f18a20a0c1858029006602fc60780d501920ca462d81011896053c2ac8c59057217fc33b4101832a15da064c035000e314c18580290066016c0c68576817f31545ed8bf500be001c629830b00520bdc05f85930192028c0218c4d0afe358c0bb8c4881930ae442b85fd1882164410f88e5011102fe0408c5500da001c6298283061600a40198e8f016a088c05f8c5b01460c4c0c6819b0202312205fcbdb17ea017c0038b5d008631341058d6310a23124298821f035a3d4c8698ed7233200241ec83588147001c6298283005200cc62d85590192312a04acbdb01460c0a00dc08717ea001c629801f18a20c2c5ed831b05e62e54051832f0036020405886a0810f02fc18d800718a6007c628830b0506313c04a80870b4e16245ed80290066258c6e5818d17ea017c03e8199006a016c6be80d5189a303c11b8d8c833302fc18d8bdb000e314c00f8c5106162fd45ca82fd01460cbc1d686a1003502fe0038c53003e31441858283189e025404386132302315204ac00707e237d2043c5f70c122f6c011800718a60b64150837d082a087c1ed4041888e0f6a00fcd93064a0af400f8f51000e0d44143837b09fa0be428c8466803f0c941f882bd1b26116c1cf90611daa0dea003c007172a308c5ed80a3003e0c0a003c007010d00ee0128bf4800f308c04a8c0f017e00bc1e9800705d231540208c4f00760bbc0c6805b01ae066462642ef858a) (q (ReplayFast.packedGroup 6 0xece49c807510450e3e5918a45046a2a2a1c6cda900dd0e161d8887886ff0d3c73382ed072d0696716805b0a72069425b43638a9211bc7e843599b3e01ba1abd145013a36a219cc50720bd0cde5aa835c86630d7c288432f89da33ec33a8fe70fba1432194c46f064f07247b8432585be0104724431983560702189c4eb0a1619ec3238e5f205a0eec7978489090e15dc1f5430d9d3e3432184c4ed20950c0e1ab8b7085170a2c48c42f789d63f220ddcb7d037501460288bb084fb13a413e40c7818e466a0accf8502b1013e009804e85df12848fe42eb801a475a0f7c4f303dd0b667d5838c85af3a3434484191c5d0af6120816b04f611ac75e90c11c3e0f941468105023e438416a8117053e0d7c453867305be22da14fcad915ca28bc42c87c514e909060b589d908d6430440c89a704f6274470f8de7020a047c8708d9f0b9617b4172925b1a9a26e20b5c16b145508de1af8db084270bd40c5416b846e0904399816b05ae0904109853b03fa05ac344868f0b96177c2f989c5197636fc08290fd053d084e29d83790b7d05ae120853b10aa05ac53888fb0d1e14ec1bc8ad5244a045a0f8d2531f5105ae120816b03a20ddc42a8ab703e2045a0b5c54903d214ec0828e8b11d611bc0e68e6309723b9c242832b008e045c109816b15aa0dd47a1424183d21dd43bb853b15ba032c273835f0a1a34fc33d8647057a3d0c1ba811715aa40b47de83bb03423b641208577201d0af615e82d7a22229c2138c5512316054c1388d64857b14ec56e84e701960d7c286867d0be619cc2ef90a7020a08d47d08dbf0ede0a7e0a981b5246623aa11bc06d12d1065e11b8e1e82eb02dc745817682e7021403740b98c3e18cc05c40b782e6264c0ba8ed5132a065c1af80b6832f10342488ef90c5502de0b989931daa265420684911df2261c5e5815302ee01bc4ac8997160602dc6d8880b0ce602142ef821a82eb05cc4c9849102ee31044c8805d0dd226520b9c0e502ee492c4c8845512cd0396216895902ee057c38180e5132e13bc0b989951f5a19cc338867d0bbe330c2ea85f302ea24dc7d48f59090e01bc8718cbb226a03140cb4175885a05cc07289951f5a19f42f986711986265c277895902ee057c3818705160620a46a18e2b04ca121c2448e9c82e73af41bb801f12b203944cb893712ce05dc37484851f521a24925861f13223dd44be40e59db62654274850d0ce619340bb870702e63eac11483ad008a26440e4818b07fa017408280e482e725644ca84e902ee1c1c286867d0be60a7c4c8840709262ecc0b9817508ee05e41728f5c85430ebc776429f80a60a4628182510383387469d81a681cb09442818423052a124c70e81a701ca094c16d81c082ef05dc4ca846f0522379c14a840712ce0a7c4c98177132a16dc4cb84ef1a5a13444be82b306ee007c67f8595177d0a7e0bb8ed513290a464c88481113905de44e829f02ee4a041488177045605ce26f854309262ecc77e8e4b05ce0bac21e81731eb90a460bb8291132613a444e84811322124c5d98749080e135c4c38e57085245b400f82951e0905de44e829f02ee1912148c89d05220a7e240899085231c1c8948f9302ef0a544cb84e7054e007c0bb8d53220d05de16f897d21c205da147c1cd04f101be03780c906f501be0378469051e0a7c52b428f852201b475e8947135e3f9c2e4806f08d2152428a8edb09a2133c1474291820a208403740c986ee29640378a2900da251c06489af09da0a4452b84570a1619cc2e582939fae2082148c06d1dba251a064c06f246a0ddc52c835f00de28a452b846b14860a4c1598c8e80df01b452a829114b228a422c8947054220d40378bb5003d01be037806d14aa251c1488a5900ba28a422c8481118e0d4452184eb0a1619cc22681052326295c15f8eea80df28a452a829114b21164036805d128e0a8441a8075003e0ea452184eb0a1619c467e86730c6601bc03981fd0e7a1cfc15e8295053240d46508e672056074c2af8cdf05ae032452b42d79486302431582d51f86296a15eca2914aa01b44a3829114b20174150883500ea007c5218481118e0d443a082b714ae103407f8ae0856f1164275850b0cf2181434a42a19dbe1204463429194aa3af41508291056d0ae61bb801e856f2864237854900da251c4d785b714b60f7c12b82b7118e043449642b788de1ba42488a2914ae115464142a180ba296214fc4fd07090a4614885131a590a465218377003e28a43cf87230b6e295c26884cf051e18747ba8ce71f3a2952147ca5b148628a467e90bf0b2a293203dc07b17810056238828f002a0f3c2a28291239614f2148c291051e00548e5826e852312ac88f428f8672447a00ac39b0a8a3aa41108521099200545c542878a92117a00dd1a7003509fe036896c84fb13bc27a8b2884f7137c1d2854f0a4209ec03681c9039a4304115427b867e153c7ff423790fa458a10ac8cd125208d446f41d980660c2c05141bf955e2d2406f888c834713c41a18eb4833711cc4fc419980da24ca0c6c0851a4e037c70a83b3076e099c134823102de37fa0bbd16d1e05052e11a817e82030d142fd40f5811e08546bd40ed84a2150c25b827d1da50396128913704a6052a071c86d05662162064c2b31a6622841b840bf80ea21ea05cc3450171008e00b8122803f) (ReplayFast.packedGroup 6 0x3af402d40af802e01b434b80150d2600bc01880af02da3df434d40af802e0054349806d0d2e073c02d802d006202cc082810d16ae1aca028c3b1196e0d1c27a82b3204d005602d837700f601b400a801700a200bc019802d015e1c0437b869702ea0c8c1a280df1afd02be057807b002a01440d480751c7e10e20d4c787003e1d5c1eb86311c2d02be00a8017005e00cc35586a31c1618e42f28f550d3501ae37b8f550e5d005603580af058602bc02d801700a201b400a86970dee05d470b80df0b46168432585f104ce08b40d440af80d60ae40578750857302bc00a806f00b60ddc15c80af00a21cbc39b8e1700ea167c3108d370e710ae605780170d3502be00b80af00da1a5c7aa85e119f60ae435183730d323f9c35281050c420d0c8378ce707f6106c14a84290d650dce7aa85e10c42016c00b802f00623df43528ce708420e2435942b986ee016a057c05b06ee02bc017802d057201b400a81751c4a007a15cc06b005e00b43cb82b90bc6168471182c2857301ac7aa82c2815f01ac057805b005e00c470b859b1b123d5410d822d05710c8e03686fc85730ae4161c06d0e290ae670b85a30c9606a67df8f62815f016c00b8051005e00b434e806d03521bda035c0af00d6016c26e85491a1501ae00b8225054e0ae434d806b0d4a179444742b9805e00c470b859b0b4636243258e310f9a1ce2153c05b002e0144017802d0d3a1bdc39781a99eaa178c2d08e2306ee1d5a057c05b002e0144017802d015e1a743af854b0736449439786f71eaa178c2d08e2306e61d5a057c0af012201ba057c02f006238c42f185a100a202bc048817b80da02da057c017015e024435740af805e00b4711805b057201ee1bc805a80d7005c028802f00621a6c718869c80b7005c35d80510ed2016c3e38e170b363624224874c80b701ac3ca84e100a2016c3da801724ba01b4115805b01221ed2035c0170d7601b41fa871080b7005c35d802f005a016c31c85a306ea1e5471182a680b700bc01990a10f4d005e00b805b1dbe1b9a02dc017005e00c403687110e9a3df4082810d10421f4a00bc05106f2005c0178033005a2e9c03d8c18802f00bc00b83af015e3af402d872f0e3636546de921480b701b475e80af002e0ebc017803100d61bcc02d86f080d70fcc00b83af015e3af40bd806b04ae3cdc01781a90e3208ec60b41a9805e00c48628f7d09de13cc082810d01521014390417b805e00c40bd86c6815f01ac00b8f371d7a1d443b682570e5608bc0178c16802f06a400b82c300f702bc0568bba802f0e2c19183e907e611d401685491daa02a46c1847501fa43b42578017209e147c6f9807b086610c45cb43e988ea3f921c5c475071611d40168bae864711d41c541a9835211d4191438b85d23f92191c1a907e603f4017802d1fca3b5423780a905d22ddc5c28433170506a6017803116f2305419182e91826458c1f9838b005e00c40d4438b909a1b7a191c02f006230542428b7900d600bc0188c0306460fa41748c12864700bc018875f0f9201bc7af84ef1daa02a20d4c3e9180501ae93f83f707e601ac0d4802f006230420d4c32309f6137423a81a901ae465c1c583dc80d70fdc27d83f309ba111c23a8ff3035201ac8cb444788b60b0a1fbc54109ba0fdc2238033005e306222dc54109ba111e05680af0a410fde0168033174d0fce114904e858700b40188b9c84eb1794329417b8d86016e27990c480a305ec1bc80510dce05ec240827b0fa501460bd822118ba1e5402885e30e9a00bc0188f55043a1c440eb91ff0e4d014602886bb02f6154c0178033005a168431b8e231c161c444d487b480a30b0c0bd909f099609d41d382230aa600ac0e5917300a24a6c02d42c38dce05ec4e3844684eb09d40bdc17b05860fdc3a68033005e05ec16183f70f6a0fcc3ca8e0b0c721794224cf55054d0fce161817b07ee1ed401983f3196e1e9a1f9c17b05860fdc38e87110c7217941f9444789021f4a1fbc06d07ed10e639d8e551ea90fde017802d06ee0fdc38087990ee61e1c1a184390e763d542f085e30c4216847508e230f5e213c355443986ee1e1c3b987990f763e2c2f18f550e750fde1bb854d07ae18e42f283f71eaa10e21fbc3d70c6a18b431086ff0df61bf41a383b11d423bb41fb870a88730f5c31a862d0c421cdc39c8731068a0ec47508eed0e8a0fde22f80a887af00bc0198e0b196e1e12161c17b0f561e741a3802f006601b41c381750c7217947aa806e82f705ec16189b31c92134439142c39d16153426e914708c602a416182df008e00cc0168031173e3c6407e84a7176e2e620bdc17b0fa612040dd86e682f705ec5eb86ba82f705ec153c06d0e2105ee3e383d707ee1b9c04d87e109021f4c16f817b0f4e30243bf8295054e02a431e879487ef0fd48ce879487eb00bc0168e230b3636241f9cf550e990f5e017802d00da0fcc388874d1eaa178c2d083d70d76388c3ca8e6707ea13841ce8ce30dcd0fd624082a70fa50fce26e8547228e37e21aac06d12a5056e0ad835487e3116463c42f79b620eec3388cfd205a1a140d08ded05ee42fc187c2ad061d0f8e02c84d487b3385c34b438d871a05d21e9c2bd12d90f3e1af8f7e84c731c463e826318510e165f983bb070907de15f82c1002e07da1e1c06d13010ede44580751615))) (q (ReplayFast.packedGroup 6 0x449d440580023aba1fbc0010b490fd600091f087e7000432a40678002019a1f4c0010b690f660008d5e8783000477a439b80023c8a1c5c0011da10e260008d6c848b00041224387800215da026c00100990dce0008556866f00042c0432f800215f2191c0011b950bfe000857a85af00046d6400b8002002a161c0010ccd04d60008134856f00042aa42a7912a22ec85388be853b39c423c84cb19a50a6612e9202852708f40eb84f306860eec16b8da084eb09d46b24237a04a452a0e2c29b0c7a279a0cbd0211315059e29a849682c73a948a4413d8902235a06dc06b017300bc10f40a981522bd2059cb2b09022432057cfe7237d02a67ee887280f712044c4406b95a6016e02d8b3d00f601ac59b407b80b62cf4036898f06ee3af476a8af913f62c5c59d829b039e3e8a035cb1700da263c1bb8ebd1a5a2be44fd84cf06863f547b08295020a0cda02dc06d131e016c1af845708b227ec59d8edd166d016e035807b122a016c054407b80da263c3de8481166e430443c8fdd08162be202dc00100d607f4036898f0a2219e432786730b961ee476f887903aa492c58b8b3705660d8402d9189033e0a7414c80f11b6901ae036898f0a1227ec03d8d8513962cda02dc05b15f201ac1bb89fb167a2c5c15b80a9851a2cea035c1fd00d601ee02e8b3c80d7016c1bb8af880b701ac02d8ad3053601b475e898f13f604340e789151dbe41cc43c406b80d6016e02d8b3c80d701b475e898f13f63f9c56985d10c4a3dd458b405b86b61424035806d00b501ae2408edf1229016e57c8879131e01d47cd8b3c80930e640b18167187d00ce221813c8063327421a8c8c805f124c2a1846b032d00b605c82ff0c8238ca015c3bf090e355a00bc0db07820fb200ad0c11025000600a802b0ce60cc400a8017005a000438c802b0ce613b428684510ea217b40178265045a150c24985db032e02a47ef8744805f11440da8650800300ac3398015002e00c401784ed17a214340da84510002194416140018062005c0178cbb0bc233ec00a8bd1005619cc27685d7226a000402480331fbe3fa42d640338062005400b802f19761784197802b0ce613b4286845117a206d432887d6805f00ac33980150a2201b43788031005e3df4082916d00b500b600a8725005701ac2ef81e91eaa00ac363848106e60a9a015c1e9005a177c057810500560024153402b805a177c7aa801509c200ac02e873901fe00cc14a82a3197a1cc465582b7015100ce2ef8f55075218cc01780331cce40d403d40af8bbe3d5400a81e906b618cc2e5864d005e00cc0f68fe70986131438c80b306be0a9c21182951cce01ee1c3873a80b7005402e8720805b177c0e2802d00b501ae036807a805b18cc01680af00da01aa057c1e9052500b6019802d05be01b403d80af008a2e9a03dc5df002e00bc01886f31c62497c10d87150de208b493e405b80b6208403d806d005e167400b802d04f6430411b8e171c4605d211bc5df0d2e3d54191407b80b6167400b827b003e385c86086a280b7016c240807b0bbe08da02dc6330bbe005c017803300621e4470587af24ca016c3eb42379eaa1b1a0e2c06d0735016e7188744802f071400b805b002a00bc0188389047208dc90c87511efa0b0a1c4c38b038a00bc018806d0e163df43a241c58716005c00a802b038a08e41c487d707b2346c05443d98716005400b81c504720e243eb872109da016c28683d788ae087a1c4c0170716071400a823900b636c463d80a908ae05aa0e2c389002a016c11b835f0716005c0e287d68713041400b801500b62f241c4438b87ca005a1c4cfdf015107166f48ec10151016e00b8673038a0e2403685df0716467415385df002a016c11c438b8bbe0a9c1c5839b8e6e3d5437e438b802a08e42ef921906be15441c59147099a132c1cd8f551ad21d421cdc0151ad21c521c5c5df005e00c405786f30902086c1e586c0815f177c2ce802f005a3d5405743898ce601b42ef801505260a9c11c855107110a9e7ab870a852718cc2ef802f006601ac1498f55054d0e266f085df0442016e240805a852718cc2ef87371eaa01aa0e2c4df0ce618cc2ce802f006600b414981c50aa209ec037806d0de60e2411091a90ea2390439d914722723f2a1c4c06d0de60dce41083238c66172c0178033020a07b4262838721c20b7c39d41c580da19cc14984df04f6486433985df1eaa05d42a88633005e00cc01887151c821c048a3821b045a459c13785bd038a0c7490683248527177c2e5802f006201b41498f55231a1bc2149c06d05261bca153ce0b0e7501ae017803300d50a4e1498718816710ac39b40af9c461a6a035c6fd1c161c0202dc6c71eaa47fc3604017802a005c4e5876300ba01b44e58763002a0a340548caf00d5005e02d867300da1bdc00a8da5002d016e2ef806d00d5005e288835f0e35005603682a7002a005c02d807b80da1b0202dc0af002a005c03d86df1c2e167c67d805b01661b0c8a483770da9005e03d806d00b6005c191817507b215242378edb0b3a1c547f886fe8647016c03d80af06e60c8c1bb8d2d039e120400f84cf20e640243e0437380b63af40578e1706e6166c6c48f550e310dce0578e170b4217c42cf8cfb01be1dc47f343239d7a1c7a15ccd251b7d06a6240816a815f005c05786990167) (q (ReplayFast.packedGroup 6 0xa7e10f829f115229d4572806d12da0a744778a2f06a63b7c08c8fa510b2121447d831e853f0a748c188ee853b06a414e81fd00da105415d429d945e09fc56889d7019609ec56c802f15ca43041b4885884ff09fc14e88ef0352430416789d7053e216417585c922923f9c7288aba85d728bc16789d71b120bac6b98ae485d70a7493242cf853e10540f481fd057700bc1e9429f9cde0a7605c81bb14ea0244517839f15ca045c036829f12da069e11489ee834b006c0d28133034e06ae2a184931c3a079c29b81ab1bca0b7c71a41a78266094470e8bcf034e094c0e481ff1bad0a3e06f8ecf0a7e3bca143c9e107663e6a06bd251125502ce0d2828700ba006c0998543092638745e782410a6e035c22883af005e079c7398059035610f45e58de5065641e416a850d0ce619ec3198647051e0a741f5801f1bde02ca147c01b050e04cc70e81e7035612b2143c2870266150c2498537075e38741298251066219ec32386730b960694036929106560c6c1f58ddd020a071a143c1a5026638741298543092614dc128849323aa0c8493283dc83ff128c26a41a5826637c45e781a483b337c41288409165906961d28545067e07fc0d24167818642441ae4111a39a43f40889134826701242a284cf092611dc1d2833f05b644148918b2c80ab460c061404989f60dea018c39900922e445d1401b839a19440e680312342006c8e08055039a09bc12786b909363fda018c1cd1e9e460c137851f067a14cc0b3401b9bf2151c1474011933e004423485490a2a133c0a48e3a80231524234827b09720cac75e82bb0b6e1454152828719aa1b5c26884d3099e1ffc71d8fd505d6006c14a82e505e20e44008826f04c6030c848835d0c4618141678abf19190046137827b0052001c0ec8031157e411415989ab002100c66408c2d17f600c409941d997c22f7c5e68be503b22f8a1aac38517e6205443742d9819e0e2206acddb01aa3362120c543096614e483b853683c30cc484b41c786b205d20c6c3310cfa17cc33d86470ce6187c2e5859d00d642e40e3817512c2253c4098713031a3caa0e3cd9f24d1061e120892e82e31684323866a82b3056458f924b02e105660c381c702320cc433985cb00da26040b881c902b207847214159830e071c08c83310ce601b44c0886b09c62bb40b88187038e0464198867d0be619ec323815f02b22a343d183751636037c68a8d2707de09a40688307055f064c15b41c79d7a061e0c38b27038e017408c8159151a2c6c036898102e2201c435837708a5071e0c38b2702e2071c02983810231071e0c38b2702e2201c02e8118830f061c58d805d06f204620dbcfa91eb20c5411d81cf0be6174c2b4826504ce3f9c67480c50781061e4f6818702b22a340b8868f0be63b7c80b886a830f0564546823b0ac244745894171920e061c0db837902e106de0b88b1b120e0ddc5768159151a01b44c0923d164e11b475e8d2d13da133c0e7823b084a109c14a81050cae356c834866f0b9a01c40db83bf07350566745890702b2061e2408b1e82b3061c43581c700da26040ac905108da133c8748425084e2bb414a8105227d061e0ac854d04460abc0c38b1e855f3a2c56b41c780da26040e88a4682e304640368171130105661e18119038e2c7c16c8159055e143a0e3c1190902241c11081c715da01b44c083550fbe21aa0e3c3c30902241c110805d2352071c5938a4700ba0cc433985df06be120448390a7020a060c1d48e4302a6062c4358e19010202141bf8b1288a72bb42298b2706aa13ec04d8df91c3a2c4c1168607148d114e06f807520c6291a1aacfdd023105c60b889ed05b30cc4157c6730b9620840f0c1051b3e291a0b8c9cb1b49030e0f08a7f02e2030c0368953021a234c0e48759055e2a0c02e82d784a2140c0d342af9db6030a0f0c02f0187078422d8a81150a0abc54180c320020b5c16c845714d10b6653d8407003e36c484885fa85af030c800882105be4382061c1e1003e2a1416c82af1506116c5408a8509de078400f875500da07244a98a791f7a1de46608db319de121424484870ce6030c19585cb05ae12d45098d5d08d6367c11e8f0f14d229fc1599006855f116c5408a8509de078400f8355055e0d8c60586e8855f01b475e89bb055e04144a988d3021a2d5c53f4355950a078400f82d9877629e2157c17114fe078400f8a8514f211a42a4895316e63fc20b8c2af1376078402e8a831db62a142a484dd003e12044698cd3107e0b644a9817114260da453d42d988b62a041fe81e1055e26ec02e8a831db62a1424088d309ee007c7f385c91986400c1a0846f0dd226cc2428e490a4e0ed453d42af855e3af454142af866219cc2e58a131b3e0d520f0c45b150209ec53f8379150601b44a981e11b0e074450941e186f22a0c13d8a7f00ba09ec53f806d12a60424087845d14d2072422d8a8106f22a0c22984e907fa1d540fe83310ce619e42e5864f067e3e9416c843d090a20fc5098a8504b2078421d81d5047e0abc189445d84f6400222dced518121244541845b14fe11747c990ef1fd5116e146805c889309ec1bd405580aa0164126849d20b5111e9028b428887090c51c44399d721b82218cebd117e233414d8567118510ae63c88be86270dcc793400180020c4a051c001014510a60008d588847) (ReplayFast.packedGroup 6 0x19ec32386730bbe03ec19f81110192048441b40fb80da10f40e4822a81b301b406c8673197d036606c81fd00a62674443809f085a13b42e585df23c2298463780e186ae38aa04fc0d903fa014c04f845101c203ec443817d124613b42488a231686037c036899d1b8e36920bec1fd00a6036407d8887013e0384604835305be29845a1927b00d505ae036899c81f7027c22880d901c248c42bc844481c303ec22881fd00a62d3424982410ca2133c0da915f02a62f4452e409f83fa014c276850d0ce6177c04f8f0b01c2220c8c38a5c81c313b4286867d0be603848d6850118360c642ed40e183fa3c2c27680530a1a19cc2ef80d9110e461c530409f83fa03640368053133a20344cc809f051e05d204fc09f089d0366276823b01b2038428682590d0a38ac338867d062a03142ea85f304ca06540be40e183fa03642918451030e06d40d4816b024a080424284911a22041407080b8840308ec0fe80530966153c1098fbd04022c7a109cb3f040343c460441a983fa014c06c806d030e06d440689990db2153c7db817a830f061c849417d82fa12320c3ce270bdd05f632d863b066e0e2c013820081b307f406c823b0172115c847868481b3055406c416b8476411c2b48d9881b3014c11d84ed0a1a1a14338867d198617cc06c9017076a158443940d989da143433e85f304760964243848910f6374413280d90f7e13b428686730b9605ec81482b682ab115c05c40e1a2da1144029845718de28144418aa504763dac86e8b3e8087010c0708517096605345ad816b02aa010c265833a82d7051c0be816b16a505f60708b6082d7010c070801d032a2d8c5af41558086038428b84b6825f064400e40439e2e0cfc070851d0a2e2acc0218b690882364c1fc404381c202e45b08b6b07ce147426f84e100520c141628b6705523c4c5ac8289066a0bec308804307ea2d9208bc579181104061d989e081c3038427084dd0a5d03865b5851d01c215e433f82f881c32da40a780b905922db2065c23d129100b61da802c8173045c097810113aa061c53980e102d602e4036896b090223b40808ae3019605540be418781c205ac08089d5030e040455c913112d6032c0d48857090201d4476830d101e2b3a0d4c6e50195061e1bb80ca8203040408bcebd019504060c380b913b2084c53b8101019601b44b781a90452045c42d836306ee0de41958abd1e522b6a0d4c187017213dc0d4816b07fa01b44b780cb09ba15245dd83ad1a160ea442d80db0d062af2109c18701720404898896f01960884372880f235e216c06d8abd00ea351451841a9820238840654187830e04140658549020202e426e806d1d1611bc3748ebd136612140d488511d061a242ef8cd30652084c4018175125e25041b486a712c9084e2ef8d1113a2269c40c840103a243dc30689ce8353061c08280cb02023a2c75e89b900da25443748485017221448338e82830f0404216817d81963af40e4846f030e05f48b4818482fb0d8c237854902fa0ba46f5847c830f07241b1821317750406065801102d602e4536816b030e040406581a90da215242378ebd136622ac13984850966288c5d281b511d23e0c47342738476073c27783fd1d063444344868b0d1e043c084841f0b9619942ec86490be610ec68680631cba099c142836b018210a20c3c06d2155040606581870a9a02e408088f109de0ddc1bc811711c623a41a180e102d60ff42378ebd1fe222ac91588be830f2344080c1a901c3004406540d191f61a3a065c0e1019603840d48101030e0344139827f0fd60d4c19f829c84ff038413f81a90202061c068833104e619f4036833f053e225446888fb1a0d0a7e1a9829d8a9e3e3c13f83310ce2330c242908f0a5909e61ba80c284e705ac13f83310cfa01b4139827902ea29bc47d806e84f309fc198867b0c8e09e406f8e5f022d09e613f835f0ea60a3408b800114e509ce036869f1006214c41e882d043f139c1988671198619cc2e5835f1b3e3bc47d0807d084604242d940d181c2087c13f810110b605ac198867300da45542718fed030e0d2c33e85f30cf6191c1af8375022e13ac3c18adb01be34546938f8107de03441dc8193070d061e745827f01c2087c0d4824b06be1b4447888e9051a23b40008116820309fc07081a9043e061c13981011dbe09fc198867b0c8e19cc319861f043e23c447188e911a209e44738345076a332213cc27f06be052c683410184fe0cc41af8551199e334413c88f111c623a46b4810111cd09ce74c8411075a09cc11487da84e701b40b5821f04fe1b4444a88f111da341c46884e70845061e0d4816b06ea153c198867119860d7c10f8e290dda045c1d788f111c613ac295842b045a08d413988d081c309fc20a806d030e07f414e802f21820af40af83310ce618cc401882104f605d4017896f21c2250416a82df01c2259214ec02f04fe061c19886730b960d7c036924b104204141534187853a01b420a802f030e272c13f924b1fe90a7613f806d082a00bc0c390c104f6101c2358427053a04146d2827f02ea25bc7db8802853b09fc036802f02be10540c3829d0fda254214ec407231e109a13fc29d11de492c14e88ef04fe087c572829f0576012c42c8a2f00da25b41d689ef14ea154413cc1cb04f10aee56c806d12da28bc5688209022d)))) (q (q (ReplayFast.packedGroup 6 0x36c22c8411032e36144c54095800a016c0fe80db08ae0174044c00b000a01ac02d80b3015213b46fb835b005e01b404d8989152a243c52781d11b0a08bc2ee8d4102161984715805f0129001602d800b0112430409a8db102aa016c04480a9000a002c86089f5149e075c54a823b1796054c707821681e7073c11d8fbd1f363a5c6628d4f00e20c5416c40d9825610146a74089800a017402d400580b60cc433e85f30ce2330c33c864f0ce6177c1af81fd09ce02a4005809b0192058c46b86db118a49cc6df807d1de203140ca831501b20c8c6c88591000a03cc04490f682c7016c198800b2182120409ac6730b9602a454a806d149e262407dcd9f03a20432076c045075608a405d40d9846a42d410d84c303ba076c04485971ace18ec09a832f091a00a421f40c99dbe002a054d1110015016e005805b21822cd202dc00b09023b7c489400b8152002c1bc805b01b102a602d800b00da03244c68a5103a203b40548b35162a046427a83fd01723e9422a82b3090a19641ba900c81db0d4c00540c986f2002a057c29b0171016e0b181a5019203b402d833100d605f466e80a901f60cc4057867282fb02a4064805b01da058c0d2806b00160f9c3cd86a910e612043f8835310ea108c419405b86be03b40b1805b10862ed406140c9801609ec06440ed801601b4076806d02c6016c4ab81a500d6002c02983310ce2330c19f83a5128a422c778416386ea002a086c67d0be619cc2ef8dbf0cda42d2076c27b1311038600889f481b302a490d40af89c628d2054c27b0017002c03680af1db602a449a806b01b205d4404879312f502be06c800b002202bc4398b2b1d7a27d476d806b0d9a2dfa057c00b1d7a02bc2e585ed0b921754661800b1db601ac06c848101c2073c11d84f31eb23ea472e8ce904ca081c18a80cf033e0ada070c06b01b227cc40f925b135902be0058edb00d6038440f80af083e26b489380ec81c3002c76d806b1fce107c070914901db0ddc23791d115e63272070c00b08de47441aa8c9c81b3002c1bb805b0186016c05489bf00b6210c036895700ea3e5c54340a99d7a002e02d806d0152255c421875d15323f7406180d9152a0324240833111ae19cc33885cb150e07542758a171b52367c039810908360d4489d80b903920a341a48a97057e002c15983610ac606f463840d980b601b44ab802f00d620840829227142d02a60548b2f0f3621c4036817501720364035802f09262cac0648459066244dc0378673045a172c2ef80e081b302a4597879b0a1e01b4054817510e2337403740a98152294405480d901920cc433e85f30cf6191c41980df1482048472f806a81b302a4017806b1066037c694867b0c8e397c52040a980da02a4404898d01be0364064833106be19ec33e92730c8e17cc090806a81b301b4017806b24e607bc1af89348153074405481051b3e17442e586470bda036443b80df24b61734035822d045e27e48ab849881b3367c2e9867d06620324017922700d502a60e880d91b3e174c33e80a9066203248b68f94815303646cf85cb0bda074443b80df24b61734035822d045e02a470e40d981b221dc06f817d166a043448981630392037c3db806b092610f4076832b13f208bc68e417d90ee05f4017806a82fb037c0b1d23f1629036606c841500123db48b681a5017207840358e950cfa23ec11a92730806331c2f986a904ca03740ca8483066d036606480d901920cc43388cc30d5a21cc24087f103922194912806b01b6103c0768875090a0d8206cc3310cfa17cc33d864719ba349c68a8ceb00d5032602d809f00a627d2054c50313f101ee1e7805280b701ec02d80a9121a12043fb8b2a80b7092c02d40a9a30601ec3d6805b019202a419886711986006c0359167045a0924123905d090a1ae47b4407b808601ec11083e700b6032405483310ce6172c00d806b00da058c5df80d91c6e0ea4573416380f6016c06480a9003601ac1e5888880f70f9406480a9003601ac02d806d00f6058c6ef8889045a39820b1c05b019202a4198867b0c8e19cc2ef801b00d60d7c2408a4f10e62c440e88d3f214e397c04e8169043901ee03d889a81b3148c1aa83bb224e2902064cebd00b502a6745908707ca2cd202dc3e50192016c06c80a910ee27e459a8af7039e02e414d9072815303641f280c900a602a207dcfdd15e903661f280c901b2014c4fa80fb18f605560aa8b3281f7006c0358d851b62058c08286732316177c0a980fa82c7243c00d806b1b0a36c433981690bbe03ee6028a4e81b30f9402d8b3501b20396110920881b3016c84340c980da016c4c6805307ca262202dc379017201b41bb80c901b225ec4b980111fa626244c58edb053618f402d40d9802203640728b1113ea058c43940e586ee004457a40d986ee03642408e8b11e903660648edb00d602e414d80d920e649640e789ac81b3219431e8fd310e903261bb806d02ea21c44f9801f02c62c3a04fc06d03fa014c04f8a8b108e256c6cd80c301922a746608f090ce619c433d86330c8e0ce454a8a1b1f8a37e455440c983fa027c029884712b6366c13c409f89da07f4029809f01b20f5c286867d0be619ec32381a500da0324406812106ea0392064c04301b206941d481fd013e0f5c7858d85004213b4029850d0ce2175477f867d0be6) (q (ReplayFast.packedGroup 6 0x2852035c0f715162a3c027806b07fa0a340ac406b81e60d445488a8f085e01b44aa804f066219cc07b8a8b090223543388cc30bbe1d6c080810503d619940e4834106ea2a2407f8019142a3a9c04091451c3208b40a9910d240246440354101951e01b44aa804f066219cc2e58d9f142903de079875b081503ce036895501ee21040798a8e81ef03dc8608a8a81ef040433985df0b9601b44aa848101ee2352080ca8f01f30cc402740f7942a367c082818881e73f74061404380861a1a077c0430e51038602182e681b7010c07c40d9808638da06bc0431995033e0218e4e8197010c66940c98086136a063d1e900dd02ce0218efe80ff30d4032c39f0009013e02684071ece0134235804d1c3e013c026806500da01fc0638485034a410c70f81051bce0a5413d800b0a1e001433986710c3e330c05940c79c3e052425a40b3834a3cac00f90fb207101fe6f38e1f05ca4382032c7e50099013e08f8c3a809b0174017c02f009a2a2c017804d138613b405c80cb153a143c3388cfd0ce618cc04f80b3009e001450d8fc5155237dc932404f87620d1c65b8d3305aa3024552404d81660dd402689b1017202cc027804d00fe032428880c700c9032622884570e1e2812063c0b3075600bc036804f009a24e403f88b504b6046c0e885111f2a19f42f9836705da05b42498265045a179c6fd80b080ff3f042878df700cb19f42f9867b0c8e27f40908822809b00bc05c809f09da026c06480cf045e143c8e6858b1f7219cc338867d004a03042ef85d50be6465489a826500ca0644077926d0b7216ec6c88d6f1ace031c03f804d056218a2067c0c9005e027c02780b31bee2322064c0cb09da00bc04f804f0166057c28786730bbe18cc5e7811b04b60b548cf82ed019229140378cb707460012064c22f20924652033c4931e41013e03680c900ce2674276804f1b4a3c2433986710cfa00842ef85d50be604445304067819200bc03680cb019e013c338867d1986175403340cf847602dc7de897e81970dd405940c980da032450488b51272100c4d840c9805e01b4064809f104624e450489b119ba34a2064c043005e013c3388cc3019228244f580cb1e6627f2065d1e11b41032605c80c908ae01b4065804f0cd219c433e8949198606da065ca61093e31ba064c0b3234a08a41d5806d0a1a19cc3388cc30192032c067899d04be2982067cd1904b20ebc1e2848502b60012065c97f04be2912064c02f23c102ce01780b900da02cc04f917e8167069405980c30ec2270c4ad8aa9039e013c78486730ce201c403b85cb0c3e17548f090471a9e331c74b80f1075e033c24280c91e560f1414b842881932e9400240b38136069405987091272267411d8cbf1cf6353c66386710cfa031418a8cc30be6424c0ca83f7203e25fa033cf091b4a00840e784ed040e17cc7da8cc50476353c74b81b7212633a418a8195018a10dc09482ff00ce34f2059c0b3013606948f0804f0ce619c433e85cb0bbe17542f989c51f8e00840f580c91412396c4d840c984ce09940d284ed0612411c10380c10322044451c8a6101e633146a7831507ed02ce0d2815f0452478402786730ce219f42e585df198617542f989c504ca04140da818302a635944d8874314c206dc06c9046809f34a48ef402f805e0dd4027802f069e02a61cf8e8b2222006c192809580b20c72017d13104724444017801b012a02a405985d30cfa34a492340b39f8e035c6a8872c81530ebc0278551039a022204ad13104724444143802e81130e7c16f8093072a034c137404f803608e4017808922220254923804f000a0ed450889b50ad5025688882390112006c00291311d1600bc8d280950e5a04046d2850f0ce619c42e585df1986035c6ca8c05242a02140b48800812b0e940028239067e38a41d7859305aa348478489e081130dd400d8239000a4444745802f234a02244118a09136227ac10489fc81131b3400280b91e12143c33986710cf618cc67e864701120d1c1b78d13012a30ec6544095867205ca044cb231aa22912027c23913fa21ec6cd801e805f44c411c81cd0aa2006c4ce89390172013c63d899908ae00ba027c175039a154400d899d18f6266422b8d490ce2330c027806b986a0012027c0cb02fd00be6d18c331291002e2038e1f0dae0a9416f8749240203dc20980191c92013c7a94005800a0044054802f000a002c02dc3770185002e00280a9005e2a5476d806b001626fc1bc8a93142e0a4c543402f84c200140178edb00d6016c0fe823b0192120412b8d2d06f2336c48687a91201016e0028ebd005e001476d806b011227cc76a8377017227dc0e289dc805f00bc1bb8004805f0014008805b005e2bd40448b2b01723ff4588408986f2001202dc06b1db60012017c00b01c20012005cebd000b016c044800500d600bc00589f5066219f42f9850304a202a454a87b10381002e002805b001601ac0598df7015204f404a800501b6016c27484570a1a19f42f98089001601ac0598df709021b7414888b0812b002c002806b00b602cc6fb80950822120448840958112002c002806b00b602cc6fb802f00da02a44c48a9513ea243c59983310bb619cc33e822d0b96177c2f982651912293a044c00500d600bc5e780950216022475b8b3282170254005800500d6016c0598df700da) (ReplayFast.packedGroup 6 0x106c03d88e10d96139c74a80172276040402d817f069208fc1ec407b80a60cc433e85f30cf6191c24088fb01be345469386eb04d201ec1198231060e0ada039c06300a208ac03985431bc101ce02880530662025c24088bd0fce037c33d8647119e397c461406380a2014c19886730c3e172c04b848100e6018c3f38cad1121018e0288053012e12041988673034a01cc2e580630ff6449c452406380a2014c04b8481066201cc33e85f300c6224c086d25b0fc5018e0288053066219cc2e5848103a2367c271810d0fd10146240805d066219f42f98063025201444678291117904a65e786ee80a3018c240805d00a2238407ac5430926094476981ff04a62cb2028c41500ba0144240806301ea0cc433e85f3025218cc148812b026a001416f8c09124e01b41fe84e9011e12041988671114a44ec1a0813d81b61afa09ace6b114a074414689271e620d1c485412b866219c467e835f09a2133c28285951216249c00280b520ea32dc1a38d3319e20c1415a833281eb0cc433e85f311b210e4148844680c70144240805d06be02e4031806f0d9210c446080f5000a01ae17b88c280c701b4028848100ba0d7c03180b7112649340a5800480c702e4028848100ba0cc41af81290b9607446cf810d11b20a3446e83fd00d61b3c0e8806280d7142406183f100d5018e07a805b0d020012028c05d066219c4661854f067e01442738e29075e149c24287b30961014602e8051090204ac05c8ec3066219e4327867106be07f409485cb0dd622946cf8da9021e0424146892709d20ff489d806312160d841598349087e067c189412b80ba1204755805101720cc43388cfd06be233c21888c1082203d44658005217e230a094c4150ce60cc40264097812e01b411580d6812f014c094806d012d04a624087f311b201bc02983310cfa17cc33985df0b960ea403681770456471c059891c8223065415b4101890202e402983310cf6191c3388cfd198619cc319835f016a040448e87fb1a4e2382080c005016a350c6ab81a102021fbc46a8d27120504061a38ded1a660c3c65a40b5800a43341da9082814f491c4ce409789020cc4339861f0b9614240ba803b195a1fca039c0c3034a225c36988ff043e090a034c011167d00f601e80a7022100f60808375007a2d0404b8a5f169e2c84034800500e62d040348005016a2c140538e99154d02d652f8097014e2a9c01e80b5169d01ce104888480d3297c5a08b21007a2d3c04b80a7154e0e7c06c8221124204a4503812b045a01a4344900b090a0b7c77c847b01fa318a034c073014e2a9c52f803d110a0e7c2a880970b96449c58282df069e280c0e68e1b072e01a41818bec8257368413a868902d23ab2094ca5f007a2d3c04b823d248209d434481530bbe3b3467a40b583be444444240a7812e00f40538261169e297c1ea81d1164247ec2788ee10a5606d4344868f0b96177c47d8d9f216a2214082815302c248cc49040518a06076201ec7d5252a2d040288129069e01cc442839f00da266c05a8aa7016608ac52f803d1b5205c42e8412980e60406442806d13362c1403a8b2122b2297a028c005016a2d0452f8051110a04fc59080f39d0e452a028cedf00da266c52f81d1000a2d042498b2104ee02e408c805119461a0205ac5470926073436c8ff7023202e459080b5099e04cc23b915d05aa0cfc6fc8b4100a2001205ac4931fee3874033824f049a0c6c59640a784c22d3c0398a5f07aa2c840538b41027e48fa053c4f100e62214036899b11f61a3c29583af016a23e404080a6816b01cc442899b11f61a3c0e88341069e131c58291270b92362425d40a782020dd4582407380e64a245a74073964202d452f84f100e62a9c036899b046a0744079852b0d12177c05340f380da266c0e88073154e08d41d083af01e6177c10c8081225d03ce1e483c700e62a9c11a83e709e2026c3e885ed0d12099c1328529032a0fda05acb2100e62a9c036899b16823de405a8da1140e1a240e785df14be029e079821880e70e84085403d910a01d4582803d06ea2d0201ec88500ea2c14039815f01be00f42e885cb0b42191c2f6826704d2064c053800520be2c82053c7d116420fb41d783bd0772081201ec885025201d45828b2101be297c0e88d9f247e04145a7803d0c960fb41d78f3f01020b8c8a78ce5140d00f652f839d069e17cc2d185e504ce09a4116822f036a281c01e818b030a146c0a98ed3043a11d491c403d873a00f4053837e8253221406f800514be02146cf81051642452c1d883470c723b2c2f985e5007a09a49308e188223444455340b596823de45908da10d1e17cc34485df0b96026c735899b04ca297c9228d651b3e03cc0b080051242012c5908347168236843448633077641c465a808102220eac05a411196822c846d0868d0c8e1a2430f83bb0a462c143bd8f8b00ee0d7442583ea8217088c06c410180ea47a207bc2b9248903ce52f85cb1b3e0e840408c3d1242177c0e88169216a49945a7409780da266a02dc06b08de016c2db8a9080b701ac75e89bd00da25542378549012e2a2c24088d51daa0ca437480cb02b22a244d9848510820ff407985c92292016a079c4f31986400c29383411c9240ca04bc01100d72a3c027875b01ee2a2c24088d5012e01b44aa8a8f009e0d7c548806b1a7e))) (q (q (ReplayFast.packedGroup 6 0x2e4114851b066219c467e86790c0a0d7c028801500ba0acc85f8005069e3a6c1e883cd00d6375c14a802f06560b32035ce6700010176027800b00da005c552806b13310056005806d002e25fc00a890480a30004027828d0172005c28d83310ce233f433c860506be1d1c5228a5d217e00141a783d1079a375c017832b19660a54733402f809e0a3419886711986002c28484b7090a4254296400ba222002c0028001069e00ac054401b80020d3c036882b0ff9002e0058047005e002c00b83e500361fd2017c02b009e0cc433986330016005c00d83e51192245c8a5890480370f940e6837d0056006c00b86cd07b631d40b78baa80570dd4000400b84424824000c0012496000476f802f00a201340058fdd06be005c0d2806d0002029c015883680a300bc005801700ba01c41988077108e014441b407786be2ed40054071813e002c00b913280bb002c0d2801723c900be000924b034a005c583878f005e017453f91e306be139c000815f105222247158565062a0314088405d8002460c670400199c209ec02683310002005c02e8a7f034a2c1c005805108850176670824b0099000602680012222002c670805d00ee01c419886730b96069400b80b900f62aa446d8a1b1b3e041c02d84e7002e1d8419886790c0a19c41af81fd068644ec03e8aa50276001c09885af06e60a0415682d080fb0cc43388cfd211e3bb203dcce10172005c198867119fa01ec1468e2914ba0ebc7768a4480f7002c67080b9034a0cc433985cb1b3e01ac00b8923066219c467e835f02da3c941468e29071e0a845a6406b866219cc2e58d9f0cfa17cc1af8dbf0cda3e8202ec3310ce6172c7a4800a80a319cc2e580fa802b005c54584031489000600581a500da005c02e80a7002a01d4358887b009a0a34441800100a1017600a800b002e01d4026805d0496211a02ec017001601d40d2806d0e5a1fd42018836802b3e6c005c01500d6002c00b892500ba01b405c802f066219ec03d81751f1625fa03dc06d01ae092c115405d802e002c0368015101a0694026806d00f5002e02783e5080e0cc433d86470ce6187c035801500da09ec2358fd502ea002c14a805d02ce40fc693880480d7069400b816b080e01b44bc8fd5052a159c4c24015834a005c00a827b02d60e9c036810b12b62524027854f067e01aa00ad11100da005c00a90c11291005603681a50136005c03e801502d501f6036801700fa43044ad407d80da05d400b82351f7a43044bf4001866219ec1af8f8b000101ee00b899d066219f42f9897f00f6001404881bb129205d492d895a80f70cc43398633002e0f14689808512910176795835d000a0d042ca405190d201d4575403b876a0012015cdb10ce6177c00b806d101a429c0828270803b0cc43388cfd0cf2193c1af81fd056634cc21d843f06e2067c096858d1141005e00e805d066219cc1af805100f604142268eef052a03fc04b81a51dbe0a340e480b90536172c6cf81e90ce2330c0af850903da12fc044882f24ce00ac06b80170076146403f402b820a088440b818102f20b7c56f807c802f1cd4198867d0be619ec323835f0a12035c06c803b14263e0468a802b002e0aba04bc3a9223235e2044ca3b0e960592041c117057d01ee02e801d0392020c03d8fa51ee238a40a385aa80f70174028807b003a14241af83310ce6177c33c860506f6072404182d7051a03fc0af83a9108a0224049c147227a32f41a8826b041502261d480b903fa05446238c77191e04e40848029197a0d446bc8c2f00320a5475382d30b8a02047d783051c320914641407b803a01741108b7d03963dcc06c82f500f501f60d2800503d20cc43388cc30ce618cc2e581c7031a43ec0f68485098a345c23d407b9e7645bc6e6406b866219f42f98dbf202201f2028c05100da017400e80ff039201ec16b806b01220b7c1cf841307221654697910c80d7007402e81c900da014403d82d700a201b4035800500ba0a34198867119fa330c33986330126153c05b8097011202e204bc813129e452c4c2409380a201b4035800500ba0a3400e81c9066219c467e8cc30ce618cc05c80891026253c4d0898507fa452c8028e45016d022600280930112252c85f89428127257485f805a81133bc41d78e29177d01ee1988671198600dc01c8bcf1d561c5c37a86f919ea3032035cedf00390146745801d80a2006c11c83310ce2330c2a8807b00da0734125801d02ee45bc61a800517da022200ec051003608e4198867300f6120412581cd0aa2172c1af80b922de00745f681050126367c002806b00dd007602882390aa2006c198807b0902092c0e684e70ce2330c8b78bed012602d42938c45111231d4242822d034200742108ff717560bcc643407b890201b40288239066219e432786730bbe172c338835f003622944678da91b3e31ec49384e907fa01ec05c8125087e0acc485407b804207f400386c51c3235940408061045a0fa450e83ff230a44ec1a6800480e70e4400240639e7e0012029c4eb17e10146036805100a60cc433e85f3012e1204115806300e60ea4059807b11260434452407b80a2025c031805300e608ac1d480b3090201ec3f48691043e1fea03dc05100a60cc433985cb00e6367c084810f012e018c05c822b075202cc33d864707ce1204338835f03aa) (ReplayFast.packedGroup 6 0x22411a91ef013902661c186390c6e179434690f8810f0eec04e406780ea348a02ac54f067e2262029c05500f5012604983bb00b5004e00980f5002609440248bcf010d0126281801380a649945e78013039a0954137401380a6124c94b854300da046c07084b70386079c267804922be37840ae822b0026019c04c82ed01610386029811b0a8601b417280e10456019e12d9297233e04cc0f38e3500cd014e94b8e8b0392194421e81ab09a2133c02480531e59031e063817481b7120401e40d98d1214aa000c001236d00f6000803c81ab00043e540d38002066a067c00121b503260008214818b000407140bd800206fa05dc001023102de000855a816b00040fc404b8002012a059c0011a0502b600090e4815700048ed40a98002435a053c001203902960008aee81470004524409f80022c7204ec0011305025e0008a1e81270004550408f800221fa045c0010ff10226000895e80ff00044a6407d8002278a03dc00111f901de000891a80e3000446f406b800224a202ec0011401013e0008aae809b0004533404380022ca201fc001169100ee0008a0e8073000458640378002233201ac001147900c600089a2805f000445c402b80022122011c00110710076000888c8037000448440198002228a00bc00110210056000886c801b0004413400b80022182004c45501710006000801b00120004027800b1e5a005404b400b80020034027835106ea008c86581150032011c00e80f90cf218141af80b90016005c14a82d119522f0c412802b175a00d2015c019001a011c00d804f0016051c0a7820b042200c42818fb080470074006800b002e1ad43b280df0f85007600d8c21001a013c1af8c2f0032011c0a3814f170e30940978006803700ac017804d005e041400d8465028602e419886730b96005c006806d00720cc4339867d0be6008c00385cb002e00dc0f680f10986131425f803f00762cfc00e8b18807f006400b891f003a241201dc3310ce6172c078867d0be619ec323859d06be0034005809f002e00ec552801d00b500ee68a8f8101be349c0b783ef060e157470a4037866219f42f9867b0c8e0d7c0058017001a0004036895b24ae05ec4cc826722820484116899d18c635ec01d40238b96167400580170032003403681f3101a256c44f925702f646ec055401b805e0064011800d003600bc145835f005e006400b80430a060f6c3668c9c804700bc0368019004600041d48f2d223213440a0929e806b0d7c5f5402f8fca000200cc02f00020dd4006804f0032047c08283310ce6172c05c815f00da005c1a880352196020408a8037007320346cf8836806f005c23f806d066219cc2e581c70cfa17cc33d86470b3a0d7c01b80391b3e07b45228a5d098613140e9801c8073002c00b800d00da1c244ad9257129209a476783ef032608cc19682b6806f002c036801703e602944ad40358032044c000802f197a013c1a88ea724c500be0278019023e041419886730b9600340368017006e00d435a870d16f607ca00cc0010752492c02783310cf218141af80b9002e00e400c91190f421d3c5c487ce803301740a2800100ba0dd4000804f026e32f41a880191d4e432c04b8139005e492c1af81fd02be005c0a38d5509720354107830305e61b3401f405d8002013c1d4802f066219e4302835f0172002c02e90cb1e9a082c10883670a060a54169832b1f9e034c07f81f480bb0d44000402f805e00e68c9804e805f0004017924b009e0a54006851b066219e4302835f01720ea40058017039202cc0c5818305da0bcc16882d3005232a401c8c2f060a12d463b8beb013a06b40518c1d1f5e320a01cc04f094a051c89e8476805f4714000804f07520d9c6bc8015826e3d32006c00100ba0a8c027800d09a2134c26785031e8a005401782290a36005c2ca90c10d9a0f6c027835f193a00e4029c2e51cc900e6000804f06be32746468be9236a002c8828093029a053c0a380e70206311425b831718ea001c5fd802108ea02f40c8805f17023252017c0170b2a430436683db0002013c1af83ab193a03bc23b82ed0175005600083ab019e0034268804f0a0a140c00a8e29009e133c29282df05b60c4200ac51b067e3acc1d783d1000a430400b80b9009e0cc43388cfd005e00542608b231a662d32006c00100ba0d9400080ed0002013c02e82a300da430406d8123001a432c06483fb027a023c002800b002e01ac03888db007201dc017805280ef379421e8e1d05b632c2038c001009e0174151806d2182036c091800d219603241fd813d011e0014198867d0be6005c148802f00a6245c491924d1191014e000804f01b60a8c03690c10246003409e90cb019201ac047835f0756005c029808b00e21b3489e8147193901c61f08d8b07c5014e860804f002e0f6c3668ea718ce02b45d5402fa182000402783310ce20eac00b80cf002a00bc5308053164501ae03690c102460034000804f0546432c0354039800201b48608123001a013c15190cb06be0b94179803900d703f42e0820c807301ac23d400da1820004027835f0756005c01c800d006a1b8c3a7910b00d712ac2538b9280bb00048cf80010756446426c84d1009e32f409b821080a30d3c002402fa182013c19886711986002c036801712b625fc4ce841d12910056000804f051a)) (q (ReplayFast.packedGroup 6 0xb400d803700020ea4014800d00de033c011809701461f3427886430c0618b41b780b1181240d40808295017100360168013000200dc006822d015a02c401a8495221a11da006c013006e00040068039213900360008045010245142f2868f0a560ebc006401b820a00bc00d8013000200c401a849507c500c60178e750106006c014801311ca03fc646401b802600f45de801b090201aa00dc0010092012c5de80db003601040da84f1046a00a401e8055006202ec080848507fa4064294404b807a2ef40334049805a00f4017848100e100be0768000805300bc76f8028806f0dd40004029807a1204016802f020a004c04d8001019201c401b801b00d600a41ba807680833b8407b83af078a02040314029805200041ad923f1102489413a80dd0d12172c2ef8d9f1b524514010806100f203e42c286bc805f00bc0208013007a120400d806b0092039c278863f0176330c60480550a5603fc0584049805a01c400d806b0116039c3e680bb00aa01da017c02d0082004c01e848100e2006c035823b01ce02ac01740418556004c016804108a2040407a805d08a200b40098049009e07247b880bd1a3a00fa024c45100a20404025804880a300b402d801503923dc4941809e809709b419380130002023c8f7803880931144051826d03923dc4037404180f60104051802301ce014405d4041808201ec03e806d002e01240258465005a000405d909d01ce016c47d868f1d0614ac24283af1f4a029c0064049808201ec03e806d002e000435b8465005a02ec84e80e7018a016c04f88fb01be1a3c8e180490a5501f6020801300f901ee020801300f601f623280b680f701ec0168041046a016c0738465017501ee0098001005a025c051804d01ce02ec1a98c0900de002c01c80cf05aa3a12028c013005a013405184f1012e01441e2852b0d1a191c1a987cd00dd01460008045001a004c6ba8c08808b000402883a901b1010600982ab005a010405d804500bb08b422580ac808b0aac02080bb190600b40098257081a3f6a020c013016a039c06280a3013a00b4000805b046a004c13e842d11f61a3c0f28529075e12140068a2301fd00b663d802c80730bbc01a402d80020dd400080e507523a6404a80130fca00f401682bf017600d407f88e5007207f464680e7090202ca01cc001002603941d48e99012a00d406a80bb01ce239407f802d057e323201ac3a900a202c4020800d81620032016c00105ba03940ab400d80a2021a005c10b00dd0006224803d002600d4022807b1d160294056803900da005c04c800100ba01f401681df0019000600580af023a1d9c049807f0001002e00f80c306d201fc005409980da005c01c80a500f63a2c022803501a6026400f80c300fe002c5bf804905c50266224803d0162302405d83fd014a034c01a806d002e074401c807b1d16004c0568045015e0264049807f0002068c0638049180d0266224803d015e0294069803500da005c0e8803900f60a4c839810e8077021404c403980f600d400980a5089200f401c803b015e01b40eb80a9002d029603d80350026112401e806d002e07440528039015e02a6839804b0fbe0072052c0a9014a02ae14680ba815300d4036801703a201ec7458045089200f40548235015e024c01680ab0cad0296277806d002e01ec7458045006a112401e8481014a012429586890d1e172c2ef8edf0be6041c6d48d650156099408485c4809302041d7804901c601fc1da8085011d029601a806d002e074403d8e8b008a004c10c85e10bca33ec3478edf021a3684052407b808a00d40098449007a120403d806b00ee02bc0298c0901760ff427780d124e2006a068c1d10209014e16a8f890161011601a8013089200f4240804500f601ac73a8ab105aa02c41a2803d015e120461d80bb07fa13bc7c38ebb010a074400b8ec301150116224803d01ae00d400984811d160d4c112804b01763e9400b827d090a07440228053007202a40688528808b02bc8398016806b004c224803d008a03841a980bb02023e9401a80a307fa09f40738485015e339c2f4843a81c3112401e8067890200da022c449007a120401b801308923a2c026803500de00b40338022805b0eb401680cb008a02c407082fd09523cd41544067814601342788097006a01bc06780df0f4a019c0568f41002d043e76f8014814b027c0518015014a010c924805a820f367c08381f2821b00041c6410b81be008a070c06505f5036605880e081330ed404c8d4b097a0362083c02300ea00d204ec06d013904160368016820702bc7d14087810e01ca06ac0d5013d040605d8009007903fe053803f0762010a071c0650162038a05cc2d1017103f616680b881f70ab405c40f9856202e207ac2c9017103c616580b881df0b1c05c40e7856602e2002c3930009038e1ca800481c30e5c00240b185be0012048c2e100090236046800481130e840024087873a001203fc3ad034d01a603480ba806706c401940318a9e368a012c1a5160d00660128428802f03840098031002e02240488019090200f413d8175010e349c32385f124b601fa048c0130062005c07180910161038e044801702ea037c009803100fe48fc04e4017802e038c01e84810032012c3ef40e3a182005a058c00501620386745801909020f9401e40b180fe) (ReplayFast.packedGroup 6 0xbc00580050072000c01680290002012400380090096010c01880348013148c1dd8009015e00ec07391430c5e1a340118da0800f01b40ba8041007e0eec07380af19fd000602884d1000a000c014806d001e02bc00381750012066411d876700ca00040298072801300540084007800a003c0578003000e00a401c8013002e0d0c67386230c3a189c2408605003222cc4ff9161001a002419580fc8033330c8de81b6802f02bc4f48481039e240c83980cb10cd004e001800f0072001400a80af00220564004848100a2133c003800100a611f400988af01963d9440e4013807232e4002800304762ff43b3804d01c50046003858e801f001401c8003005a00a400d8523001e27ac50289fd01ce0eec67f91430c5e1a340278da0801f001401c8003005a00a4036800f02ea26644bf80e70776407c6d59142801f000c11d805109a2005400280290036148c01c8059001e2c6403480572036039c015808900aa011463e400f875e0ed403280b100e50016014801b0006007c02380150022003c492800515d5003e023806d0476004c007832b001a4212009c015008e120402c83bb002e00cc479400587760162001c013007a000c591800700362bc44f880af039e120448580cb20e621ba001c01b0042039c27a8029000628244f280af004d000e012803d003200a47cb8075039e008407384f50072005402884d102061f64443801d0006022402a8001000a01cc0468091008a375c131400391ca00dc6468cff17a603c4001401d800e007201ec021005201b44ce893d09ee006c4bc8985015e039c013ccff075e00dc058805100ca13440394021802600e40368a0d169a268400d8b0b02b20d0c0578f9706ba0edc31385d3000e3fa406589268033012401c806d004e004c00c803d0042073c1fe801b008e02bc33140278026009a02cc1cf047641a477187810405015e4fe8f97163101562bc8d9300e500de1d883c5006d013e02780af0045000693b800080a334b4000402380464782027c02303f501360118e688097008c54f40498046016a023c0230185011601182568087008c54e40418046257201fc02312b500f601189608077008c552403580462702013c023139100860118aa88033008c5564017800212042a488f301962172008c001002e152400889e10902032c4564017806a206a007c26d12e1001e2a480008007000475e80011daa00040118bf918560304007814d193216dc0138c730042005c003837900760b046498c8b061610d4001803d0031009e0a4800e8043008c180805700b231cc82a8017000e0644013802105fe06745fc4021819a2fe200cc017000e064490b82c2802f0504007c00108de3b5475e8bf917ce30ac060805f002e003c0a28c72802f00040118bf917ce017c62180211856030475e8ed508de004c1bc800701d200ec649801719160a0c1f9801918fe00f61b68299192d005e0008023000e11bc64c8ebd1daa004c1bc8e811b260b0464d8c9704ba10cc90b8016807715e46458c99007610d45d4815917f22f9c61580f901f6049a01dc2ed0af232140778c8a801f0004621802119320ddc65c81f718ca322c075818f01de2e046428c93001e0bb40d78ba9037231fa01cced5000100de000854900222d0c01b845100122d1c27e8514806f008c0008ebd08de0f7c12b8c82806b00d40178029006e008c00f80c30f261f3431f8cc32016121400080110dd2430a01bc013006a002c012c025044e000423786e91daa3a0458580e70012323a01ac035000200445754035800200d41bc801e806b00d40098af0806b00cc24088f2806700040198ebd13b500ce01180010186037c6e885eb198607c2018c1cf09ee02bc1fe92708047000423780231a9900be75e8000805702fc00f4023800200bc7458ed500220cac00991110046006c2a68261008e00a46b081cd1d7e11bc75e851f096609bc2728e8105fa08b40d980b11b3a00c42e7923b111600ac4438863020621ba018c0a10ed603bc5c78b74805f0004745801100da006c2a6877d0246073475f846f1d7a405401984b2805b13bc2788158805707440e789b6804744440008fd31d16004c000802300da00444bf880d1332039c000854d08de3af40e6804703c6398c137876b03663672014c3790001008e000806d003610540098023015e0de40ba8ebf1d1611bc75e81cd09a213940238d4d1cc609bc418832b234606cc1168d9d000a39d491d82a90142204a011c01b00da3a2c842401d80023b540f18c8e80370ddc000401782b227fc1dd8a0c802b11bc000400d86c60002005c0110003002c3f280008017006c009800b002a005c006801d046a008a00bc043046a028a006c02d002600540058037001a03fc00d8029068e005c01f804d017a03ca00bc23509e201bc7bb87cc802b00dc009800d01fe006c014802d00b600ac0278093012e0d1c278823706dd002e0168013001a006c005805b0056013c8f780968017004c00d806d002e00dc00680ff002a00bc00580a30076027a017c02d009a02f4042914e801747bc278806f00161e9200ac013003601b400b8037001a03fc01e8015003a008c047834709e207449128e8d0d12106420b841b1ddd00360828013006e006c016800d017a00041d48029016230244228c28801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26259 : (runProg 6 (evenMask 217) (s26259,get4 s26259 0) p26259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h93 h100 h102 h107 h108 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u68 Z581 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z587 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z590 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z592 68) 76) 108)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26259 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4939,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1362 u28 28),Z5492,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2521 57),(R Z7290 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3649⟩,⟨⟨Z599,Z5041,Z599,Z599⟩,⟨(R u1 Z1669 1),Z5612,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7738 u28 28) u92 92),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3868⟩,⟨⟨(R u65 Z856 65),(R Z5277 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z5773,Z1977,Z1977⟩,(R u121 Z3055 121),Z4283⟩,⟨⟨Z1119,(R Z5385 u107 107),Z1119,Z1119⟩,⟨(R (R Z2316 u46 46) u61 61),Z6925,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3390,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4959,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u126 Z1541 126),(R Z5520 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u54 Z2579 54),(R (R (R Z7401 u28 28) u80 80) u92 92),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3710⟩,⟨⟨Z657,Z5203,Z657,Z657⟩,⟨(R Z1735 u38 38),Z5636,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2863 117),Z7769,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u84 Z905 84),Z5301,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2018 71),(R Z5805 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4347⟩,⟨⟨(R u7 Z1149 7),Z5411,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2384 126),Z6980,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3456,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4982 u107 107),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1569,(R (R Z5551 u93 93) u107 107),Z1569,Z1569⟩,⟨Z2645,Z7520,Z2645,Z2645⟩,Z3759⟩,⟨⟨(R u7 Z710 7),(R Z5225 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R Z5673 u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,(R u57 Z2945 57),Z4191⟩,⟨⟨(R u84 (R u68 Z999 68) 84),(R (R Z5328 u93 93) u100 100),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z2083,Z5841,Z2083,Z2083⟩,(R u126 Z3291 126),(R Z4396 u93 93)⟩,⟨⟨(R u120 Z1212 120),Z5436,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2411,Z7036,Z2411,Z2411⟩,Z3531,Z4651⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5019,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z5576 u93 93),Z1606,Z1606⟩,⟨(R u84 Z2696 84),(R (R Z7633 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3830⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5246,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u117 Z1911 117),(R Z5700 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u121 Z2997 121) 126),Z4228⟩,⟨⟨Z1077,Z5351,Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6494 u28 28) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3325,Z4445⟩,⟨⟨(R u121 Z1270 121),Z5467,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2451,(R (R (R Z7128 u28 28) u74 74) u92 92),Z2451,Z2451⟩,Z3593,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4944,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1366 u28 28),Z5498,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2541 121),(R Z7299 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨Z621,Z5049,Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5618 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2843,(R (R Z7747 u28 28) u92 92),Z2843,Z2843⟩,Z3882⟩,⟨⟨Z873,(R Z5283 u107 107),Z873,Z873⟩,⟨(R u7 Z1987 7),Z5781,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071,Z4289⟩,⟨⟨(R Z1127 u118 118),Z5391,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2321 u61 61),(R Z6937 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3424,Z4561⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1546 126),(R (R Z5525 u93 93) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2611 u118 118),(R (R (R Z7446 u28 28) u80 80) u92 92),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3716⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5209,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1762 u66 66) u100 100),Z5642,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u120 Z2912 120),Z7777,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4089⟩,⟨⟨Z932,Z5312,Z932,Z932⟩,⟨(R u71 Z2023 71),(R Z5816 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3233 u61 61) u64 64),Z4364⟩,⟨⟨(R u71 Z1167 71),(R Z5421 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6996 u28 28) u92 92),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3472,(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4989,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1585,(R (R Z5557 u93 93) u107 107),Z1585,Z1585⟩,⟨Z2662,(R (R Z7568 u28 28) u92 92),Z2662,Z2662⟩,Z3763⟩,⟨⟨(R u7 Z719 7),(R Z5229 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R (R Z5679 u100 100) u107 107),Z1824,Z1824⟩,(R u121 Z2949 121),(R Z4200 u93 93)⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),(R Z5334 u93 93),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u57 Z2097 57),Z5852,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 (R u120 Z3301 120) 126),(R Z4403 u93 93)⟩,⟨⟨(R u120 (R u84 Z1221 84) 120),Z5442,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2420,(R Z7061 u74 74),Z2420,Z2420⟩,Z3563,Z4671⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5023 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5588 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2703 120),(R (R Z7650 u28 28) u92 92),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3839⟩,⟨⟨(R u1 Z814 1),(R Z5251 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1954 102),(R Z5754 u107 107),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z3020 57),Z4248⟩,⟨⟨(R u54 Z1083 54),(R Z5357 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2202,(R (R Z6542 u28 28) u92 92),Z2202,Z2202⟩,Z3339,Z4463⟩,⟨⟨Z1288,(R Z5474 u107 107),Z1288,Z1288⟩,⟨Z2463,(R (R (R Z7134 u28 28) u74 74) u92 92),Z2463,Z2463⟩,Z3613,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4950,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5509 u93 93) u100 100),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7333 u28 28) u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3689⟩,⟨⟨Z638,(R Z5194 u93 93),Z638,Z638⟩,⟨(R u65 Z1700 65),(R Z5624 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z7753 u28 28) u92 92),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z4053⟩,⟨⟨(R Z887 u20 20),Z5287,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5790 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4307⟩,⟨⟨(R u7 Z1135 7),Z5397,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2342 u125 125),(R (R Z6949 u28 28) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3443,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4970 u93 93) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1555,(R (R Z5531 u93 93) u100 100),Z1555,Z1555⟩,⟨Z2619,(R Z7454 u80 80),Z2619,Z2619⟩,Z3733⟩,⟨⟨(R (R Z699 u74 74) u80 80),Z5214,(R (R Z699 u74 74) u80 80),(R (R Z699 u74 74) u80 80)⟩,⟨Z1770,(R (R Z5663 u100 100) u107 107),Z1770,Z1770⟩,⟨(R u120 (R Z2925 u118 118) 120),Z7794,(R u120 (R Z2925 u118 118) 120),(R u120 (R Z2925 u118 118) 120)⟩,Z4097⟩,⟨⟨(R Z941 u20 20),Z5317,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2052 u8 8) u38 38),Z5822,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,Z3254,(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R u71 Z1174 71),(R Z5425 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2402,Z7002,Z2402,Z2402⟩,Z3501,Z4628⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4994 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1597,(R Z5564 u93 93),Z1597,Z1597⟩,⟨Z2666,(R (R Z7590 u28 28) u92 92),Z2666,Z2666⟩,Z3786⟩,⟨⟨(R u7 Z725 7),(R Z5235 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5685 u100 100),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R u121 Z2956 121),(R Z4205 u100 100)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5340 u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u121 Z2117 121),Z5868,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u120 Z3305 120) 126),(R Z4419 u93 93)⟩,⟨⟨(R u57 Z1242 57),(R Z5447 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2431,(R (R Z7074 u74 74) u80 80),Z2431,Z2431⟩,Z3569,Z4685⟩⟩,⟨⟨⟨Z450,Z5029,Z450,Z450⟩,⟨(R Z1654 u92 92),(R Z5592 u100 100),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u117 Z2757 117),(R (R Z7690 u28 28) u92 92),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3858⟩,⟨⟨(R u1 Z825 1),(R Z5257 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1961 102),(R Z5760 u107 107),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u57 Z3030 57),Z4255⟩,⟨⟨(R Z1097 u30 30),(R Z5373 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2213 u44 44),(R Z6892 u74 74),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3375,(R (R Z4479 u100 100) u107 107)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5480 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2485 108),(R Z7143 u74 74),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3618,Z4929⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4954 u100 100),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5514 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u54 Z2566 54),(R (R Z7356 u28 28) u92 92),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3694⟩,⟨⟨(R Z651 u93 93),(R Z5199 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1715,Z5630,Z1715,Z1715⟩,⟨(R u120 Z2856 120),(R (R Z7761 u28 28) u92 92),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4063⟩,⟨⟨Z895,Z5293,Z895,Z895⟩,⟨(R u71 Z2010 71),(R Z5796 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3202 126),(R Z4315 u93 93)⟩,⟨⟨(R u7 Z1143 7),Z5403,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2347 u125 125),Z6965,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3449,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4977 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1559,(R Z5545 u93 93),Z1559,Z1559⟩,⟨Z2632,(R (R Z7491 u28 28) u92 92),Z2632,Z2632⟩,Z3741⟩,⟨⟨(R Z703 u74 74),Z5220,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1788,(R Z5667 u100 100),Z1788,Z1788⟩,(R u120 (R Z2930 u118 118) 120),Z4113⟩,⟨⟨(R u84 Z948 84),Z5321,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z2058 102),Z5830,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R Z3259 u125 125),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R (R Z1203 u8 8) u20 20),(R Z5431 u100 100),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2406,Z7020,Z2406,Z2406⟩,Z3521,Z4645⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5000 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1602 u93 93),(R Z5570 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2680,(R (R Z7595 u28 28) u92 92),Z2680,Z2680⟩,Z3817⟩,⟨⟨Z761,Z5240,Z761,Z761⟩,⟨(R Z1897 u53 53),(R Z5691 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2963 121),(R Z4220 u107 107)⟩,⟨⟨(R u117 Z1053 117),Z5345,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2131 u107 107),(R (R (R Z6310 u28 28) u80 80) u92 92),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3320,Z4432⟩,⟨⟨(R u57 Z1250 57),(R Z5453 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2443,(R Z7084 u74 74),Z2443,Z2443⟩,Z3575,Z4692⟩⟩,⟨⟨⟨(R Z462 u12 12),Z5035,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z5608 u107 107),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7703,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3862⟩,⟨⟨(R u65 Z845 65),Z5271,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5767,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R u57 Z3034 57),Z4264⟩,⟨⟨Z1107,Z5381,Z1107,Z1107⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6920,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3384,(R Z4492 u100 100)⟩,⟨⟨(R (R Z1338 u74 74) u92 92),Z5486,(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R Z2504 u80 80),(R (R (R Z7252 u28 28) u75 75) u92 92),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3635,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4940 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1363 u28 28),Z5493,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2522 57),(R Z7295 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3654⟩,⟨⟨Z605,Z5042,Z605,Z605⟩,⟨(R u1 Z1672 1),Z5615,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56),(R (R Z7739 u28 28) u92 92),(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56)⟩,Z3875⟩,⟨⟨Z859,(R Z5278 u107 107),Z859,Z859⟩,⟨(R u7 Z1981 7),Z5774,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3057 121),Z4285⟩,⟨⟨(R Z1124 u118 118),(R Z5388 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6930,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413,(R Z4509 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4960,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u126 Z1542 126),(R (R Z5522 u93 93) u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2584 u58 58),(R (R (R Z7413 u28 28) u80 80) u92 92),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3712⟩,⟨⟨Z663,Z5206,Z663,Z663⟩,⟨(R u102 Z1743 102),Z5637,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u117 Z2865 117),Z7771,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z4083⟩,⟨⟨(R Z915 u66 66),Z5302,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u71 Z2019 71),(R Z5806 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3211,Z4348⟩,⟨⟨(R u71 Z1158 71),Z5417,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2386 126),(R (R Z6982 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3458,(R Z4601 u107 107)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4983,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1572,(R (R Z5552 u93 93) u107 107),Z1572,Z1572⟩,⟨Z2657,(R (R Z7526 u28 28) u92 92),Z2657,Z2657⟩,Z3760⟩,⟨⟨(R u7 Z713 7),(R (R Z5226 u93 93) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5674 u100 100) u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u57 Z2946 57),Z4195⟩,⟨⟨(R u84 Z1000 84),(R (R Z5331 u93 93) u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u57 Z2086 57),Z5842,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u120 Z3292 120) 126),(R Z4397 u93 93)⟩,⟨⟨(R u120 (R u84 Z1215 84) 120),Z5437,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2412,(R (R (R Z7058 u28 28) u74 74) u92 92),Z2412,Z2412⟩,Z3545,Z4652⟩⟩,⟨⟨⟨(R u1 Z396 1),Z5020,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1614,(R Z5579 u93 93),Z1614,Z1614⟩,⟨(R u120 Z2697 120),Z7641,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3833⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5248 u100 100),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u117 Z1914 117),(R Z5701 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R u121 Z2998 121) 126),Z4232⟩,⟨⟨Z1079,(R (R Z5354 u100 100) u107 107),Z1079,Z1079⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6530,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3326,Z4447⟩,⟨⟨(R u121 Z1271 121),Z5471,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2452 u107 107),(R (R (R Z7130 u28 28) u74 74) u92 92),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3595,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4945,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5501,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u121 Z2542 121),(R Z7300 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3666⟩,⟨⟨Z626,Z5050,Z626,Z626⟩,⟨(R u65 Z1694 65),(R Z5619 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2846 u53 53) u56 56),(R (R Z7749 u28 28) u92 92),(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩,Z3883⟩,⟨⟨Z881,(R Z5284 u107 107),Z881,Z881⟩,⟨(R u7 Z1990 7),Z5782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4291⟩,⟨⟨(R Z1128 u118 118),Z5392,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2332,(R Z6938 u80 80),Z2332,Z2332⟩,Z3425,Z4563⟩⟩,⟨⟨⟨Z194,(R Z4966 u93 93),Z194,Z194⟩,⟨(R Z1547 u93 93),(R (R Z5526 u93 93) u100 100),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2612 u118 118),(R (R (R Z7448 u28 28) u80 80) u92 92),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3718⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5210 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨(R u120 Z2914 120),Z7779,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4091⟩,⟨⟨Z935,(R Z5313 u93 93),Z935,Z935⟩,⟨Z2030,Z5817,Z2030,Z2030⟩,(R (R Z3234 u61 61) u64 64),Z4367⟩,⟨⟨(R u71 Z1169 71),(R (R Z5422 u93 93) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2393 126),(R (R Z6998 u28 28) u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3491,Z4623⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4990,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1586,(R (R Z5558 u93 93) u107 107),Z1586,Z1586⟩,⟨Z2663,(R (R Z7578 u28 28) u92 92),Z2663,Z2663⟩,Z3764⟩,⟨⟨(R u7 Z720 7),(R Z5230 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1830,(R Z5680 u100 100),Z1830,Z1830⟩,(R u121 Z2951 121),Z4201⟩,⟨⟨(R u84 Z1009 84),(R Z5335 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u57 Z2099 57),Z5855,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3302 126),(R Z4404 u93 93)⟩,⟨⟨(R u120 Z1223 120),(R Z5444 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2423,(R Z7066 u74 74),Z2423,Z2423⟩,Z3564,Z4672⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5024 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1634,(R (R Z5589 u100 100) u107 107),Z1634,Z1634⟩,⟨(R u120 (R u84 Z2705 84) 120),Z7657,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,Z3840⟩,⟨⟨(R u1 Z817 1),(R Z5252 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1955 102),(R Z5755 u107 107),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u57 Z3021 57),Z4249⟩,⟨⟨Z1088,(R Z5358 u100 100),Z1088,Z1088⟩,⟨Z2204,(R (R Z6550 u28 28) u92 92),Z2204,Z2204⟩,Z3341,Z4464⟩,⟨⟨Z1296,(R Z5475 u107 107),Z1296,Z1296⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z7135 u28 28) u74 74) u92 92),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3614,(R Z4925 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4951,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5511 u93 93),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7338,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3690⟩,⟨⟨(R Z646 u93 93),Z5195,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1701 65),Z5625,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z7754 u28 28) u92 92),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z4055⟩,⟨⟨(R u84 Z891 84),Z5290,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1996 7),(R Z5791 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u108 Z3105 108),Z4309⟩,⟨⟨(R u7 Z1137 7),Z5398,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2344 u125 125),Z6957,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3445,Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4971 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1556,(R (R Z5542 u93 93) u107 107),Z1556,Z1556⟩,⟨Z2620,(R Z7458 u80 80),Z2620,Z2620⟩,Z3735⟩,⟨⟨(R (R Z700 u74 74) u80 80),Z5215,(R (R Z700 u74 74) u80 80),(R (R Z700 u74 74) u80 80)⟩,⟨Z1773,(R Z5664 u100 100),Z1773,Z1773⟩,(R u120 (R Z2926 u118 118) 120),Z4099⟩,⟨⟨(R Z942 u20 20),(R Z5318 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),Z5823,(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,Z3255,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u71 Z1175 71),(R Z5426 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2403,Z7006,Z2403,Z2403⟩,Z3503,Z4631⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4995 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1598,(R Z5565 u93 93),Z1598,Z1598⟩,⟨Z2668,(R (R Z7591 u28 28) u92 92),Z2668,Z2668⟩,Z3787⟩,⟨⟨(R u71 Z745 71),Z5237,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5686 u100 100),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u121 Z2957 121),Z4213⟩,⟨⟨Z1023,Z5342,Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R (R Z6062 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3306 126),(R Z4421 u100 100)⟩,⟨⟨(R u57 Z1244 57),(R Z5448 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2435,(R (R Z7075 u74 74) u80 80),Z2435,Z2435⟩,Z3570,Z4687⟩⟩,⟨⟨⟨Z457,Z5030,Z457,Z457⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5593 u100 100),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u117 Z2758 117),(R (R Z7692 u28 28) u92 92),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3859⟩,⟨⟨(R u1 Z828 1),(R Z5268 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1963 102),Z5761,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z3031 57),(R Z4259 u93 93)⟩,⟨⟨Z1103,Z5374,Z1103,Z1103⟩,⟨(R u108 Z2280 108),(R Z6894 u74 74),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3376,(R Z4483 u100 100)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5481,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2486 108),(R Z7170 u74 74),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3619,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4956,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5515 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u54 Z2567 54),(R (R Z7359 u28 28) u92 92),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3696⟩,⟨⟨Z652,Z5200,Z652,Z652⟩,⟨Z1726,Z5631,Z1726,Z1726⟩,⟨(R u120 Z2859 120),(R (R Z7762 u28 28) u92 92),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4067 u93 93)⟩,⟨⟨Z899,Z5296,Z899,Z899⟩,⟨(R u71 Z2012 71),(R Z5797 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126),Z4319⟩,⟨⟨(R u7 Z1145 7),Z5406,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2377 126),Z6969,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3451,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4978 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1560,(R Z5546 u93 93),Z1560,Z1560⟩,⟨Z2634,(R (R Z7502 u28 28) u92 92),Z2634,Z2634⟩,Z3756⟩,⟨⟨(R (R Z704 u74 74) u80 80),Z5221,(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,⟨Z1791,(R Z5670 u100 100),Z1791,Z1791⟩,(R u57 Z2939 57),Z4115⟩,⟨⟨(R u84 Z952 84),Z5325,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z5831,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,(R Z3260 u125 125),(R Z4391 u93 93)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u56 56),Z5433,(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨Z2407,Z7025,Z2407,Z2407⟩,Z3522,Z4647⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R Z5001 u100 100),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R Z1603 u93 93),(R Z5571 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z7596 u28 28) u92 92),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3823⟩,⟨⟨Z762,Z5241,Z762,Z762⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5692 u100 100),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R (R u121 Z2964 121) u125 125),Z4221⟩,⟨⟨(R u117 Z1056 117),Z5346,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2136,(R (R Z6362 u28 28) u92 92),Z2136,Z2136⟩,Z3321,(R Z4436 u107 107)⟩,⟨⟨(R u57 Z1253 57),(R Z5464 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2448 u107 107),(R (R (R Z7097 u28 28) u74 74) u92 92),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3579,Z4703⟩⟩,⟨⟨⟨Z512,Z5036,Z512,Z512⟩,⟨Z1659,Z5609,Z1659,Z1659⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7733 u28 28) u92 92),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3863⟩,⟨⟨(R u65 Z847 65),Z5272,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5768,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,(R u121 Z3045 121),(R Z4267 u100 100)⟩,⟨⟨Z1108,(R Z5382 u107 107),Z1108,Z1108⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R (R Z6922 u28 28) u92 92),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,Z3385,(R Z4495 u100 100)⟩,⟨⟨(R (R Z1340 u74 74) u92 92),Z5487,(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨Z2507,(R (R (R Z7254 u28 28) u75 75) u92 92),Z2507,Z2507⟩,Z3642,Z4936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4942,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1364 u28 28),Z5494,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),(R (R (R Z7297 u28 28) u80 80) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3656⟩,⟨⟨Z609,Z5045,Z609,Z609⟩,⟨(R u1 Z1674 1),Z5616,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2825,(R (R Z7743 u28 28) u92 92),Z2825,Z2825⟩,Z3880⟩,⟨⟨Z864,(R Z5279 u107 107),Z864,Z864⟩,⟨(R u7 Z1984 7),Z5777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3059 121),Z4287⟩,⟨⟨(R Z1125 u118 118),(R Z5389 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6931,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3415,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 Z1544 126),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2607 u118 118),(R (R (R Z7434 u28 28) u80 80) u92 92),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3713⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5207,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u102 Z1744 102),Z5638,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 Z2909 120),Z7773,(R u120 Z2909 120),(R u120 Z2909 120)⟩,(R Z4087 u107 107)⟩,⟨⟨Z917,Z5305,Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z5809 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3231,Z4351⟩,⟨⟨(R u71 Z1163 71),(R Z5418 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6990,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3469,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4984,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1574,(R (R Z5553 u93 93) u107 107),Z1574,Z1574⟩,⟨Z2660,(R (R Z7528 u28 28) u92 92),Z2660,Z2660⟩,Z3761⟩,⟨⟨(R u7 Z714 7),(R Z5227 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,(R (R Z5675 u100 100) u107 107),Z1819,Z1819⟩,(R u57 Z2947 57),Z4196⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),(R Z5332 u93 93),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3293 126),(R Z4399 u93 93)⟩,⟨⟨(R u120 Z1217 120),Z5438,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2413,(R Z7059 u74 74),Z2413,Z2413⟩,Z3546,Z4655⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5021 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5580 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u84 Z2699 84) 120),(R (R Z7647 u28 28) u92 92),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,Z3835⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R Z5249 u100 100) u107 107),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u102 Z1951 102),(R Z5707 u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3018,Z4235⟩,⟨⟨(R u54 Z1080 54),(R Z5355 u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u108 Z2164 108),(R (R Z6534 u28 28) u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3333,Z4448⟩,⟨⟨(R u121 Z1276 121),Z5472,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2453 u107 107),(R (R (R Z7131 u28 28) u74 74) u92 92),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3596,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4946,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1389 u92 92),Z5502,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7305 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3668⟩,⟨⟨Z629,Z5056,Z629,Z629⟩,⟨(R u65 Z1695 65),(R Z5620 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7751 u28 28) u92 92),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3885⟩,⟨⟨Z882,Z5285,Z882,Z882⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4292⟩,⟨⟨Z1129,Z5395,Z1129,Z1129⟩,⟨Z2334,(R Z6939 u80 80),Z2334,Z2334⟩,Z3427,Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4967 u93 93) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1553,(R (R Z5527 u93 93) u100 100),Z1553,Z1553⟩,⟨Z2613,(R (R (R Z7450 u28 28) u80 80) u92 92),Z2613,Z2613⟩,Z3719⟩,⟨⟨Z686,Z5212,Z686,Z686⟩,⟨Z1767,Z5646,Z1767,Z1767⟩,⟨(R u120 Z2921 120),Z7780,(R u120 Z2921 120),(R u120 Z2921 120)⟩,Z4092⟩,⟨⟨(R Z938 u20 20),Z5314,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2035,Z5818,Z2035,Z2035⟩,(R (R Z3235 u61 61) u64 64),(R Z4369 u93 93)⟩,⟨⟨(R u71 Z1171 71),(R Z5423 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z6999 u28 28) u92 92),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3498,Z4624⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z4992 u100 100),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1588,(R Z5559 u93 93),Z1588,Z1588⟩,⟨Z2664,(R (R Z7588 u28 28) u92 92),Z2664,Z2664⟩,Z3776⟩,⟨⟨(R u7 Z722 7),(R Z5233 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1839 u44 44),(R Z5681 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z2952 121),Z4203⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),(R Z5338 u93 93),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R u57 Z2100 57),Z5856,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3303 126),(R Z4415 u93 93)⟩,⟨⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5445 u100 100) u107 107),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2429,(R (R (R (R Z7072 u28 28) u74 74) u80 80) u92 92),Z2429,Z2429⟩,Z3566,Z4675⟩⟩,⟨⟨⟨(R (R Z436 u74 74) u75 75),(R Z5027 u107 107),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨Z1641,(R Z5590 u100 100),Z1641,Z1641⟩,⟨(R u84 Z2707 84),Z7658,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3841⟩,⟨⟨(R u1 Z821 1),(R Z5253 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u102 Z1957 102),(R Z5756 u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3022 57),Z4251⟩,⟨⟨(R u54 Z1089 54),(R Z5361 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2207,(R (R Z6562 u28 28) u92 92),Z2207,Z2207⟩,Z3372,Z4467⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5476 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7138 u74 74),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3615,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4952 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1461,(R (R Z5512 u93 93) u107 107),Z1461,Z1461⟩,⟨Z2560,Z7340,Z2560,Z2560⟩,Z3691⟩,⟨⟨(R Z649 u93 93),(R Z5196 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,Z5626,Z1712,Z1712⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z7756 u28 28) u92 92),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z4056⟩,⟨⟨(R u84 Z892 84),Z5291,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1997 7),(R Z5794 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3119 u92 92),Z4311⟩,⟨⟨(R u7 Z1139 7),Z5401,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2345 u125 125),(R (R Z6961 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3446,Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4972 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1557,(R Z5543 u93 93),Z1557,Z1557⟩,⟨Z2623,(R Z7459 u80 80),Z2623,Z2623⟩,Z3737⟩,⟨⟨(R (R Z701 u74 74) u80 80),Z5216,(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,⟨Z1779,(R Z5665 u100 100),Z1779,Z1779⟩,(R u120 (R Z2927 u118 118) 120),Z4100⟩,⟨⟨Z943,Z5319,Z943,Z943⟩,⟨(R (R (R Z2054 u8 8) u38 38) u56 56),Z5826,(R (R (R Z2054 u8 8) u38 38) u56 56),(R (R (R Z2054 u8 8) u38 38) u56 56)⟩,Z3257,(R Z4381 u93 93)⟩,⟨⟨Z1182,(R Z5429 u93 93),Z1182,Z1182⟩,⟨Z2404,Z7007,Z2404,Z2404⟩,Z3505,Z4643⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4996 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1600 u93 93),(R Z5566 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2669,(R (R Z7592 u28 28) u92 92),Z2669,Z2669⟩,Z3789⟩,⟨⟨(R u71 Z746 71),(R Z5238 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z5687 u100 100),Z1871,Z1871⟩,(R u121 Z2961 121),Z4215⟩,⟨⟨(R Z1046 u53 53),(R Z5343 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2126 121),Z6078,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3318,Z4429⟩,⟨⟨(R u57 Z1245 57),(R Z5449 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2437,(R (R Z7080 u74 74) u80 80),Z2437,Z2437⟩,Z3572,Z4688⟩⟩,⟨⟨⟨Z459,Z5031,Z459,Z459⟩,⟨(R Z1656 u80 80),(R Z5596 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u117 Z2761 117),(R (R Z7694 u28 28) u92 92),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3860⟩,⟨⟨(R u65 Z840 65),Z5269,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1965 102),Z5762,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u57 Z3032 57),(R Z4260 u93 93)⟩,⟨⟨Z1104,Z5375,Z1104,Z1104⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6899 u74 74),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3380,(R Z4489 u100 100)⟩,⟨⟨(R Z1336 u92 92),Z5482,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u108 Z2491 108),(R (R (R Z7217 u28 28) u75 75) u92 92),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3620,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4957 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5516 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u54 Z2572 54),(R (R Z7360 u28 28) u92 92),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3707⟩,⟨⟨Z653,Z5201,Z653,Z653⟩,⟨Z1728,Z5632,Z1728,Z1728⟩,⟨(R u120 Z2860 120),(R (R Z7766 u28 28) u92 92),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4071⟩,⟨⟨(R u84 Z901 84),Z5297,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2013 71),(R Z5800 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3205 126),Z4340⟩,⟨⟨(R u7 Z1146 7),Z5407,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2380 126),(R (R Z6972 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3452,(R Z4595 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z4979 u100 100),Z247,Z247⟩,⟨Z1566,(R Z5549 u93 93),Z1566,Z1566⟩,⟨Z2635,Z7510,Z2635,Z2635⟩,Z3757⟩,⟨⟨Z705,(R Z5222 u93 93),Z705,Z705⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z5671 u100 100),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,(R u57 Z2940 57),Z4116⟩,⟨⟨(R Z969 u67 67),Z5326,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u120 Z2064 120),Z5837,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R Z3261 u125 125),(R Z4393 u93 93)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R Z5434 u107 107),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨Z2408,Z7026,Z2408,Z2408⟩,Z3524,Z4648⟩⟩,⟨⟨⟨Z387,(R Z5012 u107 107),Z387,Z387⟩,⟨Z1604,(R Z5572 u93 93),Z1604,Z1604⟩,⟨(R u120 Z2693 120),Z7602,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3824⟩,⟨⟨Z768,Z5242,Z768,Z768⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5696 u100 100),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u126 (R u121 Z2992 121) 126),Z4224⟩,⟨⟨(R Z1070 u93 93),Z5347,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6410 u28 28) u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3322,Z4437⟩,⟨⟨(R u57 Z1254 57),Z5465,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2449 u107 107),(R Z7107 u74 74),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3589,Z4704⟩⟩,⟨⟨⟨(R Z514 u12 12),Z5037,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1663 1),Z5610,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7734 u28 28) u92 92),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3864⟩,⟨⟨(R u65 Z849 65),Z5275,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5769,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u121 Z3046 121),Z4275⟩,⟨⟨Z1110,(R Z5383 u107 107),Z1110,Z1110⟩,⟨Z2295,Z6923,Z2295,Z2295⟩,Z3386,(R Z4496 u100 100)⟩,⟨⟨Z1341,Z5488,Z1341,Z1341⟩,⟨(R u57 Z2509 57),(R (R (R Z7255 u28 28) u75 75) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4943 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1365 u28 28),Z5497,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7298 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3661⟩,⟨⟨Z620,Z5046,Z620,Z620⟩,⟨(R u65 Z1689 65),(R Z5617 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2842,(R (R Z7745 u28 28) u92 92),Z2842,Z2842⟩,Z3881⟩,⟨⟨Z869,(R Z5280 u107 107),Z869,Z869⟩,⟨(R u7 Z1986 7),Z5778,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3069 u107 107),Z4288⟩,⟨⟨(R Z1126 u118 118),Z5390,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z6936 u28 28) u80 80) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3422,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1545 126),(R (R Z5524 u93 93) u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2608 u118 118),(R (R (R Z7444 u28 28) u80 80) u92 92),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3715⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5208 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u102 Z1755 102),Z5641,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2910 120),Z7774,(R u120 Z2910 120),(R u120 Z2910 120)⟩,(R Z4088 u107 107)⟩,⟨⟨Z928,Z5306,Z928,Z928⟩,⟨(R u71 Z2022 71),(R Z5810 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3232 u61 61) u64 64),Z4363⟩,⟨⟨(R u71 Z1165 71),(R (R Z5419 u93 93) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2390 126),(R (R Z6995 u28 28) u92 92),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3470,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4985,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1584,(R (R Z5554 u93 93) u107 107),Z1584,Z1584⟩,⟨Z2661,(R (R Z7529 u28 28) u92 92),Z2661,Z2661⟩,Z3762⟩,⟨⟨(R u7 Z716 7),(R Z5228 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,(R (R Z5678 u100 100) u107 107),Z1821,Z1821⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4199 u93 93)⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),(R Z5333 u93 93),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u57 Z2095 57),Z5846,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3294 126),(R Z4400 u93 93)⟩,⟨⟨(R u84 Z1219 84),Z5441,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2418,(R Z7060 u74 74),Z2418,Z2418⟩,Z3550,Z4667⟩⟩,⟨⟨⟨(R u1 Z402 1),(R Z5022 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5586 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2701 84),(R (R Z7649 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3837⟩,⟨⟨Z811,(R Z5250 u100 100),Z811,Z811⟩,⟨(R u102 Z1952 102),(R Z5753 u107 107),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u57 Z3019 57),Z4247⟩,⟨⟨Z1082,(R Z5356 u100 100),Z1082,Z1082⟩,⟨(R Z2187 u74 74),(R (R Z6538 u28 28) u92 92),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3337,Z4451⟩,⟨⟨(R u121 Z1277 121),(R Z5473 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,(R (R (R Z7132 u28 28) u74 74) u92 92),Z2454,Z2454⟩,Z3611,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4947,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5508,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u121 Z2547 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨Z632,Z5193,Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z5623 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2850 u56 56),(R (R Z7752 u28 28) u92 92),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3886⟩,⟨⟨Z884,Z5286,Z884,Z884⟩,⟨(R u7 Z1993 7),(R Z5789 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4295⟩,⟨⟨(R u7 Z1132 7),Z5396,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R Z6944 u80 80),Z2336,Z2336⟩,Z3441,Z4565⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4969 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1554,(R (R Z5530 u93 93) u100 100),Z1554,Z1554⟩,⟨Z2616,(R (R (R Z7451 u28 28) u80 80) u92 92),Z2616,Z2616⟩,Z3722⟩,⟨⟨Z687,(R Z5213 u107 107),Z687,Z687⟩,⟨Z1768,Z5652,Z1768,Z1768⟩,⟨(R u120 Z2923 120),Z7789,(R u120 Z2923 120),(R u120 Z2923 120)⟩,Z4095⟩,⟨⟨(R Z940 u20 20),(R Z5315 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2051 u38 38) u56 56),Z5821,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,(R Z3237 u61 61),(R Z4371 u93 93)⟩,⟨⟨(R u71 Z1172 71),(R Z5424 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,(R (R Z7000 u28 28) u92 92),Z2401,Z2401⟩,Z3500,Z4627⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z4993 u100 100) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1589,(R Z5560 u93 93),Z1589,Z1589⟩,⟨Z2665,(R (R Z7589 u28 28) u92 92),Z2665,Z2665⟩,Z3784⟩,⟨⟨(R u7 Z723 7),(R Z5234 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z5682 u100 100),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,(R u121 Z2955 121),Z4204⟩,⟨⟨(R u84 (R u68 Z1015 68) 84),(R Z5339 u93 93),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R u121 Z2115 121),Z5862,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u120 Z3304 120) 126),(R Z4416 u93 93)⟩,⟨⟨(R u57 Z1239 57),(R Z5446 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2430,(R (R Z7073 u74 74) u80 80),Z2430,Z2430⟩,Z3568,Z4676⟩⟩,⟨⟨⟨Z446,(R Z5028 u107 107),Z446,Z446⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5591 u100 100),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z7685,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,Z3854⟩,⟨⟨(R u1 Z823 1),(R Z5256 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1959 102),(R Z5759 u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u57 Z3029 57),Z4252⟩,⟨⟨(R u54 Z1092 54),(R Z5362 u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2210 u44 44),(R (R (R Z6891 u28 28) u74 74) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3373,(R (R Z4477 u100 100) u107 107)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5479 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7142 u74 74),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3616,(R Z4928 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4953,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5513 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u54 Z2561 54),(R (R Z7353 u28 28) u92 92),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3692⟩,⟨⟨(R Z650 u93 93),Z5198,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1714,Z5627,Z1714,Z1714⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z7760 u28 28) u92 92),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z4059⟩,⟨⟨(R u84 Z894 84),Z5292,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2007 71),(R Z5795 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3200 126),Z4312⟩,⟨⟨(R u7 Z1141 7),Z5402,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2346 u125 125),Z6964,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3447,Z4587⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4973 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1558,(R Z5544 u93 93),Z1558,Z1558⟩,⟨Z2626,(R Z7486 u80 80),Z2626,Z2626⟩,Z3739⟩,⟨⟨(R Z702 u80 80),Z5217,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1787,(R Z5666 u100 100),Z1787,Z1787⟩,(R u120 (R Z2928 u118 118) 120),Z4103⟩,⟨⟨(R u84 Z945 84),Z5320,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5827,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,(R Z3258 u125 125),(R Z4383 u93 93)⟩,⟨⟨Z1184,(R Z5430 u93 93),Z1184,Z1184⟩,⟨Z2405,Z7016,Z2405,Z2405⟩,Z3519,Z4644⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4997 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1601 u93 93),(R Z5567 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2674,(R (R Z7594 u28 28) u92 92),Z2674,Z2674⟩,Z3799⟩,⟨⟨(R u71 Z751 71),Z5239,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5688 u100 100),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z2962 121),Z4216⟩,⟨⟨(R Z1049 u53 53),Z5344,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2128 121),(R Z6146 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3319,Z4431⟩,⟨⟨(R u57 Z1248 57),(R Z5452 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2441,(R Z7083 u74 74),Z2441,Z2441⟩,Z3574,Z4691⟩⟩,⟨⟨⟨Z460,Z5034,Z460,Z460⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5597 u100 100),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7695 u28 28) u92 92),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3861⟩,⟨⟨(R u65 Z843 65),Z5270,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1968 102),Z5766,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u57 Z3033 57),Z4263⟩,⟨⟨Z1105,Z5376,Z1105,Z1105⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6919,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3382,(R Z4491 u100 100)⟩,⟨⟨(R (R Z1337 u74 74) u92 92),Z5483,(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u108 Z2497 108),(R Z7225 u75 75),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3633,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4958,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u126 Z1539 126),(R Z5519 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2573 54),Z7395,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3708⟩,⟨⟨Z654,Z5202,Z654,Z654⟩,⟨(R Z1734 u38 38),Z5633,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2862 117),(R (R Z7768 u28 28) u92 92),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4073 u100 100)⟩,⟨⟨(R u84 Z903 84),Z5298,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2016 71),(R Z5802 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3209 126),Z4343⟩,⟨⟨(R u7 Z1148 7),Z5410,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6976,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3454,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4981,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1568,(R Z5550 u93 93),Z1568,Z1568⟩,⟨Z2637,(R (R Z7512 u28 28) u92 92),Z2637,Z2637⟩,Z3758⟩,⟨⟨(R u7 Z707 7),(R (R Z5223 u93 93) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R Z5672 u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u57 Z2941 57),Z4120⟩,⟨⟨(R u84 Z997 84),(R Z5327 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5838,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,(R Z3263 u125 125),(R Z4395 u93 93)⟩,⟨⟨(R u84 Z1209 84),Z5435,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2409,Z7034,Z2409,Z2409⟩,Z3525,Z4649⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5014,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1605 u93 93),(R Z5575 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2694,Z7630,Z2694,Z2694⟩,Z3825⟩,⟨⟨Z774,Z5245,Z774,Z774⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5697 u100 100),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u126 (R u121 Z2996 121) 126),Z4227⟩,⟨⟨Z1076,Z5350,Z1076,Z1076⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6446,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3323,Z4443⟩,⟨⟨(R u121 Z1265 121),Z5466,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2450 u107 107),(R (R (R Z7118 u28 28) u74 74) u92 92),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3591,Z4707⟩⟩,⟨⟨⟨(R Z515 u12 12),Z5040,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1666 1),Z5611,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7736 u28 28) u92 92),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3866⟩,⟨⟨(R u65 Z854 65),Z5276,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5772,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,(R u121 Z3048 121),(R Z4279 u107 107)⟩,⟨⟨Z1116,(R Z5384 u107 107),Z1116,Z1116⟩,⟨Z2310,Z6924,Z2310,Z2310⟩,Z3388,(R Z4507 u100 100)⟩,⟨⟨Z1358,Z5489,Z1358,Z1358⟩,⟨(R u57 Z2515 57),(R Z7258 u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3645,(R Z4938 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26259 ok26259)
