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
private def s32361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85770967138332) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 864785694508711980) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 1103469879702585366) (lf 1597507) (lf 1597507)) (node (lf 17248936169) (lf 828747003763834900) (lf 17248936169) (lf 17248936169))) (node (node (lf 106507) (lf 864791188308672523) (lf 106507) (lf 106507)) (node (lf 1044936280432230564) (lf 981883682867068980) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14832722061) (lf 1103512764146368586) (lf 14832722061) (lf 14832722061)) (node (lf 140204310257855) (lf 6125039690877872898070) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161240211) (lf 119856096542810) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 139646433132602) (lf 1450159) (lf 1450159)) (node (lf 1794139) (lf 8191075019440519381000) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 6125057710773940551712) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 864776895999770652) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288719541) (lf 126450683084884) (lf 106115288719541) (lf 106115288719541)) (node (lf 1099004218327990436) (lf 5903624713299868942348) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 8560181054193896308774) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204357) (lf 1035913683047514123) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 9371927868729675431980) (lf 11611185315) (lf 11611185315)) (node (lf 11953940559313576148996) (lf 1103496268653133856) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 679987) (lf 7674593213570546450452) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 125353654517818) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020251173) (lf 1026920777309962294) (lf 3020251173) (lf 3020251173)) (node (lf 6375989323) (lf 7674476113383164837896) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 8560036930209727168534) (lf 3260675) (lf 3260675))) (node (node (lf 810733704834072708) (lf 1144039659006836836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959873587) (lf 1035933474257174592) (lf 3959873587) (lf 3959873587)) (node (lf 1810589) (lf 7674593206973476683784) (lf 1810589) (lf 1810589)) (node (lf 3309867) (lf 8560054950105794822176) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 1026906483659014172) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 9371981937213971415130) (lf 12953559213) (lf 12953559213)) (node (lf 127008828350631) (lf 6051207673089068548108) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 882809992917844030) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 94567060471852) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 819754096281436212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 134702523875376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523817079) (lf 1044936278552674324) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 105561169854475) (lf 1302667) (lf 1302667)) (node (lf 846773498580123788) (lf 1026920777310175286) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412361) (lf 8781316786604770230280) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195149) (lf 7674728322658879438870) (lf 3195149) (lf 3195149))) (node (node (lf 1237129) (lf 9371720694350722990108) (lf 1237129) (lf 1237129)) (node (lf 99517816152213) (lf 1144019866924875840) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114587295) (lf 882806691161735176) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 7453376406470775062560) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 9371981903129110954012) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372719) (lf 1103469878763061256) (lf 106115691372719) (lf 106115691372719)) (node (lf 15638257893) (lf 7453205258689818394636) (lf 15638257893) (lf 15638257893)) (node (lf 3244399) (lf 1044949475108126800) (lf 3244399) (lf 3244399)))) (node (node (node (lf 73735) (lf 981883683873701940) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 864790092555223092) (lf 11879637129) (lf 11879637129)) (node (lf 12175256455500754599946) (lf 1103490773108179006) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105589) (lf 8781559987581718446100) (lf 2105589) (lf 2105589))) (node (node (lf 14026940553) (lf 6443139079) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 105558753935418) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647172) (lf 6125012661583527231496) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227927) (lf 828752501724708890) (lf 3227927) (lf 3227927))) (node (node (lf 87421711769747) (lf 8043600157037493141532) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091763) (lf 125351037239368) (lf 105015777091763) (lf 105015777091763)) (node (lf 1859779) (lf 8191237149027105013768) (lf 1859779) (lf 1859779)) (node (lf 3195205) (lf 828759099599880230) (lf 3195205) (lf 3195205))) (node (node (lf 12953329823) (lf 8043600165833586163756) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028256) (lf 1103469879031496716) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826438291503) (lf 7453376395475658784780) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539321) (lf 8560226107782356140102) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548869) (lf 85770967253020) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 94564443029548) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 1103490770423824406) (lf 5570617411) (lf 5570617411)) (node (lf 16040730801) (lf 7305631310497920057364) (lf 16040730801) (lf 16040730801))) (node (node (lf 1155211) (lf 1026920779927552054) (lf 1155211) (lf 1155211)) (node (lf 1044936280432214152) (lf 98964100350004) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14832672909) (lf 1103512766159634536) (lf 14832672909) (lf 14832672909)) (node (lf 1153061708849987774) (lf 7305631311597431685142) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 29139004465157) (lf 126452897726560) (lf 29139004465157) (lf 29139004465157)) (node (lf 1450157) (lf 125351037239354) (lf 1450157) (lf 1450157)) (node (lf 1558297154224209946) (lf 828752500516749320) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 7231862355198526914592) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682651) (lf 8486367050803601473564) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515703) (lf 125352379449428) (lf 1515703) (lf 1515703)) (node (lf 61029942616103) (lf 6493920523659648335884) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 7231979454286396899370) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 810742494416699403) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 9371972904725949218860) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 134702523777060) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 7305676346494193844244) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 105562176553024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 8043645207327418089526) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 5682263782215928414216) (lf 7449862223) (lf 7449862223)) (node (lf 3326211) (lf 7305703369191469744150) (lf 3326211) (lf 3326211))) (node (node (lf 1252030384766599174) (lf 1144040757645852683) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12148170915) (lf 105559559405632) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034719) (lf 7305676339897124077576) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211569) (lf 855785095008075808) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 981870487116922908) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 1144039658134208608) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266394310) (lf 7674521151578461880332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408225) (lf 936856486981271620) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 94567060668460) (lf 2483200005) (lf 2483200005)) (node (lf 12282290339) (lf 98961684119604) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874311) (lf 1103496269726875696) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523800631) (lf 7305793440084505690132) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 119855827861576) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 8412697182392592056374) (lf 3288719403) (lf 3288719403)) (node (lf 1513262256791076936) (lf 6124994647185017716744) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 3326221) (lf 8191246163922941165590) (lf 3326221) (lf 3326221))) (node (node (lf 1220745) (lf 810733699665920028) (lf 1220745) (lf 1220745)) (node (lf 9002839869819446395028) (lf 1035933475465379904) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 193520556818464) (lf 999900281473581064) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522875) (lf 7674755349754201849888) (lf 3522875) (lf 3522875))) (node (node (lf 14966841503) (lf 7084360466799689891884) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117023) (lf 1103478674856214536) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040878283) (lf 828753600296828940) (lf 16040878283) (lf 16040878283)) (node (lf 3482023) (lf 7674728344649111994430) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 98962489376779) (lf 1122439) (lf 1122439)) (node (lf 15637733513) (lf 98962489540660) (lf 15637733513) (lf 15637733513)) (node (lf 14698537163) (lf 1103496271069052996) (lf 14698537163) (lf 14698537163)) (node (lf 2007229) (lf 8560289130689348747284) (lf 2007229) (lf 2007229))) (node (node (lf 7674638256168252833928) (lf 125351037140999) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 5637734458) (lf 16040452267) (lf 16040452267)) (node (lf 1827027) (lf 7453178234893030866952) (lf 1827027) (lf 1827027)) (node (lf 3162395) (lf 828755800259641370) (lf 3162395) (lf 3162395))) (node (node (lf 711654513434574986) (lf 819740902141902876) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 101717107859607) (lf 1035953265466703944) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806341) (lf 7674737322161552801800) (lf 6778806341) (lf 6778806341)) (node (lf 3260743) (lf 891813892429758502) (lf 3260743) (lf 3260743))) (node (node (lf 12953329809) (lf 9371765739143089799212) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421857) (lf 1103492968776024076) (lf 106115691421857) (lf 106115691421857)) (node (lf 13503584176538181550126) (lf 5682272796012252938260) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359103)))) (node (node (node (node (lf 286731) (lf 981870486713761799) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1144008871808401452) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1103509462121775126) (lf 14161584323) (lf 14161584323)) (node (lf 140753462165712) (lf 8781370836397368541204) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1155085) (lf 9060286522) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 9371972909123995729972) (lf 11745468587) (lf 11745468587)) (node (lf 120959836651660) (lf 5903588682303826657288) (lf 120959836651660) (lf 120959836651660)) (node (lf 17249067201) (lf 6125057705276382412822) (lf 17249067201) (lf 17249067201))) (node (node (lf 10182836931262867980292) (lf 1035953267681312868) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 125352379449402) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 7674584199774221926408) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 6494001599448057430048) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638221) (lf 981870486714122268) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581241) (lf 1026940568519573594) (lf 1581241) (lf 1581241)) (node (lf 108203214755541699262988326) (lf 7305577262904345001996) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 8781541985277836836906) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 864785695783780396) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 819754092120686644) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 1103503965503078436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 7453277320681902964756) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 105562445086784) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 100061195862070) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 828743704423596040) (lf 16040730831) (lf 16040730831)) (node (lf 3383707) (lf 936849887629803542) (lf 3383707) (lf 3383707))) (node (node (lf 12282224791) (lf 7084324429206577840156) (lf 12282224791) (lf 12282224791)) (node (lf 819754100241744018) (lf 1144019866924777536) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12913288357932668928030) (lf 7010555456314998652936) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391797) (lf 1044936279357980704) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 1026906483659112476) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 1035953266674679908) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076870068535266164902) (lf 828747003226963980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539297) (lf 909835988728627270) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221568645) (lf 1144008872681259052) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 1035926877187293236) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 134702926594110) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114783927) (lf 8781532965983954173972) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695919) (lf 126450682888199) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 100063611977782) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 7231799291609604079624) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 8560226081394077073430) (lf 3260687) (lf 3260687))) (node (node (lf 1515657) (lf 8412526031313100505116) (lf 1515657) (lf 1515657)) (node (lf 30239992635415) (lf 125351037141064) (lf 30239992635415) (lf 30239992635415)) (node (lf 6913040483) (lf 7305766411889671651336) (lf 6913040483) (lf 6913040483)) (node (lf 3326271) (lf 7305676355290286866468) (lf 3326271) (lf 3326271))) (node (node (lf 53330676293663) (lf 810742497369554988) (lf 53330676293663) (lf 53330676293663)) (node (lf 1144019871287656622) (lf 1103490769484300296) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15973761226) (lf 882806691430170636) (lf 15973761226) (lf 15973761226)) (node (lf 3506547) (lf 8560181067388035842110) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122313) (lf 1035926877187244043) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 981883680853753908) (lf 12416491657) (lf 12416491657)) (node (lf 1794251) (lf 1103492972668338246) (lf 1794251) (lf 1794251)) (node (lf 69826438225983) (lf 7010456384819777716246) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 8053751819) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 126450682888250) (lf 1450033) (lf 1450033)) (node (lf 1826967) (lf 6125039683181291503624) (lf 1826967) (lf 1826967)) (node (lf 3293467) (lf 891813891624452122) (lf 3293467) (lf 3293467))) (node (node (lf 981871590588432522) (lf 85767544586268) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 135802505322663) (lf 1144040757645852744) (lf 135802505322663) (lf 135802505322663)) (node (lf 57731139018789) (lf 7674755336560062316552) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 1044936279760633894) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 981879282807029804) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 1103469879568367636) (lf 106115691323553) (lf 106115691323553)) (node (lf 1958063) (lf 7305586274501646270484) (lf 1958063) (lf 1958063)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 1026906483658555399) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 94566053740588) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235342531) (lf 1103478676466827296) (lf 15235342531) (lf 15235342531)) (node (lf 140753059315888) (lf 828753600833699860) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 1206988891270258698) (lf 119852807700491) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1417261) (lf 100060390441014) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 828739306377019400) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626131) (lf 125352379449355) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 105558754000960) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 7010510420318724866056) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326247) (lf 7674593220167616217120) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939732) (lf 85769960620060) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371814629402) (lf 8486529214475047567450) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135805324288199) (lf 8559955859918876213260) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440987) (lf 1044936280431722544) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 94563637493771) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 8043600170231632674868) (lf 1368103) (lf 1368103)) (node (lf 13893165251) (lf 1103490771497566246) (lf 13893165251) (lf 13893165251)) (node (lf 1108019663920054450) (lf 882806691967041556) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187975) (lf 1035933476472012864) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 100063611781174) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 7453151213295266594824) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 7674701301061115166742) (lf 3260681) (lf 3260681))) (node (node (lf 12282224791) (lf 774704904257503260) (lf 12282224791) (lf 12282224791)) (node (lf 1387137825643986964) (lf 9371927879724791709760) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967070879) (lf 7674638242969750470664) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 7453367399271520305184) (lf 3359031) (lf 3359031))) (node (node (lf 10805829783) (lf 8486529180390187106332) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 1103458883646619656) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498697) (lf 6493974566855176880140) (lf 57731273498697) (lf 57731273498697)) (node (lf 3228009) (lf 1071965575314260038) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074183301) (lf 864790093830291508) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 864790090139303988) (lf 12416508069) (lf 12416508069)) (node (lf 12101532526851584983048) (lf 134704134553680) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 206716307161192) (lf 8560181044298291658772) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879456909) (lf 9329115208) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 1035927977907241014) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 8191029983444245594120) (lf 1728659) (lf 1728659)) (node (lf 3195157) (lf 828750302701420570) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 819740897981153308) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544503578662) (lf 119853210615880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 8781505937789120135176) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 936849888569327652) (lf 3440961) (lf 3440961))) (node (node (lf 10625756967207516225564) (lf 819749694074175532) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1144019320927797406) (lf 1103509461182251016) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 827437) (lf 1044936278015803404) (lf 827437) (lf 827437)) (node (lf 3424633) (lf 8560181070686570725444) (lf 3424633) (lf 3424633)))) (node (node (node (lf 145140366778374) (lf 1144013269854748679) (lf 145140366778374) (lf 145140366778374)) (node (lf 15637881009) (lf 1144013269855010868) (lf 15637881009) (lf 15637881009)) (node (lf 14832771275) (lf 1103512763877933126) (lf 14832771275) (lf 14832771275)) (node (lf 1720444884026638398) (lf 7674539171474529533974) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161191059) (lf 119856096346202) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430828) (lf 6443139130) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14161600663) (lf 7231844327605877866504) (lf 14161600663) (lf 14161600663)) (node (lf 3490077) (lf 7305793443383040573466) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 1035913683047759900) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 1035947767908483156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 125909316706469) (lf 8560289124092278980616) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 8560145025396877279270) (lf 3244363) (lf 3244363))) (node (node (lf 6644097059) (lf 864785691287486508) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595545760) (lf 1103490770289606676) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17114718383) (lf 8559964871516177481748) (lf 17114718383) (lf 17114718383)) (lf 9060483083))))) (node (node (node (node (node (lf 90117) (lf 85765799510027) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 9371810775139363586092) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 1103478675795738646) (lf 4765294659) (lf 4765294659)) (node (lf 16040927441) (lf 6125039689778361270292) (lf 16040927441) (lf 16040927441))) (node (node (lf 221195) (lf 100064618414134) (lf 221195) (lf 221195)) (node (lf 1044931881714614408) (lf 9371927873127721943092) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14832771269) (lf 1103509466014089296) (lf 14832771269) (lf 14832771269)) (node (lf 140203773386943) (lf 6493974572352735019030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7748434236364146507923) (lf 125351037239303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 119853210615866) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 8560009900915381501960) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 6493992592248802672672) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305586188) (lf 8043645193033766928412) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12416639157) (lf 8053850196) (lf 12416639157) (lf 12416639157)) (node (lf 1099005867796758692) (lf 6051198665889813790732) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211601) (lf 8781541983078813581350) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597573) (lf 85770967646236) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 94566053838892) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 1103503965234642976) (lf 15369543875) (lf 15369543875)) (node (lf 1666396739890462770) (lf 8560036929110215540756) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537246853) (lf 126450682773515) (lf 10537246853) (lf 10537246853)) (node (lf 26941055082509) (lf 100063611666486) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8559919828922833928200) (lf 7449731147) (lf 7449731147)) (node (lf 3285391) (lf 7231889371298733047830) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 126452897874022) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 105561169920064) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 8560036922513145774088) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 7231916398394055458848) (lf 3326251) (lf 3326251))) (node (node (lf 2214846491) (lf 1035913683047972892) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 1144034160576233562) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941351) (lf 6124994649384040972300) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 891817192172601406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 94567328907308) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 9371765743541136310324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1103489672657010736) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147495) (lf 1071957876316946452) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 1144019866924613643) (lf 1433739) (lf 1433739)) (node (lf 846771849111306380) (lf 100063611879478) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791076936) (lf 5682272789415183171592) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 3244301) (lf 8560172038198548529174) (lf 3244301) (lf 3244301))) (node (node (lf 1515671) (lf 6715425576528734748700) (lf 1515671) (lf 1515671)) (node (lf 103915996881045) (lf 8486529200181396406336) (lf 103915996881045) (lf 103915996881045)) (node (lf 1144036915530023070) (lf 891813890416492552) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391803) (lf 7674737335355692335136) (lf 3391803) (lf 3391803))) (node (node (lf 14966579355) (lf 1144000075715772444) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 1103472077786349576) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638257893) (lf 7674566187574735667212) (lf 15638257893) (lf 15638257893)) (node (lf 3285391) (lf 1044957171689521246) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 981883680853491723) (lf 188423) (lf 188423)) (node (lf 15637815463) (lf 9371810779537410097204) (lf 15637815463) (lf 15637815463)) (node (lf 1486230763019452426) (lf 1103496270666399806) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2105565) (lf 8191291198819703324692) (lf 2105565) (lf 2105565))) (node (node (lf 11879587985) (lf 9060483156) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 105559559241786) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647124) (lf 828747002958528520) (lf 186922681647124) (lf 186922681647124)) (node (lf 3277079) (lf 7305649328194964455450) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 819740900531290140) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107957927) (lf 126450683084872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859747) (lf 8560172030501967134728) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 7305703377987562766374) (lf 3162439) (lf 3162439))) (node (node (lf 10805813393) (lf 819749696624312364) (lf 10805813393) (lf 10805813393)) (node (lf 1441187619047604256) (lf 134702523580428) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1648386740300070958) (lf 8560181039900245147660) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3187075) (lf 8560289158177139441734) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286727) (lf 85770967351324) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 1026915279751938092) (lf 12013887651) (lf 12013887651)) (node (lf 6644359235) (lf 1103492969447112726) (lf 6644359235) (lf 6644359235)) (node (lf 17248886993) (lf 7453205263087864905748) (lf 17248886993) (lf 17248886993))) (node (node (lf 1269899) (lf 1035927976698888203) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 1144013269855109172) (lf 1400875) (lf 1400875)) (node (lf 120960239354052) (lf 5460866824533992112136) (lf 120960239354052) (lf 120960239354052)) (node (lf 1153061708313116862) (lf 7674566193072293806102) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 46731190509573) (lf 126450683084811) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751766673) (lf 126450683084858) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 7010501413119470108680) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 7305649331493499338784) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 864776898415689756) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 1144039658134208596) (lf 12953526453) (lf 12953526453)) (node (lf 57731273252903) (lf 828743704692031500) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 7305766430581369323562) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 819749699509993516) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 1035922480349102124) (lf 15369347237) (lf 15369347237)) (node (lf 56629748359235) (lf 1103489671851704356) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007219) (lf 7674611227969055965204) (lf 2007219) (lf 2007219))) (node (node (lf 253963) (lf 105558753935367) (lf 253963) (lf 253963)) (node (lf 11068262641749675245580) (lf 864791190456238134) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 5903624711100845686792) (lf 14027448523) (lf 14027448523)) (node (lf 3449251) (lf 7674638250666331865110) (lf 3449251) (lf 3449251))) (node (node (lf 1252030385236402182) (lf 6641602571436743295004) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12148170899) (lf 1026926274868314176) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701903) (lf 7453250292487068925960) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244337) (lf 882806692772347936) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 8412697168098940895260) (lf 2080595991) (lf 2080595991)) (node (lf 864795044384964764) (lf 126451891093600) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9076870068535266394278) (lf 8559964867118130970636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440993) (lf 999906881764573252) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 94566053412875) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 981883680853540916) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 1103503966308384816) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 7453367392674450538516) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 9060483144) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 981884782378696758) (lf 3288719399) (lf 3288719399)) (node (lf 1712335) (lf 6272568599774962565128) (lf 1712335) (lf 1712335)) (node (lf 3162383) (lf 8560181045397803286550) (lf 3162383) (lf 3162383))) (node (node (lf 1515669) (lf 810733700471226396) (lf 1515669) (lf 1515669)) (node (lf 9002857884217955877012) (lf 1144019866925072448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1585320401457250336) (lf 1044936277747367944) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244351) (lf 8560226086891635212320) (lf 3244351) (lf 3244351))) (node (node (lf 1318945) (lf 810742495758942252) (lf 1318945) (lf 1318945)) (node (lf 140200551833775) (lf 134702523547656) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040878251) (lf 7305658327697637818380) (lf 16040878251) (lf 16040878251)) (node (lf 3359091) (lf 8191237178713918963774) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1237127) (lf 98965375418420) (lf 1237127) (lf 1237127)) (node (lf 12416589989) (lf 1026919677798449204) (lf 12416589989) (lf 12416589989)) (node (lf 1695947) (lf 1103503967650562116) (lf 1695947) (lf 1695947)) (node (lf 1810621) (lf 8781695095570539806740) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 125351037141003) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 119852807815226) (lf 12819226791) (lf 12819226791)) (node (lf 1728711) (lf 7674539163777948139528) (lf 1728711) (lf 1728711)) (node (lf 3195163) (lf 7305676349792728727578) (lf 3195163) (lf 3195163))) (node (node (lf 8043492070650799079562) (lf 9371765730346996776988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802102669479) (lf 125352379449416) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778806309) (lf 8191246156226359771144) (lf 6778806309) (lf 6778806309)) (node (lf 3293511) (lf 909828290939273254) (lf 3293511) (lf 3293511))) (node (node (lf 864779649745649808) (lf 864785690750566444) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389105) (lf 1103496267310956556) (lf 106115691389105) (lf 106115691389105)) (node (lf 1958119) (lf 5903633724897170210836) (lf 1958119) (lf 1958119)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 981870486713761803) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 981879282807242796) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 1103512760656707606) (lf 15235326147) (lf 15235326147)) (node (lf 140753462165680) (lf 7305649324896429572116) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 9887652997285959254020) (lf 9328721978) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11611234467) (lf 1035926878395613236) (lf 11611234467) (lf 11611234467)) (node (lf 120960239304844) (lf 6124949611188743929864) (lf 120960239304844) (lf 120960239304844)) (node (lf 2105537) (lf 7231862349700968775702) (lf 2105537) (lf 2105537))) (node (node (lf 10182981046450943836164) (lf 1035953265466703883) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581233) (lf 1144039658134208570) (lf 1581233) (lf 1581233)) (node (lf 999920078253867210) (lf 8560027915313891016712) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227943) (lf 828753601639006240) (lf 3227943) (lf 3227943))) (node (node (lf 103914386137229) (lf 85768350007324) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576115739) (lf 1035947767908532314) (lf 34638576115739) (lf 34638576115739)) (node (lf 128108608643271) (lf 7453151215494289850380) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539285) (lf 882806693846089776) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 94567060275244) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 7084369478396991160372) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 1103509463061299236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859795) (lf 7674638249566820237332) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 105562176749632) (lf 647215) (lf 647215)) (node (lf 103915460059301) (lf 981884780365283382) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 7010429355525432049672) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 1044936278686892054) (lf 3178761) (lf 3178761))) (node (node (lf 1302679) (lf 774704902646890524) (lf 1302679) (lf 1302679)) (node (lf 1482805) (lf 981890278326222912) (lf 1482805) (lf 1482805)) (node (lf 12913288357382577569822) (lf 7231916385199915925512) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424565) (lf 7305766425083811184672) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 1035913683048071196) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244511) (lf 9371981942711529554020) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076870067985174806694) (lf 7305604284502109274124) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 936857586492899398) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 819754091852234763) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 98964100038708) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 134703329247300) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023655) (lf 7453376399873705295892) (lf 2023655) (lf 2023655))) (node (node (lf 7600842271574581133446) (lf 126452897726536) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 8486529194683838267446) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 7305586267904576503816) (lf 5704933443) (lf 5704933443)) (node (lf 3293455) (lf 8781695096670051434518) (lf 3293455) (lf 3293455))) (node (node (lf 828750302433935496) (lf 8486313007608072929308) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638307581975) (lf 126450682986568) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 7453340364479616499720) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 8412526040109193527340) (lf 53330676293661) (lf 53330676293661)) (node (lf 1144019871287656606) (lf 1103492968507588616) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15973761194) (lf 891813890684928012) (lf 15973761194) (lf 15973761194)) (node (lf 3252619) (lf 8560226103384309628990) (lf 3252619) (lf 3252619)))) (node (node (node (lf 145136138895364) (lf 98965107179572) (lf 145136138895364) (lf 145136138895364)) (node (lf 15637880997) (lf 98962489638964) (lf 15637880997) (lf 15637880997)) (node (lf 14698537163) (lf 1103496271203270726) (lf 14698537163) (lf 14698537163)) (node (lf 1720444884563640414) (lf 7231817313704694988822) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659219) (lf 9329115220) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 8053653562) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023623) (lf 6493974564656153624584) (lf 2023623) (lf 2023623)) (node (lf 3375389) (lf 909828290133966874) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 981870486714007580) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 139646433427528) (lf 135802505322647) (lf 135802505322647)) (node (lf 6778560549) (lf 8560199052099731406856) (lf 6778560549) (lf 6778560549)) (node (lf 3490121) (lf 1071957877524906022) (lf 3490121) (lf 3490121))) (node (node (lf 6644080675) (lf 94564442914860) (lf 6644080675) (lf 6644080675)) (node (lf 141300197744801) (lf 1103478675661520916) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114718439) (lf 7453160227091591118868) (lf 17114718439) (lf 17114718439)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906486007955484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1144008871808499756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 134702523744288) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 7231871355800711905300) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 9328918586) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 100061195747382) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7231754255613330292744) (lf 6376005711) (lf 6376005711)) (node (lf 3219847) (lf 7231871356900223533078) (lf 3219847) (lf 3219847))) (node (node (lf 10537312389) (lf 125353654681700) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 981890277923422272) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 7231871349203642138632) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 8560036935707285307424) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615939724) (lf 1144000075715379228) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814563866) (lf 1026940569861783642) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128108608413863) (lf 8781316788803793485836) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 8560145030894435418160) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 94567328809004) (lf 872488965) (lf 872488965)) (node (lf 30239724199971) (lf 819754094670823476) (lf 30239724199971) (lf 30239724199971)) (node (lf 127007486173379) (lf 1103496269055787046) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007269) (lf 891813891221798932) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 1035933474257109003) (lf 1302673) (lf 1302673)) (node (lf 103915460010125) (lf 1144014369366540342) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 7674512142180183867400) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 8191210135125922136086) (lf 3293449) (lf 3293449))) (node (node (lf 1237141) (lf 8412490002516081475612) (lf 1237141) (lf 1237141)) (node (lf 169328347742228) (lf 1026926274868412480) (lf 169328347742228) (lf 169328347742228)) (node (lf 140202699612367) (lf 8560081958509419560968) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408183) (lf 7674728328156437577760) (lf 3408183) (lf 3408183))) (node (node (lf 12819112095) (lf 1026906485001322524) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 1103463281693196296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500755017) (lf 828750301761896460) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195245) (lf 936859785516154954) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221666949) (lf 98965106786356) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 8043645206227906461748) (lf 11208532105) (lf 11208532105)) (node (lf 12101532530700077023240) (lf 134705074077790) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 206716307161192) (lf 8781541973183208931348) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14026940557) (lf 139647037456456) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 9371981917422762115126) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 8559964864919107715080) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 7231844337501482516506) (lf 3227925) (lf 3227925))) (node (node (lf 85231410240267290920763402) (lf 7084369465202851627036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512784544503578646) (lf 1026940568519524424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892579) (lf 7305793433487435923464) (lf 1892579) (lf 1892579)) (node (lf 3506497) (lf 1044936279626416164) (lf 3506497) (lf 3506497))) (node (node (lf 1297089473536073758) (lf 7084369473998944649260) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1581121) (lf 1103512759717183496) (lf 1581121) (lf 1581121)) (node (lf 24428445740) (lf 8560145011103226118156) (lf 24428445740) (lf 24428445740)) (node (lf 3449251) (lf 8781541999571487998020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122437) (lf 1144013269854748683) (lf 1122437) (lf 1122437)) (node (lf 15637815433) (lf 981883681256456244) (lf 15637815433) (lf 15637815433)) (node (lf 14027415693) (lf 1103496271471706186) (lf 14027415693) (lf 14027415693)) (node (lf 141304358887615) (lf 8191048005539336503318) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10403111059) (lf 1026940568519524363) (lf 10403111059) (lf 10403111059)) (node (lf 167130062790702) (lf 125351037141050) (lf 167130062790702) (lf 167130062790702)) (node (lf 16577716423) (lf 7305631303900850290696) (lf 16577716423) (lf 16577716423)) (node (lf 3522845) (lf 7453376403172240179226) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 85769960505372) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 119854821228628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108474179749) (lf 8781695088973470040072) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260747) (lf 7305793449980110340134) (lf 3260747) (lf 3260747))) (node (node (lf 3422904355) (lf 864785692092792876) (lf 3422904355) (lf 3422904355)) (node (lf 9445602264933595480224) (lf 1103492969312894996) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17114718439) (lf 8781325800401094754324) (lf 17114718439) (lf 17114718439)) (lf 126452897726475))))) (node (node (node (node (node (lf 155653) (lf 85771235573788) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 94563637723180) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 134702523662358) (lf 5033730115) (lf 5033730115)) (node (lf 16040927409) (lf 6493974571253223391252) (lf 16040927409) (lf 16040927409))) (node (node (lf 352267) (lf 100064618610742) (lf 352267) (lf 352267)) (node (lf 1044936279761125512) (lf 1026919677798645812) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027366541) (lf 1103509466953613406) (lf 14027366541) (lf 14027366541)) (node (lf 1153061708850118878) (lf 828750302432985110) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1220629) (lf 125353386082400) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 1026940568519524410) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275530) (lf 8781370829800298774536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326241) (lf 828752502127362080) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397517) (lf 864776896805077020) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 139646433230932) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 6124985642184786214924) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 8781559997477323096102) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 85769960259595) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 1144008871808598060) (lf 15369281699) (lf 15369281699)) (node (lf 15369543813) (lf 1103509462792863776) (lf 15369543813) (lf 15369543813)) (node (lf 2023669) (lf 8781397857995132813332) (lf 2023669) (lf 2023669))) (node (node (lf 11610988677) (lf 8053538827) (lf 11610988677) (lf 11610988677)) (node (lf 3288703013) (lf 864791188845625398) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 8781280757807751200776) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 828759098526138390) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856606773254) (lf 126451891093515) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840787) (lf 1144019866924679232) (lf 3959840787) (lf 3959840787)) (node (lf 53332690034767) (lf 8781397851398063046664) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391789) (lf 7305703374689027883040) (lf 3391789) (lf 3391789))) (node (node (lf 2214846487) (lf 85769960718364) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 1035953265466703968) (lf 12685058221) (lf 12685058221)) (node (lf 131407143297191) (lf 7231799293808627335180) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 1044939579503476798) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 1035922481355735084) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 864790088797077556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 1103490772168654896) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147447) (lf 7305766418486741418004) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 5637734407) (lf 1695883) (lf 1695883)) (node (lf 846773498580074636) (lf 1144014369366638646) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184723389923400) (lf 5903633718300100444168) (lf 184723389923400) (lf 184723389923400)) (node (lf 3260685) (lf 8781532967083465801750) (lf 3260685) (lf 3260685))) (node (node (lf 10805747849) (lf 810733698726395932) (lf 10805747849) (lf 10805747849)) (node (lf 9002857885867424759972) (lf 1026926276210622528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332689952801) (lf 909828288926007304) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 8191246169420499304480) (lf 3440955) (lf 3440955))) (node (node (lf 12819095703) (lf 6715425585324827770924) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117047) (lf 1103473177297993736) (lf 140200686117047) (lf 140200686117047)) (node (lf 1908967) (lf 8560009903114404757516) (lf 1908967) (lf 1908967)) (node (lf 3309935) (lf 1071984267011932264) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 981883684142137396) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 98961684234292) (lf 12416508041) (lf 12416508041)) (node (lf 1486237360089219082) (lf 1103509464806129726) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 2105533) (lf 8560226080294565445652) (lf 2105533) (lf 2105533))) (node (node (lf 14027071633) (lf 6443139083) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1026926274868150330) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 7231817306008113594376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293463) (lf 828753601236353050) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 8412535038512355262492) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 8053850184) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 8781532959386884407304) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591))) (node (node (lf 12953329821) (lf 8412535047308448284716) (lf 12953329821) (lf 12953329821)) (node (lf 175926222913568) (lf 1103489670241091596) (lf 175926222913568) (lf 175926222913568)) (node (lf 1648378493358686254) (lf 8781541968785162420236) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3219847) (lf 8781695123058330501190) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 85767544340491) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 1035922479140896812) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 1103496267982045206) (lf 13356277955) (lf 13356277955)) (node (lf 15638077617) (lf 7674566191972782178324) (lf 15638077617) (lf 15638077617))) (node (node (lf 1400971) (lf 100064887242806) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 8486529193584326639668) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114362766885004) (lf 5534653800828964536328) (lf 114362766885004) (lf 114362766885004)) (node (lf 1148553160883421374) (lf 8560009908611962896406) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 46732801187861) (lf 9060679776) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 8053850170) (lf 12953460909) (lf 12953460909)) (node (lf 122610379350171) (lf 7231862342004387381256) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309861) (lf 7674584212968361459744) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186389) (lf 9371810766343270563868) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 126451891093588) (lf 12953526453) (lf 12953526453)) (node (lf 61029808136231) (lf 7010429357724455305228) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 8560145027595900534826) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 94561892663307) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 9371981911925203976236) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 1103490771363348516) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023651) (lf 7231916391796985692180) (lf 2023651) (lf 2023651))) (node (node (lf 385035) (lf 105562176651328) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 8412580088802280210486) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 6124985639985762959368) (lf 14027448519) (lf 14027448519)) (node (lf 3514795) (lf 882806692101259286) (lf 3514795) (lf 3514795))) (node (node (lf 10671546515) (lf 6715389547731715719196) (lf 10671546515) (lf 10671546515)) (node (lf 12282388643) (lf 1035933474257272896) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701855) (lf 7674611221371986198536) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309873) (lf 891813892027105312) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 981870488727535644) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 1144040757645852768) (lf 1564735) (lf 1564735)) (node (lf 8781695141208057757862) (lf 8781325796003048243212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490145) (lf 1044942878038360132) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 94567329103916) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 98962489425972) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 1103509463866605616) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114783975) (lf 7674728321559367811092) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433759) (lf 125353386082376) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 9371927874227233570870) (lf 4228259887) (lf 4228259887)) (node (lf 1712273) (lf 6493929528659879837704) (lf 1712273) (lf 1712273)) (node (lf 3211535) (lf 7674755344256643710998) (lf 3211535) (lf 3211535))) (node (node (lf 1319049) (lf 8043591149838238384156) (lf 1319049) (lf 1319049)) (node (lf 9002857885867424645268) (lf 119852807913544) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 193520556703776) (lf 1071957875511640072) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277119) (lf 828753601907441700) (lf 3277119) (lf 3277119))) (node (node (lf 35736342749213) (lf 810742496564248620) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551833759) (lf 1103486371437723656) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040681643) (lf 7231916387398939181068) (lf 16040681643) (lf 16040681643)) (node (lf 3391859) (lf 8560172060188781084734) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1368199) (lf 1026919677798285319) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 98964100153396) (lf 11879620745) (lf 11879620745)) (node (lf 14698504387) (lf 1103509465208782916) (lf 14698504387) (lf 14698504387)) (node (lf 140753864720572) (lf 6125012669280108625942) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1543675923) (lf 126452897726548) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 6443040826) (lf 16040452263) (lf 16040452263)) (node (lf 1827015) (lf 8559982879317617229832) (lf 1827015) (lf 1827015)) (node (lf 3244315) (lf 828759098794573850) (lf 3244315) (lf 3244315))) (node (node (lf 981871590655615114) (lf 864776894657544220) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015642841255) (lf 1144039658134208584) (lf 105015642841255) (lf 105015642841255)) (node (lf 7047258181) (lf 8560181037701221892104) (lf 7047258181) (lf 7047258181)) (node (lf 3342663) (lf 936849888703545382) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 94562832302124) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 1103503963892465676) (lf 106115691389089) (lf 106115691389089)) (node (lf 2089199) (lf 6124994653782087483412) (lf 2089199) (lf 2089199)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 981870490002604060) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 94564443127852) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1103489671180615706) (lf 13624729795) (lf 13624729795)) (node (lf 130857454665904) (lf 7674584206371291693076) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1206980094170578948) (lf 5637619719) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11745452195) (lf 9371981916323250487348) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 6272523563778688778248) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 1035953267949748324) (lf 10537312403) (lf 10537312403)) (node (lf 1450129) (lf 126451891093562) (lf 1450129) (lf 1450129)) (node (lf 999920078253867162) (lf 6494001586253917896712) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260711) (lf 7231871362397781671968) (lf 3260711) (lf 3260711))) (node (node (lf 6936696433977169445004) (lf 1026906483658915868) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 34638576050203) (lf 119854821277786) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407277777095) (lf 7674512144379207122956) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 891813893100847152) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 94567328710700) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 819754093060210740) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106405347334) (lf 134702523793446) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859763) (lf 8560081965106489327636) (lf 1859763) (lf 1859763))) (node (node (lf 9961593105864873558022) (lf 1026926274868150279) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 95119232770189) (lf 100062001168438) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 7231790284410349322248) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 1071957876451164182) (lf 3211529) (lf 3211529))) (node (node (lf 1499287) (lf 774704903452196892) (lf 1499287) (lf 1499287)) (node (lf 169328347856932) (lf 8412697187890150195264) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967070927) (lf 7305703361494888349704) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 8560145022098342395936) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 85769960816668) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 1144039658134372452) (lf 69823350956091) (lf 69823350956091)) (node (lf 1908841) (lf 6051252709085342334988) (lf 1908841) (lf 1908841)) (node (lf 3359079) (lf 999907981276201030) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 98959939239947) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1144013269854797876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 134703463465030) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781943) (lf 7674737328758622568468) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 126453166161992) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1026920778652483638) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 7453160220494521352200) (lf 1794259) (lf 1794259)) (node (lf 3326223) (lf 6051252716781923729434) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 810733702887145500) (lf 1269787) (lf 1269787)) (node (lf 65424633159703) (lf 8053751880) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876195) (lf 7674701293364533772296) (lf 1876195) (lf 1876195)) (node (lf 3375425) (lf 882806693040783396) (lf 3375425) (lf 3375425))) (node (node (lf 1297071879269629980) (lf 810742498980167724) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1144019871287591070) (lf 1103496267042521096) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15973564586) (lf 909828289194442764) (lf 15973564586) (lf 15973564586)) (node (lf 3375481) (lf 7453376426261984362564) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188989884648439812) (lf 98964099989515) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637717129) (lf 1026919677798547508) (lf 15637717129) (lf 15637717129)) (node (lf 14698504387) (lf 1103503967784779846) (lf 14698504387) (lf 14698504387)) (node (lf 1720444884563640382) (lf 7305604289999667413014) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094675) (lf 139646433132551) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430828) (lf 139646433034298) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1630359) (lf 828750301493461000) (lf 1630359) (lf 1630359)) (node (lf 3391773) (lf 936849887898239002) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236565) (lf 85768349892636) (lf 18143888236565) (lf 18143888236565)) (node (lf 7010591510958326464662) (lf 119853210615892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13134550210374361710628) (lf 8781559980984648679432) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162443) (lf 7231979452087373643814) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 94566053527596) (lf 2886000675) (lf 2886000675)) (node (lf 7121298999747529801888) (lf 134702523645972) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911023) (lf 7674521155976508391444) (lf 16040911023) (lf 16040911023)) (lf 105562176487435)))) (node (node (node (node (lf 1106053) (lf 1026906486276390940) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 981879283209945132) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734143692867) (lf 1103489671583268896) (lf 46734143692867) (lf 46734143692867)) (node (lf 974899) (lf 7305658332095684329492) (lf 974899) (lf 974899))) (node (node (lf 10537279629) (lf 125351036928007) (lf 10537279629) (lf 10537279629)) (node (lf 26941055131661) (lf 981884780365168694) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 7305541231908302716936) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 7305658333195195957270) (lf 3227907) (lf 3227907))) (node (node (lf 12147990677) (lf 1144039658134208519) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 105559559307328) (lf 3959857203) (lf 3959857203)) (node (lf 1810651) (lf 7305658325498614562824) (lf 1810651) (lf 1810651)) (node (lf 3195179) (lf 828755800662294560) (lf 3195179) (lf 3195179))) (node (node (lf 8117414155484147122316) (lf 981870486714220572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414162721943142426) (lf 9371972930014716657754) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143526599) (lf 5682272791614206427148) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 7305793455477668479024) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 981879282806915079) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 8412535051706494795828) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503777987) (lf 1103509463195516966) (lf 15503777987) (lf 15503777987)) (node (lf 2007221) (lf 909828289731313684) (lf 2007221) (lf 2007221))) (node (node (lf 1433745) (lf 105561169854471) (lf 1433745) (lf 1433745)) (node (lf 846773498580123812) (lf 981884780365381686) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040845519) (lf 8191020976244990836744) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 7305793441184017317910) (lf 3326217) (lf 3326217))) (node (node (lf 10805764233) (lf 8486276978811053899804) (lf 10805764233) (lf 10805764233)) (node (lf 103915996995749) (lf 1035933474257371200) (lf 103915996995749) (lf 103915996995749)) (node (lf 140202699612319) (lf 8781442887394336833544) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424567) (lf 8560172043696106668064) (lf 3424567) (lf 3424567))) (node (node (lf 14966595743) (lf 9371972895929856196636) (lf 14966595743) (lf 14966595743)) (node (lf 96114251527134608588390430) (lf 1103464381204840456) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66527500738633) (lf 7231844329804901122060) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342701) (lf 1044946176573243466) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13221798021) (lf 98961684070411) (lf 13221798021) (lf 13221798021)) (node (lf 15637733541) (lf 864790090944610356) (lf 15637733541) (lf 15637733541)) (node (lf 12101532530700077006856) (lf 134705745166440) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 25233924214) (lf 7674755343157132083220) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805715081) (lf 119855827861588) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 1144014369366933558) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 8781325793804024987656) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 7305631313796454940698) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 819740898920677404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512780695877238806) (lf 119854821228616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 828755801064947750) (lf 3522881) (lf 3522881))) (node (node (lf 10805829789) (lf 819749695013699628) (lf 10805829789) (lf 10805829789)) (node (lf 35738356162593) (lf 1103463281961631756) (lf 35738356162593) (lf 35738356162593)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 8560226106682844512324) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1187977) (lf 1144013270727770164) (lf 1187977) (lf 1187977)) (node (lf 15637880969) (lf 8412697181293080428596) (lf 15637880969) (lf 15637880969)) (node (lf 14832722117) (lf 1103503968053215306) (lf 14832722117) (lf 14832722117)) (node (lf 141304358756543) (lf 8781343815899115896854) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14161207443) (lf 1035947767908483083) (lf 14161207443) (lf 14161207443)) (node (lf 167130062790700) (lf 126450682986554) (lf 167130062790700) (lf 167130062790700)) (node (lf 14966907031) (lf 7453205256490795139080) (lf 14966907031) (lf 14966907031)) (node (lf 3178785) (lf 7674737332057157451802) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305635348) (lf 1144000075715264540) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076653869361651826838) (lf 1144034160575987796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1099005867797004484) (lf 5534689831825006821388) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293515) (lf 7453376409769309945894) (lf 3293515) (lf 3293515))) (node (node (lf 11208532131) (lf 8043645201829859950636) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933327044768) (lf 1103509461987557396) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114718415) (lf 6125012668180596998164) (lf 17114718415) (lf 17114718415)) (lf 810733698323546123))))) (node (node (node (node (node (lf 286725) (lf 85766739034119) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 981879282807144492) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 1103489670912180246) (lf 5033746499) (lf 5033746499)) (node (lf 17248936145) (lf 828750302298767380) (lf 17248936145) (lf 17248936145))) (node (node (lf 614411) (lf 1026920777309929483) (lf 614411) (lf 614411)) (node (lf 1044936280432230536) (lf 1035926877187604532) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14832771213) (lf 1103512765488545886) (lf 14832771213) (lf 14832771213)) (node (lf 1153061708850118846) (lf 7231844335302459260950) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 46732801122323) (lf 125353654517856) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 119854821228602) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275482) (lf 6493992579054663139336) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 7010501426313609642016) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638235) (lf 8412580074508629049372) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526455) (lf 1035953265466703956) (lf 12953526455) (lf 12953526455)) (node (lf 61029942616135) (lf 6272559594774731063308) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260753) (lf 891813892698193962) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335431) (lf 85771236081692) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 1026915281094344748) (lf 12148121765) (lf 12148121765)) (node (lf 125357547602052) (lf 1103512761327796256) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007267) (lf 7231889370199221420052) (lf 2007267) (lf 2007267))) (node (node (lf 11611119757) (lf 139646432919563) (lf 11611119757) (lf 11611119757)) (node (lf 3288702989) (lf 864791189650931766) (lf 3288702989) (lf 3288702989)) (node (lf 7449731143) (lf 5534689829625983565832) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 7231916392896497319958) (lf 3318163) (lf 3318163))) (node (node (lf 1252017190627065862) (lf 126453166309478) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12282405043) (lf 981890277923520576) (lf 12282405043) (lf 12282405043)) (node (lf 69825498701915) (lf 828755799051681800) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 8560081971703559094304) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 1144000075715477532) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 125352379449440) (lf 12685058205) (lf 12685058205)) (node (lf 135805189808295) (lf 7305586270103599759372) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375457) (lf 891820490707484740) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 1035922479140667403) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 98960878813236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1103492971191943216) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800679) (lf 7674701299961603538964) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302663) (lf 9060384840) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 981884780768084022) (lf 1433647) (lf 1433647)) (node (lf 184724396580942) (lf 6051207670890045292552) (lf 184724396580942) (lf 184724396580942)) (node (lf 3293453) (lf 7674737329858134196246) (lf 3293453) (lf 3293453))) (node (node (lf 1319061) (lf 7084360458003596869660) (lf 1319061) (lf 1319061)) (node (lf 9002857885867424759956) (lf 9371972915721065496640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556818512) (lf 936849886690279432) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506491) (lf 8560181050895361425440) (lf 3506491) (lf 3506491))) (node (node (lf 14966579351) (lf 810742494819418156) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117039) (lf 1103475376321282056) (lf 140200686117039) (lf 140200686117039)) (node (lf 1908965) (lf 828752500785184780) (lf 1908965) (lf 1908965)) (node (lf 3342703) (lf 7305793463174249873470) (lf 3342703) (lf 3342703)))) (node (node (node (lf 581639) (lf 98962489376775) (lf 581639) (lf 581639)) (node (lf 15637880999) (lf 981883680853655604) (lf 15637880999) (lf 15637880999)) (node (lf 12175256455500754599946) (lf 1103490773510832196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007261) (lf 8781587009179482718228) (lf 2007261) (lf 2007261))) (node (node (lf 14027202705) (lf 9328918612) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 105561169854522) (lf 12819226795) (lf 12819226795)) (node (lf 186922681532436) (lf 7305604282303086018568) (lf 186922681532436) (lf 186922681532436)) (node (lf 3326231) (lf 7305658335394219212826) (lf 3326231) (lf 3326231))) (node (node (lf 120407194820755) (lf 8486322014807327686684) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505339063) (lf 139646433230920) (lf 135802505339063) (lf 135802505339063)) (node (lf 7047258211) (lf 7453376393276635529224) (lf 7047258211) (lf 7047258211)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975))) (node (node (lf 106113677893777) (lf 819749698234925100) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421881) (lf 1103490769752735756) (lf 106115691421881) (lf 106115691421881)) (node (lf 1648386740299874350) (lf 8560199054298754662412) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 85771235786780) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 94566053642284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1103503964563554326) (lf 13624713411) (lf 13624713411)) (node (lf 17248690353) (lf 8560009907512451268628) (lf 17248690353) (lf 17248690353))) (node (node (lf 1663115) (lf 105557411708939) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 1026919679140855860) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120960239353996) (lf 5682227753418909384712) (lf 120960239353996) (lf 120960239353996)) (node (lf 2105599) (lf 8781370837496880168982) (lf 2105599) (lf 2105599))) (node (node (lf 46732801122309) (lf 139647037456480) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 1035953265466703930) (lf 11879686289) (lf 11879686289)) (node (lf 121510733373595) (lf 7453223270889304653832) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 8560027928508030550048) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186381) (lf 85767544700956) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515701) (lf 139646433427540) (lf 1515701) (lf 1515701)) (node (lf 108203214782563847118798886) (lf 7231790286609372577804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 8560181056392919564330) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 94567328596012) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 1144008871808794668) (lf 15369412773) (lf 15369412773)) (node (lf 12027628456416746422278) (lf 1103496268921569316) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2023635) (lf 7305703368091958116372) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 105558753935371) (lf 385055) (lf 385055)) (node (lf 103915728511147) (lf 864791192066850870) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 6493920521460625080328) (lf 14966989007) (lf 14966989007)) (node (lf 3547567) (lf 891813891356016662) (lf 3547567) (lf 3547567))) (node (node (lf 1237139) (lf 774704901707366428) (lf 1237139) (lf 1237139)) (node (lf 12282388627) (lf 105561170018368) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756454942) (lf 828759097586614280) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 936849888300892192) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 9371927859933582409756) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 139646433427552) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076843046387410583718) (lf 6125012663782550487052) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3514795) (lf 1071964475802632260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 1144008871808172039) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 1026919677798334516) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 1103512762401538096) (lf 57729796874309) (lf 57729796874309)) (node (lf 2089207) (lf 8560172037099036901396) (lf 2089207) (lf 2089207))) (node (node (lf 1695903) (lf 125353654517832) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1026920777310273590) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 828744803935240200) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 8191291199919214952470) (lf 3244303) (lf 3244303))) (node (node (lf 1515681) (lf 810733701276532764) (lf 1515681) (lf 1515681)) (node (lf 1499191) (lf 6443139144) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 7231979435594699227144) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 7305658340891777351716) (lf 3309887) (lf 3309887))) (node (node (lf 53328528793629) (lf 8043591158634331406380) (lf 53328528793629) (lf 53328528793629)) (node (lf 864796144030826654) (lf 1103489669972656136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15235375275) (lf 7305703363693911605260) (lf 15235375275) (lf 15235375275)) (node (lf 3424627) (lf 7674737351848366751806) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1630343) (lf 1026919677798285323) (lf 1630343) (lf 1630343)) (node (lf 15637815461) (lf 1144013269854912564) (lf 15637815461) (lf 15637815461)) (node (lf 1663171) (lf 1103512763743715396) (lf 1663171) (lf 1663171)) (node (lf 2089087) (lf 828747003898052630) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 126450682986507) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 125351037042746) (lf 16040583343) (lf 16040583343)) (node (lf 2023647) (lf 6051252706886319079432) (lf 2023647) (lf 2023647)) (node (lf 3277083) (lf 7305703371390492999706) (lf 3277083) (lf 3277083))) (node (node (lf 981870491076804746) (lf 85766739279900) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015642742935) (lf 126451891093576) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047258149) (lf 8781541966586139164680) (lf 7047258149) (lf 7047258149)) (node (lf 3424585) (lf 999900283486847014) (lf 3424585) (lf 3424585))) (node (node (lf 2617548835) (lf 94563637608492) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744825) (lf 1103509461450686476) (lf 141300197744825) (lf 141300197744825)) (node (lf 1958095) (lf 7231799298206673846292) (lf 1958095) (lf 1958095)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 85770967449628) (lf 548883) (lf 548883)) (node (lf 55528894275589) (lf 1026915279752036396) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161600707) (lf 1103492969715548186) (lf 14161600707) (lf 14161600707)) (node (lf 140753461969072) (lf 6494001592850987663380) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1206988890263601156) (lf 5637619723) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 783720904639398026) (lf 1144013269855305780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 6493884492663606050824) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 7674584207470803320854) (lf 3187075) (lf 3187075))) (node (node (lf 12147925139) (lf 125353386246244) (lf 12147925139) (lf 12147925139)) (node (lf 12953460881) (lf 139646433427514) (lf 12953460881) (lf 12953460881)) (node (lf 999920078253801626) (lf 828753600028393480) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309863) (lf 7305658338692754096160) (lf 3309863) (lf 3309863))) (node (node (lf 8117288054694580748428) (lf 1035913683047874588) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414164371814629418) (lf 1144034160576036954) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407277777063) (lf 8191020978444014092300) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 936849889374634032) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 94563637493767) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 819754093865517108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 1103486373450989606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1728691) (lf 8781442893991406600212) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 1026926274868150283) (lf 1187979) (lf 1187979)) (node (lf 103915460059277) (lf 1026920777310076982) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 7305577260705321746440) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 7305766419586253045782) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 8043555121041219354652) (lf 12282159251) (lf 12282159251)) (node (lf 169328347856916) (lf 981890279936835648) (lf 169328347856916) (lf 169328347856916)) (node (lf 17114587355) (lf 7453277314084833198088) (lf 17114587355) (lf 17114587355)) (node (lf 3522869) (lf 7305793446681575456800) (lf 3522869) (lf 3522869))) (node (node (lf 10805829787) (lf 1144000075715575836) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956087) (lf 1144040757646000230) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500755045) (lf 6125039685380314759180) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 1044943977549987910) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 864790088797028363) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 864790089333997620) (lf 11879637157) (lf 11879637157)) (node (lf 12101532530700077023300) (lf 134703731900490) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2023607) (lf 8191246162823429537812) (lf 2023607) (lf 2023607))) (node (node (lf 10805715085) (lf 9060679752) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 9371972910223507357750) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 7674521149379438624776) (lf 1728707) (lf 1728707)) (node (lf 3178773) (lf 6125039693076896153626) (lf 3178773) (lf 3178773))) (node (node (lf 32437539397651) (lf 9371756723147742019612) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437260579116744491030) (lf 139646433132616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15369789635) (lf 8560145008904202862600) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 891813892295540772) (lf 3408193) (lf 3408193))) (node (node (lf 1297089471455674396) (lf 9371756731943835041836) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 9371810785588483047582) (lf 1103503963624030216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15168258218) (lf 936849886958714892) (lf 15168258218) (lf 15168258218)) (node (lf 3408249) (lf 7674737355146901635140) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188989884648439812) (lf 98965375615028) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416589961) (lf 98964100251700) (lf 12416589961) (lf 12416589961)) (node (lf 14027415749) (lf 1103509465343000646) (lf 14027415749) (lf 14027415749)) (node (lf 1720444884563509310) (lf 7453178242589612261398) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013707411) (lf 119855827910746) (lf 12013707411) (lf 12013707411)) (node (lf 167129056133164) (lf 119852807913530) (lf 167129056133164) (lf 167129056133164)) (node (lf 14967005383) (lf 7010483398720960593928) (lf 14967005383) (lf 14967005383)) (node (lf 3440925) (lf 8191210137324945391642) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 1026906483658801180) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925158) (lf 1026940568519524436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108474425541) (lf 8560226073697495678984) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 7305766428382346068006) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 1144008871808286764) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545776) (lf 1103489670777962516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114718415) (lf 8191029990041315360788) (lf 17114718415) (lf 17114718415)) (lf 9060286475)))) (node (node (node (node (lf 1138821) (lf 1035913685262712860) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370608644) (lf 981879284820557868) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 55531042054213) (lf 1103490771094913056) (lf 55531042054213) (lf 55531042054213)) (node (lf 811059) (lf 7453232284685629177876) (lf 811059) (lf 811059))) (node (node (lf 11611021453) (lf 125351036928011) (lf 11611021453) (lf 11611021453)) (node (lf 3288703019) (lf 100062001053750) (lf 3288703019) (lf 3288703019)) (node (lf 5302214727) (lf 7453115184498247565320) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 7674593214670058078230) (lf 3252619) (lf 3252619))) (node (node (lf 12147925125) (lf 1144039658134208523) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 1026926274868215872) (lf 3557187619) (lf 3557187619)) (node (lf 14832853149) (lf 7453232278088559411208) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 7305676353091263610912) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615890572) (lf 85768350105628) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559221) (lf 1035947769116541018) (lf 12953559221) (lf 12953559221)) (node (lf 131407143526567) (lf 5903633720499123699724) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211615) (lf 7453376415266868084784) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 981879286095626284) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 8486322028001467220020) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503843527) (lf 1103512761730449446) (lf 15503843527) (lf 15503843527)) (node (lf 2023543) (lf 936849887495585812) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 105562176946240) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 100062001266742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 8559955857719852957704) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 7453367393773962166294) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 774704905868115996) (lf 1319063) (lf 1319063)) (node (lf 103915996995733) (lf 105561170116672) (lf 103915996995733) (lf 103915996995733)) (node (lf 17114587343) (lf 855785093397463048) (lf 17114587343) (lf 17114587343)) (node (lf 3522871) (lf 8781532972581023940640) (lf 3522871) (lf 3522871))) (node (node (lf 10671579287) (lf 1035913684256079900) (lf 10671579287) (lf 10671579287)) (node (lf 96114251522628260181950494) (lf 1103466580228128776) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1621353597059760200) (lf 7305631306099873546252) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162479) (lf 999913478834339920) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1105927) (lf 98965375320116) (lf 1105927) (lf 1105927)) (node (lf 12416589991) (lf 8412580087702768582708) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 134706147819630) (lf 1663051) (lf 1663051)) (node (lf 25233924200) (lf 8560199058696801173524) (lf 25233924200) (lf 25233924200))) (node (node (lf 11879456905) (lf 119856096297044) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 105557948629050) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 5903651732698609958920) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211543) (lf 8781370839695903424538) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 819740899725983772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503480342) (lf 1144034160575987784) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 7305676356389798494246) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910173) (lf 819749695819005996) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028272) (lf 1103464381473275916) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438291535) (lf 8781532961585907662860) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506553) (lf 8560199086184591867974) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1138699) (lf 100059450884107) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 8486484157588052852788) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13624713357) (lf 1103509465611436106) (lf 13624713357) (lf 13624713357)) (node (lf 140204310388959) (lf 6051252714582900473878) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013756563) (lf 119854821228555) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 8053751866) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568218308758) (lf 7674566185375712411656) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211553) (lf 8560181047596826542106) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635340) (lf 864776895194464284) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653868811560468630) (lf 125351037239380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099005867797004452) (lf 5682263784414951669772) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342667) (lf 7674737338654227218470) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 864785692898099244) (lf 11476967587) (lf 11476967587)) (node (lf 9445602263833815416992) (lf 1103512760522489876) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114718383) (lf 6493947549655459119124) (lf 17114718383) (lf 17114718383)) (lf 810733704162213916))))))
set_option maxRecDepth 524288 in
private def p32361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44cc0ed517b880e119a85cd0b9016942661689098a2f3039c8ba51778eca1dde3f28776a2eb023416e80d280ef018405a86cb0fc61acc03b80072135458e18780d28ecf01848b146cf816a1b2c36787e30fa61acc3b39163a2c610ba8b9c06d05be034a8b7c1ad010645ba8b8c353214945be078835321e945b601d80968da702d436987a30f8a17a28b5c49f22b1459e24b8061080e459a8b4c06122cf112c2185165899a034a8b1c00900e91b5636a80b4a2c319c41df515f80c2049a8aec5452011456e87b8784a2b3113486bc06121ad455e36580b4a2ab0a6417b509ba136090a3e6c7e70f9a188a363c6c70e2d453e030914ea2a743dc3954079a15e01e28a8c06100f1453e01f8072a29b0b2c852514b80c242c288bc061222d45261ee82faa18f151426450a580c2431c3d187170482005400390a4a18f018435d86e5218d42e685c82448e9b1f0c3a651478dc21bb2230c01b016a118434c47218f461c823b6c7530ed942d685a80b48d9b1b3405a5009816a132480486caa28b44bc1f25143a1f207528a0c061012601d489fd0f70d8544f60e0913b85c20f5289cc3b507bd44de3f687438fce1d0a89ac061034a075409291338dc21c02898c7890ea61b22363c7a30d8d44be3ec87588d4b1e8c352512d827e13fa84bc0b5212e01d2356c6ad0f2144ae8158548a253190432d51278fda1e5e3f38796a0a71b8438f4741a0a61d023ecc7db0fb1449636980b48f1b1f9c3c65123863a0cda890c3df20c341843a0511f84ae0dda88ed0770669446e18e8334a23307041ec511788a6010403b51158e6e1d7c889c7e11fd5444618983f6a21f0cd4886c7370ebe1f8432e510b86420ee41cc47e98fd61fa483d5109863a441e1cc91058e821fac3ea865aa20712c40695101897a150a879c31d21e543fe03286d10e2a02d42ef82468e3b0a3405a84610e3943f63f1871aa1f7072406947138fa61c4a87cc70121ef1f4c35b50e780ca439a87ac063216d1a5e05a86cb0d2e1c9c17d50f3866a412c1cc50f18fd61d0234fc7130d3e1f063e085e4a1df033c1ec50ed853e0a32875c335218341dc32d46c1a1821b02874c71d2183430417b50e7807a01ca872c31d20f341e432d50e38fca1b02868c08500ca07d4868828d0e231c44870c7e50e3942e685c8712a1bf019486850dd834605dc86dc0b5012a42d636587e30d7d1c3e15182f68d4f1c3c38b86970d4e1acc3b590b4a1b31b3c05a50d7816a1b2c36786970d3e1acc3b390b5a16a01da86ac7d30ecd434e39682f6a1a307d412150cf880e10da866c0b50d961a5c865c72705ed432607890b6a18f01cc0028124a18b024c17a90c38d8243063f28728a17f023c85ec4ab01a542ee85d80b4a16f42dc05a46e18fa61b8285dc6e121731f4c36750b78da24064092472d8d4e1cb285ac00908611b763f186dca153018c85450b380c600fc858c073215f02d484bd0970d651bbe3e186eea1434284387477b835604923b1c2eb06f51bae3f1870e8d471f94375469b8fc61d8a230c7e50d9900360ae86eb0dde1a6c35186cd0ef602d40068460a15b0fc41ea50ab8dfa075a0b6c08b02d942a607890a7816a1b3c34f86e1024d1b8e37187c30e294296092807321471b74850c7e30d651b663f286d8a13f0c4c1ff509d8d4e1c5a84dc717016a1a9c3694171811605c284cc1f5048105c607d8170a12f1f8c3655095817602f41ec50939fde19627f9c08b02e10f4e3208ff287a30f4c06683d08e7f1a3c2f986868d5f1abc39f5091866e412e8258740a11f081c1048638a06b0e8c2909034a11b1e4432e86ad8d5a1f7a845d05120a941ce320907b20a341cc3f4479586261a4c30c46b1a0a21ac43a0879521130e643108506a10f04d41bd5085813a124a841c41b0925420632185bb0cb141fe0ac817ca0fb1e4418e86ad0e6a0cda83dc6410ced40f681e8740a0f30cdc83bc7d70e631f9c39850758fae1972835c63d20d51aae3ec86ab0eb20f7a839c6b10faa1972838c2f107bd41be34b8781098941b61d3866ca0d70c9c1a350698fd21ac43978336a0cf188419b50658c821972831c1d30a9141863588754a0bf1e3c271505d8a46413c3ad86ad0f5a152282dc54920b31eb4356875b07c1415e2688506a0ab192433b50538d6241463aa83e08e731fac39c504f83a60f82399c73307c21aac3ac504d8fd2412e3f5872ea0930c6c19b50478a3a19b23e7c7cf0c45411626686168f1f1f6c3c750438f361ebc3a350418f1640fe3f58794a07b1fac3ea503b8d561cf41ad50398dee40de3ed873286070c5c18180d2a06b079c04e819a9ff7189c7fd5033874619b2818c2e7052d40be28e8471091540b62a3902b8fb21f6c3d5457d8c7615f2814c649076e0d62813c1ff05660a5a812c63d07160e7c1a2502385ee408638787e30e4d407e34883a10cd9407603786530881406e3b490198f861b8a80bc06f0966405622085930b3218e2809c0c5019600da101c201040618e2808c4bd01a5403e24b84c6a01b02e406381eaa01703340f550098fc61e02803c4ad200b01bc2068440a00706f42578542a00314847ffc3a90cd93ff63148ffb87463fe6290866c9fef081414b47b38fce1eca7fac5a51fcd3fce32d8ff18cea3fbe3ea8fed8fd61fa27f5c6450cb93fa619083af072d3f9e10282e504a9) (ReplayFast.packedGroup 6 0x189c2e85245a48a228a923d0f10de549164458083010e02142aa85ed0ba21a149228686a483228c4458083010e020404292411226176442385ed0752029c34286870cda2fa4922c523075a11c41cd88fd0e8e490e3cd8508a48323bc0418087010a18ec33683a710e20c741ce87470aaa17b43cd85d1245e11c447e523f85ce409a91ec5550afd48ee0418085075a0e6c4515239914621c491bc31d073948d618283f6a467020c040817f83a605fa445c9250ca218fc44588a301060214190839d24631d143ec865ca45f1344285511985ce4462916c0650ed6435484e90d90022090a77bc08709461eba75dc08901ae034a73dc51d0a311bfe0ea86ff012539c673881ab1d7539c673d8e7103663bda73dc1b1035a06d473d522b81ca07aa75dc1af035a3aea914c407089a4872913c1bd01ca462a912c6dd0d7d488e0bd8092a443156c2e8521f808e42d290ec43120df41bc03a45358a6a1354289521b837e03ec0b452198b0e179290bc6050509485607f8168a4270f740d38072a42306c41a98124a41f05a40b681010a25434e86986e48d6f158c35b520d87d646a2850c6510d09105e20c84170c711c3685082428433086438686e4a41712b4220520989a21412903c1ab024d48160f7914f21420902901c3270689480624d87aea3ff01ac0e280d2a3fb01d489f8094a3f717f434251f987d60f3a855c6dd215547de2aa857ca3eb17b42ea51f38b1a1a7e34f90dea36b0b440fa808500ca436438991b4a3e31afc04a51ef8c1e19b28f6c03b22fd47ae3488686a3d307241e751e787520b0a8f2c2e1039246328f1c1c9202144260f8828d2212086a8f0c55b0bad477e201842ea3bb17bc06951db83ae025437fd0e30dfd47662098426a0230bbc80851d78aaa175a8eac6db0d85474e3718244a1f343e40eb51d1863a0e5a8e7d17f239b1acc36e87c8a397446c8258396a39306ac0788126a38f0cd4398875707bd1a8609390190d414716305866ca3871a0c1ec51c18d661b7409351bf8d66439a8dec2bb0cd9408e8118242a3771ebc85551b982e604828a3c127228e05728d3d1a7079d46de34183d0a36b09048d9c34f079d46c61018236a35f43dc03a51ad897640128d5c57b050d46a634183d4a34f0bbc34251a58f5e467a8d1c64f0d09468625d80d2a32f1a0c17783d6a1d30b2487451918af6109a8bdc6dd0ef545be07881a30d861b143708703024a07541a7916d87b60f3a8b5c09322d31b0c8afd0f722fd455e2068426a29b428c8bf44138826104431c5149a2fe428c3bd5143893a13128a0c2c9053607c4874d0e905194426385871ea1ff1eb42a350c5808a0a8c862437d80761b04049437586ea18c41be50d1835e42a2006c0870019431604090c4a16b020485a509b80ca426a85cc0652171433e3229108a18f0b6487f501580de4052859c08722d51a9e03386a6a02f069485947eb882a405a3f3c49b218d1f9616691488fc7021c8bd47db85ae45ba3e9c4a1219d1f4604091408f9f06948cb47cb80de46423e4c1a522bd1f1e0d2914c8f8b12648b447c3810245b23dfc2d121a101d603080748483019412040978102025a146c08505190576041815c82bf020c0af443380ce10ca218c0670861024e040809288c7021c231442f80ce10ba21bc067086d10d60338434848f0194123424580ca0912093c063024d04a603181288257018c095412580c60492232c08708c9025604080948133020404c428f810a0a3a233c08708cd1eee3ed87ce8edf1f6c3b7473d8fb61cf2392c7e70e491bd63f386f48d3b1f4c34e47b98fa61ee2385c7d30e151b6e3e986da8f5f1f8c8ab46958fc61a523bac7e30f7d1d7e3f187748ebb1d7c3ae47498ebe1d2239bc75f0e6d1bee3af86fa8f5b1ebc3d6479b8f5e1e6a3c8c7af0f211dce3d787728df31ebc37c47b78f921eda3b8c7c90ee11ed63f587ba8ea71fac3da45db8ea6176a3dec7530f8d1e963a987a48f131d4c3c447a38f461f12386c7a30e191e863e187a08e071f0c38146a98fca1aa234cc7e50d311d863f287608e131f9438446238fa2188a3ddc7cb0c45176e3de85da8d531eec2ed401b8d52006a350c6a100351a7634e801a8d331a6400d46958d2a006a039c06100e50eee1ca81ad05a60eea84cc06521311dee07880630ef5056e0d1815aa06302348185027811a409a2bfc63b0afd0d2631e8348869718f41a54ff580da3fd212ac06d04a90a5e04682969fef02347fb444180de1102054c0890151160e31d85828b0318ec2c043478c7a0d1a1a6c63d06990d1631e834482d7022c0b54169811605a20b7c08b02dd3f9e0368fe68e3707d404182cb0e36439a039d14300e5056e04180ef02ea056a35bc561006d065e35b87d30e560bea0cac1970cd60652876c3a505790be616683dd05f11c6e35987e30e3643b28cfc781098d46762a1919b89aa14628ccc5ed0eff1a3c345474f8f461d3a1fec6630cd60fda1fac3fd0cca0fd238bc7530efd1ba63f186e88d4b006c3528716a32f03b409251958116070c8c6519385364332121c06504851b462578616816b1b4405a519181ce463e25680d2a31b039c8c5c4af01a542d685a8096a31325641db896ca30f021487a518586a642da837c69b0d651b2e05a906f0d95460e18080d2a30300148bfc06100e545f614c90cca267)) (q (ReplayFast.packedGroup 6 0x40329b3c2d9059635343028d2ea6cb01bc0348d430892352a90ec019000e48729b1c06f00d601a466d844919a54d8603780691a06112467d535f8a3a49f29aec06f26ba112c2288e48a6bb01bc0348cb7088632d29adc44b08a23e9a7f1c06f00d24d6c7f184551ad54d6e22584491af14d668a786b3047e1eba8e3c31b238d48e612386e3024943fe91c87a68fe319dc87f87f0a6af0edc82a935587be4d4e3ae87f2a49f0ea492753518e620cda9a7c06f00da17cc2d84ff9874e3fe29a6c51f0cd94d2e037806d0aa616ba9a4c06d00d60f141ba47678d721da42258766a68f17342e785a8a68b428c0955343859648b29a0c2cb21351a9e3538242a67f07bc99ec2d9048546be26191af0f094cee8098440a67312ec22051fb8d1e47ea99bc0e307e207aa99ac6510d0d4cce16790d88efb118c2f287a30ef945860da82db22c14cc603181b322494cbe06b818501514cb60d88124a65714742348534a28f06ac0788175228d4ca6924865e91fb063447e532781ea3fca992c15507314c8e2f993218c9a1a1298fc6430cb14c7632b8638a63704d432b9318a5f3186c30e92f8a51f0e0c947531989aa144c45184fea62f06ec95148bb8aaa475c45d85d0a62b11c424853138cc611ac24753118a4e1412987c3a9014e0b0204ec09d091d4c361db83e0a3c3023c04691e0a6173ebc6a684471f714c2668b8f67088e3da2982c82b011202341828227057d2286113834c8e1b1c3403a482b90562284417482b90564c144265307875a1cfe326873ea60b023c04691d70bb2246a970c08f0116147c28b49218c461e4427049078bb2241a444c521091d2076047808d103920ae415808f011a20fc97086450cba1f547f685d925e2175449088890bba19d2976c5eb0c2520fe047808d23ad20ae415883b06421914047808d0cba1f5c976808f0116133c2688e7b107d4c0e3eb873122454c0688683369143023c04685d923ae228288ad115066d4bfe25186d2a5fb4454891488991120ee449052fb8fae1cc488d4deb89a2138a6f4cde91afa05dc6f552f989c64bde19b92f58e6e1e4a979c089011a0b02977c3a125dd48a624f9228903b475c2ec881ca5df022404692eea5e3023c04691f4a5df0c1416052eb8c8a4baa976c7cd0a9e175a81dd03b0fdd4ba6974835aa5d70d6c32e92e98d5e1f82973c26d07fd49f631e927ca5c3023c04685d925c14b962938506a5c744fc3e152e1a3ae222296fc7bb0fdd24961d08924a5bb17b430b52dba1460492154c73105520cea96cc20b041a18e296bc7970f52152296ac08505924492969c43722ee119a968c06503de1a52967c4a3080e4b362c68436a597021c25087aea5930b5c0da90d8a58f047c1a652c5838205a2961c6470ce94b0607192bf8376034a95ec0e3037a034a95dce3f08a238e2156c2dd055a07fc14b52b99762176451547e98fd21f5295bd2491fd54ad6837842ea567039406b8d94a5631264225835fa0de10d21abc3570c3a0d7a712c2cb059e3892957c03b01291c8e3de8722a55b169412a52ab8dde1b1404a52a985c20f3a953c07522b7456c26252a5807648ac0b98094a547023417380d2a54303fc7f9853707a14a7e07680f11afd4a7634c86b4a5371d5c1f05299807a45fa853c063214d4a5e02e8036a52b10142018f9ea5270b240f8829b05194a4615186c18d82025a451c4b3114537de6fb84ed1be142ee0d290bb02554a3e19383a7068d4a360e082e7079d49ae2a387a90f561e343ec84e709c6111430d8658a4cf40dc3ac508b8772422a927c521014e067a91ccfed0ce52fee2a487ad0fe124a63c787ee924b0c141ff4913844e0d12485c4d50a2923f607a81689043208449248ef8836138245dc2e9204d228e20a84409117029c16248718a4e1522410c88b12522084423c7d720c920863cb888b1252020c04388210a3a49ac48548218e86493c48985d9108e48e43cb9267010e020494688fd08e223bc451866d0c7a2fec5f48871014e043441048a38e86222c4948083010a1a4c45188baa51b020c043922f11dd228e4519265876a0e6a927d24f0836021c93287d70f2e020c477922f11fa155481784710afa180c2e8528b871a0d32927d2650fae020c477878d0e86021492784e0a5031474320855508e2144c94085d0a51304d4943c65709fd4a1632b8378a5071a4c1898612a50317742918672a4ff0c6c1db835aa4fb0e7c336527b864e0d2293cc39f068d49de3a29037224549d632b813506f149ce2918514a4e315542e85267820a499c477526f8a3a11c4289526d8f52151a935c8fd24d3149c284505f89a2417c3cc52678106021493287d70e861e34271924f8c42493a932c88b20ca24a284fc693213d498e17383d4a4c31a4c336525f8f521eac3c687d909c6186c32e488b8d1e222a92ed259066d496e2ac8557006d496630e865ca4af12fc2a3525589c61384082841b033e124c0e584bf0a99494e31d866ca473020c04283a52471222e445890aa4a30bfc8b1524f873a228a926c5ed0d09492e2fc80d2a49344bc1f05245821a0602920c3ad07c148ee2f68686911749044458083010e14742f688fd11de1a1c917879d0e9248ea920c88b0106021c04292411042228c92289130bb2211c2f686850d0e148c1d6839b0e8e1be43cd92330a1222ec47e901f08e2) (ReplayFast.packedGroup 6 0xf7472247ab80da01a449182830b7a244411582a7108916c6043806f1cb201ac6f8806d1c3a017c2ee82d90b12128c2d69283029e22e470481d3034a436a2d6c5b10c5a16b23b7c33106c237b470885b51f7e171c48b85470f561dbc2b984569c2711ec6c84e1180de384a6f6c33106c237b2706c2731c2938168af872a9bff01b471082cb03de01ac6fa80c7029e38340d287c7229e45c41a786b31c8e1bac8cb82430b1a399a6f9c2791c6537b622387290d8e39340368e2100d637d4014801d004e053c21391911c1a159470a81a5007e453c0f786b30d6a1b7438482790256086c719835305320a6c72390311c551ca6014801d0c76109c5fb46c78c0637b40368e1b1ca2163416c84a70d8e38f472546c780da386c3068e2d1ca20b64064802708f211ec8e28d8f01021ca414b8e27053a437c36387c29bdb183423b8485090647146f6814f1be51ca606380b900be009414c83a9074205a40f587291c0a362471b8dff00760b6486e472980d6017c16590cd05ee1ca487187c31b0206946be4ded818e02e4036806b00be009470b8ded1c3e3614712849f0076384414c83a9074242d40b481eb035638c60d28ed69c2303240138dfb852e17526f9c06b00be37cc6fd8e371c2239846cd82cb034a021c24f8e0b807642c26f9c06b00be129c9298e0b1be638c46c981a5010200ec71c4e3d880e1df271cd17f21ee4cca198c36100de01b41988e3f1c763864223844d1c72390423b86031c7a390c929c49f080e46f616c858d0ef90cc60a383309f7f40b432f4f2b9e56114c2238fb69e573e9c2268fac8af701bc036806b00be111c0208f691d5e3cb47ca82d9034a45fc35986b50d763bdc871872d1f620bec23d81d3012a374a2bbcfb3088e3ea2198c36100da01ac0148025003a009c9038447089a15ec62c8fbf1eda3ac47978fa91f8213bc27481a5084e46442b285771eb20cc431c457b889a111c2bd8f2aa32300a400e91909e571134223806d00d200a400e8f2b084e11dc2e38285050e15e430485d09e5701b4035805f1ece3eb47568f2b0c0618340d28faf1f2645fc25382d90b1a43dc86c8f55a686371e00984368af702e400e803b007e15ec6298fad1ba23d543058487237a19b40c9c193015115ee014801d084e12146ec857b1b8d481e037806b1f663abc79692071de203c43e490190d7245fc01d80411ba612147d3520791fa4dd4037806d18aa01a428e8f87a38a47bc14348fd818e23f21b0c06f00da01ac0348029004a00740138d6106c231546a18f691d5e3ed422a935b1f6e3e1c71d8147084e13bc2748f2d0aca15dc2bd81a50c723d5c198c03f229e07bc35986b50dba1c24095821d069e0ccc1984f8786c201bc6b080691a864d6c0358eaf00da3da426080c7020a03b492986b30d6a1aec36e90e30e5a48447d18f871ba64a840a99337030a481c77852a180d601bc7578069020a01b47b480b900be00747ca82cb05ee0a64054847f1f62021c3d781ab02a606147784f8780d201bc6a1803d018e009c04a87c302e605ec14c8f2d20624cdc7c3829d1f29494e034806f2532350a8ead15f0ef1384e1398e12a39f00ec8b480949e8b05ec8ea4edd82d236ce6d98edd02f236fa6d9c17b02ea36ca799c68f0cd93a5634792529ad71b7409243619ad611446b084c100de01ac014801d02960d842138e9486c30d84228806f00d63a569ae8ebd029e00f407691cf1e6d0d8622a806f00d60d847658e59029e00f407691cf1e8d0d86037806d00d6053c1b08e9d1e2e3874714c03d01da473a6fbc51d26e90d860a7857b0aee18ec2b2806f00d600940138e291bee3a247648e95007a13bc27481ef229e18e435a86bb0e121cb410e83331e663adc1b083309e6701bc03587e504f23aa2714c63b0aca01bc7998e2905323d1403786b30d6a1b743848127000a0054076821b1c2538a60378e290d663d168a792991c2538a6037805f004e1b74093812b001e03b41a987af1c8a0b448188e289e67053c063806f004a009c05781b1035606947998f0b1dba3d1427784e9240a18e41a792a1071a0cc29c2c5c10ca64d2a9c1c6410ce5483623885d09adf0d4c16b90ba9ad73584034806f1ad64e0c260814b029e32dc67d806900de01ac66981a501da01b468e80c9018e429c16c82d7059635bc6a8920d1a694e0e034806f010e020c6b38ce7270314449ba537f8d2640ca9bec0a709253f8e0f793409ac3112c22484c1097e032c063806d00d235847f18d4b26c6348c9be85430d1e18449ba868319da1f6c6ab537d8892112c034814b197e4d8c7f1937d029e4d829bec1a50a0203b48a3812719da1b7c28887770fc635ca9a7c64d269d4dee895865ea6f30ed483d4d618886112c260806910e635046b08069088601ac2258cd1029e052c67c935d034a03b409386df0eee4de4280914719ca14443f18d5ca6f301a40358cd1034a01b468d80cb018e00942a193791fe633929bcc0830fb642a46a782d90d0635929bbc1ab21514dd606380251fe5056e26884e10f1640fc878850702ea056c0ea83b1072d4dce0c7816890e700a400e85c7084d21264248873042a245a9b8c73106694dbe981865ea6db4db4648817919bd4db60bd8175191d475604a91d502254dae0348081010e326423f8d44a6d301a40358ccf035606946718cf5030e))) (q (q (ReplayFast.packedGroup 6 0x1ab603484a500da01ac02f8cbb194e32b43568477036632e42038873197e162c3e987650eee119c280850326ea32a2439c06900da32b402f86030c1a330465792cf21aa4cca356c081010e322c23f8cb886ab087422580f108920cc425286ad00d232fc1aa806b194e06cc02f84c70f024b2c3d78cb9010211fc64546ad81e20874034844b06621514476421d81e20cc4037821d0d5a39544398545029e3822439c06f00d232dc22a8e5911ba01ac6f881b30936017c43991a491ef1e2426348dd80da01bc70e82cb04f238ba439c06f0102021c6c8847f1ca51ab60a580f08b631ab432f421d866203c4037806b029637c40d984771ca61284037814b090a364423b8e5300520074213806900de32dc01d808100d637c40368e1d00be4e147218e2f0c1a182472c8e5b0b1216c448440f19172106c198806f00da01a4014801d11ee03c42138477043a38ec43988fd1f0d21ce034806f1f62148c0368ef10a2e140c46e85c7050a084411784e710c20d463c987370675087607888f700d20cc410e8cb100d211dc6a288b906a2352c8c8860d1c2234221a8c40700d201ac66781b300da345c252805f0b161f4c3b2877708ce140c67188fd23de4d0c697421d86621294078847700da01ac02f844d10e63ef47598f71010e06cc10e8e431f3108760368f7100d63acc23b8fbd00be18247e282d90ed24b3a078c069066201b4035805f043a12940788e3f1a8e3ac47b6844d03663f048c881471eb23cbc01f917f0d661a6c36e812b0f92003c00b9359086d03c6198821d11ee01a422584491962051c67a854500d2051c67a806b199e06cc9b5806d1a2e129445c805f1c8e19b447e8ce31ade24340788351024e0f4c37387a50a61391e034806b199e01b468b805f121a0d446b78d4d07a634fc33d890e843b0cc40378e3b1f66051c796854500d201bc6a1821d1e5923de198806f0906147423e93751c96391c71d8fb31f623bc4281814711ee15147964e4b80d214749ba847d0906351c6588d4519c6140c0a388f70a8a33d2723c01d0a42120c33583310a4601bc03580250896113471f8fc1024246441a28e458c6e18c427f4e43859638f63d790a70d66460271cc58d267d38de0fa909a9c5b4c0c8404e2b85a2437a713c03f1c4b0a8c8b487c29c3f0a2c7f44dff869e0f5a3f4c7e92251339e0b48ce6997b0a8c8664cb3859607bc1518cb2832702e400e8192996742d404b842d0d862416389824291c719148609048917300a400e863b084d0876014801d084e1594037806d00d6009422584551d5e3edc7b481a523223d5c01f81ef229e1ad435c87090e0608740eb83332371102e886912288133cdc2258f3a86630cc44868905081624242dd86430cb21f5c3c68409088e22e2204c3310816242448685bb081201a4471814b1a95238e204814b0662243420589090b76190c32c87d70f1a241403680691a2e16346a686031a8e110c45cc4e711c5102e20483310b8a22e420549179a9611146a0440b921a01a40a5840b1a9522e60378029003a17140a588b91e552416204890500de01a40a3814b1a864d6c903484187522102482c409120a00a400e842700de01a40a58d4308aa171c7db4905881201bc034814b028e481c6a148458fae1cc48244409881201bc4228e5500de01a465b84551cb221cc9ae48458662102442285b5097e171c2e289051212243432186590fba1dc422b841f11c521160378e59121a102e2dd840a88130cc4036806b0812112c223844d196639947278e411c4637e473487f908ee121472f8d99093e211401d89090b1a245c7354cb38812111c2258331197a32cc7314cbd8e5201b430186c71c8638642c685c5121132ce2258e3f1c1a0e4413c8dff1c651026034806d195a0cc44868409197e162c205c5bd12124e144824409866201a465e890d0ff201b4656806b194e32c406480c700be16d41aa8409197612640a78cab034a35bc85d835119660d3c8e18cc0881301a470b88ec86ab01a40368cad059609e465741f983f207dc3da43518b1a0b6486c90d5086e005c205840921ea0d541a88e1b8cb21ed43ea48ed829e32aa3d5c6ad0cb10cc6034836106621eac658814f195601a40368cad197a01bc65b8cbb005200742778e17197e11142c58cb5084e4d2c4764e1780d601a465381a500da32b40378cb700be18343018caf19823894253858d0ed210dc0098017214d1da63b490d52032436400781268f570cc403780690f56052c6a14d7b888a357a6b2cd7b088a3592491c2731a211eae1b0833100da01a40a58d471a2e248c6a586030f563532491c06906620d840368d1700520074222858b1a82109c9c288ed924649ac4764e158aa615fa488c5bb0b7a2442708c21100da01a413f4e0f8c7a3fe23d5c58d0b8a1eaa3b9c7730fbd37b677b86b28edf0b5c8b843318ede052c19847ab9f7e248a3b7c33106c201b43b787ab088e11347328e231c9e11dc2428e5f1b32021c24f8407007637b48de8e6a9bdb01ac6fc806d1c46245e3048e350596245c0a78e0e922f017c0d290b0917f1cc419d4845880e127c06580c70b0a4d3c2a1850125a51eae3b7833106c201bc014801d1caa395c72c84531c9211dc2428e531b2200ec2d88e5b0c1238bc42287ab11734e142134845818e01bc2dd814f07220e2470488bf232e) (ReplayFast.packedGroup 6 0x114c20e8f47012a36fc1398f0b25a2021c23d8f4090e701bc24280951b7d00a6036806f1e2e0324014801d004e12fc228845508123d1c8c884271e1615940f7821b05320a6c14b8f1e831f03c410e806f00da01ac0c78cc110e602c40d28e9d1d8e0ac487388f70d7921ce10e80f100de01b403588731efe3b1c07691cd21cd21ce10e80f1007a0ac44394cc1831e03c4063806f004a05cc0ba8cc102d23bf2660c02502e6031c078821d08a211540b48cc099f714742474cc182ea01bc036806b00be36cc7738ef11cea3be477f81a508fe3bec13c8087092e3bbc87382cb215d32fe1588816995b032406383ce993b031c0129372831f0324063806f00d60094013818f034a068c0d381a91d5e39d475b8ec9193a4dd41f3851107aa05a434183a91bf532760c781a500d601bc0d18e75043a03c4035806f181200f446e8ecb08a63af48bf84850d6a369c8718caa91bb37dc8e2418f843a03c401e80c700de00940c788dd193a32b465f85210a3a120c0b58db310163304229841f1036339c3618cab0b8e378a673c03d22bd330606480c700de01ac6ee8ebd1df232ac076916f0d863f1c3709210997f00f4037805f0cda47148f78607197e114c8bf86b30d6a438c6558dcf1bca377416584771dee378265fc03d1bc632ee655913f21cd32b6082806f00d618ec33388b91812319c5f3819f01da05ec7a2841f10353276037806b00be121423d8487193a30246338c7108a6021c63b860d0c06311463c84a31c85327601e806f00be19b48e28607193a0b6465684531faa37b48bf4cad85b201bc02f8fdf1dee46fa46ec21d00de03c40368c3911ba372c24284871ef647142298f8091bb01ac037806d1d3a03b401e8cab0d861b843e4471ba2d232aa0c7c18f043a03c401e806f00d645fc35986b50dba438c6558cad1b4d063e05c821d01e200f403780c900d60074013848508f623748bf86b30d6a1ae435d86dd0e061cb40ea818f057602a41d38297046e171c38d8ebd195b03b43e4471b807a01bc036806b00be114c7c08ecb1fbe3e3c0768cac831f01bc064805f004e063c18486090c1a0a5c65d871b193a3bdc7ea84531fbd32767ed84531fc91c6e16c82d11f21063e01e806f00da01a402f82830c0632740c78f7d1f060b3c77b418f819202e400e802705960bdc14c80a9031e0a5c38d4c9d80de3e7c0438c9c8e370f6c03783dd05960bdc65f8ee30e363d4265fc2cb0192031c037829b240a46cc7c54cbb80de01b40358e9d1efa3d7c7a78f83010e0b542519016993b01bc036806b1ec63aa47ce8f5301da4a5496848dd817205cc00e80a902ea00f4063806f00da01ac02f8025056e0aec0b48efb1dc63bac77c8ee71cea10148a780ed0d8e1ad210ec06900de01ac66980f11a86053c67d81a501da049c37087010dca1cb436f88dd1ad20ac40eb817302f6087464e42b18a8a0d8210ec06900de01ac66981a501da049c372872d043a0ac4694421d80d201bc0358cd3034a03b409386e10e0201b468e80c7004a021416890a7098208740eb48dd80d201bc67d88dd1976010c0258c9d090a356a65dd0e300d201bc0358cd301da01b468e805f195632742428d5b08f60ac46b38d29195b101436342b181720074054829900da01bc0348d1d056234d416582f6995705ec04a4ca98172007415a80a891bb438c034806f00d6334c076806d1a3a0414064805f004e05cc927857b193a121423d8d5b1ace012c20286c7052e34a2363c08503ea1a622bdc04301290cc60638025030e05a210ec17519cd064e0bd91da81e301bc03480f1043a23740c98ca900d215ec1988069088a1b1a198c069029e052c70b8caa8327237410e80f1066201bc036806b00d2017c5e58cb11a86345c6678d41094a245c0d984030c0618349b3930b1a5e163421b876d195a326424391c5032647cc15b8d2691bb0874078806f00d223746a18d410886351a46ec0f1043a237265cc06f00d233e467f844319f532de0378069196e356c6b4844f1ad932de47e8d63088635da65ac4431a4132ce6508443193532be69984431a7132b604082cb0da932a60a58cb691bb052c46e4ca780d601a4668844319ad23f62248d7a91bb01a49ae8cba8d8f052c65f457b829632d210ec06f00da08742bd8f69029638722bdc21d0af61b1c037814f02963822363c21d00de38ec0a38f2c8af723f4363804108a60874078833100de017c0e581a911ba3cac301860d22fe3ee42bd86b309520b643fc87ae91bb06a4037805f0296396446e86031cb612a48bf86b325961ebc72980811c2523f63638451043a01bc7d9814b1ca923b61a987c690e743e48bf47298d6645fa04bc2a3012d1b1e03780f1043a3e9c0a58e488aef0b2c86e421d8896111c19884a501e201bc036806900be08740d986c70aee3cac7b386030c1a4c2c7c9858d1eaa390a363c0f1088e112c226814b0e5239343638e4e8d5b14bc3d286e6843b01ac756814b1bdd03c6078814b04390d560358069035206cc662421d86aa0cc410e84a501e222e420d806d00d61ab422688730d8e37d471081b311da365423f8e5d04f238cc043805f1c8523b645c841b0d8e37cc01d806d1c42017c6598e0c90e71ab4252806d00d6017c7328e231bf211dc0d98e5f010e101c43992cf1cd618247218e3490e71d943e9c77708c5)) (q (ReplayFast.packedGroup 6 0x102401480690fea1fec040808319663274675844319c91fee01484090ff608740a78cb9034a32dc07880ed1a4e344c034805f1abe100c02589228feb00a420487fb00d21a94657821d029e32e40d280f101da017c6898d5f0806012c69487f51222349c0ea86c70d3205cc0bd8d2d03de32cc6548d108feb01a404280830fea34b46758693070e185c1fd85ed223134a606480c700d200941ed83dd1aaa34a404380831ae233ac7f983cf07aa14442f683671a6b1a3c3424d2980d2357c0258403034a1fec65b80ed00be349c491c69903de248a693c6df024d344e014840900d21a94657821d029e32e40d280f101da009422182b11a4e0f746a78d1303ae05cc0ba92c519c9349e0d2891103b5344e0d280ed122134361a7928c996b03b485349118e02212637081268d4b102410e802901e21a9413c8cb68ff701b40348cb51a351a9603482790c123594036806f0b5a01a4076806d00be0c24135838f0b0621246918d631a261634201804b03de1fec352933e909301a4222891110923432340cbd9088a2f3a204c21d029e00a40788447089a10246938681090a3cf469482791e4534a603684851e2a307402f90e705961acc301848708f6471479f8f39193a3bdc0d58eda8d03349c014844d01e200f410e814f00da1a0478d8db704e63c0413c8e251e211a06693802901e200f410e80ed1a5211340a782791b8a1a041358f0e9a53349c204821d005203c46948477029e34d4226803d01da36e4793868104e63c0a69ac44d007a03b487382cb0d661aec39682f71a6a37146e08273010e101c9688db49a6b0a6407690e70d661b7490886b521c6113401e8025004e1a0404a829d02e605e469a82731e6a40c47904d359e0e4b1476a4d299a4e00a4226844701e200f410e814f01da3cf46de868104e63c223bec2d90ef9349e71480f09a3b32ac24f8917880e242635f88b38ebe118a442c4a7093e3e12204c02901e208740a78e29081121ce8e6914e8813111c225844d007a03b4037806d08123c647a588731b8609cc3408f0c90e721cc1398f0c90e701b478c803d00be07bc23f8f49010e101c94e90e68d0307bc040914f0d661b7437592d1024e10ac057824287e30d3c656436188f6326a10ec68100d20874078806b199e03b41b08d47005212641f881b326ca01b468b9367214d1a0610e806900520d846a3844326d635021f8c21d00d200a41b08d47089201b468b806f00d635246b0890d07e222141ba83ad0fd2243c34186811a9a0dec2c686350b6624221f8c90d00d235240358ccf00da345c03783531a7e1fa448786830d0235342c689090ab616ca1b0c21d06c20fc4373876d005201a46a08403122e01b468b806f0c064c2c25392cc87e300a4034806f06c2087448b83f10c064c2c25380b900da345c9b3806b199e03c407692111a7e35040258bcb018e017c4598c99010221cc23c91c507d24da40f587af02e647c2459c487238a06441f4900c90e700a4034821d1a8a127c04383611a82100c48b806b199e01b468b8bcb00be02443e984910cd64d9c46e8ce303561b321b0c0f100d201ac10e8ccf00da345c5e5802900be121464c84770906351424f8407047633d43e986df06c206ac67183311f0d0d8610e806901e201ac667823d81da049a11dc043010203b40d28cab0d861afc370869d0f5e08ec092421d81e200f48bf8029089a112c03786b30ebe08747958fc108ee3ef424f840708c5087635a8361043a08f407880290896438c01e80c7004a11fc6eb809502e605e40b48ef4847b03c4014844b00d63ac4076806d1eda1acc01e8fbb010e101c96891911eb108761b083f10d661dd4014806d00d608f474c86030c1a3ad410e8ea4847b22e435986dd01e200f401480ed08ee120c8e28127025202ac05881ab047a0cc4779423d8d661d7c34d86b500da017c2038467086e1a64280823d26ea3b921f8c06901e20414035815287c706cc09343618052111c0368f6708963ea4359877500de01a4301860d26163e4c10ec4a70b1a0b3c2f2402981e2031c05c806f00da087401e80291a3a31547b4836126b63cac7d986030c1a3ee47ca82cf21ce1ad435d90e30e5a0bec1ed81eb10e605cc8e280950322374a1b0c21d01e201bc68e803d018e00941b08fb708aa3ecc2428dd322fe1ad4871809502e605e40b48ef086c33474078806b00de3abc07683611f6a06cc093821d1a3a01bc80c86b9229e46447ab43619a3a01bc10e80f1007a00a40358eaf1a4e3ecc2da806d1ed2148c1b0890d1a520f8c1d6835306ea22121f1c06f1f2a072c7d183f111660f8c897865e9a533474036806905e2464413f4d2780de031c24286031ba618347dc917f1f2a0b3c35a86bb21c61cb417d83db2549024e15180929a3b053c0144d099a1211442298fe09a133f5c22a8fd891ef09ac2bf4873818e02e429081ea831f114c6334029843a03c4037818f1e5a00a479288f700de21cc13c8f4691ef01bc01e8dbf11ee339c361809491ef01bc0b988f71b6533060d8876e91ef00940638168805303c4037818f1e5a08740638025005205cc76e80f1043a063c0378f2d005205cc0368f1721ce1aec39682cb017200748aa80a890e711542298f43090a3cda014c06f00d63a24076806d1e2e439c35986b50e121b64871803d022600a47a188731e6e) (ReplayFast.packedGroup 6 0x10ac0498da9193a39e404180ef25a1024e0bd80928327113401e806b00da053c35284850d8a3a047468d9f04f209cc74181931cfd1b160358485089a00f4362871b1b551b1624282730c061b1401e806d00d645fc35986b50dd6438c6558da31c7236b2362c03d00da01ac6d08cbb1d211a9603580c900da3a6c76182790c063a9c76282cb21ce163435986eb21be4cfc75190271d251a7603588b9180d1a66034806b00da332402f8279199a0b2c36690e3012609cc663457b8d861c2c10d446183b602e4035806900be007464e80a9198611fc0c880ef19aa331420381a308c1076e064806b00d2009c04280811996076c646440984f23aaa1f8c06b194e111c2258ec087df18a431284fe86c3134427041f9a0a219ca0edc2b7052d064e165929082b71afc20392d0803700a4078821d081207e40c9815b089212640a7806d00d2006c6788d1f1a460ac404381db04f234520edc06900da053c67881a501da009409390a70dc20b343808d1903ae05cc0ba92c519c1006e01480f1043a10240fc819302b6112424c814f01da017c00d81a50562049c3fc890d0dc235bc85387010596076c355865e80371264076806900be33f49b08087080e4644677804903de006c38b846282b7053c034836102b60d9c67f415b86c2106c0a7806902b609e430483ef06ce33f46818d05093e101c2c5877c87df01b4021806919e2347c44289171955056e021808101da01b4034805f07de33c468a8d1f034a05ec655849f080e3d1436186bf0d8a1b6c370869d0dd21d7c3d7870302220f8c18f84670592056a1f7c04300d20d9c6798cfd0596127c20383ef035606c466f8cf707e21d9421b92cf0b162efa1f8c02521c602540b992c487df017c1b38043012202040768069004a42dc693835321c633dc04a8173258a4db21b3c04301da06941f78caa86c3053c076806d00d20d9c2428c9f1922324c043849f07e20d8464b43f1880e127c034806d090a324c13c8ca30c12162c3be8ca486cf053c076806d00d235c46908cff093e101c0d283671a72049c373876d086e162c13c8d7686cf01a46b8849f010e01b469080ed06c108ee13c88f6832707e423b8409043a053c07880ed00d211fc11d8367032633fc0d283f0832703c40218409043a053c13c9361034a0ac40c943678812087401480691942112413c8ca2847707e423f8477081208740a78069047602046508c9105621fe211dc1f908fe11dc204821d029e00a40788069047633fc6798c9109324d841b381b3035634049c08cde86cf010c034806d19e20b2c02f90b50546202a11dc1f908fe11dc20480f101da00a40368069047632846498c9709320d8616586808477069407880ed07e107e6204821d029e03c4076802900d21a943fa87fb03f20d841b381a508f608ec64d83f182f615ec1f7d0e31a4d08ee23d81a501da01a4201804b088a08ec2538d2721c632ac6518603194908ee23d81a501da01b4034805f0476324c64b8bb919460b2c1f790b707ce0fc211dc1a500da01a402f823b196a348c68a82cf10350d9e1b0806919f211140348bc11a060fbc1f386650192031c3018d05094e23749ba8cad0a220f541b3868487df11e48e2436181da01a41b08403088a1a6405884a712221b1c49183ef177f340c3018d04924701a469d86031a79206e3018d248d8f01a46ab86031ab10fbe0638069004a0f740ea817302f605d40b4847b191d0d86076806919f234cc6a781a507ba24440ea817b06c107e601484090fea1fec352821d029e03c4076806d00d2017c0fc83ef093e101c34c8d1b19f234cc6a782cb034a461234cc0ed00da01a402f804b088a1b1c6788d0319ee484436f869903de202e1398cee8d8f111402580ed00da01a402f86c71a62345469d92110dbe1a640f782731a0d1b1e222804b01da01b403486c71a320b3434046c7834a03b4034805f0596436485b869d06a607bc6ab82731a150fbe036806900be33f468f8d5d1a6e354c0d2844505960d4c6b990b7094e180c6ba41f9805210243fa87fb043a053c07880ed019201b4034805f004e07e467e8d1f1aba0694201804b1a4e438c34c86c703de34ac687829705320ad49118c9e83f308741f781f88d03069485343ef87ce0e2465641f98052101c24f821d08121fd43fd86a5029e03c403483ef09221a04290851d009611149ba936d1016137c20f881b11ba069420480f101da01b4034805f10464e1432f8127103e1f5436f864321c61a6465581f919252376034806d19e233cc66f82cb035632d2340c06d00d2017c68d8cf90476326a1f7c49f01da248c24f848707de23740d2868100da01a45df91c5178a0b2c5e44bbf80da01a469d82cb1a4523760348bc111ba340a340c49f214d0fbe06480c700da01a42da84450d02346c67c8d330cda162c0d282cb07de1a3c6ff90b89247041405c806d00d2017c00e8923090e11140cc8d1b19f234cc05481a5059645f2491c06d00d2121c4918bc1178a2f245df81a5059642a2491c0cb018e01b4034866d238a1a3c69d8ced1a46467416590d11af11fee49187fb010e01a4243847b17a6357433684450c1635ca491c7fb010e02040348bb91936327c2228479238a328a3fdc0830102021406480c700d2009401387fb191e325414b83a902d11fee041808700d2327423d8ce88feb)))) (q (q (q (ReplayFast.packedGroup 6 0x170c2d54deda6aa19d26f2c1550a15378e1528d6e9a6334c419d4de18caa157c31c4cd183a633426eed12b0cb9375e2ac82250afd33a62a98ce89b9f194c31c4dcb8c3a33b26e2c1d326191aae355865a9b87177417886169b8340b48944dbf876e471a6cfc2f11b3d36f629090849b73107c2704db580ba109a6d9c31b0f9a41d2675c1d319d536b697b84e68ea71d4c3ea4dab8636192c3da4da9875a41c26d3cb2b0bb227ea6d2c5c70c3134f669e8fea9b470c6c8874da186260d526cfc1cb07c935ee18a91829af30bc46bac4bf0bba185a6b9c5b5250535c610a8d6f86360cd26b3c2f11acb12fc30c4d538636354a6b0c4a92199357e17882bc9abb16dc98f4d59821a33be97c8cee99d70edc6754d5384220cd26a6c5c70af932fe2a98cbe895712ac25b86169a8b02441624d41a0ce139269ec31b223934ee4019245112d230e1ee8671118534e632786389a6f448c19b831b1541330e1d08cc29a6705644ca42af855e185a698d0770cbd34b62a4902b0cb134ae0e992d69a530ebc95b4d27801a235a454c00d115134960e98d23876e4ada690c159246d347e0e083d49a3b1e5c9364d1b82aa48da68cc0a70752345667f865e952b4c7c54a4d1380623fca688c4d7006d343e8a2865c9a17072c0cd4d0786120b12682c649076e19d2681c1dd01a534060828155033933fe29087d70fbe1e343d6925499fb1a443424cf9a096474267bc3b5225240f48e84cf3a24641dc8944cf182ea0f8207dc1bf01f605aa677c65d09c71f5c398878d09c533b688e865e99d71ccc8244ce98b8615f2672c1d3030532c695d8cb099c30c2430b4cdf89a24c4266ec4d90c71336e26893112082138266cc5270fd1335e93383e499ab16f43f44cd187ca44bc32d4ccd8c4a19b2665d08d09cd33262a6902b0cbd331e91b904b223533161da8b1099870c141624cbf8b8615fa249c05d092521164228fea99770c6c08691149973074c95b4235884a08d42c04cb7836e034a65ac30d06a932ce3209230995f018c85d4cad870e0dd2655c3b521e532a6006885a994f08ac2c14ca5845615fa651c10d06a13286006880886a30d442734c9f801a231a64ec1d302f9326e07a8120992f171c2bf4c95836e07aa649c307058932462e3858289c7419c2714c8f8c8219145214c8d8c92422a5dfc0812665248e03292c8922f129c90c4699897e1a62233c08908cd025e022809691fb113447e49118a3a4c52487c2e12581243602192228fc7127c3f147d180761f42158c497056103c60e180f091ef010c65548dd8a424df245cc6931249221617692ac90830edc82a481f837a48aa3e7c0630f9d1c2e348870a9037047494748178d1e4c8a405c2e51fed1fee02a82368ff3171422047f58eca227a3bec58d0d4d1d960418085246d1c6e25e82e901a51c2e1e293348dd31b3c001801325691b6e32791ea8d8f18dc1bd42f985360be2353d21d0d4d1b1625e81c90d06150a352c53712151a7602c81208d33112c684467d94d62d4408689948aef00ec8b5446780d2035480844618dc604aa215c1ef05ae0902204c55f006d0fc632090930ce50d56349861685631014233421d8b2a4ce20adc3d521420f3a078c4b50a22150a065c56108de1742049c1fd04a9017e02b80a8805315442db8e1a8037163499e400d80d601a400d821d0052003402f8093029e3312049c4470d3a1134225806b0196024c225806b01e1032e03580cb01e3053c74540cb80d6053c2418e868127053c8e28e8c80bf0034035801b043a00a4078810500da072c049803d088e112c226869d0196076c02f815b1d3e32ec6d4415b80d601bc036866d238a181c6d58ea11da616b40bd858d103d017e035806d00be14749ba815b090611e474d8ec31b4a39cc75f82790102127c2bb8ea682b701b403583f11d3e3b446d48e7908fa46440408cab01de3b340ad8e968197032c244848707e1032e223869d089a01ac0658485238a3b0a065c4470d3a1134225806b0196031c036805f07e23a7c768847f04f219b47668eab010e127c20382cb21ce1acc3af87af08ce069c0d485011d723b3c33e8542812703c400d806b00d2024c646817b0086072c0068029020a32ac35f875f03b632fc66b82b1090611e46688cd50806127c23142b180d201ac0368cc9177a01bc33691c50c0e336c2d6858b103d076e290819e812701a400d806b00da33245de800d043a00a404983f119ae122424c844926c60ac413c890d199a0b2c33687f90396017c34791a5121e0d540c9c1a70fd1024e034806b177a12142438cd1238a111466d400d8036087401480f10196031c036806b00d2017c0a780930836111c0258445194e332466281db19b609e43018ccd19ba0b2c253858d0326327423d8cc319aa03bc0ba81a3001a140c97f850119b219bc2a1419380d201ac0368cc904f233341658cc503b619ac02f8c8d092205ec86e869919860d549ba851119b1024e10e814f00d601a400d802901e2024c6628cd10326335c2428477191a33540218d1c832701a400d806b00da332410e802901e212649b182b104e6331c02481ef04f233341658193191a32742308cc3075205d440b4193856203c40bd82a3108232fa049c14f00d600f4225844d03263b441398e971d16453c35986b521c61024375806b00da3a7c0f782cb0486) (ReplayFast.packedGroup 6 0xaf404f828b21be0e144b190e7077225d2873d1d112e9437e1d0869311720fdc1d6931707a6132c2ee8cb4a1bb0e8418986930716089c73590ed07ee480c0dd82e707b1436e2ec8938a1a326d42da90d1136216dc85a89b2a1a342dc3eb8731217a0844117894f2193446c4ba50bd8b8e48f285bd0b7136626d489485bb132542ee88d894ea16f26d489485b5216b1a4c18992eca15f16d491e50ad870241aa854c3812405428602e8f02a12f16342c48fb6a077192481d9054a12706dc04580e52179422e0db8168a10f06ec856508580c2425a83bc59b200941d601e80ef02ea05747a38074a0e3038403481c92315419e04682e501a5414624f8407085d0fce07781a302b9083614b820d0ba10fa61f983e90cd940e60d98124a06715542e9502d8bda184a7efcfdf0ead3fde2f685d29c27384c2a44da38c8a3fdc6d1502b875a384a813c5230a9140463478688a01b1d0c3ab8ef29ff30ebc7eb4ff784220a0a7f8c32126493f9622f85d09fbf1d0c7eb4fdd897e36827edc10d20913f6628f90329faf0c741cc4fd582aa442a7dfc4471fb93eee08684e69f63193c037806b09aa3ec2465c00d11953ec629b84fe86f701b403586350c5a0dea3dac31d0f693ebe34793349f570c841d783589f531a4c18686128ecf12643b341198a3e0462746c0a71d193aa61d38ea89cd70e7c73544678392119a73fc51f1cfd3e8604190d08ed3018c3b44f9f834a08f27cec451008201d27ccc7150d7245fc00382429f231d9c22590190f92005c00292b49f1f020c9bb4cd799ae448a7c5c2270589244e1d289129f0f205c2f9873f0b8247943094f85821a448a7c1c3a50cd93e0607291029eff40e48914f7da492196a7bdc5f724953d8e17192bc9ebf0f241e380d29c7738ec7794f598a4e4152768c05700b606521a5c5d3101616ca0b0c5c702c20e9c1178ed10afe18d40a5834a82c305847abc3a9014e08ac6834f558112023c2484f538116023c28c4f419146482c245437f86f209641bf4f3f9d8a3b4a741c62f0c62040a6fcc4251bf105867a985c71bae15542be857f084a0844778847f08ee11ac7aa81611e820e247414161811e3c0c0b080d31a060c5479f4f55860217c430a4f538a423d4631d937e9e9f08ac91e45358a3e14d27a5c6350c5a0de2107c249041d3d261bd8379049a0f527a3c6a30d693d162d186389e87052c0a482869d1707241ea45359d16146429a81c301a516be32a85ae9e8332a4693800d1a7a220a79fc07d01d13cf693181bb0382066a77acef516953cee26593129e7304bc0814e258cae389279bca7306c229ea79ac5f10ba53cbe1b089fc9e570a6c1ef4f278bd6174a792c61d0ced3c8e14d91d099bb194c66e4f21901639e2689cd13052d3c7e7d08fab0ce23eba781c08f1e053c6e332861293b30edc1da89d89e330ed41cc4119874e04640b2819c9e2f0ebc5214e7f82ca39fa78ac4d526393c468ce85169e1f155465f85eb055a174a786c2dd052d3c2e02e857c9e13011c04a4f0783823fca781c40f006d3c0629187e88ea3179c3de87509dff149c1f847338e660cd2753c67720aa3a9a77ec3ad25093bee09c837a9df3192493f4ef5962e0ebc56e4ef3876a0f82778c55524e2175c0ff8ece9ddf0c9c98e4eeba4164ce430a4ee782c61452771c64125d24192760c6551d8a18e274fce9f1d813b761da8a989db73b3c9384ed5965e0ed457f40fd86f603f431c4d43889211546a14ed38cae3372768c57f0c6a0d12767c5d70be20a5a766c36114393b2e194832b006d3b161968ec49d0701b40648e829d9304bc0a94ec789aa3a2a762c32f006d38d63208e3483f319040fc4e4380ca390a761c61b09c13b0657383b9155d05860b0811503ba065275fc65709b20cbc31c4a9d8cea2a743394ebd833e06740ee8ff29d73148c1f84a9d9a0a0ed454f852715393ad633c92c3173e149c5d54eb18cae421a757cb01223629e2756c0a711113aae09a83749d5304741a64ea78c8e2b62752c3b5072d1ba603386e89d472b841dc8aa69d3f0edc1da8aa29d3b04e49434e9b966e149c59f4e9781ee03e431c4d0383c6340a749c1bb07a93a460cd814703393a3629084909d17147c2894cf9a2360ed467c4e89863a0c6c54f4e87a5f644a2741c06b018e0f541ba4e7f89ba145273cc6530b5539d605e80bb07ad39ce56d86589cd70e2c84f4e699cba0d12733c3b707bd399689884c69cc74d4c33a4e618bb2287a2aec57306c110262ae84089cbf1a4c8884e5d844608b401b4e5b8722427a70ec6571c3939662938dfb224e415272bd1310985159e18d8db30ad6159c6764e558d1e17cc40b861323ca18426d9c6451b65394e97a84e49ca3028c0ed4e4f82aa06625fdcbfb0ced393630d85069c9743fc2a44e49908241346b74e478236028c0ce4e3f883e0d8271dd267066d38e603791a09c47388c82b4e359fe21972719c2e90db538be26b8d389a3b34742824e2589ae18e2711c7990f1e0d82710c4bf0a46151a70ec389210d386e1c392749c2f141c709c5230d1138363228e0c9c23148c40b4e0da11a0d82704d02d0cb937fe02882829bf713449724df98b8e08c42c14df7863619141ac4df5972a13445c14adb8c8219143218ada9be709cc0a94a95a2522a526f8c08b011206726f7c0632191170e32a82510aa6)) (q (ReplayFast.packedGroup 6 0x37c64580e71b2a038c6c092051b0a069401f80bd0412364410393bb84aa0d3c9a2917e8413038c6c080df1916039c7c88d94840f037c64580e71b2a038c6c092051b0a081c1048bdd13b513ee5ee84990936364427d8d96a40b02140d282d1240a405c3b7834f093612746c58d8d1b2e366c9dcc3eb236d45b6164829b22da0bd209ec1b3035235f46c0813d2742322a769c2eb17ba00c407f93b90c723b4c3298254a77300c4175859f2722095227ec4fd1b2d457624d915ca76f362c12c8d82a76b09c46c153b3802a090a9d8c06901be034a9d7c17302d14aee0d382cd0f5d4a5e04292baa2f30b2c1688d8922f2361a209c413252d4eb66c583691af94eae0d293a2a7530dbc6c253a788924e969b68d98a74705046be53a1a72a00fc03a86b30d364dd46cd84b720a2364a9cfc13f1af94e7614d8d86a73703749598c8b272a45a2838c4a520e2365a9ccc01504814e5e13b8d8aa72b112c0a68c8aa7270a6c17b472385aa0a3439185e4a7230d946c54e37810a38da9c7cd87271b4a346bf5381a7124e029c5c1511b154e2616c844b0ef94e1e3018d98a0e3127c24c8d931b2a023c83853858596019484d90cd03da07d414c90311b0d4e06645827184e2362a386c00300221c3248bc087092e01da3e0c6b322a105c60d087c11b1a06b40d88d7f1afa14440b847c183422f7434183e907a91ee69b88d7c8b7f0b3c2c384990f820b3c48b82f70b0e11243dc85d90b7d245e16789170e4d4dd66c482cf08961df46c2937526fb09646c553759b124dd46cc844b059e360c01f80750d66245e3ba8916a6eb0b3c225877d1b0a4dce1338d8aa6e3050c6c5536d84fa362a9b5c58d0806129c21b5369a4ee3f5a8fdc3a92061026e1d4809b033d1b4634780d31ef61b448fd528f862a186407082889d6b19d43208eb4a23b0c2494747539aba1d4c88e5367998a2d129b2cb2b076a2bea9b0c9d926c217649b1cad7168e0ebc58953618bb22b969b08aad07722b929b0c3b7076a2a824edc4f309d618e24ecc9d913b627ac1dc8a0293b327644f483af13ed13ee27b84fb211d3bd674f8ef4a6bb3fac56b511d8aa244729adcb2f1316043453053599d8a4a12773c51f1dcd4d563479182a6a714842454e079b62381a9a5c38925094d0e0a18bcaa67b12a43d7533780a60482992c05b02414c8e96682c2a26344c426251c780ae471a86fc5eb21bd4c768538769262b005c2175313841a1752797c5d9083e3cba981c543018a034a97fc4d11a394bde2ec89f89dbb0edc76e52ed958a2c041d78b30a5d317c4309492992520d826b1c44b0886358a972c5cd091d4b7e01a8426a54b074c83f48d5907e023479388d4922b094414348d5a54a235446785bb12294b4e7f5903d1fd14b461178cbea3cf022404691e6a59b007c01692cca4fb1a4c93e48d5a54a16f42db88d49bfb37f442052cd861208da964c08f0112123a788c6332399031606280c1011e022c78852c18c6218d42d44e3b863a38ea684c5b5089a34226dbc1791b6d4a9641f92a4a5770b4c86c52ad874248d2952d1e1124e246c2dc88d8a543135428d42af8cca17b41578ff6a53b094418485c507120a02754c2271d514a5601984db252339ec8a28512a51f0e9411382bca4ff14dc8d14e63876a398c779526d876a3f7c779524997b24924641526b889630b2933c52324dd495623585d0a4a7023404482c11055492e977882aa493112c63b523181da0f8a915c7b326e2187c2ba41f783de07dc19a50c18c8a43046b752238aea187c19a4c4f85b20b2c627521d969e04344c9521984e62f2a903c401084d480e8718094a3e719147be51f18a7e47ea8f5c9b5021a2e0a8edc627239b023404785d6a39701448ab51c78c76455a8dfc5f90c2546f62ad85d2a3730e2c72f51a18ab617ec2e9519d875e3fa41ef8d5f8516357a8cbc09b0589464617391e8a3170c748e551858d220e841e292349e7f3cfc01b4f878d1e17cc2e08f870c213d8e25e8f62a307193c2a0868899a70184669431f863e0cda669c06300ce334a0ecc54503b1460616480b4a18b0f7416690c485eb0bd48a7517da1920f1499a83f503d23dea8b7c527270545ae1dc8321072d3c9e2ad8f269b6345bc8b58db0a2e317ac910516f82f636c26d7c17b02ea36ba122c2d704891df6253877c9c9b3fa41d791209c070e1412882808ce7149c7f6903f1c9a19ca6fed353261936ee6c28dfd02ee380a6d8cdbb02ea36c28b5c1791db1213648d884d042a21da2bdc045054615ec04b5169807e01d28afd2d9052d454e96c903085eb454c17a515586420e628a2c1c302d11a5e1678696a267069489981249f473da41a98fa2a27f266c4c98527132110c691684310033004c00c909a9ac30b246b0512b895212742a3435d80c601941ae512787420c1415e511d8b6e1642888c3a10722397a887c4711cf544360f283a31cb543fe02e8236a1f73b2c01b8117068d43e696f8676a1db1ea41f28d670a99439e2be84771d9d437e2ad85aaa1bb12ac2f785d0a1a3133487d50c983c20f0c1fa50a9873e42a285bd0b712e942ee34983130b8e184a85bd0c91362261485b87d70e6242f4108822f217543264c2866f216e1f5c39885d9127243744a790d104224322868c66f216e1f5c4da85d9127243744a783a1062643443a188cb1986) (ReplayFast.packedGroup 6 0x361c1658d8905ae363416c8d9b058e03ac0038bdd097a365c27c83d9210e0f541a7832f1b020f6c1f585cb0a8a03f41b991331af913e616c85fd1b350b7616c8d9b000e12c48bc42098d0a18b42e84203835245720f6c58905b2090c38c87890f7a13ea013c55f0b0a17745ee80271afa13e432992d90406423c73c8d871b06361413d8c8b26da0822013c585004e092c6c24027804e07b4016800705b2426c04280871b0e364c16e81ff0966360c9d88c8b04864db637586b3229d426e16c849d03da426a013c02d004e06cc0d281b11b2e36046c684b9121d4cf60318065275235f21b2c66f1b0206941a780b71b12001c03880e91b160d946c693cf07ba0ef43a590f704b24f5294fc1b100c61acc00787af05ae0b349ee8d848f8b16142d287c51b21464e01f910384ae360a3b4c7e71b2d0da61719102848b02148c941b98ed210ba03bc35308c20912003c27100ee001c6ca81b91b220da46c280cf08a211546c78d99200a13b42c2859509ea365c6cd8d7d267a0b641238f8f1b1a07046bf4077800e365403b849b1b2e06e43edc4ed1b2101de03b8271a716322a03bc0771b02001c6ca93df1b2e454435e81b78f121f9a03bc27106d236140d0814d036e06ec6458d7f1b1a020c16b807684e316140dc8d91000e033c22088a3081a12320e3c085010e4f646c341b9800e36541388d7d037236040df8d7f010606841b48d8500ca07146c682d7038e365c3ed8c8b089645723edc27127450a0622191de84e3001c6ca84990fb636340e08d7f1f1e0da46c282cb1b12001c6ca82711b0212647c882808fb7001c6ca82711b0212647c88c8b06d2361416b82470b164e92138c0071b2a12641b48d85036e06ec6bf87db1b19001e1388d89000e0a069cb8c8a84e30da40038c8b253e09c4178815105014cf6252933d1b214a7e00385aba6da322a003c5ab1b1a06ec0e281c11b0235f494f8007268340643e44431808242c2003c0071b3216ac6c681c91b2e07049a08d91267a35fc04183691b0a01940d086b9229e360c21880b4a67b12a42508d9b267a364a218c3691b0a0b2c21853418b5636340e08d7f010607246cb81c51afa4a7c0038d9906d236140d084a507c6390c80c8d890d72453c9a045ab800e36642d593c4a67b105410e45ab8b5635f40dc8d81037e35fc04181c71b2e001c6cc83691b0a0b5c03281a10c061f946cd933d0e4d4d061378d828b570da46c281a10edd10c61378d88800f4f9c1b48d850342001c6c8858b089a10c416b8d8d27c2428c8a840078b56364c04383691b0a4f7c6cb93e703424f4c6cd93e9222e453c8bf8d8f1b06001c803858521364d041688d8927d70ab46c353e986d2361403281a10d664b2c16586091b1116ae20a83691b0a16d406788a3203a161423b8d8f0082114c03a86b30dd638ac6c3855b0b9a16aa9f3d3171b364f7c6cb84a5094236446c985eb11454f7e1b48d850342071c0e48d7d0ede36329ecc5cd1b254f5e4518d9286d34f749ec81a11b16099412c8c8b1b0601841b493df0d76365c39693e71b1a0b349658d9327ae35f40dc8d8107ba0be49e38d870b9a366a9ebcd8b04ca4f9c9ef8d9727b21b749eb8d81036e4a7c1f153e7a7b21b749f0c1a1038a07046be929f024d4f66359836927c54f1e16782fa86d30da46cc887384ba4f521b4c369019a45448a7844d1b06364404985a51b3613d44398d7c86d34df46c193c7191600fc1a7917f0d661b749ec8d8b06d235f48a493e0a7b307140e093d91af94f969c88d8ca7bf07240de93dea62f129c25493ab1b2121ce4399316a7c74f1c6455317a78e4c5a9f0cd7f036e4f7e9eb8d80a62f322c6c682db27ae36040db81bd1afe365c2549316a7bb4f446c453dba6e63662439d3c70392365c25481c11afe21cc7c753d98ef635fa14dcc8b1b1a0f74166937d1b0600fc17a829b1b0e3fd47f38d910b0a17349148d92a7af322c6c693d11b121f94395937d21ee4f568a78d82a7a3097c6c55317810606849e8914a90e7033c05d80c719160b5416d82cf1b0e36346c49317038a07046c08d7d253e095c4398d82a7a7018416c8589122f426c394c7af000e1ca227dc2d9092a12e425684b30bd2365c6ca8d9308aa245c29684c8840f0b546cd82c91b1213ec10352b5889a02cc163840727a616140498d83007e4ad29e9d22927a300fc9db53cf859a0b6c6c48d9b01ce12c48b953cd892e101423153cb84c636229e4c26104d236242df8d98a78f09946c553c59b124f0e13c8d8aa3a7474c09553c188a64efe220840d1b1d4ef6177821d097600bc06953939b3612742c282c709ea35f403181b1048e36141728d8725aa1e8c2f486712755091e0d8806306a648e486c90f50e2600541235239801e004491c5021858e0bac1738d851b0e4e046c18e2b20424e4a9ddc08503ea4d029d5c4ed1b2d4ac66be836f1b1913ee04285a51b22019c05f80bb017a02dc27d8c8b01c203749d88d951b02362424c82c905364eac86644fb8b4a36442cb8d99007e113403a86b30d7613ec3968d89240b0b249c944fb81ce365427d8499093a36442d28d9a89f7039c6ca803f0b0a13ec9588d9089f7038c6c08061010a16946cd82d5202e1ebc6be81a909f908260f882d10485081e06f8c8b007e038c6c080e71b2a02f40d292051b0a081c27d93ba840f))) (q (q (ReplayFast.packedGroup 6 0x322c9b88d7d01fa018c13881c70d9e41442178d930806363c23e817082bf093c6c8815f1b0a163412c8d9704e24dc46be80fd004a00ac00c81a51b0205349138c8b27123652138c15f1b0a093c6c893711afa03f41f38d9b0b1a091c6c682e105ce36246c390211c56365438c876d259e4dac13843e782be36149b88d7d01fa03ac17782e91b1a361c0d88353230d0c2e2d58d9882bf0c2c9b88d7d05d636340d882e51b0e02140af430b803635fc08080ff26e235f407e80eb00622f741f38d9b0616071c12a834f21ea06c47698d8c87cf0f9c2af8c8b049e36449e893748abf093c9e48d9087cf09646cb93711afa009401580071b2a489c2578d8101a606940708c8b049e36449b88d7d01fa03ac85386e9010e111c138cd9304cb11dc6c74259803635fc291825904ca0d3c01883e71b0a0bac12a8bdd020203fc185855f1b0e0214138455fa51a4464348932084cb0f9c6c2825905d64dc46be81b3049e364400d8d7f020203fc07e80eb00622f7481c86e70eda43d404280870026361c6c984370b0a09542e783710c7109666c68265049e364407593711afa096481c86e70eda1b841f38d850366006c6bf80ff00c603f401890f5252e004c6c3843705ca1614942825484cb09641278d9101d64dc46be90390dce1db41f38d85036603f42af842f002643d212cc3e71b0a4dc46be81b3049e364407e834f1b16099412c855f1916360c01f80750d7a4574842876d0b0a371a2afc26704ca36642268c8a82bf03f40af43ed8b1a00621f3d3711afa06cc1278d9101fa00642c68d9b038e09c69b88d7d01fa06cc0afc0eb214d00669168019086d006e0af801b1b364dc46be8083049e364407e80250056001c171827101a6039c6ca849926ed09c600d8d9b26e235f40d58083049e364403180fd092a12dc25886d51b2636543b6840706e610ba0afd3711afa06ac07e808300c6167c36a87a504e236142af8d8b06a636341a7815f0036366c00391c31b2e0f649b88d7d0036366c0d5800717ba19bc33d85330a62140c6c983cf07da0f9c6c0866d0a8a11e46ca459fa6e235f41388d850abe0d4c6c6834f02be006c6cd824f1b22001c25291c31b2d157e6c4815f04e236141278d9126e235f4012802b000e157c6c6859f092a126483880d32566322c3e38d808abf057c1388d850b3e093c6c893711afa00940158007092a12640698d9501c24acc64588ed1b01057e00d8d9b04e236149b88d7d0356093c6c880fd01d6001c17782e91b1a361c1a983952136167c0af84a50a02365c2ff91008037093c6c884a704e236149b88d7d0356020c03180fd224a42742af8d89211e006c3948c8a8abf4dc46be82711b0a362c1278d91094e06ac07e808300c6449484e858d04d64cfc6c1427182aa09c42af93711afa06ac041824f1b2203f42d08d9b1b16099c1328d991916161c8ac45a181064dc46be81ab01fa018c0aa82710abe02d480c80eb00620bb412a834f0249157e1278d9126e200c42538d9b05da095419784d9020509c60aa9371049e157c9b982708abf16846ca855f05d64dc46be81ab049e364407580250056001c2cb84b11b32034c8e08f448b4316149b88d7d0356020c1278d9100c603f424c85a10daa366c3b685971b32112421a455f8abe4f6a2cfd3711afa020c0d580eb01fa43d22afc155049e36449b88d7d004a00ac00385b504e20bb42af84950932034c6ca92b31e8a039c0708d810d66362436e877b069e0a6a2afc58526e235f40d58083049e364407e8d8b04ca456464542719d064b042d486330205093e9b88d7d00c603f45ee855f2266161413889051b0a16946cd859f1afe020c0d591250e5a1e8c1278d8d27a236249e383b70bd1093e9b88d7d00c609c45ee9133120a36142cf8d7f035603f404185a51b36093c2c2855f069e001c1ec866f0da5167e07f81010b3d24169b88d7d120a06cc9d54905a6e235f42af83531b1a03f4899858504e245e41a780071b1624148fc8d88920b03f413891330b0a38dc6c393711afa157c1a98d8d069e4e14482808307b64e32482d38505f60044482872aa2f30b9c71b8d8684e309c405891330b0a4dc46be80fd01d6049c80c8f991b0a169498b8d9aa26700cc8998440a2bb03f47f38d87010a4212899d3711afa03f40758495097212cc6cb8d930366021c853455f8abe12e46cb93711afa12540d980eb01fa12cc6c9808721e9157e9b88d7d01fa00cc00384410b0a44cc6ca915d191605342af8d81034a093c8e98d84a2bb00cc26c844126e235f407584ed1b2e06cc09290190b0a4dc46be80fd17ba3e646c2859f0b4a03fc6cd8d7f09523e3a899d3ab006611042c284d926e235f407e80eb17ba06cc24d90f5010648e46bf8d8501fe167a83bd0771b31435e9e88d84a1371bb438981f504830d4c120508f8b1a3f8c9da45a79afe068c09f8d808b43129c9e48c8b26ea112c13190d70b0e36622cfc5a10b4e18e227dc25d1b0503f616384fb1b3600c407e859f0bd609527a2cd9501c2322c22691508b3f03f49e88d89059a4f9227dc4fb01f9157e012802b01c2463a27dc2cf27b913e6092901b20a10dce22593a719150c2e2cf8f4481fb36141658d89000e00ac16380fd05ae363401280d305a2361c16c8d9b00622f7481885cb06163afc1e740fd804a361416e8d9505a2) (ReplayFast.packedGroup 6 0x1048ea80091b2212b41218585088210040f68d930032118a122c1a51b01090e6cd80091b2212b4003806f048a090c9518d87027a361400c802705961a7a122c1ed1b26021c1228027027a361416581ed1b26021c9c58c8b00c200640048d910b0a401c2188d8e848b0064013813d1b0a0b2c9c58c8b00c2245a121cd8d036206d427e8d7c83db00246c888a30b0a04f40048d91004e07b46c680191b0a0b2c12384f51af907b60048d91095a00640378027027a361400392a31b0e228c2c293bb031313d403cc4ed1afa06cc6cb4019801236440378007262e366c00c8d97093612846ca8d93217e17d445140198fb6002600480191afa13c409f82451b2d006600481a504b100260c4806b0032127c0048d92803301e46ca8027027a3614165801907da162c9c38d9a801301e46ca938b1916001c85f8009088e0992004c0791b2a009c09e8d8505964e2c645877d1b364e1c174858b1b0e38ac38c86eb0eda1acc219800900e9062603c8d95004e04f46c282cb2716322c6be8d8b031216140f68d9b270e0da42528d97029e03aa0f6c027027a361416584a707d90626013813d1b0a0b2c9c58c8b00c206246cd858d094e208448b418980f23654013813d1b0a0b2c9c58c8b270e162c8598d930b9a361c71586eb0d66445c13240798852009c09e8d8505964e2c645800727120c2c22584991b361a9c2c58d9903da361c04682e901a601ac6be81890fee01e20c4c1b1031236320f6c13d1b0a4e2c64580270596126422586a70b1636649c48d9b08520c2c0f68d8d05de090c0c48d7d23fe022c2d3418985de006c0038bdd035606cc0d28d7f1b2e360404580d30c020cc433681890a1a05aa121c13d1b0a021424c938b1916112c01382cb00f3018403c41ed827a361404284992716322c22580270596018403c817183621ee209ec13d05ca361c013937d2282360a09ec06d000e04f46ca90bf1b2607b40b88d9083db04f46ca806d000e12b4069802f11aa36642cd920a82e304f46ca806d004e001c0b88d97095e419c06988d51b32361c8a084fa82e304f46ca80272716322c0b8844d1b324e1c6cd836f059e4e2c64580611dee1acc4394171893e021c09e8d9500da009c9c58c8b03da36649c38d9b059e05c4842803f09f505c69c58c8b036a36340b887c083db009c9c58c8b000e235406984b11b36161c167836f216504f6036802705e24e2c645800726e6366446a845501a607b417a8d910b7e366c09e84bd096e09546cb8d93069e0d949d684f920a200143b686bd01f907b66cc81ed087e36420f6c5852716322c22a80270b7e366c25b8d9307ce459a013c0271b1103f62258074804f09c486b802711aa001c2c4858b1b3636441718e38804f4e2c645802700da01bc6c28d91089a362c1358d8303de00fc03a86b30d361bac12180b30869009e07e8d9b11aa16d40038373004e36142d681ed22ea034c6c382e1010a38ac6c6871309da4c5c4918d96804f0dcc07e8d9b11aa001c8b980271b22095c1af8d82804f125416f88d50036001c3e5843b1b2a0eec01c802720250eee9c58c8b05be235400387cb1b2a1154953437386e6435a1afd38b1916113401f849506bd0dce07e8d9b2716322c00382d903da45d46c38e2b0dd61acc1b98d91094e0da21b9d38b19164f049c58c8b00ea01049df41ed85b24e2c645849506d236440f681f51b0e0ab40f78d8286d3113435340fd91aa4e2c645800701fa0b8c6ca80d3097612dc6c88d9322ce1dac84e9229007e360c12b8d851c564faa185cd911b0a0dcc6c183691b364e242df830a86e70b2c03384952702366c25b84bd1b26365c043840706e60dbc86c90d5085d0dbe0d481b3273e36021b4c2cb05e212dc6c984bd1b2e0dcc04384952716322c01f93a1210a09160d48d80827b0bc46cd84bd1b2e019c24a81fd040a360c6c382c9027a091217acd8905ea07f41028d832282361a17ac4b31b2612e46cb84bb1b3609541b293e308aa0bd21b2c1b3036a4ac217ac061010e0b3c24a86ca8537103410e4271a786366212ccd81038f053c6c54171a1fa071c0b88d86838f128c9e58205010e006c17881c704ba3f9c1b7933d1afa1ebc0d58d7f049f4b1481891fb0589071e34d85850b363644203843682e34f2c94984fa82bf06a496540fd81ce0da2075cd81191602c405980fd00da03ac6c28d891b16057c6c693b9069e42920afc0b100da04063b78d8481fb03f4003810105c6463207ec01b005a007c017808f11aa364c6cc849f1b22165499d40eb81d6001c03680fd1b0904066c08c8b1b1203ac24a800701a604046c2815f1b1a071c1b2834f1b020f740588495000e2f742a181711afe04ac372874f0776361c2e58f1506c6362a0e3cd8d07ba322c059829b26fa36646c1859705ea3f9c9ce415f9b02322c080815f1b0905c60788d93093e1f6a0afc0070d0603ac9c883d8820303ac00380fd8f8e23b41a791c31b1903ae17682ef1b0a23b46c6401b97ba093c6c8801b1afe03fc08080eb094e129424f8d9b1b2e364c2e486390cfe03c2075d3711afa03f407580250056001c12c8d9704e2057c6cd81c7097a034c0b892b30abd05c60af8d9b038e4dc46be80fd01d605c42afc6811b0105c61278d91029a4e54645817107cf1db435e915082e3093c6c8939502be366c12c8d97029a)) (q (ReplayFast.packedGroup 6 0x1e1cf90ac800b00646c293d1000e0d3c00c8d852716322c0e380050012362407482cf0592003c6cd8d871b224e1c7f392b50b6a168c9a38d92800f00646c293711afa4e2c64581c7000a002400d800700f2362407482cf05920b340078d9b1b0e36346c89387040a11348a880270d6645ec6bf40798032361400293711afa002403c8d87040e440a03cc0791b1a00646c293711afa4e2c64581c70012006c0038205004e35fc8c9914880f300646c293711afa4e2c6458005016602bc8c9917f0d664a7c6b54027a58a40c47f9851f013500666c5800505ae363416c8d9b001202e416e8d95059636249c58c8b038e360400c8d83229e1af43c482791b32115401393b90ed1009e00293711afa4e2c64580191b06453c35986dd015e0d3c0954019800a0b2c1358d88801f00141668d8d0592361c1678d9b059636149c88ff4800b002400780271b22001403c92b2800b003c9c580ab001203a400c8d931b02009c6c893711afa322c0758d85000a1acc36e86eb114616149d987c880334dc46be938b0946128400c40059b0203ac6c293711afa4e2c64580ab001203a400780271b2245fc09e80051b1e401c2c293411f3103ae9db938b191602ac6c480eb001202f4003914f0d761cb40808d8705f245b46c641018d761cb4359877501563624075800f004e36440048fe71fea16146cd93c70fca0f6c6c68e750cde178a055c00f0012039c0558d9481d7003c05893711afa4e2c645834f01d642946c240eb869e02c49b88d7d2716322c9be8d83268a453a055c0271b2201e624d93aa804f4dc46be80092716126425384a51b2a4acc00ccd9b01d6365a007d3711afa02ac12280ab04861aec39686b30d364dc46be81ab1afe00640808d85001e01e46c4801b024a0db41b881891b22009c6c192051b0e0814127402780124acc05c80b72716322c00d8bdd004e363c22891de824b002405593711afa06ac6bf80190202361400780791b1202f49c58c8b0036001c0928d8722da4eda092d2c503ce4a32055c0190202361400793711afa4e2c6458061216200e40028041007e43d46c78d83069e0752007d3711afa002405e938b1916006c0038bdd010a021c04180ab0006003c6c38d931afe45fc10292c50d6640c47f986dd0a1e049404d83e9236504060808d8902e20f6c0cb938b191645fc121800303d905c600c93711afa002405e938b1916001c0b881ed036606946cb8d81256606246c893892352366a121c00926e235f40d28d81256606cc6cb938b191645449ca87da83db04046c493711afa4e2c7218c8a82e34dc46be938b1916021404180ab1b0e35fc68690a4820300649b88d7d00124e2c64580e31b0206948528d8b069e0fac03c808501064e3a03cd3711afa00240718d81034a4e2c64580611c7900669b88d7d2716322c6c681b102024f749c58c8b26e235f46c681b1020200649b88d7d1b1a06c49c58c8b00c201e43d786b3027a363c0b88039007e360c0eac1fd001202f405c80b72716322c00d82550b0a00dc781840d1b2609746c890b31b3105c69b88d7d1b1a06c49c58c8b00c201e4858413da716322c020813c80f336349b88d7d0006004403c8d83027a1acc375824126fa361209ed38b22fe322a03cc00f26e235f46c680791b0a0d4c215871520324cb203cc0091b1a006403c8d81256603949c58c8b010a361c009800305e23f9c6c582671b32115403a86b30d361f1430a4079a716322c0418d7f0006006c00393af242500669b88d7d1b1a06c400480b92716322c00d834f0032361403c8085010e003c6c38d93040a04f46c790a11b060494851914e827b01e40078003069e4dc46be81b100124e2c645813d1b12039c6ca845125b601d209ec079010635fc0428d87001e0d3c9b88d7d00124e2c645801b000e04f49598d8107ba4ebc89a413d827a1aec39682f70532202a09ed38b1f3a322a03cc34f26e235f40d8938b191601843d790d90d661bf4370813d00f23e746c7413da6e235f40d880090036001c6ca92b301ce36046c4877b07ba35fc9d781d480f34dc46be81b12716322c03080090f5e1acc05f80b9016e006c5ee84bf27a203a46c5836306d6009c6c1803f273642146c8845520ed009e0fe841280334dc46be8d8d03624e2c3b78c8a801300640048d9100f2002427a8d90803305c46ca801900123644013813d1b0a0b2c9c58c8b03da363c0208451210a1c34043858527ad07b60048d91081a07b46c3808d02e236540048d9100de009c003824308824a8c0698d8d05d24e4a121d38b19160184013813d1b0a0b2c0048d910966364c25c8d9725961c9c17d83db03da361c00382431b1a091c3379262848f009c09e8d8505964e2c6458061003200246c884b31b26021c36a87bd0976179c6cd4243804e04f46c282cb2716322c03080091b2212cc6c984b91b2e4b2c39387e504b107b60b88d95003200246c88027027a3614165938b19160184003808503ea38dc96a90d90b0a1c843d190f71f3a363c20693390882366c0688697051e179c1ed83b5236a36320b8c019001236440378027027a3614165938b1916018400384ad03da4e1c46a80d305d2361c042817121b238dc87b8585222e401c6c7417183da00246c8806f095a001c9c388d501a60bbc0b88d8c83db00246c8938b1916090c2c290071b1e) (ReplayFast.packedGroup 6 0xbe61d483a507422e4c3d58ca70bea0ebc1da896b25da043467782f88beb33ac3d583a1074a0ea45c985f50d5a341c55f8c8b1705341e1d487ab19d617d435683a1074a2e4c0e9895f19162692356cb8503a6269a2facceb194e1eac1d083a507522e4c28086ad0bea04340e98cef175d17d618e89c312d633bc9758feb228e17d2356cceb194e1eac1d083a507522e4c26a85010cd61ab40e981d11a0e3f5c0aa85150a46125483989689a0f0a641d083a507522e4c653831d0f561d143ec8d0720ca25a2683c7430eae1d243f987450e7a40dc77c90291a0a0cdc1ef823d05b2434a356c31d0a02341c24a85230352242c0aa8ff90e8a1d2481b873d0fe60cdc77c8d0509521ab2683c963021a33bc5684ceb87420e941d48b93194e0c743d584d50a0219ac1f087570eb61cc43a187ad066e3f5c0aa85150a461524675810d136e12544b14ceb970a125455f4ca78f560e841d283a91726329c52189431476074c2ff8a409957135464a81eb0a721452653c7ab07420e941d48b93075e329c95b8c8b12ae074c5454ca7874a2a5c3d583a1074a0ea45c983210cd62a244aa81d30bce148c4858155201a3c623d5c3a1074a1eac53083a507421eac5198a6307522e4c645c649077219ac839865d0a461f5c48587431fa92b967bf85a48f570e841d283a917260c743d58b4b155e4d6c74f8c8b0a462b92645c3a107520e949ad8aaf063a19ac4858155212245525eec41b11f11eae1d083a507522e4c33584d50f56256c6ac8aa68f57191432e840b0fae1f542cf87431fda0ee488587ab20a92e4e5c98ae1148a25b40868cef15cd2e4e5c98a55128a293451883b703a64adc5294b9389aa2e4c5ee810d191625f25eeccef161a2f7458b4b9397262a6a645c95912f60edc933907297bb2f7418d864919d64c044bd4bdd953633bc5514ba192fa2c046ac8b1697272c0457f89711a4a2be224ac3af064212544204ae5a0d24152566cafb1fb625da563c64f0d1207041b9492385ae0b4c7ae49179fce09541769032920b084465548f98b8e329a476c1751de50ce697a833890e70ed483947f189aa14dc352864f0d1234e43edc1c124291f2e2aa855e8f8f261c0868b2a8f8b13c490d890a8f832e2c3dccd5913791ebe57293628f570554939477d876a3f5a3bdca4f15f625dc6ac8b108dc745541cb91c90dc638aa07fc0ff02dd002607280088eeb068c83a424185ae09023b7c1a502551dae2248d6288db11b494a46e98dd21cfa3b4c45522d10a0624c82808e531a3c91d4721871e3aa238ec38523091c6601d80748e2b0b8484343f382ea0fca389c38721911c3632791f08a6b135429a46eba0f63a9a014c64300511ba69a78e548dcb0f1c71946d38c7a3bba367c5211c8d1b1e1968de08d5b1ab411e438180ca1b1c1c0823f21611b1e3b686bd22fd1a9e0f083f48d3f1b84389939924211a5e0ff90308cff18bc363467b836a19c436945ff9de644bc83245058a8e141425f845f26a517d63eb874322a910c634884308b2f3ea42cb82468bd317cc38545e783a637f22f1c4bf0fe1170e2688deb0a0e041472745bf838205b2004c4b1001116ae3d583608b530e8434992348b4f017496f82368b4b04340be45a3810216860308e0a87070e0c87d811f20d5064e0d481928b3f2cc4086898c8a7b14f42d085170a260704317868c8a77034c29d85fd0b3e168633182088b3f483c28b459b8a6a11cc06985391dcd165e25883a11cbe427c07280088abf171c652450f810a1c72286c31d067113f60ba8dea827b0f1409e443188621a22188c1e9062113ee1dc89f4840b0eb410244f986421f32273c51d2635130629b84bb89aa49ba25cc499098912de03c8633221d125681d87ed0fe61cc43a1875d22463bcc8a38f18887f4bec832431186220ffa21dc4991f2110de0d281d6886b13042958dc0804f155403c8c911222015415a802688673d7c9aa8f7a88631a441fc83f71ec61a1a215d07b07db1fb43a1879721110fae02d91d887cf015c8ec43dd9d8619721ddc5ed0e150e06252843686e7469c3444371875e0ee4592436f80b201540ce436da0de41421b5c2491d610da607c8d1086cb0e2412683c11d5505ae07a816a86bf18f47658638866317b4185c64f0d1e1a1a17cce9f15b90bd62938e4a85cb149c96b850685c700d414b82e901950b7623891f4851f34bc7cb84511f2509c624391c4808f011c0bb92ab02b909961148d0684b31a3c18091be849f35bc8268d04848f1a4c1868618848b17c48ee4243873e4a2a103c3270706047c1a441ed864e0e0c93a41c787123aaa0c4c1c70c862e4c39f8643172606243228ac70b8607b45c8420585160e5a0f6c645158e071c1e683cb11f2232c0c4863f0bb2287434791f124a2411436841c7831219040f68a83038e2e743218ba10c8a2b345af85bd1b96084410a929d144107b632086431742191456681d584a2065a0e3c6410c8a2b3432185c31741065e19383831d61062632186410bda17ac5d04171857e0b1433592e4827b0e7c19390a90702447c1fb412583863fca080c62f0c6e0de2075c08105920a7486640b985a238da059c10d20fa139a057c51d015718f47c140a9851633e204dc5d9144901e623885d6804f02a406d902e8037036c05440198c6a18b41bb400f845632fa004c2ef257d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x419429587f10f3207443eb87e10106057440887430eba1bbc1cb9181227120064cd89af09a216c44de88010b76003c4e048018cbe33b43eb82110e0f1e341b0841b192116c62de85b11b7107ce1d48109021a328429882f9020a0dcc32781f3102a25844c881350dae1b040e5833107120c241e683cb02a601f436846959b16496a0f9c109021a043c083877b063a0dcc268879f0cbe33b43eb82110e861e343b28361083615cc400841d03e6203c10d85530b01086e1d48965040b19942fd9335040a46f20f9c65f04221f5c1d482990c861f342a781f30b02206434a87070435203e1d48c91137120061d483a5192219f23cfc3a919420dcc1d285b511aa1b5c37489970c8616dc32e867d0fae157c2a787cc8daf16f42dd88d50b6a0ea433286e912ce26e409a855f071208ac1848f4b251e184c1e68f7a821314c43bd82f90752327c084899d101e263c3cc89a70dae16f42dd89a11f0e268a3ccc52710e51b5e298865f0fc21d743ef87ad0fae1d0c3bd831d19da012410883a906e604244af8c9f05321e641d68fd7072e0f7c07781f10592044c36b90fd05191e6632b83a9101e19943449183266a148c29f854724a23dec25f809f02e11b0632f87df0f5a1994994902b0a91042629882f90ef60dcc33281d30bfe042455e8b7d169a195c360865f26521f7c1d687ad1c251b0646f85b50b761ba45bc41098ef614c40e985ff02120be41d483a5053205644b683ad0f321b041988d948d8316d40e9815912da0ec42de879f22361cd439886f90eae05fc36083e48f3f074c0ac896d07620c74332879f0eae43b23cfc74322120e723ccc1d3063a197c67687d70fc2084437a87430eba05fc1ce83e501222e4a298c77b05f20ea4298879916ea05644cf47998752487417c877b063a04344d487990cbe1f5c3c6836119da106c1088573192226c23ccc5bd0b7626c400789b28a630ea490e82f90ef60dcc33287f10a620eb43cf810d12c626a44db865709a21a2429185070f3240dc3ec911b0cbe420410885b5100223e23cfc77b05f20ea490e8531075a1fc41988b848a631fc414c90f31fae25b43a287470fb21be43cd865f0cba42042b7861b0312141c28581a9094214c43cf87a521c61c1448681d7248a2e040078b7e92db3f7c1f048f991f216f44cd873f132d23e64de873f137123be32b8688900338544d9477b87420e941d4896d05f20dcc33289590cae1dec5268945149629240e984d11002106c27087930f1a1d743d4906310e2148c52a8805a4821a22400c3a5075223e41d283a90ef6292417c8a4b09a2251452683a112da291c6dc85bd0f221e343ef87a9210244a48318a511c2229523bdc8ef05f20ea4086897309a2201440083a512de33243c887df0cbe419484085bd12fa25e47c3877a99930ea41d284e11b72106c47cc8f90ef523be1d483a1074a25b43328af912e2074c47783090c2e184c25f85b5199123be1d483a515f20be457b8ae911de16ec2de8afd001e1dea477c3a9074a17742f68eff1afd0dce6cd83a1074a0ea4477896d0cca36cc0868373149936ce17c83a9074a25cc4a28e0d09a234f420d85731b6608443bd854f0b01366e1d488ef12e20e841d283a911de25b4332837315f136063328d8086e7074c1a78feb256e348c3ef83ad1afe1eb48c1864f20c6148c1b9496d92da29140868ae091df0be41d083a91b3619141d28dc11b96260c4a384d11a7a36cc32e82110ad6153c3eb89870f1a23bc2c04dcb821a296c0ac8dca9bc3149c2154dcb8c8a19743eb874322aa442c1d6833114c5370617c83a10752366c322834f0cba1f5c3a18b27130205648aa910b1b81371e23b85d09b830eb419892ec9b370c843228299075e3fac95b92eb0fae1f547cf87430e721b7c7f4835921c2366616881f505191fbe1d783211fd64adc97587d70fc206a40768f9f0e861d743708fe922aa0f7c3808085059205d48a386810a4a075a39eca730a4e29c2371d0d323910d6e19087ed0fde1d0c39e83590dc60d6a518ca53146225ea6cbc15924d936565ab899b14de2b945af4d9381120afa6c8c15916f604345404d8f87c244bc8944b9385162e4a6c6c2910ba9362e31a86331b1304dc0814d879afe0cea6c2cb1b163e05646ae92371642360e1458f269b03494430c4ae582b20434572442b82b210aa3b1c0c31d8a1d8a518c10d15fd25665188959021a2a6a6bfca5512fa04345804d7d821a341a59ccb3914c62cc42cf8d069ad71eac8c4495b844208a401b47ab8f56256c4c647638cae1d8c9ac495b8772256a6b1c593200934e63c68dea9a230f843ab87590e621f6492e4d0d9bd605643c5879121e21f7c92c83989a0f41f46f54ceb99de2b82653cf1714a9322e522910b14652e4e17882be958f0ed47928f188ea7190c3a947bf9ef21efc7c647c5875e455203bc1b100ed1eae1da83af12d51a960e98ef285f30ea433587c50d4a14e41d482f90a6e195c33583a107123d2490a847123351a963d582f90cae0ea4335890b24361a941ba825126311fc6659877c8fd72a144a881d314bd1eae1c482f88d5b4d945c546a585f213541d4866b1216486c94385130a6e0e843348665227a347c0e082ef242a1fac30945f58b3e41949ad453789aa19ac33486650a6e49fc3f885c90a250be61d0866b0cca0be429b8ac70d49) (ReplayFast.packedGroup 6 0x2c08482f907520e8410291230e6e1f8439790f11b0a25fa102c2f907420ea40c080f3001604243328cef22461cbc878903f063a2c9c4c0820502b2195c11a4205a2461cd43c8831d1bd64454553418187422c74079800b063a042417c8181043e0564102421f8752264a0c0c18101e60424005831d05f208160c49300835b04d49a5418181e6042400591230e5e43c418e8399075a1df491b903f030219941458b670c9e1a24291850908be475a0c0cb6101e6002c08491230e6e1f846ae8b6301e6042400591230e5e43c417c83a9132605f40ac8b5882fb360c91b4171812e430c387400b821203cc0058cef15f1002e079810902e20ea4677800b12e105c60798109074233aa005c1d300160f9468787570c3a4d42005c1d30cca0bc40b885b500160cec39a87ad1aca1532005c1d31a220b342b781810cba187419b87350df21eb40be81832466418c2a681ad093632f4005857a83031f5c37a873103060c7c2bd417183a60bc4332865f1a621f5c3ef82110dea1eb40b7c1830a9a024425f81710c2d03d676e8af481e7042417c83a50742199410280f3149a29145258a4903a637ac92f906310e21e4c2918a550eba193c40240f385f20e94084821f14f629cc079878b1bd503ce33583a507520be408483a1040a087c52e80f314f629cc2688159207e48bc283845f0a4603d43eb86f50856060207aca69210241945438817151503ce53d8a7309a20564434841b09ca1e2c3c98791207e1bec3ef922f0a0e05f40c084a1012203cc07a816f02b238040e581431fd6343415b8de881eb21ac46580210066197483284270c862a2c7c38a8681e7056499280f301ea052c7f58d0d1cde0ade1d88cae843f081417c83a50742087c52d81d310ca2184084866514e217fc92f8a830a9a152432786c1097e148c2da8689075a1c346c092b7079a28e210fc20505f20e941d081090cca056410f81d3056e29646f5904120ad0ade0e985230a4e298c3278689075a343452c421fa0fe1bdc37986fb0df21f643c7903f0f621d6c6f58a5902b20f841f283ad075e0adc291821e856f28dc47783bc843f0bc4283854b0c3612fc32d85b50c3108161d483a5128a0e844a38299040a250c1d783211fd64bac3eb87e10e861d747f4915507be0b24371420585f20ea41d2894d129e0e844a38657040a252415b821f0fbe1eb443886c112ad0ade1d483a50b7a16ec4a8800f12a508161d283a912920ea41d2894b07520e941d0838905f225344a281091bd61e2c3c890f10fbe42044a9800f04a21fac75885bd063244a41028956843f0ea41d2912912ae0e941d487ff2102254c10cc5c50dd104a633285f3102e1cfc38686170a820f2c8b141119a56415a085c1bb23050426172865705f20e941d4810907421dec335810b11aa21ac42c886510be1ffc0e981590d8214c2085c2e5026a0e94084865705f20ea43bd837307420e242c1810b039605340888219043e0564094421f94ce16f42dd8a7d001e29fa10cc12902b2296c2a78a7a825339bc67180ed025200f48a6411182120e9465482e50cae0be41d4877b06e60e844a38949129e25343cc89570dae1b02085c3a905f20b941c48583026a04241d28ca907421dec1b9810502a601ec0858111128e252c4a4894f129a1e6426889570b621b5c4a8865f04561f5c3c6836108361a542c04111853236c40ba82b7057639bc7748ee101da04a402481f10431042e1728135020a0e240a983a905f2160c1d2810907421dec1b982991d0a3b6407681290dbe1b643848111075a0e540ac8db114b629c453382bb2652042c2de821f1e090e5608483a519520e843bd837305f20ea44a38949129e25343cc93290dae255a088ce8501da3b640828f2906ea0e5412d8f1d1e0a0adc0248e070221160e07f816d038249d22a7c5ff0d822a0a298c65f0fae1bd43c6879706c248bc6fd841b08be298c0bf842b812212421deca79076a1cf421542e582120dcc1d28a3506e60e9408482f914720e841d48943146628ec0e9877b02b228dc26882e51486193c1de8a3d0d8216ec0078a3e877b13442d842359fae0e741d6874b0e0e1422084c3a102120dcc2a78aa70cae1dec17c8b27075226040ac88b1115a14c433483bd099e186c2aa85f50b0618e420782351d8917d68eb88bb247a0a2c2da9105246d0ef61d081090752153c1b98aa7026a195c3bd82f9164e26040ac8b290a6219a433285551d7e160c0b7879f0f521f5c2fa866f077a1d1c3cd85070a4649323a5c45f0516475a1dec159115622bc18e8fd7073a0eb416987070a8e15240e7817b077a1d2c3a686e1016a1f3c24b8d9d08fe39da2fac3a9074a0e842fa479f8e861e5c7eb8507075a1c1e29185270d122cc22c1c5810afa08442da88008a9f0e8417c83a9021204344c184d10a621dec18e879f0422153c2da865f0e0e1f5a2a7c5831c2a15fc20d89890a9e190c490479f87420be41d48109021a260c268877b063a446c21f8737131a1f843cf865e8a63042417c83a9074214c408687c7130613442d8897e90034bec32f453187420e941d4810905f21dec1b98b2b154e26045938159026a2ca418e8389163216f432f87d70e861e5c7eb839d075a0a2c1988f4b0bae2ce422f926883e70ed46c741098ef60c7417c83a90a620424086810703e620041da85ff10e6)) (q (ReplayFast.packedGroup 6 0x72c693800d1106191432e87d70f1a327c1b088c91a4e00344418645115219743ef87ad0192031c03680691f62232c1eb88db076e38d42a686991a7e4e247b246d7993e1b040828d27001a220c3228cca8d8301ac03481528d63003469488908d3301bc036806b1f463ada34ad20d0c6649ba218cf5f08610c461c883108ce719cc6bb8fbf1fc119e62e885d705d2457a339c6990ed635b22acc5d913d906b619781ac83fb15640fe857e8c470f349aa443388663d7c18545f583924c841e845a58cc218422bdc08b196d153e330866907fd152e34986128a63002c1624339879e33f41ec41b99f76043419c4013a63a004c0dc4509810637ba283c0c107a913967128f3e88c3137426d80368857127426440f981f21a72205c3f31e8e4a621dec3bd034606ac74043bd9c6239b21d9c5630526174a1cac3951d1e068c73e43958356069476f4373874a2282120c1b106a61184120435b811a1c6a1a8c061059e129c858431f9ad61eac4be4307a05e0be6710926e85a74bec32c42bf9fd63fbc68242b99146175215bc06300ca3a82107c62d0ba507c67e290971ee106067888f5281ff485407f80c70a3a11b4765417d8fc645dc828416f8d1e40b202fc48f00be122a0adc2930ac6083a094c07d04fd042e0aa896c81e71944394400b8752002c08589a500160ea40858129137603cc3c8800b0752042c17c89ad17ba0d82094c0f30f220be41d4800b021626b42688db9133103ce17c83a90016042c4d684d1025225ec18e80f3137e208c41386650e8e1f2c4dd85510c46192c32389691386056c386833105720eb41e583cd23a2034c928828b013e0afa0adc823104e1544311864713861c342f683310c2e0f2c1e691648217002c17c81f10252042c5868b83172a0564332810d1f0a0604397873515a240fc87886f90cae05f2085c2f90016056c5ae82f90016056c094810b021a05bc108822b06a2107c5cd416f8216056c094810d03e2074c00582f90cca0c2485e8b9b083e3eec3c9878d0df61ea40b7415b85a604a4085810d03e2074c00583a9074219940ac83070f261e3439b87a920922a8c32b854910e20adc2918ba107960f342f6815a860f042c09482e5821a37aa169c129021604340f881d300160be42d286f7206e1e3c6f58f85160d042e0f881d300160be45bd8aff02b2042a095c6470a4e19da085c3a905f2002c1d081f115fe0b4c1c48583026a0d3c0948665053249b44b68ed91cde2e3c1d983b1021607ac09583070dba432c77642d382122b0a15bc1d320c621c42918689162d07c600583a1167e0be41d0800b166e002c1d08b2f0252002c1d483a507420a640f88ae702b2262a0f8c4d115ce22f49ad82051bd63f5c91b878b0f260b4c81f87370a0e1434292852903e2143a11ac1d302b2042210fc28b0735086e52d894702b22912094c2f9074a0ea400589551502294c0ac812904361e5c82b8a768437002c1d283a1075204a4530895515121ea48314129874a0e84291866500160be45408a890a4e2a5c3278689075a0ea44aa8a6103a64a6c1d28a53075225540ac87430f2e0e641cd86210516142c22f91f481e7002c17c83a502522a2454080f30a46149c40b8a9681e70e94005812914a603cc17c8a8102b20e845308a8903a61ac45298a61075a0ed439f8a96840b1d143c78dea82530e84005812915ce03cc17c8b3702b22cfc1028b4b0bd646f4910828b08be48dc8219268840b0e84005812915ce03cc17c8b3702b2194c332873f075a3f5c3a385fb0d0a4884291845f24850606824904b0f8904a6094800b07520be40798653040a2c345838aff03a634e43ab87a903022c1c4388ba08303074c0c042058cca448c39787350e6240fc87886f90eae05f40ac8b9503a61a945d191230e621d5c0c0d30707c105f67eb877d193a0eb45d78b951bea385a094c00b07520be407983a5021a2e0c0e98a311b2249b44b69307171d04261d787410f8903ce00582f9075226b400583a9136a0ea400583a1074a262c0798955194225ec4138999134a134408487570f521fb40be89c30252388440b417d8cca149c1da91390cf235e42a341098e621e3488d8db9042232fc4dd40f38752002c4da83a10752002c4c5858512f6209c4b483af0b8a1ba44e1864906b63d62005c3a907420424079800b030205f4102821b001e261c2de936e843738b44c4420585f205f40c080f300160424102936f074216d42dd85bd043e08d40ac821a846b003c59a421f87423d3c5a1421b91aa16d41d08665001e1ba41848b470c32184c29384bf0bba151c33987a6840b05f40c0800b01e6042417c83a11666056410285bb0b7a2cf40078b3a840b2ccc102864f063a199489190e50e5e186c81f90f10a0e40ac1cc420599e62d020bec0f300160c7408482f90cca448c397903f21e2081410d821f19e641e430d863f0c8605f210fc1810b76199417c810901e6002c102821b22461cdc3f0872f21e240fc18e840b20ca186c31f817d831205641cc8507075a148c344817d1759086e89187370fc21cd43d681d30cbe335c2a685b51acd081607981090016448c39b87e10e5e43c497e8181063a0ea48328cef0cbe42044d385bd1346003c10d418181e60424005820522461cd437c818105f233bc10f92a51699087e08480f3075233bc4c7420581e6) (ReplayFast.packedGroup 6 0x1f5c0e587430bb2455450881550752224e0538521033522460558abb15322a9455a88730f32148c55984711d8d222e89487d70e86220e885916b096f055414584b688e7148423943719a662d6a07ac0f5154a03d41b88ade81eb03d41d78edd1575105e20b901490cb0c5c8224861875a217e1c892ac88630c44218485b817a402a346c64d0bf61a3242cc53f01a520d608288328adf1cc42b783349067493c6cf838085870ea416141c5838a13fa219c70d08650e0e1c18a6a86b70c241c0400d801a0d6a2bdc00d0af510c6006843088c3003423044e5801a1392413c00d12b51d8e00687628b3700342cd4009801a00222cbc00d0b2d208e0068d7a86d300341b44409801a10221afc00d06bd09160068244886700342194819801a4ef240ac00d217d104e0068412901f00348504809801a4d62402c00d1d812006006925a8fff003498147f7801a45f23f5c00d1f0d1f3e0068f5e8f8f00347c047bb801a424a3d8c00d21f51eae0068f7a8f4f00346814535801a14d23cfc00d1e051e6e0068eca8f1f0034762477b801a39723b5c00d25791d2e00692a28e8f00344874741801a494239ec00d1d751c6e00692268e1f00348f14709801a4792383c00d23290c0e006830281a700340694037801a00da29ec9331ab2272a137c26f0c2d14ee2b08e2e80db003434785ed25e211c416e806d041a14f41489251208a14ea37bc6b1041b17b423882dd241a083431686d785ce1ca2036c00d01a202fc067806c8157130405544f78c7a41b21a5c00d014e493c46e8e8d212606720b4c3df05160bc4987413d815e28d2088c551063a0ebc3258dab0f761cbc3aa87451ade0f7c8a08396815705a4055811116a102ae0b484f7015605a4104834b027a1b5c3718d7d0bb2272a09ec00d071a1a3c09e882b073e17b406586e9204a0d1c08f811721f6031c0ff8ff68dd318c431a83290dcb1ca48188ff68dc7176449946d794d619f4683434b82d213dc055816906961b065b585678bb2283a1a5c4d10d1e383c1a585d913960eec2b389dc869700343478521074619b43128ffb119e17b47fb87290d0a174437283c9096a034c68990348413156457741698156032600692ef061a17b435b8355203e133426584791ebe05a42e840ab81922d4405581118bb22812055c0c916322ba4358898f169a05645a781d3015629944b683ad066103260648209069613dc36092f70d1e1764499811114111b4622f91708d831a3c58f8b61132a04460ac81110a46193c926434b84120d2c27bcb5b0bb2281a1a5c0c904121b44268868f1c1e14842ec8a0f106a272c2f6831d19de041432783310d821a1433486d30052383450689dd1e4e156c1a583cb09ee457a369c5730ada33b2368c00d0d1e233c5b58b610bda193c38683310d0a07242918d7b02de185c2e284bf16d2190c704450586c2106c28246c1801a17b4347866d0c4a189c39486851fee17440e482e7096a340c68981988413003434785ed25e21adc36083090c2e133423c91f50ba20824148862d0da2072439446c1801619b235bc00d25e217b434786250c4e0c2439486851fee437430b81c905ce4592358c00d07521a3c800830925e64c3c31386250bda1ca486e82910c2e434434244738752029c746819d08be3792055c3a50d1e02ac31e85ed08e60c2430b82711f1511ce2f6868f08e611e430845698d1e17b467043838cfa33ba064caef15e62b7c2ac8aeb09a22bb40648a471ab225bc1d480a7061234542da816e81930034449868f1c1e0e944b781d30bda0ecc06583831532191495b8ddd075a032227cc4f90ad20d8209ec65102790b0e05382c2823b05bc08e861088e700342f6868f0c2205bc97882090ba247940b4c62d0e5104760068651266a479434240c7801a1ada037c00d1cd101b6239853a80d717b485d40698a3a11c493785171ffa13740b44025a0b2153200ec00d014e0e0417f830f0a42493c0ce857b099611ac756400d818e0c4c034800d003a031c0a3839f00d5007603480c7004a007409083a303ca01ae34983fe80d30e44063400d9a4e031c036806b00d2232c0a981cb03ca00344638809050e16d408e88830c8a196469687d70a461cc403792791fb6216a08ec0c700da01ac6569349023a0eb478088da80df01bc0358e448b87149c2e146998cc6185a33fc1550f8916b624c842e87af0ebc7958fe8818f031c1c483d688070ea415e43d7801a235c06383d7001a220c20185c700da01a42d68da28b5f084469e45ad818e0034441840304d642f2201c00d119a100c32288a90cb61f5c3a190c1001a22441d78fe922821aaa201c00d115201bc03680690b6a16dc469934f0b5a236c2ee824f04220854141830910650f5e1c78ca887030ea4445437b875a466208ec06f00da01ac33f9286818f22a406383d70b5e1b040828d27001a1fdc037806d00d601a464f88cb24be047465081d320c63a147968f1319ea0dec25281b3080601041c088828b5f0f5c36081051a4e32a46778c9e87af349c45481cb001a0f5c1bdc06d00d60dd41bd83ad001a01bc03683e126521d642da87d90b5e197432188d287af1ac444140c7818e0f5c035806d06ea0eb433f88a9039601bc46592890a46416a1ebcd270d82327c08283d719de32a21ebc37b00d601b433f86d28193148c8cc40c78dae))) (q (q (ReplayFast.packedGroup 6 0x252c1ff83f700fa41ac0f093050012185417787ab07b10026004928287ab4bbc1ea42fb9c0a0bea455cf951f26111c6974005807a00ec0024673915619ca454c8a91a963f042258fb692a70344877494b828a4b9a4a3c0ab14dd2516328901091db1df4476912286bb1e341ae44739bd60d840828472921f02340449323058124368f38741232e034a47ec3af0f8a05d48f948f99046185a384c709197d1e7e46e879f1d5923be3478e0e8afb15f454548598a82216246fc68f0c2d236e0558b5685bf0b7c12a47f7870e1fda00ec3a9003911b628e846c8aaf02ac5b643dd8aae0f723fbc6930fed166e26a859a91af06a490041d983520762132c0a504c916ce04f8c928a7f3f446ab84471f9910f63298635087a1e6a218c53f0861141e0618506887b10f42d9406f871e1e6c0374473883611ca037c7b1006201ba218c6910c9e10c2121c22d023e090a469c321073923465608a3d119b35644b248cb8a82468a464c75d2339231e322864315a5152e88d8d6f1541102e281840a81430ea4050826485db36ec6d78db71dad086e10d8c8a81270c4c144828701260bb42a548bd8bb2276233dc4a90cf522ee2ec892c915f04346d648ad9d2a0582455cd0911fa356c2278d689153350c6a3844d1f6513de2ee84f6914329e469e8ac4911734f44e5484988ee18520b3c46102ce39ea400c5bd01e91fc67f587e10eba0afc2548d231cce10260d490cc8573102415c47c786b227923acc09f091d10463d3819e81f3104407c471f879617e47d744118cae18ec46a85b50aaa48f48fb86e3194a375c384880f082219e2384c231044a00da371c63b0aaa3afa368c1c90a8515f652683b514b915be01b880107bb108c2be43d59f52091c00485a88707133426580d286e302fc06781ea86b341943f0875d0fae1d0c1da843f1e4644e208ecb430b762c7a07cc0f90d1e23542da85ed023903e61ac85bb06e22d841ac85bb06e203e41ee8b6d15de2c7c1da838314d6206c0f68197132a09346f08d1f07aa3a2c5ad92a1114615ba1c1cb5106661fc43cc8873070605543688b5a86b30dc41ee8b0f06e20f7407c8b4317662e941da8641170e0d64546881b1372074c6f08bfb1732148c273435996860ed419987f106b21e64839815517321b4629188aa86e30f742db85bd16e20f742de85b711a22d8c07c8b2110422bc41da8b5306e217fc4398e35059e17640e8852b2199165e04882c08a9f274c6ac8a1681f303e4003c007028e39aa07cc5b5070e0c4c38986931ae6195c09a83650c32443418988d50b6a165c34984b10f8e034c2a780e1251e054c02c80f923610fe62dd8bb283bf077c1fc456f89aa14e474e456d8bd618422b3c6610c311566384861087cf122c1f3848e89f319042938e0889ef0bc430943ed80ba37fa1eec5b50caa094486f437187be1d5c3ac878d0fb215b41ee43698786034a103c22d040d0d665468d5913710d2e6828dc31ccd0ae61b48dce846714841a5420f859e433209ec3b91eb2149c0ac83ec815f03d40558b7316d62ae45798111046626645b28b55015e29b41dc8321041e2d740558b7307722d5426a8fdb0e5e3fb49339054815f0ee4190820f16ba1a4c199813d0d2602ba119c11101ea2ae45798b6501562dcc5b5823314da159c18680ab16e60ee49878381051608448c542338d262d5419083b9041e2d7428f84f6841f19247ac852709a21fb487c87970aa2337c3688b6e823313447299122822303d45798ab901562dcc5918b65022226640e985e70212149c0aa8b5d09aa443a088c0f516ca02ac5b98b2315e62ae45b5811914da2d541dc85d9141e14841d480a7041e2d74238917116de0444267872124dd046607a8b6501562dcc5918af316d62ae45aa83a7077223642ec8a0f0a4213dc053820f16ba11c408c8ead0c0e183c1d980cb070208cc01b420f9cb2149c0aa8d0b1bf904f62ec813c82af149c18d8f590fd215bc3f6413da6be272a07ac4f9027a191407a855920ca1f5c3ea87430e721b8c44583b90642323471a92eb06b2148c885916b0246055c10781b30bb23664424871e841f1d0c8b5828b221617741b884d51e4e083c15c84fe9117156407a813d09f21b8c83287df0f5a1f5c3cb878d0e621a4c5748fdb148e2bb49af8aeb09fb37ec27e88708dc702ac4ca896f0772323471a85dd0dc63ea42da888b227d13e609e80f50ab202ac57a80ab13362db4322869316ae19743eb87310f1a3f6c537935f16be0d7626884f8851b0e7c8dc413d81ea15640558abb156e257454c86931562419445087d70bb21cc44ee8f85027903d62ac80ab01ea22a4322865d0fae1f543a18739115e22ec190910b22d63b8c1ae8359035607d416888ad0bb20a3482991c891772b7c4b78d2515d922be4cd8b2519722d9a456d0650fc21d748398e3509522c7c1ef829f0a1d22a60558abb1532257455285ff03a62ad2450cab520ca1f547f686411566149c8b785d91c1217744ee84bf1969224614591268ab344344488645015603d4450855911522c74646865d0a46149c3eb8b1b0e86147c7f8890a9157147c48548a986423fac64682bf25d61f5c3f084a90e861d748b58f1922720b247d047218a4612522acc0ab01ea22444508aef15d22b7c2ac8721148e348c67781cb020a493a450c0ab15ea2db45928feb1a52) (ReplayFast.packedGroup 6 0x17ce189869322521f547f687d70e8624e449e892d125615446d5838f099e24dc8878155221624ba2e4d20d24de177475c459b83a6363a1eac5c507a9158e22f93108a7f148c1d689448a771f5c3f087310e861d7447644f78faa1f847f6875d0cea13dc1ef453799ee357c89c450980160eaa283d03d1ab913fe086833b0ae63502271c523075a1a320cbc0cd05ce065a154c2a9030512de2e290b489570a444b1448d8626171470143f98f6216f41fc40c180420302119c3a904650b5e1a982d688631a4c43241458ac20512216c60321cd10466f8841087d702248d8416785b619ea060c0c102cd06ae0d58508840b043410240ff811603fa16bc2d70d3d011e0d18046879712ac98943a787221a9a1d2c1e907e90e3e8b78d7509f10e362ee8fe486ff2c0453c8b7d1a42269a1bdc3a3070e01ba1bbc3850b510dce09a81528693147c7a8434596060d8457c43439d9a2852194c10d25f2138c32c43278bda40ca15bd2e323d90a36168910884df050c27f425ba1321c446cc422785fe0b9c16084870c2d04260e9810883ab2e9c4dd81d3168905b683181d30a460dec1f041178bda47d42e8862d0689022608b81d50112045c00385c50e7e1a3c2f985f504b20f3a08bc11702da206c044416d91de045e0b68117011105b61c7816d044e0e9448983090c6a0ca4162424b8d1e17b4978838311f105b61c7816d064e096c3288729079a0adc34785ed25e20e0c137416d8d1e0e3c31e834902da001c32783450d1e18f42f6820723ea0c0430b84791e660d0c146416d871e193c347816d000e193c1a2863d04964bc4374853b1fee1dec3198f3886bf0bc46a243498a3a14dc33643458dae081a19fd3671769081e34785ed040e1ca2098c13106fd0cf64658822865717b446f43298bda1a3c30b82df88f6174215ccf071fe6070c345416d82da07040e18688849b17b434787291fee46443424207a3d21a1207ec03f01f907b61c1848a832f09142e94117864e001c0f68197026a081c126811709b2040e68f8102805f00bc2138f548493031c4af8036840f081c19380070c7a07b40cb85070492031c27242b7a4f617b41938207022e0e344058eb0851b02242f6830b000e1a3c46583cf05ce3fdc2b1828c825304a4069428d8bda0a341a4811f0292045c1c6880b10290a3631886350dc9096e32883cb049a0dda075c0eb071509563e284b71fd1090e139826b02dd08be2ec89e681130e3c044409d8a4211c404e859a845b1a6424542239de6398c3ab85dd0e86387c819412d8a46177434a411d914646b42e84111a6c20d12075c031252102e612288f88113001c04483a7074a090c117936102220f4433586650c7a0e7c1ec824b044608b419e88191eaa10c425f801b099a1244488846f006e095413a826d04b6184c2ee82450b9a17240d0812d00e204441e884d906be18fc27780eb06e602e44dd8b1115aa2ed45cd813d174d02e620f8fcd1f963e247e38f750b72129405c40eb823a12347c68ddb1f360adc3df842d01d5095609784d91d92040c42d87ba849718f41a486370c6218d4194832b12be473433c803708d601ec146882304fe3f9c79a82548487052404483430496090c2e38dd705bd090e0038089074a0d0c29f811f022e0cfc1e8866b0c7a044440c8f550485092e0448343023e045c19f866b0c7a171496882850496194c1f58f55057114fe85e936087b3228c1ec834d806a0d32121c0c713b6254c4b3853f0c061834121422f845e325c31a834892a7254c6a7844d1f8d254e22984451aa120664a991d88f7f20643df4953884e18b44af443192a610c240acf0d04fd161e2c485871eed10c640a84311f8e113c7e748159fa220547e949798ac2257e171814492a709d44b347b196e22dcc2db855686e72e0c1b98b7b0a4e2e3a246c48d023b16ec2de811d17660afc569448d88b61dcc32c4373970626945978b8f0bce2b0a1a2cd571fa6112c7e84089811244741138309068a244c194837312be0a448b88255029209fa1a6c56107150d1e9768ea3076a0edc54d4345845a4b1a16fc28905be0a12044c345045a08bc111863d073e257c1c586350c5a15841a383eb0f62023404480c30baa123412a86030c123d0a1a2c34d068a18dc3188635023e18f44af867884df09bc30848199f1a3e6c14e8dda902b110c7e64431889211147e443d988824ce445180d126250e7e2e28f270ab617ac790438b9d9e1742146c0cd052e3c9c2e98255242e09fa121c5d3101609fa0a2c46f0bad024e40a85d0801317645cd4007871639ac003839f028a00241a6406f83ca0ffa003c007073e1a4c1c5831307fe0a344bc83d91146254c21883f70376024c121806f1032032a4a9c4cd01ae12321ecc38b07b110c61cf925287b34c141ec428da60a1a4c9af838b073e39ac14681bb131210c44a9854287b339ac189828d0b8a08640dd828705d60f624c4c147068e18dc318912c8b27164c4ed49679312259c22384511f9d26267e48d4f08963f1a4c0c8a3267249c24bcd27d0906186414d86168ce7122c451867292db00cc21349679aa2110c6aa496383760f621eac3d51171252e4a58d16801309d4004495f811e11bc037495b92b616242c58fb892b73da42c38f7292973da42258f6c871b174c2ea808f018d01f602d842680130e34349839f04da)) (q (ReplayFast.packedGroup 6 0x17649b08547073627ca088c1130112044426d856501ea197c3eb878d0e621a241bf85d919aa14f42b0863f224638fc79787ef13c1044e26d80b9022e11ec10684770aca02ac2f6868f097e03240b9811b1196044a0ccc62f0c66093208dc65f0fbe1eb43ee87710fae1e343a187310112176429e85610eca448c88d80490ae60d0c22b845d0a8e15342bb81a91b9a0d446ef4113a5520cc2088c4db117902e6064811103ba078c05c839f022502e633281911112023c23580b88227032419e814d028e078c0ee85211be2044c01080a30d9e22242388ff28227091406580c90a4215942138f410ce904462b28801019205cc2b2865f0fae1e340cc811100f605240a881411e6231747e08e411d6603b40d2823d0dbe1b9c370877721c61b643b687890e0223dc21b8dd90a8a3f0c27484ed09de0fac7db8f5b09320a0402484c51f5a044c2d8847f06c2134c2328fbc8223066426d833d0aca046c332856d07b20f4408880f4823703242b2811b0d320cf41cf867a8333136c19e865f0faa3fb434485650b8a0d2c13e807b04f605240a081990cca185c4bc85dd084e40bc1bf93611d69066606485210aca076c0cc860108fe0d342134601819214848179353114603c41f7866d0c02136c344856507a203d41bf85d91e3e107c31f434b8b8a136c19e865f0fae1e343a180890192159435b866512f20f6407a8675084e028c768888902aa11c41a585d926c23f5c2b046b78192046c2e2833d0aca19ec34cc979084d19ee0649353114619d626d856507a24d844b380f4867b1a3c96e85ed0e1a4bc419e44938a42028c249465385224c3a31fca1513be27bc64683b90a4e04b450945c382963cc47d28dd90292069c37f803b1a95046e08d8e508b3f150c88092548b37293452a8a490b86292a2c6c9111fe515864f78e3f13e101be1d1839100dd14de2ec89ee89b7443406444ab82b237ea1aec69307421b5a096c3d3025a1fa2064c08901910d1620d85748437056493441579fa216347bc40c9895603240ab84db0d6e1a3c2f6800b0662232c7998227079d055e064865309b6086c0ab86e90c8a238c32d8d7f0b3e1f5c3f083af219e1b943ae8cf082af002c0648157068a15841ae85368ac30d1c6ac831e86bb44a43f0875d0fd215141f04157a2521f5c39880c90ac2055c1ae85271ab20c7c3f4435d95563f6c4c24157868e2ca40ab8aa6843703243298c8f0cb61f5c3a1821b06ba2a2c5418a5512ae08d4521435d8ca6323c064865b0fae1d0c10d87d51fda2a743ef87ad0b3629ec5398a3b06ba29322cdc63f0b3619c4831463f863e250c7ac894c8a6f159407a91290fae1cc43c6867b22521f7c3d687d70f1a002c1a285470a9a13e40e9863f0cea1fbc4714345a2521f843ae87d70f1a1cc474483350da6084429b83448cf703242b08e3f09f22ca2329c4db0ca6027e238851d018a1354995919b24de070c33d848f013e1ffc1228d8c8cf7181c6c683828ca7136c28e80c50be7002c36b456b9a0a04b4420421b8436298a2b0cb2715523f6c4c1434b8fc21d743ea8fed0fae1e342b0856b1c7e29bc51a834b14ad15ae3f0875d0faa3fb453c8a59069628da2b0c7e10eba1f547f68a8314720d2c52d44db89b601b42b280ab0bb2197c3eb878d0a7a15ac86086450cbe1f5c3c692f10bda15cc1a1868f0c9e1c3446586850a46382425f88f88a7b273471f89ce89b719ec06486890cb61f843ae87df0f5a1f5c3cb878d0bb2136c329853d13f628546e289348a7b14f42b083b71e5d158620f8e3f1e5e0d0c2cd893689b7159428e84710be640bc2478057084e158426d85c88be703242b283ab26c217cc3f486070d1b148c34a46898c821914346467b8bb21a244eb40c9819212ae2de856501e9032604480c886ff196c3eb85d9143627a44fb835d1441032633d869901920e8434992ef0dae12ac374864506fd1ba64b5832915890dfe255865b0fae0dfc19486e486ff1d0c3988eaf06fe084444846e592fa269c4b5835d135d1b5e28e8471208e18a431385131cf648340e185f1048a1a7e1c187588d3319ec1d084ab0d2603246478a4314f2196c3eb8a550e860c841ae8a83208e18a4313910f00f20554145839c8d131a644a0467b895619ec344882b0956176434586999ab2286a346c5d913d11a26255882b0d121a2e2f68433886210ca344c5d913ad19ee45d867b0c8a176432d892f126a24dc1ae87d68cf717640368940871b45bc1c693108ceb25cc71f8970895702242554653925a278c4ef84fd13c112ae25b84aa8ad724b419489de895715ac2558693074217cc18691290faa3fb43eb878d0e861cc41ed8653218208442b99127051645ac1a2838f15ee3f6c4b94653a2521f547f6863f071e42dc1948abe8c7f2af46ac896089571a4c1d085f3061a44a43ea8fed095629cc1c78a7089571a4c1d085f3061a44a43ea8fed0fae1e343d9866f09560e3c2face3f14d112ae1d08a7f14ce154420f85750422444472d84ab224d17ce82386290c4e17222b5c5d90d2644a43ea8fed0fae1cc432083130be617d431f90c106363f6c2b587cd099e194c509838f1429194e89487d70e86443c0aa910b13dd18fe6ac89de8beb0c4c34991290faa3fb43eb878d138a27444e5838f139e17d42678db9139917d689487d70e86443c0aa910b138d) (ReplayFast.packedGroup 6 0x37478980d51b92020407386bf25763d943af85c31ede03847b587e30a021b12070c0df1ec217347ae828701c1172e0a08e988b87037c7b080d51b92036c7b680dd1e26039c3648789093215142634287a1fa4a4a073c09701c309d47a640db81b63dcc07080e70c060a1a2dbc4ed1edd168638c8d1681cb02042d08d1681b7039478980db035206947b7859b89e23a6206dc59b1ed2129c0738f61059e038468b80db0b4637222cfc8f71c31166e0738f61059e038468b80db1b9200ec04080e51e2613b47b784a90352452a269cd171eda252c22890051ecd104e5fe866c84ab0ebc89082548767029c488816508e248341d985d50c6618d4313862d0522443c2698413058906760ce828b1a35087e1d4912903e60ed43eb87e103961d0c3ae889307be0bc40aa821f261d05a618e865f26de33b40b487e089f7022453a44dda2461cbc878831d07520b0c1c0828b05e20e7466b81550396224a212c0f90fd105960b284dd221d0a4e10890ae804f009c2aa807905264a04212846089a7148475687070a250d7e0e9875d0df60f941af8ce486a3171c8fb4205962a08145a480891526134c1a884fb15b214f61d7810a86a308145a484fb15b20ebc0448a93137e2eac0e983e10eae1cc41a8912282d308443ae88348217042c08291230e5e1cc4878875702d24742085c521014e0ea4927819d0396042a27dc53d09a613ec3588bb68a7b14f41d684fb176e19441028b49137e1a3c2f68bab0d0a074c82e453d89f603cc5db44d39456134c27d8bb7124e10dc2e3803104b20a5c19344fb8a7a13ea2b7c52b0e4514f62b7911b0e6214f22b7c20516920ed42b791d10e8614f63ab853d175515be108828b054228ac19982c30add14f61028b4922721a944df859b19f20a9429e459b840a2d2489c829f0a7b28ac1d4853c8adf08145a48a93137e0d4471d81d3175515861da80a70a7a1d5c3988743224634047eb453d9de644e40e582f111260e040aa8904840b2c5488689bf171a15845cf81590a7a15bc56c8bab027a2edc0448691152608144308fd68b2f084485e40eb8aaa147423884d501d516364948f588adf15bc0f283870746427a2bbc5dd1fb915be0448b15152615845cf8b8d06a2341a2b0c53d124e0d7229ec303257113ee0448a9289a717645d843ff8c96191c56e43038f960ffa094c30302510d361a689d489970b6c25491610ce21d42262cf230d55124e3c6873109fd0f2e1da85b703e633dc2ec83d30fd21aac0d48d6086df1d7439b874911d90cc6537911b15e90b5e002807484bb13ec4f34195855a184a066c00522fd013e7f6812a80430dbc0ff8521079608bc010802300ba013c02c80550926244426586030c1a097413987f9032a48fc066419580aa01640108ebc819b148424885cf12220a5c06682c71fe60654198859f1d5602bc09f8e7119a64c2498584d3115613142d18bbf1a7e0b5c66743cb8a420584456923f06610dbe0ff8089052e0ab41e580cd0be2096478d866302c208bc87f87fb004216341b74535a672482c30843cb83fe0a5c15692e8845f07fc0448236815314d40548471045e2b541e191d7079600c426a8422845f08bc29ac0a900da223404f40a98dee05cc29e8693155e02a429a453d911a17cc29ac53513cd02a64b486b115ba02241848a4107024c3c10880a9154514d62ec816115a914361c88924894b08540448a40879f02f405d83ce871b1f5c3ea87971fda0e321f1c6dd0d36129498a83e288f311e433644d9804225b2269cdd31932111c6e844c58952129c7da44ab83624212237c031004208da232cf69094a3dba22bc0f907a50cbe931913b05810b461d685a883eb07d4168850e857719ac15d849082c70cbc0b1432d8b820cb221bc5c71bae37e42b7442d8b8e375c85e86e31de2203c8fb44238a3a11c494843ff8b8e0fde6eb83d986261a4c85d83d91b490fb61c1848e87d7043482f84aa87b3155421643cb8b96173476d43c38aaa48321bec9bd06fa2a421bfc423084a1e3a1bec10d17150dae122861086a32e3408689be869b2864086893e865b1954793880b21bd079e46e8ead0836117c66d41df83be0e8c1ff83f703ce0f04196418382b23f5a09cc1390a1a084416282bd01220a2c0c1924723a104e6397873521e21be48e881830516165a080c139037a0404943405f8176017a196c0d3048a0f2a0adc32d02b5077e1d183c303bd027e005809f0dad09362e2891484431954128824c82b708840ad434b88d64c4a1a1c32d06d509362e290de83b747bc24741818f3e181c065416389b2362208dc62b2001044e08a8410805f0f341c1401f803e00ba088c68f0bda4b74394868503920e0a07ac63709c902360468d928173032405c80a707520a6429084db02e615940448309121e0e04987821105160a4435883d10222132c1c180f50b7a197c3eb81130f2e1e343a181730f4e10440cd810502aa058c45f859b0b860e6c9328ca68227180c8e2827304ea317c6208bcb17c6314416d837c822302e406483090702159446e8ead08de36d205cc5651002136c05c839f0226197c3ef87ad0fae1d0c26680c90a4204440c084710236076c2f8853483b711c42908181241a4c4c2ea863306023f9c73d8165018e028c1f68910823711c425f85650c06483434a85d50c66148c1458e7b02aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1d435986b50dba1d843e480170841000e0a4802b1ed2345c0018f6d1a2e12146e484771ed6127c20391ed11661aca001c02b1ed2051c789843b000500ae02d8c3522ae00ac01680f700a6154c66e4053881a2602016c089264900ae02d840d22ae014c016802b11aa4cec2e08f7080a7045402d843722ad011e8e48e98808b11440a48d16800704ec74c400180020ad46e4400180ba3dbc0018f1301b63db42a2849b02ce020426187830f021e1c8718703008e076404a8001008a00ec46b8f4d1a2e09b47b082f30131011e02c8e1900063c4c02980bb02e605dc023405981b63db402e8f6f00063c4c2a2849b02ce010c0bd8e570129000e00180bf017602f439e80e31b923d8407380590d8602ec05e80bf0e7a372406e87c31a2d016605d80bd017e1cf46e480dd01fa345a029c501012e03bc77280531b9205dc0bc8f131c32037407180b700b209fa05bc0030a02025c0778ee500a637240bc8e1901ee0352029c05d000618dc28080ef0a363b9404b8173016e035c78981751c3203dc029933708ea1e6a077c09702e6000c05d9214812f03bc6e481211e26038c7b080dd1a2e059c04b87d0824301747b781a901b63db42a281d700ba3dbc06d8f6d02ce06dc38240ef81b63db402e8f6f0936035c7898545035214bc3d2870503ad039e14c82a3053a3d347ae8201052d025e00186310c6e02f461a8299053a025a02ec0db1eda017424c80e189da3da204bd15f1eb9017600180db1eda025c27684f11ed23a640708d1700ba1d9c789901923923b940f187da81c33da4001816701b602ec05e80df01ba3d8478981a500260b3c1648f731eba1a0c070820b052e091c93140d582e6022409040979eca02dc05f80bd01aa3c4c3b58f61059a025c6e480dd1a2e00ec040816709e212ac74c40d59eca059c0d380d51a2e037c7b082cd09da13c47b480131d31035606d805d1ed9025e06d8f6d01aa035c68b8f1300bb13b41588f68808f05ac7724003800608bc7b482b51b92017404b8f6701b63db406f8f6102ce011c7b991430f06185487180e6808f019c06d8f6d093203bc7b280470d8903be06e8f1301be3d84040816701b63db416681a70d95011e0b38501008e3b94288817d1ed5011e06e8f13008e03bc215409780ba037c7b082b51b92036c7b6822f1ed212640b384171e9a44c404b441780ba000c61a8416887b1a3c30c442b8292386220bc05109de13a431c857923b1017615a8dc901b63db41178f690932017468b42b582ce035468b915101b63db41178f690932059c8ad42b189e210ec74c422f89da000e06d8f6d017e02ec05e8f6f0936000c2a28f1301ba1cf468b805d1b91036627984eb082d01760b380db1eda456c38c40039ede01747b480031b92036478980dd09390366040806701b63db40b3820301b2036c7b6849b02ce10f468b80df1ec20b247ae85930f0a43542e690511ed503667b980d91ec2037c68b80e31e26059c06d8f6d0fce1e1407ec16705610366040806701b63db40b382cf0856080c3c28f1321ee03742d0400380ba3da47b7800301aa345c06d8f6d1ede059c07e80d91ecd03f624d8041235d03667b5808701ae3c4c06c8f6100ce036c7b6816701fa3d74164820281fb015c06c80d501b63db426480fd056a46ac11740fd9a2e03f47a644c98d7a1e24269400381b63db424d816700061322269c16701b63db424d84c88007035c78980d51a2e036c7b681670b32000a02ecf6f09a601747b5859d1b92166606c85988b3b3dbc269805d1ed610f468b80df0b333d8416782c91ee617347ae42b1a1ee1c6202ec0db1eda126c0b385930f0a1e0c87b877721c601747b080d901be16846e4405d82ce036c7b68c35059a0b3c1648f651ee63d742cc8dc9012e3d340ff82b11ece017438c8d1701ba16742cf8f1285630ac478485010a0605cc2df8ee48b3b02fc05b840d006e110480e859d1d2d16667ae80db1eda035468b85991ee21da47a682b50d2d16667b980db1eda0a6c7ce8f6689a7036c7b68f6f0936134c6e480d501ae164c68b8f1301b63db40b3800380c21e143c090f711ae000c03a459382ce036c2648f6c89a7036c7b68f6f0936059c04084f51d32018c0d99008893b345c21ec03b01b63db424d8167235d0ce62318f6a82cf036c7b680bf016e30d42e181671ee211542278d171ece037c06a80dd00a210342768f611b923c4c22084f509d63dbc2a281a91d32018c21e82cf1ee616744028338887b036c7b6849b0102469219cc2cd1eca17ec84a41678b86036c7b680bf02ce0a6c2ca8f6709a6228c06f80d51ed63d846e480e70d7e1d7c9e641678b86036c7b680bf016e30d47b9849d0b9e3dbc2f88f67200a10346b185850b26166427a8e9900c606cc0b38f6101b2038c6e48f13010215142f98e1900b63a5c21e8339264a3d940b982db237517ce0bd90ab1f3d0ce605d80bd016e1e3c19c416780c63dbc7b980bb017a02dc17885f31b92015c06b878f1e260ce41fa8f650efe230c0b345f381b63db47b982cf1ede127404093310f4617922f8c5cf1ede036c7b6849d08a2345c06f80d501ba3d846e48f1301ce151473245cf89da170e06d8f6d12963da406f80d501ba019c24c84491ec237247898f710102039c87180e11ee60b3c3668287834a172a070c0df1ec2019c06d8f6d0932) (ReplayFast.packedGroup 6 0x2ca400b8a1511ce00f45c286510e3e0c24088403d81f22be40f983b5084a06a422b91290fc21d741ef88e1002e12a4472820e80572be45c180f9002e285438e8b8522521f5c01e87430e62005c50a831d22360844893828b072e0eb41bb401780562afc0218b29096e2e045c184db16fe155400b4043970617645bf802b157e191402282f10b8e010c0b78b84808b2afc57c83af1c9a0f7c12a828b0eaa0c9c8198fed170a177454e4043811229cc0158b83157e17645bf8555217a005c1088b811b7e17ac0219170805700ac57c404385e2171c4248d4c80572e0c015803d811229ca015c0f905320c742ec8b7f065a2e04321865b0fae1cc42cb8334802f02245398c97042243042dd8b4e80270edc6f640038c860ffa000c0031c32010c68b803d000213b47b7914d0055000600b8f13027e010c7b480131ed6000c70c8d17007a0db40238d171d32004c7b58f69093e252c2268f710006386407680171e26004c7b58087000230d424191c5008a429c7c781b11dca3d940c383e91929011e0018e191a2e004c7b58f69093e3d9c984804b20de477a021c095002f011c74c801709ea010c7b480530282252a029c0131ed6101c86a80430b5a3db200bc043002e3db42a280131ed61e1480740478006386402180171eda15140098f6b0942131c02387848087000c70c80431ece012c0098f6b00a63a6402c8d1709ea3da4984836c80b3172c029c0131ed6010c7b384050006386400b84a11f3e1b7c3bb80130671011630686030089010e02180530282345c02e8f7100b23b940df808b0006386401e80131ed6005c25081a9010e00048a582c701a612c47b982cf0c1a3d8202ec44d09ea3da202ccd17000638640098f6b0816005a029c0531dca022c02181bf00b2004c7b58017000638640008061007a01d4359869b02be0b1c06984ad20a23da2021c0990085014e00b80131ed6000c70c85030eea0fcc68b805d0dd9010e2428dc8802f3dbc0098f6b010e000c70c84ed1ed2019c24f801700a63db4021894b089237247b8827b02823d8474c80ed011e3d942338f73059e1a02047c0131ed6021c02dc7e525761c9a029c0171ede004c7b584ed1ed2101c24f8067010e014c7b39309088a0a1c7b8860d0c063d847b982cf0fa61b32029cf6f00263dac2768f69080e127c0018e19090a372448488f6802f005c7b74043800638640bd8042802f13b47b480131ed6000c70c84f120a202f474c40138026016c2db4013802637240298f13000638640bd8043002e3d9c0258097016e345a02dc0531e26004c6e480031c3205ec021802b0dbe438c02d401388f63db40298f1300263dbc2a2849b0162467a009c01301c101660a08d168027014c78980131dca068c04180bf00b211ec7b680171ece023c00080d5058e034c0e480bb1ec90356221849900ce1b2a009c0bf00b211ec7b680171ece110c24c80531e26023c00081c301a60b1c2788e99034a004a05fc47b1eda005c7b384430932014c7898f6f0a8a130c3c290d50501016623d8f6d002e3d9c221849900a63c4c0018e19096a11a47b78059035215140eb84c302e605d43c08ee507c603ec74c40bda0363e7a02cc0b10df9014e0298dc908f6016205dc2db124617347b940599eda005c7b380b10d663e7402c40b1802e3d9c34d86dd05023da4276802b1edd014e0a680910102005c7b380031c32000468b805302f23b9405884b3082a13b427a857b1ede3a64163802b01da06cc80c90a70d7212a488b8f73043a3dc2058cd17002e3d9c0018e191ed24c2416b86b30d361b748ef80b108ca08f42cd40539a2e000c70c80171ece012c02980b7a61247f2029c0031c32005c7b3804b0175005e23f80171b91010e0018e190086014c0a68f1302823a6405b8f9e817713b47b7802b016f480c36f4095829a3c4a029c0031c32010c68b91fd1a2e252c2768f6f255e1b0c370802b8006386427a92311d31005e0018e19002e00ac27684f51ede3a640d9823d0dbe406487186b90e32345c0a68052802f005c23b8f6c802f025400b8d16812b3da404a80031c32010c03a86bd0f1212e200bc47f1b9202547b48499000638640a681411e263a6447b81a5002e1afa04ac4bf000638644a5847f029a3724789814111ee3a6436180478dc23e7a015c4ed1146103c04780031c323dbc05b8ee5005611fc0288dc9008605e404a84270d861c24370812f008d02de259847708fe3db46e4849b016e13d474c40b78102000c70c800101da06cc853823d058e1b7c2bd90e300a723dc789402b9a2e000c70c803d1dca11dc23f80531b923a640bc802b0129026674c800306ce386204bc0031c32016c361805d8dc205047cf8e9880b7000c70c847b11ee372202cc14d1a2d014e27a894a808b3dcc1678f60805b12f406940178d361b742178017024d00ae91291c88007000c7b38147029204ec7898d171d320104015802d00ea1acc36e876f069e02ba016c1471e2604ec74c81a50292345c0018f67186a114c02293091ee23db425684ed0c06183406c8f6f1ee63d8407b84a9059e3e3c7728053005a047c07f40538a4206348e2402da66e03946e4402b82763a640a48d17028e3c4c0018f67186a1594674802b08a601149848f711eda12b427984ed0882180c30580d900661064342858102c20d0434e402b8082)) (q (ReplayFast.packedGroup 6 0x196c2dd80aa845f075c12a822701fe136c05e9129096e20842dd80b6844f08bc07f80bd01b203e412a81d7044e247a117c21103ae03fc05e848d045d095618181d6848f0224429422f9aba2082113c5e9263e208205ec1d70fae02f411380890e86083c1178237912e1d9442e422f81fe136c3a183bb01f21a4c1178fd90c52189c11b87650b92229a11bc0ff0b9221ea117c0ff09b61d0c0418085040221542ec839b070e0b4441442018e861bd404180810eca0802113c7d704470224105420f8fea21ba105c7970e86020c04381f1041e1d94105420f8f2e1d0c44b876503e102f631d87d70f2e1bd40418087010202f410786930162022442a82230e3a229c93488991fb234ea111c08910aa42f410ec7970e62020c0438211066a18842858ef108e22262107c7d7017a1f5c3a18083010a0e741cd8319075a386a05ec7430e62020c0428089017a1d944698852817b022405e8854841748bc44c41f18106021c0f840bd817a21fa100d245100507c642e922f10c5075e07f81f10b2e22dc05c80890b2e22dc0eb80fe83eb0ecc23886071111075e11088210a0e075a0f8c1f50fae022442b80ff1a7a07c20fac7430112075a0f8c65f01f222020f6c0891051077e830913883b3176405b41d790ae1d9444741c3811221ea0dfc089001d03fe07f81bf104903fe45280ff1182022443a81c31096020c042876503ae331c3a1810504221d5c41941c3810602140448875114a331c1088215217a246207fc8a5010e020c07f88ff11e248bc3ce87490eca070a0ebd2770ec903fe0eb89190bb203fc42541d7837e0d2441241bf837e070e0448874837f23c40418081248a1bcc8788765114906de0448a58834712fc411832a833b0f041b4417582ea00820cbc0e314d906560058089121d06361418363051105fe31d837f0af213920becbf50cd900b60de802c82f3109c02b82c482ef28f4086896482eb448c058416b8f56034c34382e10c2d059e88d80b082cb3f5c0ba9122804f3d5c013415f9a82041400e8211244504be07c865a824f03e432f41218c8a40dc3ec8d6f0526196a08fc2e700d50456978868a820306ec08040ffa5de0d72061c0c3032d03f62e3879481f70e241a140c18062030207bc2ef044d03be324822281cf0ea448640e586be1e4a071c0db016e03862e3923d045610b206ecd5915d1036e05b8abb0b8e05844ae8a99156a48f48fb821104563bc488d87310eae11dc3528795154902de05b8aee80df0c4c03740d981f244a205bc0d90666155c5b580af01f233cc33e855716d6190405780f90cb61f5c3a18e870422233c06d8b1f016e02fe3499127051647441d680be81b7155c5b58641015e03e432d87e10eba1f5c3a18e8704220ed467b9139098a0a2c1788403141503660448a6a817f0e149564099813248f2010ca89001e00843e5910d07222a1406483d5017d012e3c687970089003e0258a87004221ac0078a8901b603e406c40db8bd63c9c1488817005e0c3c42c40d980962a1c544855b0bd6483453d8f27051600840588a5d151615f410f9129129e1f5c0ac87430735003e0258a870042003c54280b9151103562ff80b08097012c01087cb150a16e4534404b8b0a2974010829910ce012c545864715122a543eb87d50fc21d0c7f687390eba035451d8d051082177c0588ef31fd23eac0d481f481ab16140258a89152a1f843ae87d51fda2a2c3238a5d00420a6443388690afa115c83d8f7d07be177c2f0840880972a24321865b0fae1ecc010886b01aa3d5c1d48521014e2a1418482c50aa202e4108804a81ab29745448643004221ac32d87e10eba036454285550bda0c9c06a82af0ba20acc23b8c9081b30324063c6510e3e01ae3948da90221012e38f86510aea106c2f687290222012c1e6846b0e81008654489d101b2031c0358021018e0eac06ac63b0d1e17b41938e9524e211e423e832b055a3242010c0c701aa2a1c32189d10bb22a142f68327078615540108a7b0b0242bc00b841b0b55031e4e880d9018e0d4206ac9d101aa03662ec8a8481ab21ac3f58ce9018f058420d8a8b0c8203ac8468f36817f02fc2ec871d13a102fe07c886b152a1f5c3c685d913a20d7453d85f5002d02de34983850626077a058c0b7161a005c57680b1161616ec0448a4d065225d40b085c70e1a096432186590fae1e3405f889b218233b454f86210c461384069889b08360e0c6de40b1817e005c05b889b0fd633a40b0841b12ea328c05840bf842242f405b40bd9aa642f205bc08916122c3457685bd149a02dc4ba80bb8652005a05bc0bb020a02dc57185d90cbe27cc3eb87e1249e1ecc3ae81cb10660f9410882f119da4c3c30f82910aea106c11940b783ca493c05b40bb9a621764108835b13e502de2ec89f28163022452640a998ee111c636408f811e279a051c08914d90276785857e81330654819409793ea28bc1da8a00812b256c0f8408f894a2b52045c0a9159501d60ac906303a605fc292852907c20f941d882a7243d01760aa926480b30ed4096405389a20e32017c71f0d1e185c017933480971c7c7d783cd03d9011e0b2847119f63ab404e80a3018e092414a8078808b134423940438a420ea4053819d0585008e01a8023046d005e0218b7f002e1f2c50a4043970600ac05c403d876a115a015cb830056) (ReplayFast.packedGroup 6 0x482409040eb813201ac3278729040e0b9c16e40e780424744058406b80d6193c34785ed0d0a148c39483cd0e3e049c3ef87ad0fae1cc40448569097e12bc2a380e70422059a035c0990c9e1a3c2f6868525e21c7c09387e10eba1f7c3d687d70f2e03ac03581b681d717b4989845f010a148c904820d0a460484075854684b317f41a5419f81f234620cdd2d307ae0a347d54099810a02620c1c0ed04b105e60cd9327033d02668868098825336d40bc4099862605bc2e285b506260e4404c83c50e161fdc1fe86032591026604482c306260e4426d88c7249602641d682d1025225dc1948afa8253022416183130722136c463924b01320eb4168829702522b24569931f0faa43c40c1896482530e44189809907920eb432c82d30faa084439c8df7070608e46d085f702510b4651e8a7d12a2293c1908159220d0b0e161806c858b1a4434384310f9d0b0e348806e856b18ec1d59046846f06cc11b42b18d1e184c34385590d090abe0938e7282cf059c01042ad88f2185a155c0f907e200842938a5b007a292a03ac1270fc21d743ef87ad0fae1e3439886f5015a3abc155802114c629544ab887900ea0d82155d11b1b0d036e06d8a34853b0b340f842819a0a210425483b706361d7439b86af07be0f846b7902903520a02118c08502c1055e2c38156841f126c10741b7853a2cac0db82310112296410a89fb061222c459780b9054f1c7c3288110853b0214118c29d165a2cbc1538da70aaa022485e85c71bae08c46a68a59055616ec58c42ab842222c4860817f154d0a9e00b8b31054e149c59388b1013d0a9e0448a5906122cbc14e8b2d1662191c00b906520e607e470487d70fbe0eb42ee84bf0e621eb430a854915c20d1c0e5912307123aac082826906e506de0db80b9165d06de59781270fae1cc4570911b036d0a768b885eb165e0a7459585c119d23c3c424429d844202e20e2c541038a460a14bc3c70bf21b6a04dc09b1751095e29b8afa8487241c421421993da02244e389f501f20ca4497882f016216c432f84cf09a21f7c4f887ad05f2011a075c4bf0679025604a822b044a0f645978089171e084453b80eb051633e457f40eb82c226945c78f27206617741028647165e005c0e9801701d60bd45bd40958b8e0f74479868f04322d5429a8297048623cc10c820502de095c3048094852f171c21e826d04d622a2075c22b02e603aa02dc185103d0046008805a852b0044350429380220f2a148c0110fe10a2600891ba850f004499942838022452a101c01104050a060088fe284b3004434042558022390a123c011266108de00890a6845f0044365422780221b5205ac0110169088e00886cc843b004486c420f80224492105c0112171080600890c683e3004486641ed8022405a0f3c9cb06623a1c4f641d78e96174c3139000839f021405541c39ab224da06cc0d916ed04be50985d916ed04865c885d9143903fe32d87d70e62446c079c9731ab22bda06ccd59135502f60219061106502b65d18089150602b44d78d5916f902b60b08b9d16fa2e8c05e8089015902f605c80f9172e1764510865f0752029c3eb8cff0f661cc43c6861b0c4202f4541815f0ae643aa05ec81b017102b65be89af150604346778ba28133026435387ab0db5026618b83a4810f171445140858bda1a3c2e3809881070414021404b8096079c3d49256810314ac2ef83f080ff073c2968548804f05844ab401181fe009c3eb812701fe02f4040801110fe009c3eb86450cb616d4453875700fe0f7c1d6868f0bda1cfc04c88211aba227a03fc5b505e205ba008c0270fae03fc05e808500fe1914726865b05e216d4008816f0385004604280bd00fe3fa43a2903701fe393401387d70c8a1cec7d58011015a020c6ae8d712045020e04280ff017a01fc7f487450242009c3eb86450cb616d472682f102de247a03fc0270fae03fc32f808910a602140418cc7042242bc03f408181fe211c013c089004e08440408743046d009e01380ff010e1d0c39880bd010603ca043c087025d020606c81d70102082a0ebc02701fe42bc32f40f381e61f143b2824681e721546b7887e810f1d0c3988083010a18741ce833510a901fe07f80b9110d009e3a182270faa3fb406c8027010e088c10880f3011201fa079c4710e861cc43d980ff06660cd4100820f0172187c74680f90689021e3cb8081010e02240f840878666082a040c74301fe021c04084710112083c03f82010172029c1c080f91bce09e46ea407f8e8602f4041808510aa49943e2839b10f6214c1d680f2804f036404380830f2e48bc37a80811eae009c0eb92451025009e7ab80ff011201fc013806d040221ea06cc0d9217a084411781ed01021c9404282110556022417880830dea02f404085c702de058410e9233248a008210ec7430ffa1d9410e422f81b21c9437a80bd0102021441c82ab05e2005c2e3923302de058440640d981b217640f6c1ed0e8608ba06cc7970e8602f40418087010a23ac91788fb041a036448f422f8eca20b2113c089046d075e044886281b3499444f40bd844e075c05e80ff0106021411784db01b20eec4538cc7038508be12a822701060214044886f198e227a113c25503ae03fc03f822709b608bc48f82590432208212cc25501fe075c11384db045e247c4438645017a))) (q (q (ReplayFast.packedGroup 6 0x46c5f640df8006312c029863b089a114c63a8c6b238e10345f68db501bd048e09f8c1b18b6048c01a80a900a606a403086670cd2198409d84f50266476c0be8c55088e314c23b808f0706315c47b82c725961afa09fc13f024702a402980350246114c0208c5b000630146208c5d0366180c62f816b859e12a4141412387de00d4001863b1882314c8e3840d1b6a2f8c7138c2881bf389c6184035a6862f5c054803507dd037607c81270ee6116a01acbbd179606cc03180031792052c5dd823d0dc200d43018bdb019f12a414340358006198430985eb000619843098bc91dd6228c01a8bd3071222142508bc505960872054c0a9179602a40678143177902a600185670cc2185c06780dd09ea050c05440dd981a0fbc029829b08a2301a06dcc6718d2112c5e740cf8cce000c2b385c502460fbc45186610c2e0a6c24540938596024c5e240b784ce3162057d26b185d02a606d80528127099c5e5404d800631146308c1f218a2f9a01fc03f179e01345e1408f98a612145f1407180e201dc054403f808200fc615407780ee063c5e84077888a11345e7407397de2f9c2268bb880470ee45274003800618942e2802304be437a011c0030b8a18943308c5d22e2437c2b6805304c22f2c229847718a5000e31391cd004601cc00180df0c4e1984180824501260daa039c27b0005008e001827b000602bc1898277004601cc0eb8adb000231740478133180a31740eb863b0cc2014c1fc85bb20ca2d0c03b84f6811f16f40294073815e000c13b802304da0c4c0678205061218ec614800118ba01942c5858918aa317c3048c59011e08fc27a8c0506a631448db874718b6306c10185450b722e9a011c6250c563bea001c3130005004e0c98072800702dc06e91db0006182405783090602004c135801300a6008c61e8bd9191230cc16c816b18da111c63b84ed09ea053c6428c11184a12a40f6416b88ee12141c18c7f17de068408dc4a30b45008e02986270236371c011411b8c4a0ac431d866108a60e0c5e18bc517b604cc0f785710b122ef45698bb316860814120864509ee4192011c0530c4e2f3c226811b18cd004e029863b0c7a0a1462e8bcb0046114c226920b1b6a3e9a001c0dd016e0bc40b58197040a000c2d285dd0026014c2dc819e802718ec5a28ad500262ed20cbc5a50bba18ec05c8053032e067e9248bd9190646b42288c6c832f014c1fc85bb1c6a2b4c1db8b4282d703740eb8197062a1c342d286610cce1894314816b038a46b43398052832f0c2431d863d11aa4b344268c328237228c2e840bd817a014a06ec60d00a609e430286270ba2228c5e580db98b202f62258c54816f02bc3158e1c815f098412f826300a62f2c62e845308aa11346298c59200e3152025c527009502ae08280bc8147069414a405381b602bc06d81d900a6046c05580b70146049c3f08089032e03740108b1d06de02c206ec0a3024e1f843ae8089033e1a9406e8a46833f028c09387d70112295c24981b6832f02244038949132625fc4b781798c82049c3ea8fed0fae1cc407c911b26f233dc01e8293042615ba055c0db0156028c029899b016e049c3eb8089128e124c46d411b823604c618692ef070e1c4c2d488b9078207a412283831b41046e05180db016e076402981270fae02244e5893309262812029c0a301b6076405b80ab0a42007c02981310752046c0bc819708e20ecc3038eac82f3028c09387d70f2e1e34022817911b5065e09387d70f1a1cc43d980f90112299c5a68b5902bf33bc0cf84df02bd05e605181270fbe1eb43ea8fed0fae1e5c3c680f9008a00ac462852722de21c427c87e905b644ac0d3822e8263028c09387df0f5a1f5c3cb878d015628445028a0913f204c450384d10a4e1412098c0a301f20164104411b8a420ea4053811b1ffe038c36b8309199a189c987838121ba3cf43d3813102f1014e051812701f21a4c7fd8ffd052e28445028a090b92014c50340e385fe194a06dc0a30aca022406d834f032e02140b080e3039d037606e896e839f0a6409387d70f2e252485e8021010a29bc7788a4708be11c410d8a66832f021405180db024e1f5c39880f901121f2c85e821103cd036e0cb80890aca021406d859701461f2c4454197814602242b2808501b605842aa85c70afe065c1088d3d014600845378d251291065e0518089010a0a642b280db032e0fdc52b41978aaa16bc2bf40a395e6073c0cb8a0f0f96065c50780a301562dcc146800b13322bcc0448a6d0a4215845918693052f0c341bd428d96ca02245368af316ba0fac5aa419783b20a341a780890aca065a146caf3039f028c5ae8ab9015e2d940428b7302c204f44cc40a38146073c50781d904620a3455c8999052e1cbc7ed8b54852f2bcc1468ab921e20a5c4418b72852f073c106428d851a1594199834f032f02140cb428d8d82073e0e788d9013d081e1d4856083af0264035864f0222030a0bbc021017626c2061c0890d1e17b43948207079e0b8406182e70c4e47d428482ac8223193c38f872925e204441e6830904b2208a090c1d32652138c9bd40eb958205dc67740d1959a2562035c06b01720264327868f0bda1ca497882b10d0a07242da8523010a081c1e792a901a20b9c1958f2723ea12fc463845f0cb61f5c3ef87970f5a03ac0eb8547002e) (ReplayFast.packedGroup 6 0x330c2448481090e08b42f78385033a397a02ac3030112010453e85d90262273a028c0d9009b01340208089150226b4583830d07420e1c2d488b9075a072c5bd810d027101367308303173501061818041009a26b45658b9b16f60c6c029841f115d013618180410192036200dc01b173101060448a8101920c0c53e4005800a0d3c064808914be261c01acd59036d00160eb8089000a1f5c7f54005800a0d3c0648a91137a00d42c286450e621d0c3d78b1307f200ee0b28f7c806b0d3c064800503ae26f401a803b22e211c45898ba9046a02b201fc089152100ee46a85b5069e03245d985ed056205bc31682f11fee0a2c7268b0e806b0d3c06486450cb61f5c3a1803511c600ec4dc88fd161d00ee322865b0fc21d7401d91a10c9a478408f873e80770d3c47186450192196c3eb8743000a26f447e8b12806b0d3c002808901922a444a88a8d02420082002c645076e00d4002865b07a61fa47be87d50fc212a40d487390eba0f7c167803e800b0d3c01a866f0b6a010401d8239009a17742f5824f04220014029404d869e032402689b91ab22e1a026c55b1cf101061a780c90112254469281be807f17943de87a3044e091c0328356806b0d3c00d803480770edc6fb86af222500d606483b70c8a196c3f487d50fc23fb43ae80351b8a149c2b589aa806b191432d87e10eba0edc1e985df0bc226c498683df039a240c322865b0fae1cc40df8de303e1006e2dd8052800b42bc06485bb07f22b4c4dc8b43076e32e45d240038036000c3308613000a09d413e8c29007600d400d862705bd00ee002826904fa00fc01d8be2807f000c620403b8036000c0b882cf189e30fa01ac01b0006198430b401b80360544002401b8cce006c62e8603006a315414d85951146122a01acc5900a600140338141180a00d42218c52806b0014333863b0cd2198402884270802052413a8269029a05f46148001183601240f780ed0145006e02980050cce19a4330801b18aa11142248c59029205340a0817d183630141b3808e8037014c00286670cd2198400d8c53089e31640a484ed029a05040be8c5b183630147cf86df0eee438c47b8be308f6315c20284a108c5006e002863b239500461c48378800b00145e58005006a006c5e8805300222f3c2218bd509e22ef403b8bd90c062f6c253800317920b3c0a7814b1782060c5dd40118c76001400d8bd100ce000c5e48661002200ec242805708fe185c5ea84272432024c5e9849700062f24313803f05c6175a01fc035000619a414c85b3057a07c40d0800c80770044002800317922ee401d8bdb059e05c490c8bc280772ee431d80031792199c301848f081e36d45e18171059217345e34011800a18ec333801f00362f440338003179200d433086190c2611dc2668bd30e1e127c5e680111796053c5e04005800a006e2768034800b014c01a8003000a01c400d8451088e31cc622860318f213c41678c09007630b40b88be708f631c462a84a3029e07b460f403b80e2111c1398c548037014c03880350006036c6218c670c0631bc27882cf094e301c7c78c15180e000c621860318de0b3c01a801b007e30ac17d81ed02e20f6c60e805b17c9006e0018c430c0631bc16780350c7a00ec5f2805500360a6405382f719361cac6738bf68037015400d932f031637ca01dc6670c76198431e8091056e124414c80f10a2211bc15c4005800618ec31e8005188a00ec2428be7056e0a6415185a7185900ee0018c450c76199c00f80350cc2159c30b8c7309e2302401d848f18e2125c0208c391982095463081a50e1e035c60f404184ce315201dcc730006198430b8053006a18ec207847f017a01f46da8be7029e2fe40578c1f01d21c3c0bd804c800b18ec029844b006a000c27880051892303401d8c7b081e11fc6da8beb1c4e30ba01dc0530896000c33086170ace18ec333801f006a127c0018c490c5602dc61d8e1d1982095463181a5236e1c3c0f48c20800b18ec333801f00a6113401a84f1000619842668477090a00143098c4d00e6304463f870f0076127c63282cd03620a0a002c48508ee133401a84af0c76199c00f84d909e2189433486610c7a180c02082c5061649fc42c82eb024a0b1c7488061103e4c9424f8005019a0a0c3598395077a1a6c96740418c06121423b8035095e13c431d84d90006199c33486610c7a01042a186d1024a400c0d08e9107f64c940a9800500c2021c627826707120bb418f8c36810f127c14140618006311c6408c0b182e0b3c2538f8e8083121423b803509e218ec26c8667003e18a4280853925220fb40b982c70082473c5f4404180c2127c3f187790e2e43dc11391ed019a2f7c0a381a517c100d601a81230c521894054826f08ee45c4803403580a600d40548123010e037c229814f0286052c0208061000630646128c0117e2180c0d9823d184e1b8406740418246052c02980350152021c06f84530082000c33386690cc206a408d8bf30826180c0b58bfe8237021c0d481230286014c01a80a901be114c030800325321acc87b86dd047a300c6088603019e304a06fc14f183a050c0a58c071c522fda043c123006a02a40438143181d021e0a78c23034a000c62580df190a180c64382cf00a6046c6358041088e0a0c63a84a3010e31f208dc00318960b3c23b848518fa)) (q (ReplayFast.packedGroup 6 0x2e241f5910d137501b603b84d513762e247c280b30e6a106c3d6830680cf0114588803b011e00241ed8bb500ce26ec0ea8d9680cf00ec0478ba716220c741ed833f00122ed405180a9144e0884102812b0fda1cc43a1911b05423a9201dc03b00ee01b201dc009022a02245478b11007626ec0ea8ae5171100ee5888009022a02245478b4500ce00ec5c44067801204545d3891b1712193c268872900460724291806723ea117c25a81a31a39019e327872900ce40c407d8198811f2c445da8ba700ee26ec35287570eaa1d0c7f6809280ef13540448a8f015601dc260808f221e2c4419f8155012101de0558b45075201dc34780a9176902ae28f809c81532c440518cc50216206c54740a395aa2c440448cc5174e2a3c05185271eb24d5c72487ed0fe608441528743144e002c46440a3951e33141ed8009092a147c26a85230a2a2a3c0aa8b1101232d14048810b21e60a94513409d874601f2049c4d5221e49bc0aa8523158d02460ef877c811f08345da404581122a3a01dc03b0422446c3978735207e1e44022408784220392041d11b2246084404140038006076a03ec00324c101e600183e680ef000c9a64073800619e2038c00309c901ae001827080cf000c8a9406580064002030c0030d8d016e001866c80a34da40584049800618cc07a404194f2269c6908b00807b0e3c00ac51d0011003601285550abe00942e38025247a00f401291f70aaa075c0b08089023a010400a85dd01fa075c56d923d042247dc20d800d0cba00243eb87d50f1a3fb402440158aaa48f4029861504760052006c00d056901260eb8361002e45bc4504041a3ee48f423b8ef0807b08ac1cf40258172001a011c5ed1a69001e00380530112008c00288d08047075c01281b7116a2ab452f8b470636008c42287d70faa041c08787310f1a1ce43d78df720e638d477181f70a4606cc2ee803d06c2107414a403d8d2a0022012c17303ae00944368a3d15220edc7f592b720e638d43eb87e10a4606a425487430eba399c16782890a4e002428f890b0cfe293a012c02503ae1ebc01187d70faa1f8439887430e721d742a58d37009200f456b87c7154100f61ef81d70c8a37dc165819b15f6016c589402583ae0a641d487af00461f5c3ea87e10e621d0c7f687390eba152c1ef821105e20af414591d115422274589828100a237da011d06526b9001e00384db221a008c04c8041004a00f439b87e120ca1f0201ecd3701a232341be40258a46009434983130079010600384db221a03ac011403d8a3a11c4034851703820e9a012c09909b6008c88687c1004a002429384f90aee07e2012c4db159e26c465d80168047001c26d8a3d00a60084189869301322a4425b8a8d0b7642043ea8fed00460e3c0044023804604b200dc1fd122d005613688a8801b198c2aa809d247a20fc1ee8471078601e417481ff08c200dc93780c1001a1a7c1c54009804a0054056806b0011005600480250cde00f40b080612252006c004803d00820054012866f02c22b245828321166a0edc793828b19660e5a02dc31b076e33bc77182bf20e6041c254823680a308fc1489072807b005405c8008802b002409387e10eba1f547f687dd0f6e1f5c3a180f9069e1904020802502e6014403289fd107a27c40f99139007a4de40d482cf0952016c111850f0d4600540fd815d1e3101960048127004a19bc0b085d900c31f5c3988041166a02245828a7d00af446c18e802e80a301443e58b050112002409387d70f1a1cc43d980f9004a292c058815f15ed014602b808900a1016e1da8ea50736187c192832302ba1bc437787a3040202d42f280670b21015e0128009024e1f5c02ac7312236448c10881050039014600480f90082009410f8a5a809b44a43ea8fed0fae1d0c3be8cf726f200f40d782d50952143a020d10d0049002601280090cde01040b08b9a8083000c012852126fe2c1c0048b37076a00942ec8a1f02160224540403b81561372004c0ad004a1ac40568a1f010a002201ac41f00a500be3f0875d0fae1d0c89c91411d4900960208089004a296c4c18035166d00960128b95031226a4044802100a600bc05680850bda2e4402885bd024e3ebc05887d7075a1cc43a1803a805f00945ca81890cba02240128021135214ec0584025804a2c1c017802501e500be0128089149500960448025129a2a040e9802f00a2049c07c87df0fc207cc3d6875d02da02b2017c089010a02b40f980ef01f228e2012c31d004a084488d87350e621eb43ab802f135a074c3528733015a0eb41d78acb204e2512017d11b0e6e1f840938051010a10fc0564025863a009488d87370fc200bc0938051215e33b2017c02522361cc43ab831d135a074c3528733015a0eb41d7804d0e51009602a89ad03a6016c5cd8215143e015c18481d3120202b42f6832b005e12fc56583af0049016e4d6805b010a02b202dc1d300af38ec0868b7a80ab01542b28cbf215e075c02982af015a10d43f0836f076a07cc1ac8e350eba20441ef81d1059e176c113405580a2015440889ab0bb2075c0bc80ac80ab049c3f0875d0fbe1eb429d9063209e14fc0564051808200140648ac8809b194456540418606010402a804d00a204bc2ec81c28083000c02a8041009a0264056864101f20e8497780ff04221a4c186866d0b66) (q (ReplayFast.packedGroup 6 0x447558009075a38fc073802f008101361c481270fc21d743ef87ad0fba1edc3eb873101f20d3c13f8239008e04140168372808f0ccc8918175066e33bc4b88afd15c2187c30e90630b1e132c8274037802602e41d092ef061a330c03e85b3090e00da021c1d700120ccc09387d51fda1f5c3cb873102ce01d48b783350bba18842b185d4806f0d54389824480231474062809e801f010c04480b90026011c184804d054e027c00980b9061202240218047009a0a9c0058265001e056c02c828b00be0aac01785dd075a032c32b80370f1e04dc008405f824e1f5c004878d0e8601d42ae804080b3051405c80890086011c02680130612002c16082bd014a003c10888270f1e01d409b802f07123bf2026c0130aca142448740478026029c03283a90a4202e40ad80890aca038c4878f3b02260c241c080a100ca06044134043817204c4009402f824e1f547f680f908ae41ec66c85dd008500661d6802d07e9004e00984db024e00bc189838501121a4c3ef87ad0faa3fb407c806f00da0e3c004851d08e204b41d6801907ea17740e593830a9a148c25f805f00d100be2ec80890026136c09387d70e6202644eb89f7221a25047c28a1a8053144c00440138112004c06481270fae1e3439880610bb20134014892f09fe271a014c013019201842ec81270fae075c0268731005225047c289d68053004c06480610bb2049c02687e10eba00a44e486a5125500a600980c9024e1f5c39885d9063a446c249802f1261004e2ec80b9024e1f843ae8013008e00a44fb80c713d5011e97888508053004c2ec80b90052280c34785ed0e3e4cd412c83cd049500a62b280b90bb2004c02381270fc21d740638657005200242389171145a02242a8864308e214842ec81270fbe1eb43ea856513ae1ed4267926f00e6148c31a925700f100a640d89d7063a0884516802909a2286a023c1270fc21d744ff8243018e026a009c5d90172004c10c89ee802702242ec80b901f2004c00789c90f320164004401380a6176405c81270fbe1eb43ee877101f201ac3c6873102e60c7488d8217005e20c44ff81b7008e107c25f854d00261172023c1b71c7e011c004406b8aca1f5c093802480c30324044806c80670b3c0f8402d83ae0094016838904a23aac38a814d049900b601c802d03ae009404481270fbe1eb43eb8731039601dc00480330422059c43880748067075c0168025011200e403b800910b63a4c01981ad211604d41c4865706f20dc4030800b0b6607ac08081bd085205340a388a3200a01ac18480530472002c14c81270fae1e343a180f9039614c415e848705160a3c658808f25320d3c06e8d3f1a92333c671849b059a06aa047c6b50d761aa43968e3f0ea60bf402081f315f901ae245849100b601ac307818c80ef00e4016885b03ae3a4c03b80610016009404785b30a3a32aa047c1ad08da209a019c1d7005a00e442d8e93038e0092016c02501f601840168229060a0294298402d83d200941c38077026a00e40168033101206740a381632656160a016c02500ee018401b84d703c207a41b280d308724a24016871b196901de0ca80618112075c01281270fae1bd401c81cb00c2148c273800900ee019c0418527004200ac4d8810d0551020e3e08a9080ef049c3eb878d0bb201b4293894113ae0b9450d406d8bb2049c3eb878d0e62008401584ff127101860e5803900c20092033c54f1275018607c937b004202ec86d817680871a340044039804a00e4021404d836e075c4e68837143605e429b40439036008405881270fae1d0c39881e503ae072c02185d901060242021c039039607940eb80668073072c0ee81e303ca206c026806d024e1f843ae87df0f5a1f5c3a1873101f20d3c0eb854d26f6126c01c8061152224745a38cef07ca0f8408282cd036a02d43a683bf2236084415280431451018602681cb024e1f7c3d6854d01f24dec24d8523069e21c4296800909aa3b1c28f890b2636053c0a39289030a16142598411058e094c10580008073049c3ef87ad0396153407c937b0936148c3ee877100ee21c429680091cfe1354763851f25c2242c98d8147251210540c2806100a610a42598411006e107c22c82c700720a0a03bc1e503ae03e440d81270fae072c9bd85d90fbe1eb42a6849b0fc21d743c68731069e01dc4eb884f14060f941f082cd036a02d43a687a1077e14cc2ae911a80ef078c0f281d701f2072c9bd8523026a077403b84d51d8e147c0a792890a2a4c6c25981850af6094c197837480ef049c3eb878d001238fc029406d836e00ac03680f926f6049c3ef87ad0a9a1f843ae834f03ae0f841f282cd036a01dc53c88f5041e1d3c0b483be80ef049c3f0875d07ca0bc43ef87ad0a9a12fc438800925e6011a036c1270fc21d740eb806d01f200ac9bd8523024e1f7c3d681d70bb220ec50d88710012091434a404d903603e40f281d7039619ac0058191030e023c2ec809100ee27ec4e68257106e286c21f82130099024651280d513fd01de09387df0f5a1f5c3c680f900ed023e09387e10eba075c03681270fbe1eb43eb878d01f2019c03bc54d26f612fc291890b0012420c1b0406d836e1ab41f04067967603545d4401988e248342ea880b0031011689b915480772e9c588804500da00ec5da8009174e01145888067168a) (ReplayFast.packedGroup 6 0xd803b0046007c007805b001601bc0088089001a0024000804300a6000c1f580068003001401a81190b1a01840098000800b005c0db813d00260012004c089001a0044005800f00b6007c03e8015002e06dc00980050bce00240844015801601f400f8089001a0044007805b004601bc00a80610026000402880090929005600d803b006a002c03e801f0112003418e8011001e016c00188af00420092008c00f00b6007c011800b003600ec01c803d006a02241908041001a22bc29e80188017003c00f8023003600ec044800d063a004401c8035115e36b40058019020a148403280a701c63cec2084011802a00441108070802b007c044800d063a003c02d801b007601ac1da803500c2000c0368dac8023191c044800d001e016c00f801b0076176400880090cee1fb43f987310e8601543ae80292246474403683df042643a2004c1550a4601a400480130a4e056402f40118c8e007c044800d063a003c1cc90f326d21d143a48211020a40dc3f9801d00ba04ac0088676801f007c011801b007617640268047009200d4015917100e21544323802d002a00bc49084cf001e00dc29181550112003401386571b5a01cc03b8635013a01e403d85e2804f01d401380450dd500be18e8030805b191c268852706c22484711878b0726013a015c45f19b600aa00fc01b007617640198023003600ec02d8063007e00b4058803501120034001801f00ae328c7dd800b010d000e290804b00ca029c1d4802b00b2000c2488607019604a2010c721001d006e3e5830301c208c4010802307a201bc018802f04620ccc1cf855512f226040388c970b8e353403f82111de2006c0ab841b0102117c96187ed0e621e5c66f805c804315540104029a236015c19d4021804200a202ec00102e9016600a848e80af007c086802c806302240064029805600541c58037005200c48a24009802a00ac28b8008806f1464004402b88e20022010c4d50011004e2908206801b0214011802b001a0174010808320c61eb43ad86a500b100360068067004600ac045803b0bb2004c01b80210012012c02b408b80460584006408580b6004c2ec83030075020e2918527001d01a629184bb00d102060dc801880470444040820d25e217b4219833d0102045c22f8009010a00ec25f864f0046148c2ec804925fe0132040c68f00b6019432780c2805f0c7418d802e80a30144010405b87424bbc186869310be143418881bb00b6091430b405b8d26217c28681bb07424bbc02d80f70705000600091ea8077000401d407f8002025203ec001011501ee000809680ef00041a6407580020972038c001040901be0008ef480db00049ad406b80023b52034c0011d35019e000887680c70004573406180022cfa02fc001136901760008a6080b300045294057800229da029c001158501360008a18809300045114047800228ba021c00115a101060008b4a807f000458b403d80022b7201cc001171d00ce00089f4805f0004551402d80022bfa015c001152d009e00089e6804b00044c5401f800225ea00cc0011385004e00089d4801b00044aa4007800225a2002c9a5000300343e58007001a000401381050072493a000c007000a00940098d5901f200040eb8089001a020c0158976800b001c009800100320014093801f130e00f44bb401f81f20ca40094005800a004c00088cc8033004c0eb80010f71001e00687cb03ae00045c588e9000e0064595936501f21904006829908ae10947be86ab095206a40194019801a0e840168e5a801b003409387d70e6200640098555107e37e400f8211044a0cd418c8070803f42f400cc025024e007c00080191656075c5c58013007a095a00cc0250002007c0eb8b8b002e0e1401783130031007e013801f004900f63eb873100ad007e082803d0a42027401e8521003e25e41c481d7005a04d407d837300f60124404878f04921d8c081403d8026075c044800100ce020c0138105021a20744d88025071200bc1d6802d01f606b41b9807b0491009e6778013804e00f401f800109f602244a880070042004c0178009075a13540d68422807f0384006403d83ae000401f85551bf2022443e85c7217a35346eb817f0019009e886808903ae00040138161149d009e04481d702e6000401e8027007d00f604481d7000200f40b08a5e807b190404481d7004200041da865d10e61e6471a87d70fc2148c296852b00121d0c3ae851f22720b3c0b0886d03e2242c14f805c806f029c03283a903e900ae89487d70e86000404489511d0e084405f4013a0ca1f7c3d687d70f2e1e3427e40118a46003e25d80088003004c05c81270fae03e40078001042222fc082922b0836075c00882210612014c20f873122360ccc3ea8fed05320cd430e8afd12e235fc02080370056198c01e404184220e8415d82b308e2010a01bc895024e1f843ae87df0f5a03e403e802b15c23344827808100fe0a72008c0e30465000605c838900260c2401b800f0702088409387e10eba1f7c3d687dd0f6e1f5c39880f9069e1594026807b000208e413480471eb6085c109814d028215cc7988eb31f5a018c0d280ed240e0a52000c0b9001e004c1848381011a0a9c09387d70e86014c1c483330f1a0d3c14c800104b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32361 : (runProg 6 (evenMask 217) (s32361,get4 s32361 0) p32361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h76 h84 h93 h100 h102 h107 h108 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4066 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z5245 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z6174,Z1659,Z1659⟩,⟨(R u120 Z2909 120),(R Z7058 u28 28),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1018 84),(R Z5395 u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1959 102),Z6670,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3256,Z7189,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z431 65),(R Z4644 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5550 u93 93) u106 106),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2295,Z6790,Z2295,Z2295⟩,⟨Z3471,Z7398,Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4981 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1421,(R (R Z5769 u106 106) u112 112),Z1421,Z1421⟩,⟨(R Z2611 u118 118),Z6886,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3689,Z7616,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z5291,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1735 u38 38),Z6330,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2947 57),Z7102,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,(R Z4400 u93 93),Z290,Z290⟩,⟨(R u54 Z1083 54),(R Z5425 u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1992 7),Z6726,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,Z7225,Z3323,Z3323⟩⟩,⟨⟨(R Z491 u106 106),Z4692,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1248 57),(R Z5593 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6813,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3524,Z7432,Z3524,Z3524⟩⟩,⟨⟨Z705,(R Z5015 u106 106),Z705,Z705⟩,⟨(R u126 Z1541 126),Z5831,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2655,Z6903,Z2655,Z2655⟩,⟨Z3754,(R Z7733 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4226 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z5325 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1814 u100 100),(R Z6494 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3019 57),(R Z7135 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4463 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),(R Z5467 u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2035,Z6747,Z2035,Z2035⟩,⟨Z3373,Z7267,Z3373,Z3373⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4936,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1322,(R Z5637 u112 112),Z1322,Z1322⟩,⟨(R u107 Z2446 107),(R Z6840 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3589,Z7468,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),Z5050,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1584,Z5970,Z1584,Z1584⟩,⟨(R u120 Z2693 120),Z6940,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3821,(R Z7761 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4282,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5350 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1893 u38 38),Z6574,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z3200 126),Z7162,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4561 u106 106) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R (R Z5511 u93 93) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6766,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3425,(R Z7310 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z626,Z4958,Z626,Z626⟩,⟨Z1368,(R (R Z5687 u100 100) u112 112),Z1368,Z1368⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6860,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3633,(R Z7578 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z790 76),Z5214,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6042,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2843,Z7016,Z2843,Z2843⟩,⟨Z3864,Z7825,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4074 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z5251 u100 100) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),Z6206,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2914 120),Z7075,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4348,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1022 84),(R (R Z5401 u112 112) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1968 102),Z6710,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3260 u125 125),Z7195,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z457,(R Z4654 u112 112),Z457,Z457⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5566 u93 93) u112 112),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,Z7403,Z3489,Z3489⟩⟩,⟨⟨Z682,Z4986,Z682,Z682⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5777 u106 106) u124 124),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2620,Z6890,Z2620,Z2620⟩,⟨Z3696,Z7652,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4191,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),Z5302,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R Z6362 u28 28),Z1765,Z1765⟩,⟨(R u121 Z2952 121),Z7111,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,(R Z4422 u100 100),Z294,Z294⟩,⟨(R u54 Z1095 54),Z5435,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1997 7),Z6732,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3327,Z7241,Z3327,Z3327⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4707,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u121 Z1270 121),(R (R Z5610 u106 106) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2405,Z6822,Z2405,Z2405⟩,⟨Z3546,(R Z7444 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),(R Z5029 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),(R Z5842 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2660,Z6912,Z2660,Z2660⟩,⟨Z3759,(R Z7743 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4246 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),(R (R Z5330 u93 93) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1824,Z6514,Z1824,Z1824⟩,⟨(R u57 Z3031 57),Z7145,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4482 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5482,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6751,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3380,Z7275,Z3380,Z3380⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4940 u100 100),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1338,(R Z5645 u124 124),Z1338,Z1338⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6845 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3596,Z7474,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z751 71),Z5195,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1589,Z5986,Z1589,Z1589⟩,⟨(R u117 Z2757 117),(R Z6961 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3830,Z7771,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4287 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1006 84),(R (R Z5356 u100 100) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z1899 102),Z6610,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z3206 126),Z7170,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z386,(R Z4565 u106 106),Z386,Z386⟩,⟨(R u71 Z1171 71),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6773,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3441,(R Z7333 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z646 u93 93),(R Z4964 u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1375,(R Z5693 u100 100),Z1375,Z1375⟩,⟨(R u54 Z2566 54),Z6864,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3647,(R Z7590 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z801 76),Z5221,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1635,Z6078,Z1635,Z1635⟩,⟨(R Z2850 u56 56),Z7037,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4089,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z5257 u100 100),Z864,Z864⟩,⟨(R u65 Z1694 65),Z6226,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R Z2925 u118 118) 120),Z7081,(R u120 (R Z2925 u118 118) 120),(R u120 (R Z2925 u118 118) 120)⟩⟩,⟨⟨Z247,(R (R Z4374 u93 93) u100 100),Z247,Z247⟩,⟨(R u117 Z1053 117),Z5407,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6716,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 Z3294 126),Z7202,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4674,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1225 84),(R (R Z5575 u93 93) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2336,Z6801,Z2336,Z2336⟩,⟨Z3500,Z7412,Z3500,Z3500⟩⟩,⟨⟨Z692,(R Z4994 u100 100),Z692,Z692⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5817 u112 112),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2637,Z6894,Z2637,Z2637⟩,⟨Z3713,Z7672,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z5313 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z6390,Z1788,Z1788⟩,⟨(R u121 Z2957 121),Z7122,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4432 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R (R Z5444 u100 100) u106 106),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z6738 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3341,(R Z7252 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z525 76),Z4924,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1282 u93 93),(R Z5616 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2426 u43 43),Z6830,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3564,(R Z7451 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),(R Z5036 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1555,(R Z5855 u124 124),Z1555,Z1555⟩,⟨Z2664,(R Z6922 u28 28),Z2664,Z2664⟩,⟨Z3764,(R Z7748 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4252,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z5335 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,(R Z6534 u28 28),Z1831,Z1831⟩,⟨(R u121 Z3057 121),Z7151,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4493 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R Z5492 u112 112) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z6756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7285,Z3386,Z3386⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4946,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1355,(R (R Z5666 u100 100) u106 106),Z1355,Z1355⟩,⟨(R u57 Z2509 57),Z6849,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3612,Z7505,Z3612,Z3612⟩⟩,⟨⟨Z768,(R Z5201 u112 112),Z768,Z768⟩,⟨(R Z1601 u93 93),Z6002,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6993 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3840,Z7780,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z141,Z4295,Z141,Z141⟩,⟨(R u84 Z1010 84),(R Z5374 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6630,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z3231,Z7179,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4583 u106 106) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5527 u93 93) u100 100),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6780,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3447,(R Z7355 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4969 u93 93) u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1385,(R Z5701 u100 100),Z1385,Z1385⟩,⟨Z2576,Z6869,Z2576,Z2576⟩,⟨Z3656,(R Z7595 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),(R Z5227 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,Z6110,Z1640,Z1640⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7046,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4097,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R (R Z5275 u106 106) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1701 65),Z6306,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R Z2930 u118 118) 120),(R Z7097 u28 28),(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4391 u93 93),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1076,(R (R Z5419 u93 93) u100 100),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z6721 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z472,(R Z4687 u124 124),Z472,Z472⟩,⟨Z1235,(R (R Z5588 u100 100) u106 106),Z1235,Z1235⟩,⟨(R Z2346 u125 125),Z6809,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3506,Z7418,Z3506,Z3506⟩⟩,⟨⟨Z701,(R (R Z5000 u100 100) u124 124),Z701,Z701⟩,⟨(R (R Z1470 u30 30) u61 61),Z5823,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2647,Z6899,Z2647,Z2647⟩,⟨Z3737,(R Z7695 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R Z4215 u106 106),Z35,Z35⟩,⟨Z917,Z5319,Z917,Z917⟩,⟨(R u107 Z1802 107),Z6422,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7129 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4450,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1113,(R (R Z5452 u100 100) u124 124),Z1113,Z1113⟩,⟨(R u71 Z2021 71),Z6742,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,Z7260,Z3355,Z3355⟩⟩,⟨⟨(R u107 Z538 107),(R Z4930 u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5631,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2440 107),Z6834,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3572,Z7462,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z736 71),Z5042,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1566,Z5954,Z1566,Z1566⟩,⟨Z2669,Z6935,Z2669,Z2669⟩,⟨Z3795,(R Z7753 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4264,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R Z5342 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1842 u44 44),(R Z6550 u28 28),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7156,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4508 u100 100) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5501 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6761,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3413,(R Z7297 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z609,(R Z4952 u93 93),Z609,Z609⟩,⟨(R Z1363 u28 28),(R (R Z5680 u100 100) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),Z6855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R Z7526 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z782 u8 8),(R Z5208 u93 93),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1605 u93 93),Z6022,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6999 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3860,Z7801,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4309,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1014 84),(R Z5381 u106 106),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1952 102),Z6650,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7183,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4624 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R (R Z5544 u93 93) u106 106) u112 112),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u107 Z2230 107),Z6785,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3456,Z7370,Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z4974 u93 93),Z657,Z657⟩,⟨Z1390,(R Z5763 u106 106),Z1390,Z1390⟩,⟨Z2596,Z6881,Z2596,Z2596⟩,⟨Z3665,Z7603,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z827 1),(R Z5235 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1655,Z6142,Z1655,Z1655⟩,⟨(R u120 Z2860 120),Z7051,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3947 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4067 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5246,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z6190,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2910 120),Z7069,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1019 84),Z5396,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1961 102),Z6682,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3257,Z7191,Z3257,Z3257⟩⟩,⟨⟨Z436,(R Z4649 u112 112),Z436,Z436⟩,⟨(R u120 Z1217 120),(R (R Z5559 u93 93) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2310,Z6791,Z2310,Z2310⟩,⟨Z3472,Z7400,Z3472,Z3472⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4983,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u76 Z1423 76),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2612 u118 118),Z6887,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3690,Z7617,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4114 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R (R Z5296 u112 112) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1744 102),Z6338,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7105,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4403 u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1088,(R (R Z5429 u93 93) u124 124),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6729,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3324,Z7230,Z3324,Z3324⟩⟩,⟨⟨Z493,(R Z4702 u124 124),Z493,Z493⟩,⟨(R u57 Z1253 57),(R (R Z5596 u100 100) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,Z6816,Z2401,Z2401⟩,⟨Z3525,Z7436,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z707 7),(R Z5016 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),(R Z5837 u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2657,Z6904,Z2657,Z2657⟩,⟨Z3756,(R Z7734 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4228 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5326,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,Z6502,Z1819,Z1819⟩,⟨(R u57 Z3020 57),(R Z7136 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4467,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u118 118),(R (R Z5471 u106 106) u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2052 u8 8) u38 38),Z6748,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨Z3375,Z7270,Z3375,Z3375⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4937,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1331,Z5638,Z1331,Z1331⟩,⟨(R Z2451 u112 112),(R Z6841 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3591,Z7469,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z746 71),(R Z5056 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,Z5974,Z1585,Z1585⟩,⟨(R u84 Z2696 84),Z6941,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3823,(R Z7766 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4283,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1003 84),Z5351,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6582,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u126 Z3202 126),Z7164,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4562 u106 106) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R (R Z5514 u93 93) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6769 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3427,Z7313,Z3427,Z3427⟩⟩,⟨⟨Z629,(R Z4959 u112 112),Z629,Z629⟩,⟨Z1369,(R (R Z5688 u100 100) u112 112),Z1369,Z1369⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6861,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,Z7581,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z795 76),(R Z5215 u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6062 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2847 u53 53) u56 56),Z7020,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩,⟨Z3866,Z7830,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4082 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R Z5252 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1675 1),Z6210,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 Z2921 120),Z7076,(R u120 Z2921 120),(R u120 Z2921 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4351,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z5402 u112 112),Z1023,Z1023⟩,⟨(R (R u102 Z1971 102) u118 118),Z6713,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R Z3261 u125 125),Z7197,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z458,(R Z4655 u112 112),Z458,Z458⟩,⟨Z1222,(R (R Z5567 u93 93) u112 112),Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),Z6797,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,Z7404,Z3491,Z3491⟩⟩,⟨⟨Z683,(R Z4989 u124 124),Z683,Z683⟩,⟨(R u84 Z1431 84),(R Z5778 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2623,(R Z6891 u28 28),Z2623,Z2623⟩,⟨Z3707,Z7653,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4196,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R Z5305 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1768,Z6370,Z1768,Z1768⟩,⟨(R u121 Z2953 121),Z7113,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4429 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1097 u30 30),(R Z5436 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2007 71),Z6733,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3333,Z7243,Z3333,Z3333⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4921,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1271 121),(R Z5611 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2409,Z6823,Z2409,Z2409⟩,⟨Z3547,(R Z7445 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),Z5030,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1547 u93 93),(R (R Z5845 u112 112) u124 124),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2661,Z6915,Z2661,Z2661⟩,⟨Z3760,(R Z7745 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4247 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R Z5332 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,Z6522,Z1825,Z1825⟩,⟨(R u57 Z3033 57),Z7146,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4486 u100 100) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5486 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6752,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3382,Z7276,Z3382,Z3382⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4942 u106 106),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1339,(R Z5652 u124 124),Z1339,Z1339⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6846 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3609,Z7481,Z3609,Z3609⟩⟩,⟨⟨Z758,(R Z5196 u100 100),Z758,Z758⟩,⟨Z1597,(R Z5990 u28 28),Z1597,Z1597⟩,⟨(R u117 Z2758 117),Z6964,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3833,Z7773,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4288 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5357 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6618,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u126 Z3209 126),Z7172,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R Z4567 u106 106),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5524 u93 93) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6774,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3443,Z7336,Z3443,Z3443⟩⟩,⟨⟨Z647,Z4965,Z647,Z647⟩,⟨Z1376,(R (R Z5696 u100 100) u124 124),Z1376,Z1376⟩,⟨(R u54 Z2567 54),Z6866,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3649,(R Z7591 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z808 u112 112),(R Z5222 u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1637,Z6082,Z1637,Z1637⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7038,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4091,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R Z5269 u106 106),Z873,Z873⟩,⟨(R u65 Z1695 65),Z6230,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R Z2926 u118 118) 120),Z7088,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4376 u93 93) u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u117 Z1056 117),(R Z5410 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6718,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7207,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4675,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5576 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2342 u125 125),Z6804,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3501,(R Z7413 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z695,(R (R Z4995 u100 100) u112 112),Z695,Z695⟩,⟨Z1459,(R Z5818 u112 112),Z1459,Z1459⟩,⟨Z2642,Z6895,Z2642,Z2642⟩,⟨Z3715,(R Z7689 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4206 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z5314,Z907,Z907⟩,⟨(R Z1789 u43 43),Z6394,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2961 121),Z7123,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4442 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1107,(R Z5446 u100 100),Z1107,Z1107⟩,⟨(R u71 Z2016 71),Z6739,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,(R Z7255 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4925 u100 100),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1288,(R Z5625 u112 112),Z1288,Z1288⟩,⟨(R Z2427 u43 43),Z6831,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3566,Z7454,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),(R Z5037 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1556,Z5856,Z1556,Z1556⟩,⟨Z2665,Z6925,Z2665,Z2665⟩,⟨Z3776,(R Z7749 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4255,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,(R (R Z5338 u93 93) u124 124),Z961,Z961⟩,⟨Z1834,(R Z6538 u28 28),Z1834,Z1834⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7152,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4494 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z5494,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),Z6757,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3388,Z7292,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z593 76),Z4947,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1358,(R (R Z5667 u100 100) u106 106),Z1358,Z1358⟩,⟨(R u121 Z2535 121),Z6850,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7515,Z3613,Z3613⟩⟩,⟨⟨Z774,Z5202,Z774,Z774⟩,⟨(R Z1602 u93 93),Z6006,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6994 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3854,Z7789,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4306 u124 124),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1011 84),(R (R Z5375 u106 106) u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u117 Z1911 117),Z6634,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7180,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4584 u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6782,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3451,(R Z7356 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z652,(R Z4971 u93 93),Z652,Z652⟩,⟨Z1386,(R (R Z5707 u100 100) u124 124),Z1386,Z1386⟩,⟨(R u54 Z2579 54),Z6872,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3658,(R Z7596 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5228 u93 93) u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1642,Z6126,Z1642,Z1642⟩,⟨(R u120 Z2856 120),Z7047,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4098,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R Z5276 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,(R Z6310 u28 28),Z1712,Z1712⟩,⟨(R u57 Z2940 57),Z7099,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,(R (R Z4396 u93 93) u112 112),Z287,Z287⟩,⟨Z1077,(R (R Z5421 u93 93) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3320,Z7219,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z477 76),(R Z4688 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R Z5590 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),Z6810,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z7421,Z3517,Z3517⟩⟩,⟨⟨Z702,(R Z5001 u100 100),Z702,Z702⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5826 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2649,Z6900,Z2649,Z2649⟩,⟨Z3739,Z7703,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4216 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,(R Z5320 u112 112),Z928,Z928⟩,⟨Z1803,Z6430,Z1803,Z1803⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4451,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1119,(R Z5453 u100 100),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6743,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,Z7262,Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4931,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5632 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2441,Z6837,Z2441,Z2441⟩,⟨Z3574,Z7463,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z739 71),(R Z5045 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,Z5958,Z1574,Z1574⟩,⟨Z2674,(R Z6936 u28 28),Z2674,Z2674⟩,⟨Z3811,(R Z7754 u28 28),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4266 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z5344,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1843 u44 44),(R Z6558 u28 28),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7157,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4510 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z5502,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6762,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,Z7299,Z3415,Z3415⟩⟩,⟨⟨Z620,Z4953,Z620,Z620⟩,⟨(R Z1364 u28 28),(R Z5681 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6856,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3618,(R Z7529 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5209,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1606,Z6026,Z1606,Z1606⟩,⟨(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56),Z7007,(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56)⟩,⟨Z3861,Z7802,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4311,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1015 84),(R Z5390 u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z1954 102),Z6654,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3246,Z7185,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z424 65),Z4627,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R Z5545 u93 93) u106 106),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨(R u107 Z2232 107),Z6786,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3458,Z7377,Z3458,Z3458⟩⟩,⟨⟨Z663,(R (R Z4977 u93 93) u124 124),Z663,Z663⟩,⟨Z1391,(R (R Z5766 u106 106) u124 124),Z1391,Z1391⟩,⟨Z2602,Z6883,Z2602,Z2602⟩,⟨Z3666,Z7605,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z828 1),(R Z5237 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1656,Z6146,Z1656,Z1656⟩,⟨(R u117 Z2862 117),Z7052,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4068 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5248 u100 100) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z6194 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2911 120),Z7071,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4342 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1020 84),(R Z5397 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1963 102),Z6702,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z3258 u125 125),(R Z7192 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z440,(R Z4650 u112 112),Z440,Z440⟩,⟨(R u84 Z1219 84),(R Z5560 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6792,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3475,(R Z7401 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z680,(R Z4984 u112 112),Z680,Z680⟩,⟨(R u84 Z1425 84),(R (R Z5773 u106 106) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2613,Z6888,Z2613,Z2613⟩,⟨Z3691,Z7622,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4115 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5297 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1757 102),Z6342,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2949 121),Z7106,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4415 u93 93) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u54 Z1089 54),(R Z5431 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1995 7),Z6730,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,(R Z7238 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z514 u12 12),(R Z4703 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1254 57),(R Z5597 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2403,Z6817,Z2403,Z2403⟩,⟨Z3528,Z7437,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5019 u106 106) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R Z5838 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2658,Z6909,Z2658,Z2658⟩,⟨Z3757,(R Z7739 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4234,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R Z5327 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1821,Z6506,Z1821,Z1821⟩,⟨(R u57 Z3022 57),Z7138,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4473 u100 100) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u118 118),(R Z5472 u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),Z6749,(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨Z3376,Z7271,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z583 76),(R Z4938 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1336,(R Z5641 u124 124),Z1336,Z1336⟩,⟨Z2463,(R Z6842 u28 28),Z2463,Z2463⟩,⟨Z3593,Z7471,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z748 71),Z5193,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1586,Z5978,Z1586,Z1586⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6944,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,⟨Z3824,(R Z7768 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4284,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5353 u100 100) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1896 u38 38) u53 53),Z6594,(R (R Z1896 u38 38) u53 53),(R (R Z1896 u38 38) u53 53)⟩,⟨(R u126 Z3203 126),Z7165,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4563 u106 106) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5515 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6771,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3428,(R Z7322 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z632,Z4960,Z632,Z632⟩,⟨Z1372,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1372,Z1372⟩,⟨Z2560,Z6862,Z2560,Z2560⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z796 76),Z5216,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6070,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7021,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3868,Z7832,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4083 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z5253 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z6214,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2923 120),Z7077,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4364 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1046 u53 53),Z5403,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6714,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R Z3263 u125 125),Z7200,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z459,(R (R Z4666 u112 112) u124 124),Z459,Z459⟩,⟨(R u120 Z1223 120),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2325,Z6798,Z2325,Z2325⟩,⟨Z3495,Z7406,Z3495,Z3495⟩⟩,⟨⟨Z684,Z4990,Z684,Z684⟩,⟨(R u76 Z1432 76),(R (R Z5781 u106 106) u124 124),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2632,Z6892,Z2632,Z2632⟩,⟨Z3708,Z7658,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4199 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),Z5306,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,Z6374,Z1771,Z1771⟩,⟨(R u121 Z2955 121),Z7120,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4430 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z5437,Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z6735,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3337,(R Z7249 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z520 76),Z4922,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1276 121),(R Z5612 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2411,Z6824,Z2411,Z2411⟩,⟨Z3550,(R Z7446 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),(R Z5034 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z5846 u112 112),Z1553,Z1553⟩,⟨Z2662,Z6916,Z2662,Z2662⟩,⟨Z3762,(R Z7746 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4248 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z5333 u93 93) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1828,Z6526,Z1828,Z1828⟩,⟨(R u121 Z3055 121),Z7147,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4490 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5487,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6753,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3384,Z7278,Z3384,Z3384⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4944,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1340,(R (R Z5664 u100 100) u106 106),Z1340,Z1340⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6847 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3610,(R Z7491 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z761,(R Z5198 u106 106),Z761,Z761⟩,⟨Z1598,Z5994,Z1598,Z1598⟩,⟨(R u117 Z2761 117),Z6984,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3835,Z7774,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4289,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5361 u100 100) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1902 102),Z6622,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7175,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4570 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6777,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3445,(R Z7343 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z649 u93 93),(R Z4966 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1378,(R Z5697 u100 100),Z1378,Z1378⟩,⟨(R u54 Z2572 54),Z6867,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3651,(R Z7592 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z811,(R (R Z5223 u93 93) u100 100),Z811,Z811⟩,⟨Z1638,Z6090,Z1638,Z1638⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7040,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4092,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R Z5270 u106 106) u112 112),Z882,Z882⟩,⟨(R u65 Z1698 65),Z6262,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R Z2927 u118 118) 120),Z7090,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4381 u93 93) u106 106),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u117 Z1062 117),Z5411,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z6719,Z1977,Z1977⟩,⟨Z3317,Z7208,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z467 76),Z4676,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5579 u93 93) u124 124),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2344 u125 125),Z6807,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3503,Z7415,Z3503,Z3503⟩⟩,⟨⟨Z699,(R Z4996 u100 100),Z699,Z699⟩,⟨Z1461,(R (R Z5821 u112 112) u124 124),Z1461,Z1461⟩,⟨Z2645,Z6896,Z2645,Z2645⟩,⟨Z3733,(R Z7690 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4208 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R Z5315 u100 100),Z909,Z909⟩,⟨(R Z1790 u43 43),(R Z6410 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2962 121),Z7126,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4445,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1108,(R (R Z5447 u100 100) u112 112),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6740,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,(R Z7256 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4927 u106 106),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5626,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2438 107),Z6832,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3569,Z7459,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5040 u112 112) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,(R Z5862 u124 124),Z1557,Z1557⟩,⟨Z2666,Z6932,Z2666,Z2666⟩,⟨Z3784,(R Z7751 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4259 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z5339 u93 93),Z969,Z969⟩,⟨Z1837,(R Z6542 u28 28),Z1837,Z1837⟩,⟨(R u121 Z3059 121),Z7153,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4496 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5497 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6758,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3390,Z7293,Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4950 u124 124),Z599,Z599⟩,⟨Z1361,(R (R (R Z5670 u100 100) u106 106) u124 124),Z1361,Z1361⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6851,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3614,(R Z7523 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5206 u124 124),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1603 u93 93),Z6010,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6995 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3858,Z7797,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4307 u124 124),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z1012 84),(R Z5376 u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u117 Z1914 117),Z6642,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7181,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4585 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1203 u8 8) u20 20),(R (R Z5531 u93 93) u100 100),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6783 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3452,(R Z7357 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z653,(R (R Z4972 u93 93) u112 112),Z653,Z653⟩,⟨Z1388,(R (R Z5761 u106 106) u112 112),Z1388,Z1388⟩,⟨(R Z2584 u58 58),Z6873,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3661,Z7597,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5233 u93 93) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1653,(R Z6130 u28 28),Z1653,Z1653⟩,⟨(R u120 Z2858 120),Z7048,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),(R Z5285 u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1714,Z6318,Z1714,Z1714⟩,⟨(R u57 Z2941 57),Z7100,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4397 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1079,(R Z5423 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6724,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,Z7220,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z478 76),Z4689,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1242 57),(R (R Z5591 u100 100) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6811,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3519,(R Z7424 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z703,(R Z5013 u106 106),Z703,Z703⟩,⟨(R (R Z1472 u30 30) u61 61),Z5827,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2651,Z6901,Z2651,Z2651⟩,⟨Z3741,Z7705,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4221,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z5321,Z932,Z932⟩,⟨(R u107 Z1805 107),Z6442,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7131 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4461 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),(R Z5465 u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2023 71),Z6745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,Z7265,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z577 76),Z4932,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1319,(R Z5633 u112 112),Z1319,Z1319⟩,⟨Z2443,Z6838,Z2443,Z2443⟩,⟨Z3575,Z7466,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z740 71),Z5046,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1578,Z5962,Z1578,Z1578⟩,⟨Z2680,Z6938,Z2680,Z2680⟩,⟨Z3817,(R Z7757 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4275 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),(R Z5345 u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1844 u44 44),(R Z6562 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7158,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4558 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5508 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6763,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,Z7300,Z3422,Z3422⟩⟩,⟨⟨Z621,(R Z4954 u100 100),Z621,Z621⟩,⟨(R Z1365 u28 28),(R (R Z5685 u100 100) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7568 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z785 76),(R Z5210 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1614,Z6030,Z1614,Z1614⟩,⟨Z2825,Z7009,Z2825,Z2825⟩,⟨Z3862,Z7810,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4312,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1016 84),Z5391,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z1955 102),Z6662,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3247,Z7187,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z428 65),Z4631,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R Z5546 u93 93) u106 106),(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨(R u107 Z2233 107),Z6787,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3469,Z7378,Z3469,Z3469⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4978 u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1392,(R Z5767 u106 106),Z1392,Z1392⟩,⟨(R Z2607 u118 118),Z6884,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3668,Z7612,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z840 65),Z5239,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1657,Z6162,Z1657,Z1657⟩,⟨(R u117 Z2865 117),Z7055,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4073 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5250 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z6202,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2912 120),(R Z7072 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4347,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1021 84),(R Z5398 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1965 102),Z6706,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z3259 u125 125),Z7194,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z450,(R Z4652 u112 112),Z450,Z450⟩,⟨(R u84 Z1220 84),(R (R Z5564 u93 93) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6795,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,Z7402,Z3488,Z3488⟩⟩,⟨⟨Z681,Z4985,Z681,Z681⟩,⟨(R u76 Z1426 76),(R Z5774 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2619,Z6889,Z2619,Z2619⟩,⟨Z3692,(R Z7645 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4116 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R Z5301 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6346,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u121 Z2951 121),Z7110,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4419 u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u54 Z1092 54),(R Z5433 u106 106),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1996 7),Z6731,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,Z7240,Z3326,Z3326⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4704 u124 124),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1265 121),(R Z5609 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2404,(R Z6819 u28 28),Z2404,Z2404⟩,⟨Z3545,Z7442,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),(R Z5020 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),(R (R Z5841 u112 112) u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2659,Z6910,Z2659,Z2659⟩,⟨Z3758,(R Z7741 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z5328 u93 93) u100 100),Z943,Z943⟩,⟨Z1822,Z6510,Z1822,Z1822⟩,⟨(R u57 Z3029 57),Z7140,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4474 u100 100) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5481 u112 112),Z1129,Z1129⟩,⟨(R (R (R Z2054 u8 8) u38 38) u56 56),Z6750,(R (R (R Z2054 u8 8) u38 38) u56 56),(R (R (R Z2054 u8 8) u38 38) u56 56)⟩,⟨Z3378,Z7273,Z3378,Z3378⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4939,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1337,Z5642,Z1337,Z1337⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6843 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3595,Z7472,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z749 71),(R Z5194 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1588,Z5982,Z1588,Z1588⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6949 u28 28),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,⟨Z3825,Z7769,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4285 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1005 84),(R Z5355 u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1897 u53 53),Z6602,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z3205 126),Z7166,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4564 u106 106) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R Z5519 u93 93) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6772,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3430,Z7325,Z3430,Z3430⟩⟩,⟨⟨Z638,Z4961,Z638,Z638⟩,⟨Z1374,(R (R Z5692 u100 100) u112 112),Z1374,Z1374⟩,⟨(R u54 Z2561 54),Z6863,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z798,(R Z5220 u124 124),Z798,Z798⟩,⟨Z1633,Z6074,Z1633,Z1633⟩,⟨(R (R Z2849 u53 53) u56 56),Z7025,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4084 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5256 u100 100) u124 124),Z859,Z859⟩,⟨(R u65 Z1692 65),Z6222,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2924 120),Z7080,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5406 u124 124),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6715,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7201,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z460,(R Z4670 u112 112),Z460,Z460⟩,⟨(R u120 Z1224 120),(R Z5572 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2330,Z6800,Z2330,Z2330⟩,⟨Z3498,Z7409,Z3498,Z3498⟩⟩,⟨⟨Z686,(R (R Z4992 u100 100) u106 106),Z686,Z686⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5788 u106 106) u124 124),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2635,Z6893,Z2635,Z2635⟩,⟨Z3710,Z7671,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4200 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),(R Z5312 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1787 u43 43),Z6382,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2956 121),Z7121,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4431 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1104,(R Z5441 u124 124),Z1104,Z1104⟩,⟨(R u71 Z2012 71),Z6737,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3339,(R Z7250 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4923 u93 93),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1277 121),(R (R Z5615 u106 106) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2423 u43 43),(R Z6829 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,(R Z7448 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),Z5035,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,(R (R Z5852 u112 112) u124 124),Z1554,Z1554⟩,⟨Z2663,Z6919,Z2663,Z2663⟩,⟨Z3763,(R Z7747 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4249,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R Z5334 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,Z6530,Z1830,Z1830⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7150,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4492 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5488 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z6754 u28 28),Z2083,Z2083⟩,⟨Z3385,Z7284,Z3385,Z3385⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4945 u112 112),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1341,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1341,Z1341⟩,⟨Z2507,Z6848,Z2507,Z2507⟩,⟨Z3611,Z7494,Z3611,Z3611⟩⟩,⟨⟨Z762,Z5200,Z762,Z762⟩,⟨(R Z1600 u93 93),Z5998,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u117 Z2764 117),Z6985,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3837,Z7777,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4291,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5362 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6626,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z3211,(R Z7178 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4571 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5526 u93 93) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6779,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3446,Z7346,Z3446,Z3446⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4967 u93 93) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1384,(R (R Z5700 u100 100) u124 124),Z1384,Z1384⟩,⟨(R u54 Z2573 54),Z6868,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3654,(R Z7594 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5225 u93 93) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1639,Z6094,Z1639,Z1639⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7045,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4094 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,(R Z5271 u106 106),Z884,Z884⟩,⟨(R u65 Z1700 65),Z6270,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7096,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4383 u93 93) u106 106),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1070 u93 93),(R Z5417 u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1981 7),Z6720,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,Z7210,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z469 76),(R Z4686 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u120 Z1228 120),(R (R Z5586 u93 93) u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2345 u125 125),(R Z6808 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3505,Z7416,Z3505,Z3505⟩⟩,⟨⟨Z700,(R Z4997 u100 100),Z700,Z700⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5822 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2646,Z6898,Z2646,Z2646⟩,⟨Z3735,(R Z7692 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4213 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,(R Z5317 u106 106),Z915,Z915⟩,⟨(R Z1791 u43 43),Z6414,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2963 121),Z7127,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4447,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1110,(R Z5448 u100 100),Z1110,Z1110⟩,⟨(R u71 Z2019 71),Z6741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,Z7258,Z3353,Z3353⟩⟩,⟨⟨(R u107 Z535 107),Z4929,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5630 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2439 107),Z6833,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3570,Z7461,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z733 71),(R Z5041 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1560,(R Z5868 u124 124),Z1560,Z1560⟩,⟨Z2668,Z6933,Z2668,Z2668⟩,⟨Z3789,(R Z7752 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4263,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z5340 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1839 u44 44),(R Z6546 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7155,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4506 u100 100) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5498,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6759,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3412,Z7294,Z3412,Z3412⟩⟩,⟨⟨Z605,Z4951,Z605,Z605⟩,⟨(R Z1362 u28 28),(R (R Z5671 u100 100) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2541 121),Z6854,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7524 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5207,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1604,Z6018,Z1604,Z1604⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6996 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3859,Z7798,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4308 u124 124),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1013 84),(R (R Z5380 u106 106) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1951 102),Z6646,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7182,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4622 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R Z5543 u93 93) u106 106),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u107 Z2226 107),Z6784,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3454,Z7367,Z3454,Z3454⟩⟩,⟨⟨Z654,(R Z4973 u93 93),Z654,Z654⟩,⟨Z1389,(R Z5762 u106 106),Z1389,Z1389⟩,⟨Z2589,Z6876,Z2589,Z2589⟩,⟨Z3663,Z7598,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R Z5234 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1654,Z6138,Z1654,Z1654⟩,⟨(R u120 Z2859 120),Z7050,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4102,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z890 u20 20),(R Z5290 u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1726,Z6322,Z1726,Z1726⟩,⟨(R u57 Z2946 57),Z7101,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4399 u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u54 Z1080 54),(R (R Z5424 u93 93) u112 112),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1990 7),Z6725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,Z7222,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z480 76),Z4691,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1244 57),(R Z5592 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2384 126),Z6812,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,Z7427,Z3521,Z3521⟩⟩,⟨⟨Z704,(R (R Z5014 u106 106) u112 112),Z704,Z704⟩,⟨(R u126 Z1539 126),(R Z5830 u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2652,Z6902,Z2652,Z2652⟩,⟨Z3752,Z7712,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4224,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z5322,Z935,Z935⟩,⟨(R u107 Z1808 107),Z6446,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z3018,(R Z7132 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),(R Z4462 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),(R (R Z5466 u106 106) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,Z6746,Z2030,Z2030⟩,⟨Z3372,Z7266,Z3372,Z3372⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4935 u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1320,(R (R Z5636 u112 112) u124 124),Z1320,Z1320⟩,⟨(R u107 Z2444 107),(R Z6839 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3579,Z7467,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z742 71),(R Z5049 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1579,Z5966,Z1579,Z1579⟩,⟨(R (R Z2689 u20 20) u56 56),Z6939,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3818,(R Z7760 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z88,(R Z4276 u106 106),Z88,Z88⟩,⟨(R u84 Z1001 84),Z5346,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,(R Z6566 u28 28),Z1871,Z1871⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7161,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4560 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R (R Z5509 u93 93) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z6764,Z2145,Z2145⟩,⟨Z3424,Z7306,Z3424,Z3424⟩⟩,⟨⟨Z625,(R Z4956 u106 106),Z625,Z625⟩,⟨(R Z1366 u28 28),(R Z5686 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2548 121),Z6858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z7571,Z3620,Z3620⟩⟩,⟨⟨Z787,(R Z5212 u106 106),Z787,Z787⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6034,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2842,Z7015,Z2842,Z2842⟩,⟨Z3863,Z7821,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z194,(R Z4315 u93 93),Z194,Z194⟩,⟨(R u84 Z1017 84),Z5392,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1957 102),Z6666,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3254,Z7188,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z430 65),(R Z4643 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),(R (R (R Z5549 u93 93) u106 106) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2241 107),Z6788,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3470,Z7381,Z3470,Z3470⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4979 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1393,(R (R Z5768 u106 106) u112 112),Z1393,Z1393⟩,⟨(R Z2608 u118 118),Z6885,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3670,Z7613,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),(R Z5240 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1658,Z6166,Z1658,Z1658⟩,⟨(R u117 Z2866 117),Z7057,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32361 ok32361)
