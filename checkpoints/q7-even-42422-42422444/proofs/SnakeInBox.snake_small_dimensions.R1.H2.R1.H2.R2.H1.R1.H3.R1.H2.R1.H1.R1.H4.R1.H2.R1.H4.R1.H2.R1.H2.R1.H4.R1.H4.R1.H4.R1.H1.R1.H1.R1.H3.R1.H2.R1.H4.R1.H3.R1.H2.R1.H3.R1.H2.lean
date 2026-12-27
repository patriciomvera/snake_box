import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s32451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9059893259) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 900818886352863256) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 8486457137089800208438) (lf 15503794375) (lf 15503794375)) (node (lf 17114718443) (lf 8191246156226359771144) (lf 17114718443) (lf 17114718443))) (node (node (lf 13490069641) (lf 1116978478555529244) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 8486276978811053899804) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 9150566955237920948296) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153058410315284664) (lf 7453250299084138692628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879456909) (lf 1026920777309929483) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 7084360466799689891884) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 1103490769484300296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 891806190077001770) (lf 3326231) (lf 3326231))) (node (node (lf 14698143899) (lf 1144034160575987723) (lf 14698143899) (lf 14698143899)) (node (lf 12953575599) (lf 7379517383576880857140) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 6493929528659879837704) (lf 6778560549) (lf 6778560549)) (lf 3211601))) (node (node (node (lf 1597573) (lf 105562444922904) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 900825483422728216) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 9371981917422762115126) (lf 13490512069) (lf 13490512069)) (node (lf 17181819056) (lf 7010429357724455305228) (lf 17181819056) (lf 17181819056))) (node (node (lf 9731940485) (lf 1008900880973791243) (lf 9731940485) (lf 9731940485)) (node (lf 3288719403) (lf 7822239228152575868956) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 8486484175180238897236) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708850118878) (lf 855785094336987158) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14161240211) (lf 1026926274868150279) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 8633895976193365557292) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 134701181108260) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 891820490707484740) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 1035953267949748324) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 8043681235024925491252) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407143526599) (lf 6125057697579801018376) (lf 131407143526599) (lf 131407143526599)) (lf 3244383))) (node (node (node (lf 4630585349) (lf 126450682494987) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 1144024264971190296) (lf 15503581351) (lf 15503581351)) (node (lf 15772377291) (lf 8634031095177303195712) (lf 15772377291) (lf 15772377291)) (node (lf 1859795) (lf 7453223273088327909388) (lf 1859795) (lf 1859795))) (node (node (lf 385031) (lf 900818890849321012) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 7822320292945868685340) (lf 16040452267) (lf 16040452267)) (node (lf 1728711) (lf 8412724223781565628506) (lf 1728711) (lf 1728711)) (node (lf 3195139) (lf 828753601236353050) (lf 3195139) (lf 3195139))) (node (node (lf 810733704834072708) (lf 954873077803057163) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 8486403088396713525292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862815) (lf 134702925938750) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391797) (lf 104460584615998) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 1117021358502264843) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 8412724202890844700724) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 747672311913824264) (lf 66527500738633) (lf 66527500738633)) (lf 3228009))) (node (node (node (lf 1105927) (lf 864776894657298443) (lf 1105927) (lf 1105927)) (node (lf 96768164659336) (lf 1053967664244621336) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 8634112159970596012096) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 909804097522712588) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 1053941277911760948) (lf 1433759) (lf 1433759)) (node (lf 1450157) (lf 8486484144393913319452) (lf 1450157) (lf 1450157)) (node (lf 2040033) (lf 9150639026026098540640) (lf 2040033) (lf 2040033)) (node (lf 3195149) (lf 828759099599880230) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 1008922873824018516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819259547) (lf 9371927868729675431980) (lf 12819259547) (lf 12819259547)) (node (lf 7181492323) (lf 6493884492663606050824) (lf 7181492323) (lf 7181492323)) (lf 3195205)) (node (node (lf 10625756967207314882576) (lf 1116978477548142616) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 125908377215173) (lf 8265006136212335362102) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857655943338) (lf 891813890416492552) (lf 130857655943338) (lf 130857655943338)) (lf 3375481)))) (node (node (node (node (lf 548869) (lf 85770966892568) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 1026919677798285336) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 9150566945342316298294) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 8191264170624869285896) (lf 16040911055) (lf 16040911055))) (node (node (lf 221195) (lf 810742494416699403) (lf 221195) (lf 221195)) (node (lf 3288703013) (lf 6715425576528734748700) (lf 3288703013) (lf 3288703013)) (node (lf 1513262256791076880) (lf 9150593976835685220424) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17181868252) (lf 101165002719252) (lf 17181868252) (lf 17181868252))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 8412526040109193527340) (lf 29140480991253) (lf 29140480991253)) (node (lf 990912328639266970) (lf 1103492968776024076) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277083) (lf 891813893100847152) (lf 3277083) (lf 3277083))) (node (node (lf 1946378261) (lf 1035951068658057312) (lf 1946378261) (lf 1946378261)) (node (lf 140200686117023) (lf 9150404814656219037748) (lf 140200686117023) (lf 140200686117023)) (node (lf 134155788370084) (lf 7453160220494521352200) (lf 134155788370084) (lf 134155788370084)) (lf 3342673))) (node (node (node (lf 1597575) (lf 116553869885451) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1026926274868150296) (lf 125906229436549) (lf 125906229436549)) (node (lf 110514207752328) (lf 7822320312737077985344) (lf 110514207752328) (lf 110514207752328)) (node (lf 974899) (lf 666609716033650700) (lf 974899) (lf 974899))) (node (node (lf 95118293049477) (lf 1035922481624170540) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 8486322014807327686684) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647172) (lf 8634085149367948017748) (lf 186922681647172) (lf 186922681647172)) (node (lf 1148553160883421374) (lf 1071957876451164182) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 46732801122323) (lf 1035933476472012864) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512780695877238806) (lf 7822284272944942678060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451407) (lf 1103492970520854566) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 999907981276201030) (lf 3162411) (lf 3162411))) (node (node (lf 778271) (lf 1117018061242564708) (lf 778271) (lf 778271)) (node (lf 1597507) (lf 8633977045384704884788) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 7453223270889304653832) (lf 135805726941351) (lf 135805726941351)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 136347495104523) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 1053958868151468056) (lf 11879637157) (lf 11879637157)) (node (lf 14832722117) (lf 8412697187890150195264) (lf 14832722117) (lf 14832722117)) (node (lf 2040053) (lf 7305676342096147333132) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 981883683873701940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8486403079600620503068) (lf 1450033) (lf 1450033)) (node (lf 1826967) (lf 9150612001129799385178) (lf 1826967) (lf 1826967)) (node (lf 3326211) (lf 7453277323980437848090) (lf 3326211) (lf 3326211))) (node (node (lf 7822230220957683957892) (lf 1026930672914726919) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 8043735273822407524396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587343) (lf 1103503967784779846) (lf 17114587343) (lf 17114587343)) (node (lf 3522869) (lf 891820485338775620) (lf 3522869) (lf 3522869))) (node (node (lf 6510092319) (lf 1144050653854679160) (lf 6510092319) (lf 6510092319)) (node (lf 55531042054213) (lf 9371954894725486215220) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 7231889363602151653384) (lf 1925227) (lf 1925227)) (lf 3457387))) (node (node (node (lf 581639) (lf 954848892238331932) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1117019159478976536) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 9371999937318829768768) (lf 7449731147) (lf 7449731147)) (node (lf 2089207) (lf 7305586274501646270484) (lf 2089207) (lf 2089207))) (node (node (lf 1187857) (lf 1116991672963498036) (lf 1187857) (lf 1187857)) (node (lf 1581233) (lf 8634085118581622439964) (lf 1581233) (lf 1581233)) (node (lf 1794139) (lf 9150621013826612281444) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 909828290939273254) (lf 3326221) (lf 3326221))) (node (node (lf 1677893641) (lf 1035944469373550603) (lf 1677893641) (lf 1677893641)) (node (lf 12752142490) (lf 9150593961442522431532) (lf 12752142490) (lf 12752142490)) (node (lf 15369789603) (lf 630578721601978376) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 2885984291) (lf 864785690750451736) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 9150449851752004452406) (lf 15369543813) (lf 15369543813)) (node (lf 876589) (lf 101164197412872) (lf 876589) (lf 876589)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 94567328481304) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 1144013269854748696) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874311) (lf 9150593966940080570422) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773485287) (lf 999873891047030792) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1269899) (lf 864785690750451723) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8043591149838238384156) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 9150611991234194735176) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640382) (lf 8191246162823429537812) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10134659219) (lf 900825487919087680) (lf 10134659219) (lf 10134659219)) (node (lf 169328347742228) (lf 9371756731943835041836) (lf 169328347742228) (lf 169328347742228)) (node (lf 1810651) (lf 134700107366420) (lf 1810651) (lf 1810651)) (node (lf 3440925) (lf 7305793455477668479024) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 1053965465221333003) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325167) (lf 8043645206227906461748) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616135) (lf 6051225685288554807304) (lf 61029942616135) (lf 61029942616135)) (lf 3490133))) (node (node (node (lf 1335443) (lf 119856096296984) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1144019866924613656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500754599946) (lf 8486403099391829803072) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1666396739890462770) (lf 6272568601973985820684) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 7379562406379015110684) (lf 7449468967) (lf 7449468967)) (node (lf 186922681532436) (lf 8634103163766457532500) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249067201) (lf 891795194960723990) (lf 17249067201) (lf 17249067201))) (node (node (lf 46732801187861) (lf 1053947873035026443) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 8486367059599694495788) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357382577569822) (lf 134701583761450) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309867) (lf 130854232637544) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 1053968763756265483) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 8265096207105371308084) (lf 5570617411) (lf 5570617411)) (node (lf 1108016365720846502) (lf 6494001586253917896712) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 774704900767711243) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 1026940568519524376) (lf 11879637129) (lf 11879637129)) (node (lf 14765605060) (lf 8486511185782886891584) (lf 14765605060) (lf 14765605060)) (node (lf 2023543) (lf 855785093665898508) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 1008905279020367883) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 8043735265026314502172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14161600663) (lf 9371999951612480929882) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 84669375315994) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 1035937874518523976) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184567) (lf 8634031084182186917932) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338129) (lf 134705073422430) (lf 6510338129) (lf 6510338129)) (node (lf 3522871) (lf 909835983359918150) (lf 3522871) (lf 3522871))) (node (node (lf 4362313745) (lf 819740897712504856) (lf 4362313745) (lf 4362313745)) (node (lf 13490495683) (lf 9371972909123995729972) (lf 13490495683) (lf 13490495683)) (node (lf 61030076604459) (lf 8191120055436793167880) (lf 61030076604459) (lf 61030076604459)) (lf 3309935))) (node (node (node (lf 1630343) (lf 1026906486007955484) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 6641602571436743295004) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465414) (lf 8486457146985404858440) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023607) (lf 6125012668180596998164) (lf 2023607) (lf 2023607))) (node (node (lf 5435957261) (lf 864791193073483830) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 8634103132980131954716) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224209946) (lf 9372063007504822370404) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260687) (lf 1071957877524906022) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 1144030862041055243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 9371972904725949218860) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 7010429355525432049672) (lf 15772442819) (lf 15772442819)) (lf 3342663)) (node (node (lf 12013838499) (lf 1008900880973791256) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 8412616117599299239990) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076833839) (lf 855758702970912776) (lf 61030076833839) (lf 61030076833839)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 100059182202891) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 1026920777309929496) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 9150611981338590085174) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248936113) (lf 6124985642184786214924) (lf 17248936113) (lf 17248936113))) (node (node (lf 80999653353768227677749252) (lf 981879285827190828) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 9150395794262824747036) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 9150639012831959007304) (lf 14295916691) (lf 14295916691)) (node (lf 141304358887615) (lf 7453178242589612261398) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10403111059) (lf 981890280943468608) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 8043600165833586163756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101304989) (lf 134700241584150) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 909831590682116158) (lf 3277089) (lf 3277089))) (node (node (lf 120956816408724) (lf 1117015862219309152) (lf 120956816408724) (lf 120956816408724)) (node (lf 1581121) (lf 8633941016587685855284) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 7305604282303086018568) (lf 61029808136231) (lf 61029808136231)) (lf 3440987))) (node (node (node (lf 1089541) (lf 125351036649479) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1026930672914726936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 8043735284817523802176) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 7305604284502109274124) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 864790093561856052) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 8486367050803601473564) (lf 12819243183) (lf 12819243183)) (node (lf 14832803989) (lf 9150621005030519259220) (lf 14832803989) (lf 14832803989)) (node (lf 2105537) (lf 82470352060438) (lf 2105537) (lf 2105537))) (node (node (lf 99516339626117) (lf 1144019867529101376) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841239) (lf 7822320301741961707564) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 16443179088) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244337) (lf 891817185193279550) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 9371900851529957670964) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 7305658325498614562824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079))) (node (node (node (lf 13221601413) (lf 810733704162213916) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 1053965465221333016) (lf 12416491657) (lf 12416491657)) (node (lf 14765555852) (lf 8486529200181396406336) (lf 14765555852) (lf 14765555852)) (node (lf 8523800679) (lf 101164465848332) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 1026919677798285323) (lf 1695883) (lf 1695883)) (node (lf 1450159) (lf 9150539909450900865052) (lf 1450159) (lf 1450159)) (node (lf 1843413) (lf 9150612004428334268512) (lf 1843413) (lf 1843413)) (node (lf 3227913) (lf 8191246171619522560036) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 1117002667811340360) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 8412697176895033917484) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668572) (lf 5682227753418909384712) (lf 140752589668572) (lf 140752589668572)) (lf 3440961)) (node (node (lf 6509764625) (lf 1008892084880637976) (lf 6509764625) (lf 6509764625)) (node (lf 125908377182403) (lf 9371999930721760002100) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411765419) (lf 792708306576998408) (lf 131407411765419) (lf 131407411765419)) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 1035913685531148316) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452195) (lf 7822194192156302082076) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 8265123239698251857992) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 693635711844433940) (lf 25233924214) (lf 25233924214))) (node (node (lf 401425) (lf 900819990360948790) (lf 401425) (lf 401425)) (node (lf 12148170915) (lf 9150620974244193681436) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350171) (lf 9372063010803357253738) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211543) (lf 91266445082662) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 1053962166686400523) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 9150638997438796218412) (lf 69823216672815) (lf 69823216672815)) (node (lf 6778806341) (lf 666607518621007880) (lf 6778806341) (lf 6778806341)) (lf 3260747)) (node (node (lf 15235080355) (lf 1116987273641295896) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 9371846809433940754486) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503516619794991923246) (lf 882780300735184904) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 105562176487435) (lf 90117) (lf 90117)) (node (lf 29140078338083) (lf 954862082686615576) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503777987) (lf 8634031089679745056822) (lf 15503777987) (lf 15503777987)) (node (lf 16040943823) (lf 891787499989942280) (lf 16040943823) (lf 16040943823))) (node (node (lf 900799099506311300) (lf 1116978477548142603) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 8633850931400998748188) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 8412724213885960978504) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105589) (lf 855785094202769428) (lf 2105589) (lf 2105589))) (node (node (lf 11879456905) (lf 1026920779927552054) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 7379508371979579588652) (lf 1466531) (lf 1466531)) (node (lf 999920078253867210) (lf 134699302060040) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490073) (lf 891806191687614506) (lf 3490073) (lf 3490073))) (node (node (lf 14698111123) (lf 1026943869403299936) (lf 14698111123) (lf 14698111123)) (node (lf 12953575583) (lf 8264961099116549947444) (lf 12953575583) (lf 12953575583)) (node (lf 13134550210374361710628) (lf 828744803935240200) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3244369))) (node (node (node (lf 1138823) (lf 109960223064088) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 954868679756480536) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 9150639002936354357302) (lf 110514274869385) (lf 110514274869385)) (node (lf 2097328) (lf 7231790286609372577804) (lf 2097328) (lf 2097328))) (node (node (lf 95118293082253) (lf 1026915282100977708) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 8043600157037493141532) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8634058127770183745620) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708850118846) (lf 882806692101259286) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 7748434236364146507923) (lf 1026926277217255488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 9150404810258172526636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701915) (lf 1103512761596231716) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 107764488208452) (lf 3260711) (lf 3260711))) (node (node (lf 253979) (lf 1053967664244621323) (lf 253979) (lf 253979)) (node (lf 1153027620231119024) (lf 8265042163909842763828) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526567) (lf 6272631650169745866760) (lf 131407143526567) (lf 131407143526567)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 126453166161944) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 981901273039798296) (lf 15503646887) (lf 15503646887)) (node (lf 129207314800843) (lf 9150539929242110165056) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 8781388846397831544844) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 954862086109429812) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 8043681221830785957916) (lf 12819226791) (lf 12819226791)) (node (lf 1728663) (lf 8634085152666482901082) (lf 1728663) (lf 1728663)) (node (lf 3252619) (lf 6494019610548032061466) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 954873081494143048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 8633977040986658373676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070927) (lf 1103490773510832196) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 8781650082664010203198) (lf 3424565) (lf 3424565))) (node (node (lf 999903581552459926) (lf 1117021359777448042) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15235375299) (lf 8486511179185817124916) (lf 15235375299) (lf 15235375299)) (node (lf 1621361843598311524) (lf 8781397851398063046664) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3342697))) (node (node (node (lf 73735) (lf 900805696441352220) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 1117018059967332376) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449747535) (lf 9150620994035402981440) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 5682272796012252938260) (lf 2040055) (lf 2040055))) (node (node (lf 1695903) (lf 1053941278180196404) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 8634058096983858167836) (lf 106114751766673) (lf 106114751766673)) (node (lf 2040009) (lf 9371999954911015813216) (lf 2040009) (lf 2040009)) (node (lf 3244301) (lf 855785095410728998) (lf 3244301) (lf 3244301))) (node (node (lf 1677910037) (lf 1008922871206674443) (lf 1677910037) (lf 1677910037)) (node (lf 12819194011) (lf 8412724198492798189612) (lf 12819194011) (lf 12819194011)) (node (lf 15504023779) (lf 7305541231908302716936) (lf 15504023779) (lf 15504023779)) (lf 3227973)) (node (node (lf 10625756967207314849808) (lf 1144000075715018776) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125907571875973) (lf 8412580088802280210486) (lf 125907571875973) (lf 125907571875973)) (node (lf 129207784521898) (lf 909828288926007304) (lf 129207784521898) (lf 129207784521898)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 85763786211339) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 1035926877187244056) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 8412724203990356328502) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 909801898499457032) (lf 16040911023) (lf 16040911023))) (node (node (lf 352267) (lf 810742500255236140) (lf 352267) (lf 352267)) (node (lf 11068262641749675245580) (lf 7084360458003596869660) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396644407632502259728) (lf 9371954905720602493000) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2089087) (lf 1071957876316946452) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 1116992771199516683) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 8486313016404165951532) (lf 169328347856932) (lf 169328347856932)) (node (lf 999919527894007962) (lf 134699570495500) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326235) (lf 909828291610361904) (lf 3326235) (lf 3326235))) (node (node (lf 1946378253) (lf 1035951066443415563) (lf 1946378253) (lf 1946378253)) (node (lf 12819292335) (lf 9371765743541136310324) (lf 12819292335) (lf 12819292335)) (node (lf 1099004218327990436) (lf 675614716265152520) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375445))) (node (node (node (lf 1204363) (lf 116557561364504) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1035933474257109016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 8043681241621995257920) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 10537246853) (lf 1053936877918584843) (lf 10537246853) (lf 10537246853)) (node (lf 4228243499) (lf 8633895967397272535068) (lf 4228243499) (lf 4228243499)) (node (lf 186922681647124) (lf 9150593983432754987092) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249067257) (lf 7305793441184017317910) (lf 17249067257) (lf 17249067257))) (node (node (lf 29139004497941) (lf 1035933474257109003) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503480342) (lf 8043645201829859950636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451359) (lf 134701315129382) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 108864000032838) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 1144039658738401380) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 9150485879449511854132) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 8191093033839028895752) (lf 131407143297191) (lf 131407143297191)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 136348770959384) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 1117009263874179096) (lf 12416508069) (lf 12416508069)) (node (lf 13624713357) (lf 8634058116775067467840) (lf 13624713357) (lf 13624713357)) (node (lf 2007269) (lf 7453250294686092181516) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 981883680853491723) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 8633977032190565351452) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023623) (lf 9371972930014716657754) (lf 2023623) (lf 2023623)) (node (lf 3416479) (lf 909828290133966874) (lf 3416479) (lf 3416479))) (node (node (lf 954862087519248516) (lf 1026930675263766600) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115288719541) (lf 8265096202707324796972) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587295) (lf 134703462809670) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 107759119499332) (lf 3359031) (lf 3359031))) (node (node (lf 1946361873) (lf 1144050653250650123) (lf 1946361873) (lf 1946361873)) (node (lf 11953868501719538221060) (lf 8486529193584326639668) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449960523) (lf 7305676339897124077576) (lf 7449960523) (lf 7449960523)) (lf 3162479))) (node (node (node (lf 1122439) (lf 981870486713761799) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 1144040757645852696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 9372062987713613070400) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 7453160227091591118868) (lf 17114783927) (lf 17114783927))) (node (node (lf 1140957193) (lf 1144013270459334708) (lf 1140957193) (lf 1140957193)) (node (lf 1450129) (lf 9150593952646429409308) (lf 1450129) (lf 1450129)) (node (lf 52232909840411) (lf 9371981942711529554020) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 101166210482214) (lf 3162383) (lf 3162383))) (node (node (lf 1261021641035644936) (lf 1053958868151468043) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12752076954) (lf 9371954890327439704108) (lf 12752076954) (lf 12752076954)) (node (lf 15772475619) (lf 5534689829625983565832) (lf 15772475619) (lf 15772475619)) (lf 3227975)) (node (node (lf 2886000675) (lf 900814488306286616) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 9371810780636921724982) (lf 125908377182341) (lf 125908377182341)) (node (lf 827437) (lf 1071957875511640072) (lf 827437) (lf 827437)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 98965106622488) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 864791188308672536) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 9371954895824997842998) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485263) (lf 5534689831825006821388) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1400971) (lf 864785695783780396) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 8264952078723155656732) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 9371972920119112007752) (lf 1745107) (lf 1745107)) (node (lf 1720444884563509310) (lf 891794097059708948) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403094675) (lf 954868683179196480) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 7084369473998944649260) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853149) (lf 1103472078725873686) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 891809488611885104) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 1053965467436007520) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325151) (lf 8265006135112823734324) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616103) (lf 6125012661583527231496) (lf 61029942616103) (lf 61029942616103)) (lf 3539285))) (node (node (node (lf 1597587) (lf 123154362794008) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 954873077803057176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328513094792527882) (lf 8633977051981774651456) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023669) (lf 6051225687487578062860) (lf 2023669) (lf 2023669))) (node (node (lf 139275) (lf 1144008872412823596) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 8043645193033766928412) (lf 7449600047) (lf 7449600047)) (node (lf 14295916741) (lf 9150611997831264501844) (lf 14295916741) (lf 14295916741)) (node (lf 2105593) (lf 8191246163922941165590) (lf 2105593) (lf 2105593))) (node (node (lf 99516339626131) (lf 1116998269764829248) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 8633941012189639344172) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321435) (lf 134702926594110) (lf 15101321435) (lf 15101321435)) (node (lf 3457325) (lf 7305793463174249873470) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 1053968765970890854) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 8412670159695316156468) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 828753600028393480) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539297))) (node (node (node (lf 13221568645) (lf 774704907143184412) (lf 13221568645) (lf 13221568645)) (node (lf 12416508041) (lf 1117012562409111576) (lf 12416508041) (lf 12416508041)) (node (lf 13557596300) (lf 8634085138372831739968) (lf 13557596300) (lf 13557596300)) (node (lf 8523817079) (lf 891813890684928012) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 1008905281906409524) (lf 1695889) (lf 1695889)) (node (lf 1369129474381430800) (lf 8265096193911231774748) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14966907031) (lf 9372063002007264231514) (lf 14966907031) (lf 14966907031)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 1035937872303685643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 193520556818512) (lf 134706147213416) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326271) (lf 108858631127110) (lf 3326271) (lf 3326271))) (node (node (lf 6509797393) (lf 900805692213133336) (lf 6509797393) (lf 6509797393)) (node (lf 125907571876035) (lf 9150620987438333214772) (lf 125907571876035) (lf 125907571876035)) (node (lf 13355938164155175485482) (lf 8781415865796572561416) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3342703))) (node (node (node (lf 1122313) (lf 1026906483658555403) (lf 1122313) (lf 1122313)) (node (lf 11611234467) (lf 6715389547731715719196) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 8634031099575349706824) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 6272586620770541846548) (lf 2039929) (lf 2039929))) (node (node (lf 139273) (lf 864791188308672523) (lf 139273) (lf 139273)) (node (lf 3557187603) (lf 9150611967044938924060) (lf 3557187603) (lf 3557187603)) (node (lf 1558295504352788506) (lf 9150639029324633423974) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 882796793409601574) (lf 3293455) (lf 3293455))) (node (node (lf 10404368998033136959498) (lf 1008926169741606923) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211759) (lf 8634112148975479734316) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442787) (lf 7305577260705321746440) (lf 15772442787) (lf 15772442787)) (lf 3457353)) (node (node (lf 15235063971) (lf 1026915279751708696) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 8486403093894271664182) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438324271) (lf 7305793433487435923464) (lf 69826438324271) (lf 69826438324271)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 100064886702104) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 1035927976698888216) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 9371972910223507357750) (lf 57729259970569) (lf 57729259970569)) (node (lf 2097390) (lf 6272559594774731063308) (lf 2097390) (lf 2097390))) (node (node (lf 9887580933094851559428) (lf 981879282806915083) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119165653132) (lf 9371756723147742019612) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794259) (lf 9371999941716876279880) (lf 1794259) (lf 1794259)) (node (lf 141304358756543) (lf 828753600967917590) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 8264961094718503436332) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810645) (lf 1103473179177041956) (lf 1810645) (lf 1810645)) (node (lf 3326241) (lf 999903583229689918) (lf 3326241) (lf 3326241))) (node (node (lf 120956816408716) (lf 1144037459715145824) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592305) (lf 9150449850652492824628) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798918) (lf 7453178234893030866952) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490139))) (node (node (node (lf 872488965) (lf 125353386082328) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 1035937872303685656) (lf 11745419427) (lf 11745419427)) (node (lf 15772278987) (lf 8265096213702441074752) (lf 15772278987) (lf 15772278987)) (node (lf 2023651) (lf 7453178237092054122508) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 864790088797028363) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 8633941003393546321948) (lf 16040468655) (lf 16040468655)) (node (lf 14295802005) (lf 9371981933915436531796) (lf 14295802005) (lf 14295802005)) (node (lf 17248821441) (lf 999881587628425238) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670533) (lf 1144019866924613643) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 8043681230626878980140) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603743) (lf 16443179112) (lf 17114603743) (lf 17114603743)) (node (lf 3309873) (lf 8191246185913173721150) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 1144040758250029158) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 8265123228703135580212) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 7453232278088559411208) (lf 66527500755045) (lf 66527500755045)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 819740897712504843) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 1117015860944044056) (lf 12416589961) (lf 12416589961)) (node (lf 1695823) (lf 8634103152771341254720) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 1071957875780075532) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 1026919680415924276) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 9371900838335818137628) (lf 12953460911) (lf 12953460911)) (node (lf 1745097) (lf 9371972933313251541088) (lf 1745097) (lf 1745097)) (node (lf 3260681) (lf 891802893152731172) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488019) (lf 1117002668079775816) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 8486484153190006341676) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 6051162634893771505672) (lf 1859683) (lf 1859683)) (lf 3522881)) (node (node (lf 6510092313) (lf 1026906483658555416) (lf 6510092313) (lf 6510092313)) (node (lf 14295834821) (lf 7379562420672666271798) (lf 14295834821) (lf 14295834821)) (node (lf 129207851638955) (lf 792708308187611144) (lf 129207851638955) (lf 129207851638955)) (lf 3424627))) (node (node (node (lf 9740205143287027277830) (lf 1053928083772227612) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15771984035) (lf 8043555121041219354652) (lf 15771984035) (lf 15771984035)) (node (lf 16040714439) (lf 8412697192288196706376) (lf 16040714439) (lf 16040714439)) (node (lf 25233924200) (lf 8191093040436098662420) (lf 25233924200) (lf 25233924200))) (node (node (lf 663569) (lf 954863185621057590) (lf 663569) (lf 663569)) (node (lf 12148170899) (lf 9150638988642703196188) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066955) (lf 1103472077786349576) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7305703380186586021930) (lf 3227927) (lf 3227927))) (node (node (lf 14698127515) (lf 1117012563415990362) (lf 14698127515) (lf 14698127515)) (node (lf 69823216672799) (lf 9371999926323713490988) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778806309) (lf 5682272789415183171592) (lf 6778806309) (lf 6778806309)) (lf 3342667)) (node (node (lf 12013887651) (lf 1144008871808172056) (lf 12013887651) (lf 12013887651)) (node (lf 13490512067) (lf 8043735279319965663286) (lf 13490512067) (lf 13490512067)) (node (lf 13503584176538449985582) (lf 8781532959386884407304) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 123154362793995) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 981883680853491736) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503843527) (lf 9371900852629469298742) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 8781541966586139164680) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 1116978478823964700) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 9150359765465805717532) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 8486511190180933402696) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105565) (lf 101165002522644) (lf 2105565) (lf 2105565))) (node (node (lf 96766755176584) (lf 1035927976698888203) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466515) (lf 7822230229749414133804) (lf 1466515) (lf 1466515)) (node (lf 999920078253867162) (lf 1103512759717183496) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195163) (lf 909820588586516522) (lf 3195163) (lf 3195163))) (node (node (lf 8043492070650799079562) (lf 1026943867054456843) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114341567) (lf 8412535051706494795828) (lf 17114341567) (lf 17114341567)) (node (lf 125909316706469) (lf 7231799291609604079624) (lf 125909316706469) (lf 125909316706469)) (lf 3260753))) (node (node (node (lf 1204359) (lf 109960491499544) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 981890277923356696) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 9371999931821271629878) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 10537279629) (lf 1026915282369413164) (lf 10537279629) (lf 10537279629)) (node (lf 4228259887) (lf 8264961085922410414108) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 8412724220483030745172) (lf 1744981) (lf 1744981)) (node (lf 1153061708849987774) (lf 999900282413105174) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1220629) (lf 1026926274868150283) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 9371765739143089799212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 134702523793446) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 107764488405060) (lf 3309863) (lf 3309863))) (node (node (lf 253975) (lf 1117018060974129252) (lf 253975) (lf 253975)) (node (lf 140750441922736) (lf 8412616116499787612212) (lf 140750441922736) (lf 140750441922736)) (node (lf 127008828350631) (lf 6493992579054663139336) (lf 127008828350631) (lf 127008828350631)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 128651921014808) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 1026937269984591896) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 9371900858127027437632) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 828753600296828940) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 954862082686615563) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 8265042150715703230492) (lf 16040452263) (lf 16040452263)) (node (lf 1827015) (lf 8486529214475047567450) (lf 1827015) (lf 1827015)) (node (lf 3260675) (lf 828755800259641370) (lf 3260675) (lf 3260675))) (node (node (lf 954862087519248530) (lf 981894678989979720) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 9150485875051465343020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587355) (lf 134703328591940) (lf 17114587355) (lf 17114587355)) (node (lf 3473717) (lf 891820483728162884) (lf 3473717) (lf 3473717))) (node (node (lf 4362330141) (lf 1144042957273284714) (lf 4362330141) (lf 4362330141)) (node (lf 8338874188302428700867) (lf 8634085131775761973300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1621353597059760200) (lf 6494019600652427411464) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3391851))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 1144039658134208536) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 9371981922920320254016) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 6272568606372032331796) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695919) (lf 1116991672695062580) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 8412724189696705167388) (lf 12953460909) (lf 12953460909)) (node (lf 15101239497) (lf 9372063005305799114848) (lf 15101239497) (lf 15101239497)) (node (lf 3260685) (lf 882806693175001126) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 1008922874092453972) (lf 13745439023113) (lf 13745439023113)) (node (lf 12013887643) (lf 8486511174787770613804) (lf 12013887643) (lf 12013887643)) (node (lf 15772459235) (lf 7453115184498247565320) (lf 15772459235) (lf 15772459235)) (lf 3342661)) (node (node (lf 1335331) (lf 810742494416699416) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 8486367065097252634678) (lf 15369674949) (lf 15369674949)) (node (lf 1071985919098699946) (lf 101164197216264) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 85771235328024) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 1053941275965161496) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 8486511180285328752694) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718415) (lf 999873890375827464) (lf 17114718415) (lf 17114718415))) (node (node (lf 614411) (lf 819749699509993516) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 7379508363183486566428) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 8191237155624174780436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570207763) (lf 1116992772475125814) (lf 5570207763) (lf 5570207763)) (node (lf 169328347856916) (lf 8633886968994110799916) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101305051) (lf 134702523645972) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 101166881767472) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 1035951068926492768) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 7379562419573154644020) (lf 12819292319) (lf 12819292319)) (node (lf 134155788124324) (lf 8191029983444245594120) (lf 134155788124324) (lf 134155788124324)) (lf 3391829))) (node (node (node (lf 1335435) (lf 119855827861528) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1053947873035026456) (lf 1368103) (lf 1368103)) (node (lf 58829174300739) (lf 8265042170506912530496) (lf 58829174300739) (lf 58829174300739)) (node (lf 811059) (lf 666609717644263436) (lf 811059) (lf 811059))) (node (node (lf 11610988677) (lf 1053936880133685292) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 9150404801462079504412) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 9371954912317672259668) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105599) (lf 882787995705966614) (lf 2105599) (lf 2105599))) (node (node (lf 46731190542357) (lf 1035933476740448320) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913153249393756454942) (lf 134701315325990) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 1071965575314260038) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 1144039658134208523) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 9371846808334429126708) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 738665112659066888) (lf 135805189808295) (lf 135805189808295)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 139647037456408) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 1144030862041055256) (lf 11208532105) (lf 11208532105)) (node (lf 14832722061) (lf 9150566950839874437184) (lf 14832722061) (lf 14832722061)) (node (lf 2007253) (lf 8191120057635816423436) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 1008905279020367879) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 9150485866255372320796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1630359) (lf 9150621008329054142554) (lf 1630359) (lf 1630359)) (node (lf 3449251) (lf 891797393983979546) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1026930672914726923) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 8412670155297269645356) (lf 12416639157) (lf 12416639157)) (node (lf 9371954918371161129118) (lf 1103512763877933126) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408183) (lf 999906876395864132) (lf 3408183) (lf 3408183))) (node (node (lf 4362313753) (lf 774704900767711256) (lf 4362313753) (lf 4362313753)) (node (lf 11953940559313576148996) (lf 8634103146174271488052) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181459531) (lf 7453250292487068925960) (lf 7181459531) (lf 7181459531)) (lf 3244399))) (node (node (node (lf 1237127) (lf 981870486713761803) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1117021358502264856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 8265096218100487585864) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 8191029990041315360788) (lf 2023655) (lf 2023655))) (node (node (lf 139277) (lf 1144013269854748683) (lf 139277) (lf 139277)) (node (lf 12953460881) (lf 9371954881531346681884) (lf 12953460881) (lf 12953460881)) (node (lf 1558297154224275530) (lf 9150639028225121796196) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 999900283486847014) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 1269787) (lf 1269787)) (node (lf 11946770586) (lf 8486529189186280128556) (lf 11946770586) (lf 11946770586)) (node (lf 15504007363) (lf 6124985639985762959368) (lf 15504007363) (lf 15504007363)) (lf 3260743)) (node (node (lf 11208532131) (lf 954857684640038936) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 7305766411889671651336) (lf 1957999) (lf 1957999)) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 98965375057944) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 900819985864507416) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 8486529194683838267446) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 5682263784414951669772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1663115) (lf 900814488306286599) (lf 1663115) (lf 1663115)) (node (lf 96768634470564) (lf 8412526031313100505116) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698586323) (lf 8634112164368642523208) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884026638398) (lf 81370840432660) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12013707411) (lf 954868679756480523) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 7379517379178834346028) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305045) (lf 1103473178237517846) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 909823888732012592) (lf 3211553) (lf 3211553))) (node (node (lf 121506572230805) (lf 1117015861950873696) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200551833759) (lf 8412580087702768582708) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731273252903) (lf 6272586614173472079880) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 1597603) (lf 123151744958475) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 981894675969933336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328519692063694858) (lf 9150485886046581620800) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 253969) (lf 1144008871808172043) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 8265006121918684200988) (lf 11879702699) (lf 11879702699)) (node (lf 14295916693) (lf 9371972926716181774420) (lf 14295916693) (lf 14295916693)) (node (lf 17249018049) (lf 891795196571336726) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670547) (lf 1116998268757737483) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 134703463465030) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 882809987549134910) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 1117019160485757030) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 8634031088580233429044) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 7010510420318724866056) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 810733703893778460) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 1026943867054456856) (lf 12416589989) (lf 12416589989)) (node (lf 14765605004) (lf 9150593972437638709312) (lf 14765605004) (lf 14765605004)) (node (lf 8121147495) (lf 909828289194442764) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 1026919677798285319) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 8412670146501176623132) (lf 11879702701) (lf 11879702701)) (node (lf 16577716375) (lf 8486529217773582450784) (lf 16577716375) (lf 16577716375)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761))) (node (node (lf 10256524826167014998022) (lf 1035937874786959432) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953526453) (lf 9371900847131911159852) (lf 12953526453) (lf 12953526453)) (node (lf 15101321437) (lf 5460866824533992112136) (lf 15101321437) (lf 15101321437)) (node (lf 3350935) (lf 999907975907491910) (lf 3350935) (lf 3350935))) (node (node (lf 6510092317) (lf 954848888546885656) (lf 6510092317) (lf 6510092317)) (node (lf 14295802051) (lf 9371981916323250487348) (lf 14295802051) (lf 14295802051)) (node (lf 131407411962059) (lf 7305703361494888349704) (lf 131407411962059) (lf 131407411962059)) (lf 3482023))) (node (node (node (lf 9739988966106397196292) (lf 1026906486276390940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 7084324429206577840156) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 9150539933640156676168) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 7305604288900155785236) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473609) (lf 864791193341919286) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 9371972895929856196636) (lf 12282405043) (lf 12282405043)) (node (lf 12765570287405265141786) (lf 9371999958209550696550) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 891803991053746214) (lf 3326223) (lf 3326223))) (node (node (lf 10671595675) (lf 1026940568519524363) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956087) (lf 9150620983040286703660) (lf 69823350956087) (lf 69823350956087)) (node (lf 8634112179769926238370) (lf 666607517010395144) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195211)) (node (node (lf 11476983971) (lf 1035922479140667416) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8633977046484216512566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 7453367386077380771848) (lf 69826438291535) (lf 69826438291535)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 105562176487448) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1053942375476805656) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 8634112154473037873206) (lf 57729796874249) (lf 57729796874249)) (node (lf 17181819056) (lf 6493920523659648335884) (lf 17181819056) (lf 17181819056))) (node (node (lf 9887652990688889487364) (lf 1008900880973791239) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96768634421388) (lf 7084369465202851627036) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728707) (lf 9372062992111659581512) (lf 1728707) (lf 1728707)) (node (lf 140204310388927) (lf 7453250300183650320406) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161207443) (lf 1008911878707740736) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296204436) (lf 8412535047308448284716) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832803997) (lf 134702523777060) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 104465953521726) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 1144037459110920203) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926223028272) (lf 9371810779537410097204) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 693629114774667272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162463))) (node (node (node (lf 1409359877) (lf 125353654517784) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 1053952271081603096) (lf 12282290339) (lf 12282290339)) (node (lf 14698504387) (lf 8412670166292385923136) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 6272631652368769122316) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 864790093830291508) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 9150449837458353291292) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 9150639019429028773972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 7453223280784909303834) (lf 3162371) (lf 3162371))) (node (node (lf 117110136348821) (lf 954873077803057159) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322647) (lf 8265042159511796252716) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321375) (lf 134706147819630) (lf 15101321375) (lf 15101321375)) (node (lf 3326257) (lf 891817186803892286) (lf 3326257) (lf 3326257))) (node (node (lf 12819095703) (lf 1144040757645852683) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 8412697181293080428596) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 747672310303211528) (lf 57731273498697) (lf 57731273498697)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 819740903416971292) (lf 13221666949) (lf 13221666949)) (node (lf 828759099600830600) (lf 1144037459110920216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 9150611986836148224064) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 891789697402585100) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 1035926877187244043) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 8265123215508996046876) (lf 12953460909) (lf 12953460909)) (node (lf 2040021) (lf 8634112177562782056544) (lf 2040021) (lf 2040021)) (node (lf 3293449) (lf 90166933454884) (lf 3293449) (lf 3293449))) (node (node (lf 12282159251) (lf 1144024265575612488) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780468) (lf 8634058105779951190060) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6913040483) (lf 6124949611188743929864) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 6510092305) (lf 1035913683047514136) (lf 6510092305) (lf 6510092305)) (node (lf 15369576645) (lf 7822284278442500816950) (lf 15369576645) (lf 15369576645)) (node (lf 130857656139978) (lf 855785093397463048) (lf 130857656139978) (lf 130857656139978)) (lf 3506547))) (node (node (node (lf 9731907717) (lf 1053928081825431563) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 8264916049926136627228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 8486484168583169130568) (lf 16040845519) (lf 16040845519)) (node (lf 16712130745) (lf 828753600833699860) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 5436219409) (lf 5436219409)) (node (lf 1499315) (lf 9371999917527620468764) (lf 1499315) (lf 1499315)) (node (lf 122610245066907) (lf 1103473177297993736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 891813892698193962) (lf 3277079) (lf 3277079))) (node (node (lf 10671579283) (lf 1117012562409111563) (lf 10671579283) (lf 10671579283)) (node (lf 11732696719070564040734) (lf 9372062976718496792620) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7047258149) (lf 6124994647185017716744) (lf 7047258149) (lf 7047258149)) (lf 3359055)) (node (node (lf 15235113123) (lf 819754091852234776) (lf 15235113123) (lf 15235113123)) (node (lf 13893181639) (lf 8265096208204882935862) (lf 13893181639) (lf 13893181639)) (node (lf 13503584176538181550126) (lf 7453376393276635529224) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 126452897726475) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 1008905279020367896) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 8412697182392592056374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 909801896888844296) (lf 17114718439) (lf 17114718439))) (node (node (lf 106507) (lf 1144000075715018763) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 9371720694350722990108) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252492816) (lf 8634085142770878251080) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007261) (lf 999900282278887444) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 1053942377691824182) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 999920078253801626) (lf 1103463281961631756) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244315) (lf 855785096081817648) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 1026943869671735392) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 8486322028001467220020) (lf 140200686117039) (lf 140200686117039)) (node (lf 134155788370116) (lf 7305586267904576503816) (lf 134155788370116) (lf 134155788370116)) (lf 3293521))) (node (node (node (lf 1335431) (lf 116557292929048) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 1008911876090232856) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 9372062982216054931510) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 11611021453) (lf 1035922479140667403) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 8412535038512355262492) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 8486511196778003169364) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153061708313116862) (lf 101165136936982) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 29139004465171) (lf 1026926277485690944) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 7379562415175108132908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701855) (lf 1103490771497566246) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326247) (lf 108863999836230) (lf 3326247) (lf 3326247))) (node (node (lf 516127) (lf 1117018059967332363) (lf 516127) (lf 516127)) (node (lf 140750441873584) (lf 8486403092794760036404) (lf 140750441873584) (lf 140750441873584)) (node (lf 135805726941383) (lf 7305649318299359805448) (lf 135805726941383) (lf 135805726941383)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 136348502523928) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1035944469373550616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 8265123235300205346880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1108019663920054450) (lf 828755799320117260) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647215) (lf 954862086377865268) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 8412616103305648078876) (lf 16040583343) (lf 16040583343)) (node (lf 2023647) (lf 8634103167064992415834) (lf 2023647) (lf 2023647)) (node (lf 3318163) (lf 7453250302382673575962) (lf 3318163) (lf 3318163))) (node (node (lf 954862087049461892) (lf 1008916276754251848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 9371846803936382615596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070879) (lf 134703462613062) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 8191246189211708604484) (lf 3506485) (lf 3506485))) (node (node (lf 4362330137) (lf 1144042956669141003) (lf 4362330137) (lf 4362330137)) (node (lf 1613893) (lf 9150593965840568942644) (lf 1613893) (lf 1613893)) (node (lf 1621361843598311496) (lf 828755799051681800) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3441003))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 319495) (lf 319495)) (node (lf 101166882259080) (lf 1053968763756265496) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989323) (lf 9150639008433912496192) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 828744804740546580) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574581133446) (lf 1116991671687872523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 8486511165991677591580) (lf 11879686289) (lf 11879686289)) (node (lf 136354475966664) (lf 8634112179761805312100) (lf 136354475966664) (lf 136354475966664)) (node (lf 3293453) (lf 891813892429758502) (lf 3293453) (lf 3293453))) (node (node (lf 1677910025) (lf 1026937269984591883) (lf 1677910025) (lf 1677910025)) (node (lf 12752142506) (lf 8634085127377715462188) (lf 12752142506) (lf 12752142506)) (node (lf 15369789635) (lf 630578719991365640) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 2617548835) (lf 819749693805658136) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 8633941017687197483062) (lf 14295801989) (lf 14295801989)) (node (lf 876645) (lf 999900281473581064) (lf 876645) (lf 876645)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 94567060045848) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 1116991671687872536) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 8634085132875273601078) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 74773770665992) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155211) (lf 864785695515344940) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 7822230220953321111580) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 8634103157169387765832) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640414) (lf 891794095449096212) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812127763) (lf 900825487650652224) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 9150395803058917769260) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832853205) (lf 1103492969312894996) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 7305766433879904206896) (lf 3391773) (lf 3391773))) (node (node (lf 1946329101) (lf 1053965467167572064) (lf 1946329101) (lf 1946329101)) (node (lf 17114325175) (lf 7822284277342989189172) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 675614717875765256) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 1597579) (lf 119852807421963) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 1116998268757737496) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 8412616123096857378880) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987))) (node (node (lf 11611119757) (lf 1116987273641295883) (lf 11611119757) (lf 11611119757)) (node (lf 4228243495) (lf 9371765730346996776988) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 8486529211176512684116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249067233) (lf 882787997316579350) (lf 17249067233) (lf 17249067233))) (node (node (lf 46732801155093) (lf 1053947874981527616) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 8412580083304722071596) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357932668928030) (lf 1103512761730449446) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260715) (lf 12348883024) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 1144039659006836836) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8043735278220454035508) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 6272640657369000624136) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 139646432641035) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 1008926169741606936) (lf 12416589991) (lf 12416589991)) (node (lf 14832672909) (lf 8412724209487914467392) (lf 14832672909) (lf 14832672909)) (node (lf 2007221) (lf 765688909446594572) (lf 2007221) (lf 2007221))) (node (node (lf 1302673) (lf 1008905281637974068) (lf 1302673) (lf 1302673)) (node (lf 1369121227842879504) (lf 9371846795140289593372) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 2023575) (lf 9150639022727563657306) (lf 2023575) (lf 2023575)) (node (lf 3514795) (lf 891797395594592282) (lf 3514795) (lf 3514795))) (node (node (lf 30238247673875) (lf 1026930675532202056) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526455) (lf 8486457131592242069548) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 16442523728) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 1071964470836527172) (lf 3424567) (lf 3424567))) (node (node (lf 6509797401) (lf 810733698323546136) (lf 6509797401) (lf 6509797401)) (node (lf 11953940565910847266820) (lf 9150611980239078457396) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7181262891) (lf 765686708812726280) (lf 7181262891) (lf 7181262891)) (lf 3285391))) (node (node (node (lf 1368199) (lf 1008892087498440732) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 1144042956669141016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 8412670170690432434248) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 675621314945531924) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 1144013270727770164) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8486529180390187106332) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 9371999957110039068772) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 101166210678822) (lf 3244303) (lf 3244303))) (node (node (lf 10404098780955983101962) (lf 1117009263874179083) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104465551409306) (lf 9150611975841031946284) (lf 104465551409306) (lf 104465551409306)) (node (lf 15504007331) (lf 828743704423596040) (lf 15504007331) (lf 15504007331)) (lf 3293511)) (node (node (lf 11476967587) (lf 981879282806915096) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8043681236124437119030) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 855758701360300040) (lf 69826438324327) (lf 69826438324327)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 1008906378532012056) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 8634103147273783115830) (lf 57729796874309) (lf 57729796874309)) (node (lf 9372022478413690945710) (lf 6051198665889813790732) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1155085) (lf 954857684640038923) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 8633886960198017777692) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 9371981927318366765128) (lf 14295916739) (lf 14295916739)) (node (lf 141304358887647) (lf 6272586621870053474326) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14161191059) (lf 954868683447631936) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 7822239236948668891180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1843421) (lf 134702523662358) (lf 1843421) (lf 1843421)) (node (lf 3244321) (lf 891817192172601406) (lf 3244321) (lf 3244321))) (node (node (lf 86321998758028) (lf 1117015860944044043) (lf 86321998758028) (lf 86321998758028)) (node (lf 9371810785588483047582) (lf 8486367063997741006900) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 56631493189671) (lf 6493947543058389352456) (lf 56631493189671) (lf 56631493189671)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 123154631229464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 1008916274136809496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893198019) (lf 9371846814931498893376) (lf 13893198019) (lf 13893198019)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 1144008872681259052) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 8412580074508629049372) (lf 11879702695) (lf 11879702695)) (node (lf 14832804037) (lf 8634112170965712289876) (lf 14832804037) (lf 14832804037)) (node (lf 2105569) (lf 999881586957221910) (lf 2105569) (lf 2105569))) (node (node (lf 117110136283283) (lf 1116998270033264704) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 9371810775139363586092) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862875) (lf 134703731900490) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211569) (lf 7453376422963449479230) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 1117019159478976523) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 9150539922645040398388) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 7231871349203642138632) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506533))) (node (node (node (lf 11074117765) (lf 810733698323546123) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 1035951066443415576) (lf 11879620745) (lf 11879620745)) (node (lf 120959836651660) (lf 9371954901322555981888) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121147447) (lf 999900281742016524) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 1026919680147488820) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 8634031075386093895708) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568218308758) (lf 8634103170363527299168) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211529) (lf 891802891542118436) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856673923078) (lf 1053952273028038728) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136902151184565) (lf 8265123224305089069100) (lf 136902151184565) (lf 136902151184565)) (node (lf 17248821471) (lf 5534653800828964536328) (lf 17248821471) (lf 17248821471)) (node (lf 3408193) (lf 122052770775120) (lf 3408193) (lf 3408193))) (node (node (lf 4362280977) (lf 981870486713761816) (lf 4362280977) (lf 4362280977)) (node (lf 15369543875) (lf 9150639001836842729524) (lf 15369543875) (lf 15369543875)) (node (lf 131407411962027) (lf 7453277314084833198088) (lf 131407411962027) (lf 131407411962027)) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 1035913683047514123) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 7379472334386467536924) (lf 15772000427) (lf 15772000427)) (node (lf 16040714443) (lf 9371900862525073948744) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161192) (lf 7453178241490100633620) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5435957257) (lf 900819990092513334) (lf 5435957257) (lf 5435957257)) (node (lf 1482931) (lf 8634112140179386712092) (lf 1482931) (lf 1482931)) (node (lf 122610379350219) (lf 9372063008604333998182) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 891803992664358950) (lf 3162391) (lf 3162391))) (node (node (lf 10537361555) (lf 1035947767908483083) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956063) (lf 9371981911925203976236) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 8191020976244990836744) (lf 1876069) (lf 1876069)) (lf 3244363)) (node (node (lf 12013854883) (lf 1053936877918584856) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 9150485880549023481910) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438291503) (lf 882780299124572168) (lf 69826438291503) (lf 69826438291503)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 105557411430411) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 1116992771199516696) (lf 15369412773) (lf 15369412773)) (node (lf 12101532530700077006856) (lf 9150620988537844842550) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1949872) (lf 828743704692031500) (lf 1949872) (lf 1949872))) (node (node (lf 9887652997286160605194) (lf 1008900883591462956) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1433647) (lf 7379517370382741323804) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 8412697198885266473044) (lf 1728659) (lf 1728659)) (node (lf 140203773386943) (lf 7305703369191469744150) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013756563) (lf 1008911876090232843) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 8486322023603420708908) (lf 1499191) (lf 1499191)) (node (lf 1810589) (lf 1103490771363348516) (lf 1810589) (lf 1810589)) (node (lf 3211559) (lf 1071961177267748926) (lf 3211559) (lf 3211559))) (node (node (lf 120956816359564) (lf 1035953265466703883) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115691389105) (lf 7822320306140008218676) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214755541699262988326) (lf 693629116385280008) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211615))) (node (node (node (lf 2483101701) (lf 126452897726488) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 1117002666804314136) (lf 15503515811) (lf 15503515811)) (node (lf 15772246211) (lf 8486457142587358347328) (lf 15772246211) (lf 15772246211)) (node (lf 2023603) (lf 7010501415318493364236) (lf 2023603) (lf 2023603))) (node (node (lf 647179) (lf 900818890580885556) (lf 647179) (lf 647179)) (node (lf 12819226795) (lf 9371810766343270563868) (lf 12819226795) (lf 12819226795)) (node (lf 1827027) (lf 9371999948313946046548) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 6272640667264605274138) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283269) (lf 954873081225707592) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 8412616112101741101100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862863) (lf 1103490773108179006) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375413) (lf 909831585313407038) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 1117021359509012586) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 8634058110177997701172) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755017) (lf 8191102041038283653128) (lf 66527500755017) (lf 66527500755017)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 864776899422322716) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275492) (lf 1035953265466703896) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465223) (lf 9371972915721065496640) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 891789699013197836) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695879) (lf 1035926879670681652) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 8412697168098940895260) (lf 11879686289) (lf 11879686289)) (node (lf 1843401) (lf 9150621011627589025888) (lf 1843401) (lf 1843401)) (node (lf 3326217) (lf 828755801064947750) (lf 3326217) (lf 3326217))) (node (node (lf 12282224791) (lf 981901273039798283) (lf 12282224791) (lf 12282224791)) (node (lf 12819259563) (lf 9150566939844758159404) (lf 12819259563) (lf 12819259563)) (node (lf 7181475939) (lf 6272523563778688778248) (lf 7181475939) (lf 7181475939)) (lf 3178821)) (node (node (lf 10625756948515482959888) (lf 1053928081825431576) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 13490495621) (lf 8043645207327418089526) (lf 13490495621) (lf 13490495621)) (node (lf 130857656139946) (lf 882806691161735176) (lf 130857656139946) (lf 130857656139946)) (lf 3252619))) (node (node (node (lf 13490004101) (lf 1053928084040663068) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 8412490002516081475612) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 8634058121173113978952) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17249018041) (lf 8191102047635353419796) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731940489) (lf 1008906378532012043) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 9372062967922403770396) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 134702523547656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 7453376411968333201450) (lf 3293463) (lf 3293463))) (node (node (lf 120407194820755) (lf 1117012563684425818) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 57731139018789) (lf 6272568599774962565128) (lf 57731139018789) (lf 57731139018789)) (lf 3178833)) (node (node (lf 8338730055520019054755) (lf 864790088797028376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 8412670160794827784246) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943847) (lf 891787498379329544) (lf 16040943847) (lf 16040943847)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p32451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df423840178d92005a362c6c5002d1b0636080168d7b1af400b5001821e0194800508f8346423a7cfc0931f3d3e660498f989f2719247c9431380b60c4a2c4c64b0b110c6e327831a848f01bc123427d812609f2203c071080d05860368160810701ac04140b1811e02c22c6c64b0b19162e325858a897b193425e43198c9e0c6218ec64f06390c5e32783168d0319243404f6181223d820c2c09103093e0e3278f829eb301bc7ac50918d5e1a227fbc06d1fed423e044810b031205ba846c571006d1cce3a287d50e651d0607a8740a117062c0c48e26a01f046c1b7472ba01e1caa823c1ad00ce0c8482350898efe1222843c63b0bc542162a6908389361422353c6ad0d4d1dee3aa877aa1030f44228507f8502404a83ec2c10c2d08ce03382328de301ac83e40c98de2032283ec4df010540160338321200941ee175906e9f8f1d9c36a46eb81923f1c375507985b2039a83bc7050ed1401680280c8a0eb1da43bac7f10ee941ce04982b501cd41c603180c90dd61fbc36a8079000e3faa3b5c2e701cd1bbe06486eb0dde1fbc3ef86d50ed601dc00483f2a0d7032437586ef0fde1f7c36a876b20d60fca223c095088d41be03782b701cd41b620c8484a0d306b40449068a0d7002403c472586421c92834c10f0642402a396c6d90e59416607a846520b1419622e8063075e4192833c06320cb104c1fa46f58dea03221bec68d06f9418e06486eb0fde1b5403c50618976139a82fc06302ce055282ec5511ee1416e36c8782a0b31054361c0630d85415e37580c89fd73fac11947d98fe61f64318505380c6414a82ac0f300f7018c03d5053807e01d2828c16701e60a8c392501187360b4a7fac55109151c9603190110f4a1c941188011000e3fd2808c0630dba1bfc8085005a00a08da827c6fb0e0d3ff600b80c91ffa1b02398c7a50e61413615d86168ec71f7c3b1504b83de0a623b8c7550ee11bb637680c89ee303242458f710dd5412615d861a8dc71b643715047821e054a135c08b04d541163c487550dd11b9e39887a50dcd405e04781010526405a821ca49141a2ed40968a9694932924095812f15ad2926524813113bd3f862478fe08d9f1b3c3c850418ca619da81fc7f90f2f1fcc3cb47e58fce1f92379c6f301911e363f9878ca07b058c186503b88d2404a81cc2c10c3940de7e7830aa06b0ba41d250338e921d743f68f5ea063194c81643a385d20e8a817c30b205b1d243ae87ed0cf140ae2f58c5a8feb1fdc3fa8fd0a05311f42a646c781fe1b1a7f3c0cf01aa3f9a813c06d037a0cc40b047298fde1ca2390c7df0e41409638b86d98fbe1b623a0c0670e81402e03280c920160562811c30b20433f3c33b501f8e56403c1674741807a01d2365c6cb04021d04185501d81f2404a370c7f10dc1405e02b80b0a0131fc43955005a0121c8238ec067202d1b1e047804d01611afe38e87250d7e1b1c36a876f2009406e37780c88d87032437586ef0d7e1b0c36a876b200b401403c50198fbe1daa80bc1eb046540561d783f8a027032437586bf0e6a0b3a808c075000a054a807c7f10e6d403680580c8a00f401c06446fb8fbe1bea805c6fb20131f7c37750078de23e140a9473b8d8e1cea802c00907e91bde3f786f69ff701947fd500380ca00fc07981671fd301d40648fe90da91c263e787089fe33fc438e50018356054a7ffc7ef0e391c163f887048ecf1fbc3b34ffd8fe21bb27fdc10f1ff3032437786c30df605527fbc11102c11bf637e87cf0e453fd60a980751fe71bdc7f8c7ef0da93fbe17483a69eff02547bf4fed8d8e1c923e2c7f30f893fae39280c90d8e1bca7f4c7ef0dd53f9e02a80b09fcb12ec0a34fe39eca19d27b4c21f1f151d463298f688da31ab430386a283f31b443a841f783ee07e43234fe189563f7e3c886790d9f1b3c3f54fdd8da63ed27edc6531fa21b4e36987f49fb30ba47ebc6b90c453f5605284589fa719542df86749fa3194c3494fcf8fc63f363f987409f971f8c33c4fc58c9e3f12366c7e50d9a1d641ce46d38da61f8433c4fc985920e727e3c6bf0efe121a7e2c2f506313f0e092830c9f83192435986809f7f18bc1864fbd8ca619e27ddc1f1006d3ee63c784aa9f6f123c2774fb58cb61a4a3a5c7f70e953ece3fa87f70e7d3ec6178830c9f5f144434447db8fb618c23c7c7e70f1d3eb632f86a28e071b3c3814fab8f161e563fb87949f531e543fb87e09f4f1b343a783269f4b18c43cc87e70fb53e8e1b4836b060609f23a1c7e70e850b6e17682db01cd3e8601880330ae93e7628f8f9c9f3f07f4160827c9f3b02940cd4f9b8c6a3db27ccc2bd04f93e5e288844108a13e562a987e50fce1eb22c3c64b0b0d3e4e35586809f23196c1ba83249f1f0da41b6809303de0afc13e4313862604540a04f8d812a11cc1dd84469f17193c1aa83169f1301c433684069f0f1db47c2c7cf0df93e0e17b83169f03036406f803683e307c40f986469eff11d42234f7d8c36188c15d8f7b88fa039a7bcc51708a93dce7b984869eef1174244479d8fde1e727bac51708b13dce3b38f718fde1dfa7b7c64f043e163210ac229042a00da7b6c51f0d111ed63f987b49ed7145c3444f698cee3d9e3488f658fc23d8e3fb87f49ec304840c24f5f8cae19e27aec497093200da7adc62906153d660fa82bd048d) (ReplayFast.packedGroup 6 0x123c3cc87430fca1e3c1888677095e08042be83c70b1a267a386c70d0112201c4bb808d0f2a43f44b4864d0f5a262c88a9126a297201c4bb8125027a44dc4b4514184ee0db2403c7ad131614344038637224d201e3d6898b0a1a04944038503120a267c899c64b224f1adc34449058bce4502403d10d137a148432991330ff21a4c1b8868f0bda14d429c8807010a0224043890510ee06443888743224e0da427f83672296229c13880e7014e3de28a5c5eb0bd2267c4d891438aca17728a0c441136124161b8850d221a26f40bd83690c720bf434489050d760dd449551338a6a14e404480870e1e3f340c8887702f6201c042912706d20db415f8f9d01cd449e17782f7224d44c61b883688f5b45044b481250f5a0494899914112d2450c89b89770aa6148489687e30e1e44c28a4c5110882140a898c089010e44c28a3c5670b0d450e89b849b12ed4506899910d137a450424a911f12ee1e5c29187ab0aa545060928089010e450443b81910e221f948965141a26644344de86530a3a19e43f587af0aa61484291911d12ed44fe2b283e10b0d44ce8998969024a44344de86530112023489f86750fc61f843878fcd0f2e3d8c2a884f10d2645044bb837110ee04f446e817b06d20bbc186513fa26625a489f89772286148425d8807010a12e425a85050a06044c26d89530b82267c22c843d0b0e01548a2c569006d450e88689bd0ca619e43f08f630d1e17b430d88410d72076c4955141824a02240438190a27f44344de865301120234291910109e144f64bb913b8a4613c288fc089011a123424a911ea267049489b8977226644e68898876a26f022404690fd226b123c7dccfb90f3144ce2898551221a26f4329817b0336015433c8125221a26f43298807010a1f8c3f0878d1ec612ac349848d06e214241b48115060610f401b5131832221dc897c513223944b68868fbd13793fbe35c8feea2570f7422c51298d721a223d6c7ab0f5a1e343f284ab0c4e19e2886c6ad2219449e18688dca24b04ec25e51238ad2159c01b512189520f1c22c5111892a140a886d10d1316186c30089b10a2e44423b5c2d70ed544462f39110a23f13cc4bb511d82f6141288dc60f01cd446609e831aa22f04c40c851158112023428685152229443688691130a3e21da88ac97721fa25a2889c1cf108144368869111933e443e3258688a21b179c2f589b1114e180413b86890c6a177a885c2770bbd44262b28588a20f09dc1b351058582440e0f7827ca2031e6487fc7e50cf143f624784f2a1f7019c3b790191fda406c0068232a1f3023423487b0a1ef14442844f75888e0ed47ba50f5875e1054879c3f51f8f3f1c03c50f180ca1f4c7c38158a1df010407a841b00f143b62b585dca1d714640cf50e99f8e01da873c5430936140a27ec4fd1ec143962618502a1c7191c0f880370ace08aa870c1b10642054a86fc49b0a1a14cc28150dd807e01e2846c5732119436e2d085a70c8d43662ba8646a1af193c34450d58a3a1a22855c5730bc50efe0d790aa877b0efc1de86469fe33fc411950478642411c37e8230a1a7051c28e819aa1a314fc35790cf8c1a1a82866c2f5062d432e2128082a19311843d850c780da06f407350c58cd21abc29d86a4a18700ec20c80770dc71b8c04d50c1837e058285fc6190d1142f62b28586a17718042f050b98a361a2285bc1ad02dd42d61cb82fd06d942ce1c180e69ef707047bd50b18286052c08a8316a15f0eac1f950ad8c06039a855c46b0fdd1c560ef809b0dc21c52854cff507d9429e119801507e9429615185930bf13dee1638f7aa14715942f15025a04a077a850c30b1f9a1d5c1ce46c582aa3e1436243a187421a2284fc70502dd4276018822aa13704cc1068036a13305548278170a12f178c2b28573045542560f8822aa1271b6403c506d88f60ecc20350698c9e19241ae50678f62422282fc6690d4141660de8ff6a0af0b1c828c47b01cd407e3908782a02b1a7c1638396a02300c408d831904553e6e1ee8f9b0b0d400e36c807aa003061c3634ff587720edc3234feb80ea3fcc80047f7858e1a641cb426d85420a040f4901f04d91fce3d78552868f059c800433f867e18fc1a347f1835e3fea3f7c0671fd51f9e04690588d7f01a435f47df834a400a3eec0f720d91f6e2308ff48faf0a9480847d5855e41a23e9c46720291f460d2905e8f9f069482847cb88be419a03cc06300f101d6031807480ef018c03b416f811205ba118c06704610276043809c84db022c1364171811205c20b9c08902e50fd603483f48133021c04c4433811a10ca1f9c06907e50fe603483f887ef01a41fb423580ce08d211cc067047108de033823682b301940ac415580ca05520abc06502ad054e0328152886302342184435811a10d204dc0870135027e043809e84df022c13747c98fce1f6a3ddc7e70f751d3e3f3874e8e1f1fcc38747c18fbe1f023d8c7ef20ad1af63f786bc8ebb1fbc3e5475b8eba1d6a3a4c75d0e911ebe3d887ae8f371ec43cd47918f621e423e1c7d50f911ef63ea87bc8ee71f543b946c98fee1b22238c7f708e11ee63fb87b88eab1d543e947a78eaa1f0a3d2c7550f4d1e263aa87888ecb1d543b247a38f4a1f423bec7cf0f451c663e787188d831fc436047618fe21d82318c7dd0c611b263eb863088e3)) (q (ReplayFast.packedGroup 6 0x1bc0358025003222e4478892909ba051c8f991fb1ae301c403580250032051c8f9812f1ae616546bc48f18cbe47fa3d9c06d00d6009400c814723e604bc6b583211ae11ea647e81db11e11b067e6830c88e308041648260825304a432f91c109c6080a216c5e71089080e4a3882303b6243a094c02500323e4c1ac84dd028e197c8e083530d5601bc036806b00c247fc90080f323e6480c4198801103a205c40981c905e2154c3d587a90f663f343ad830d061600f4094820100ea098436b86d905920b841ce880f06e20dcc1018fad20361b042f6860107e211c42168844a407059c0b48e6f082a39b2900c989107e076c49451ff80e201bc30385b6a3fb105475c51fb825e35b28e7d1ef1075219643291cea3f3163441d51f780de01b41c791f585fa0d228f9c82712c2076c48951f180de01b417a8344a3df01c403785630b693e4e32f8f9284df174413740098db61db420983f3001201da8f6c2a30fdd1afe35f8232a3d7190432281fea3d30bf41b451e783ce47961588232a12712148498782809b013407f8082a3c73e0420350cf88f6101a0c6c6ad219d042e085818d02e1478633586a2a3bf13ac0b9437d836a0acc1be4099854202628eec1ab021e05628edc06503661bca8ecc49d0786191a8ebc2a9047147560d88158a3a7144421c90e6a13306ac087818902c642623acc78f0eb147468e891d313b604bc56a51d3825604c452251d194122a540968bb2a39f20244138131102521968e78855025e21928e7c12d0256230a50dca1b0b7628628e6c6070cce1a828e5c6550ce9472624991c78ce2191a8c9c6270c52464a8e2c5190ab1470e7e7830ea3830d6c8d851bf8ac6161a8dec2fb026e0c6a8ddc52309d946e60578298a36f029422a43e387a60f8c01b51b59b663b942078ee6844b023c049822505353fc67f88078a10f02540499086a36717a445846d18cce1b428d8c6b50d0146be28b919c8c6318c43c884a8a34714748d151ad8a3e11528d5c2e90c4546a62ff861ca34f087c2c451a5825e40b28d1c64d225140b6816830ca343086c14b519f85e204ac186519b811e02448cd5033a0660c328cec095011e1152739ce73031639cc04780930312386a8cdc5190335466624784aa918f46644638815026220aa463c12d0256231a8ccc80d10b204bc4344e639cc6062c70951978c9a1a228cac48f025e464e2559191861a463e3a48792a1a7023c015801b0122434c0cb518d811e024c14c518b811e024c14d4e73811e024c0488e35031e39ca87ac2e10531240e23290f485bb023c04982dc911b240c446488b911617a44715189812a024c85d42dd85ba0a62483c657120d3e9e7d387fa83f307e41934907864e19e40fcc1f90fd9240e04a80930bd217ac4818906a30f148c2775185812a02448414903a146240a8c1c7c90ff546063008620a2ff3fcc0a9517d83f607f4323517b8c8e07f41b6517981160a8437946bd80ce079c35e5177888e45d6288814aa2e7023423387b0a2e30abc0da901aa2df1964348516d80a2020a8b5c6b70c3945a62f58b748feb1fd43f0511d893644728b3d13901ce02441b650e9a1d20fca8b2c47b0d410cae7e383f686470c8c314832a84db1744136516389d610c204cc28301311b9e02d814681330264373826a8dcb1c24372809aa2c313740a3515fa0b6121a89ec5d10bf544e604982bf01cd447e084810f1c293fe60328ff8a09f06ac0b7904f02a91cb6396826aa22b07ac135510d80be00da806c56d0cde191a171c2e30e57029c14c42cd85420b34395826a920b11cc4824e6d9cda13147344d0f834a40340ab4d0986fe26f617e8366936f147c4d8c0af033d262e3c787fa92ef085c18b49698d6a1a224a9c5150d1124ae3298fe08297126c2824145829600740a248dd8aca21061ee85868e1b1c344db898b2272254c4bb870d136e210426e896890831c344db89b112561ad489b8663108204bc46e83570d0126c638689b71362262e270898a9363076c420499f857e0e5a4a9c5130e1a26dc43bc64910ed24161dd8406914f02bc14e48778d661a22386d10d137a1c343f18fbc8e1b1e5c88689bd0112023438691150a2244f44c5470d9362267c2f588a70f2e1c34046808722be25dc482895312d2447c344864f1a1e342446e80af026221da88fc6b70d72262c49581d522c1254e4d8899f0f2e17ac453915f12ee2414386808d010e193488f8689097a1adc35c83db131624ac4a981d50b8221dc0578e60a2bf44344de8089011a43f489d8969229e262a896c2f706d926c64d8898b0d6e44b43f187971362262c88a910ea2b3125425e5113815e11624d8d15f078e444c45385e9217a26c2889c08d225a1f8c3cb80890e1a45644b490fd12ee444c8b0d15d10ed457e046912d0fc61e5c044870d22b225a487e89770fc23d8c3c6864b221a26f4254848d0a2245444d885e9114e1a248ae887703aa1ae4495515d8a2202bc0bd819ca2a3144432985650882140c8a885dca2b717b43475159a21a26f4044808d223e44ec4bb850f22af0f9425e51558ce2135a8a9c6b905d218728a8c5ed0a421a3a8a6c2f106ea0c9a8a5c20f006d201e2908fd08f5b0f942c5470d824a022404387ad1316201c4bb870d032221dc8a588dd0a3245344b4914f8c9a449a8a6d10d137a194c044808d21fa) (ReplayFast.packedGroup 6 0x3c9c20e8f2a9e5310547974f098c7e135a76cc6cf09513ade06e80db0d761abc1cb4eb38f623fe436a800500e9350e6a384191a8538460f587ee8e3b0aa438e4df79e6a3bda3fac7f52081343e32b90211f61211601480190c9a192c1f643f187e221148fc806b1a1e37dc70891f91d662112706c17b23d137de0358411081a37dc70684bb0aae4262687c3f1108a47e4038806b1bfe38042ab8d0f082e3abc6f94ead8cd647da687c3f100d601c470143f1908a47e41f88d0f09b2103c20c83c700e201b401280191e123ac40a38143062a061c0798167034a3ab476b4d0fa3f221141f88d0f1d67155c2aa9197004a006486b81469d5f12ec84c4d0f9a1e01c40368025003203cc7578f471e523acc25d81a5028e050c18a81871d5a3b62757c413082a3d5a756d02520a5343e204807100da00a401280191a1e12ec1f681430c963db42ab81671d66104c75b4d0f80e201b4687841322ad343e0b38eac908b47e41f88129108a343c4c4920d081e26542df8409106601b40b38eaea41b0fc44228d0f131204a44ca85bf23f201ac90992149a1f47e41f888451a1e04a44ca806b2426483490acdf90816383a687c4131a1d21161f88129132a47e490a8845083a16fc6878988908b48541f8883300e201b442252178ce247d290ac3f102522654038806b241a380a909c40920c148463f18fcd1f6147e68fc80711d1e01c40358e939ae61074749520d8b7e48328fcd1f908263a52907c4e1025148362e08989085a260a8fcc06b23f235d2904c56b1e9b260c2f3898e87e301ac2a782d107e23d346ba476d8eda40647c2901b001605527a6c54f07e20b44038806b1bfe0fc41688409025201ac8308f4ca39f10346fb4fd3908e19e47e9867b0ca220fc2e091cea40b158c2c45099804a00640a381431e9f193c7b64f4d9bee10347074f35855e1c921f8d20905a20fc4687cd0f081204a48308eab1de7103c7a54eab80e23d4a687c071081204a4036841b082a41847a38eab098e059c8f7920487e3482416883f11a1e106c204812900e201b48308eab02ce211c2df883e9a1f01c40368eb50252059c41f88471f2a472a1f8d20905a21024094806f00da018420784151d5e48347798f4d01e6059c84c8847100216641f88d0f1e9e3cd43a8869f1099483690484090252418284cd09913693abe8308eaea4130b449048e95882a3a52905cfcd062141d683a83f8a4130b440388e8ea40b211c2e0883a8b6f0f9427345b38b6e18ec2d94ea382ce3a8a84ccf950cf53c26793840f1e453bf677e82831e1138e60c781891c713aee35686889cdb1ab488742d1a132106475d8409025201c403682d11cda41848abc1671d5539b675d909905a201b40b481671cd90b4684c92050832107475d84810906102409488470cf61f8c3f487e10f6a1ef47b182d11076139c74fc4930a36455a216c66d23dd0b46168883f085a17b4303884d0b3f194c34742d1900201c403680610caa15742cf859b0b06414c15885eb0daa1b743ef880f0f621cec17081c905a23a7a216c07100de19b42dc856b0859481e22085dca40b426420c841d1d7604a4423867b0fc61e3409280710962209c25d8f489a1f0c841578d0ea133102409480711d7601ac273806d1b0e380c20b8df320c235cc0b188470b820f9441d4ebb8902102409484e70822104c03581290812102c6fc90611af23aec8d880df01b64814356854d02c64262902c06b0822104c2058df9096e340c34450998822104c03581290812102c6fc90611af246c475d81a509d2042484c81551b3e1be427f87752402382a8ffc66723fd41d683a8430a40710242735201875e10c27fdc1ab1ff5458606d80251eda0612478c1ab20251ea60c781891ab1005e00b877107f104a647881290f52138c26e8203004a00648b091b102c647e40a3835923f701c40358de1082237a28fcc07100d635e42088d72a3e70d4c49450f3802a001c87951b180e201b40358d8f0822361a8b0c07100da1074209884582ce3ad23d4c7a9214219fc311861b0c02211417085e9101d1ea63d490a18d663eb278dc3751e35399e036806b1ccd053e0a8814f1ff93d5636a876707e50d46332835123613aee038806b1d763d5420e8e009f5b198c3404ebb8826104470848f18cc647023f9c2f1214104a609488f10fe5399e6bb8d6f00da01ac6c1c1631b0535de0b381691ccd35c611c86fd02b123c606f80db0a9a131c3248fc10cfe3eba3f9c4dd0cc63f0427187f30c92009400c867f1aee23c46b84d7786b6059c038806d1d763acc20a82029ae301b40358d8d02c635da478cf6d02851fce47889290fe6198c8d847f3902e20cc094884d103a0dd47da87f30ff924a6037806d0cca0bf41a248f182521ea6426867d0f5122e61ba8fb50fff0e743ad87fe8f5301bc035835923820d4c409881d102e11c617883750cb61a4c3fc87ff1f9a1d6c1858471073904a632f8f9306b247041a981291066207440b81d51012137440982f1004a00640a388270aa61eac7e6830b0f5220b43d9c51302f606623d4c2010f1a123c2548581078e47e2094c1291f260d4c32f91c106b201c4037806b004a00643d488b903b6233c47884dd028e47cc6b887b3025e48046bb869f0b6d23c6037806d00d6009400c8d7d02c645846b648b98cbe3e4c8e0812906b2))) (q (q (ReplayFast.packedGroup 6 0x21ea912c2d112ae179c4a552238ca6195c5c552219732487e2f38b9491af235c2f388e0a12703dc849509b843a426a808c11120213a4e23b8e92801303dc004409981de02628b8c06722e143c60d990f0a08f0abc823409d808a0272755c4151d55477e0d791dea39319348e4521d81e2026a827c10f209d486e35b8622a18703c486147db81f61f6a3ebc0f90fad1f4e03487d2a3cb144c8f250098a1e4022767c45d1d9d397e0dd8e5ea43306ec76b477382021dca8cbc043232d485628f9112a4270dd47da50158382405288ec5132239483617b8366a39b1ab48e651fd837613f27cfc5d71f3d47ee1da84bca3f3096c30f51f78b321afa8f2c17b0a0d475e0bd91cf8a0a46c6322836ca2c311f416080e6a22b44ec4bc50f38c7e0d9a804c17b1e010d0617e83409fc70d6c7c94fd38cc24702377c6ef0006003c8744235a1e608d27ccc6430b693d46185862f09513d260b38f349e8f19141a24f379fe601da799c2f706d11afe87986be9e5311f40e0869f0a993c4e0f591d69e23016c0a44f0f88261f7a781cba518de04c45634f01892a141277dc56f006d3bde3298fe30d1d3b6e35c86209d9f0eb42184e938bb245da1e6c1f51f31012e02584170afe0f3272fc47509fe1532705c119204d376e2b8843f0bb936b628c91269ad306f41cb484583da091a400c27705291e9622f85950afa079c2e287bf0f823ffc3c18233016e121a3b9c28f0e83016405847298112043c0d58ffc8aaf16648f2444f834e1fd2168c2d1089e01b403591b11b15113e2ab82d100da104c8fe42d18aae113c2078413082a0b447a547158c9a1924273467f8c6e3b3a227c2d12049107e28d84bc87e3123c25442d185a20f1c1f88109024a10240b181a50e2a153c22784e7108e3f4c3f481550ee63e1436d8e9f1076170420f803d0e51113e38a854f07e2058c20488451e5201c4036867d0cfe04a429084d709364584344844f0e82397a38ac3f102c620cc27083f102c620cc20481a5078e04242ab80290032211c26c83ed104e055438087a510021c5433c846b1d2614b2400c6510caa47bc41f471587e2058c42384d9104e20040d282d1078e04242ab807100de19e43f187e90fc21e343b98f630e2a2134349868f0bda11b415985b31ff220fc0798591083d1c56038806d0cd214ec26b848d09511af6369868e85a30fc40b182d1100203ec0d285570822104c794806f00d61c546b48dc10896382c76d8ddb0d7a012412a8dac9db70a8c76d46bd8aae0ebc0358413082201bc6e083f102c603ec168880108be04247948ddb04aa36b435e90888e2b010c38a4edb81f6069422f806120cd3b662ff85b29daf13fc0c24ecf8c66135a766c1a501f23fe275bc26b0e6245e23a0c3f102121d0274ac67b1d27123c76c4e5f824a01ac3d481971011397608481549a8706cc0aa47df9d2a106420d8f528e4b09542c445578fbe0b442ab841d0e4a0fc4079803d1e92350a168c54f05a1350e038806d1d691f7e2ab83f100da01c4758810902d21d06079803d0e5b01d436a86f70fa11ca607980748e4b155c1f8816901e60334038806f00da00640c3818f03121f7c77a8eb11cba3b340d280b104fe1c9480b828f1dae3c0482981e705521cb2392c06d00e23ac40378ef51e263bec3a087250daa3ce43948363222a3c023efc55700e201b420e8eb50aae1074038806f1dee0fc40c38557083a3b3c0c780710fbe397a402c51108a91f7e06d8025030a155c1f880cd003202c44029017051e107420c80711d6e3a4c2258d431db63c0c04687de9d27107420c8e929d6f01c4230845d1a86112c27f8f469a8701c47a84805834a10740b480f300e23bec4028f0f201211747a848059df6036c01281850a22069420c816901e601c422584ff1a863c447a386890f9e15442308725063e40247998eb710093c3e045808d1dfe0d8c3928f369df701c415182af05523c3c1b18efaa01306940b480f3007a01847f44ecf831201c476747df85521f7a7a4c1a51e91155e038806b07e240246ff854f00d601c40368d87034a04240b181550df61c5c38087a51a02036c01280fb03be061c0c48d99030a145c27486890aae3804230852ca01301ac038806d1b0e0fc40d2810902c6055437d87171bfe03ec16881df030e063c8048d6285a31544168500980d601c40368d87034a04240b181550dfe1cec0668019016209fc80491cf1b954026035807100da361c0d2810902c6055437c900900de36e41549114a39f033400c80b104fe01bc038806b1b720a3c6ea82a301f20b3a8cbc18f01da026a8abc67106911c560c78714a0c3190425e4d758a36124c25e43f187e235d4812c07100d640946f98dff082e380a812ceab24293abe038806f0cda16d2755c411239d35d6757841b083235d47554f4982ce409403a409d850e0272757cd7507e23aba7a2c6b70ab13abe0388e959e8a10747a44e9380e23d226bac4150826103c7a583f188123ca46ba84bb004a00640a3831500520fb41f8852121321622256c78d09593a3e6b584151cdd35d67498e8f1d2a01ac6ba4e939d1e01ac20984111af13a3e038806b1d5e3a4c7474eaf9e52102475786b720c14266038806d0c8218ec26b5061a0c219fc7574f578f261d241884f2980d63d5c84c8f291bc942667ab841323f53d5e03580711bc2) (ReplayFast.packedGroup 6 0xc3a46bc62f09e5037e1ee9214805300a406f4863893a00da0e1c8630386235c13980af0a3e444c90f9295247a4a7495192ab255e179c954929919494aa632980af0a3e10ac33c87e30f2e4aa2957c653015e10ac28f9121891e4482956c12f1fc14aae95585e719694aae2f38a65025e464c7f052a38a3e21dc95292a3254f179c65952a3a52a179c28f887708564a8c94c8cd8a547123c95152a58bce33c294ec27322264a94953929d0bce327a94ec653015e4a72953c5e719954a9628f8877253f179c664523d90c6070c94a851f015e487c139911310ee3e34215929f254a32fc65e8f4d1962147c91e92a7253232a2953c523254e4aa689d816d03354a9e3cc879b0fca1ff482092130b76300c9428cb6a54b4a547c69299091e147c057842b254a4a9c3299120a54f02bc5da8f5f184a19e432a928519e94a96247851f10ee10ac6708cf9254746ec3cc878f09564a8609289b6a53f147c057921f10ee235c6518cd1199e194c94ed29d0cf21f8c5da8fcd0c5e0c2a94ec20125370b8414e52978cb60dd43485285848616ca90fd2611f4a0d8c223819d006600840a348d784e6444c46b51218cf21f8c3c68797095643f4092816d0339444e057921507ae444c06fc0df088d2ed628f8bb4a227147c04a83d707d200dc0bb819a976b1f8c3c6912091af02bc28f842b176a4a1488985e711ae2f4443b8bcf0ca6487c94b8bc125331adc30d5297891e147c93b87990f1e448290fc42b0bda11dc7ba8bc124ee148c3cd87fd0d1d444e46b92950856444c35b927ca227147c90f83c72225235e46b8095252a147c3568fa50e8a1dac310529588ee111c1da9214a50b4a145df529387860ed42c351018ca6440493b529186ea3ec47d98690a51f0f748df528d836e04640c2528b8cf248b63f18fcd0f1a48b2944c201078e162a827cafb15c60dc41c78aab05e23d7c48387e31f9a1e5c87e830d025e413a943d0370cf544d689a9276a50b179c5de52838cc216ba940c131025e278a93fc3c10066192433184d723b20bf40b041c3a492070a93ec2e10c4149ee90587e2a4ef123c8dd52658ca64992939c03724d30c14931c49f0c8d497e32f818ca49311dc915c2e10c3d3d5e7ab84aea43f2efc5e28bd91f57123c8dd8fab09513f762918fd09f4b0634356925e9d1b0dc43fa4e7b893e05748aa4cc38a461fd20e1c2e103851f0e3e18ce0951f148c45c41c390c6111c1da83c30b0e218c0e1829124d11f0e2918cce8e8b0e4c93041c38856218c7c69175088e00a41e083b5006600840a4926324da0a74226809504e2029c0738f4504d2070c1b88393071a431c5478cc31cf6179c7ee8ca519b62b9460581311f621d1426b866d0f86494466a4e7b9f4a0bc42f38be2998739ec7468ca915d2335c6618ce119c6303c26b8131091e194c1788fb10e7e19b4364855d19b93a3674692749f533d8c9094e8da45607545718afb1d1a2aaa547d259243e49540ea8a9115322a6c5448a8f1d1b123c7af8fa92375070e1b491e924c2070c177814d24923a347d285e724e632946608cdb15ca49dc66c5273829a49ca7d2d26f247a49ec5598abd157e2adc24786530abe3e948dd527b8262179c5f1921118b93a3673d8e8d19522ba46618ce119c649de098892a9d1b3a3493ac1d515ad3a360a69277245539ee6208c691576314c62d8c4b0262148c73d85811d19492692c921f0bce49d27eed24909ae19440ea8adf15e62a9c2918fdca4f303f4375527383aa2bcc57a9273154d49de0ea8afb24e62aaa93acbd1179e2e14939c375120d498e170886324c649a2938c5e7187949be2f38c4ea4db1acc311525b8bce496a935c12d1fc149a622383b508b21a14311526390c6111c1b1836507860f042269262a4cf075456a5263a4c2188c341864724c6187a932cfa90ced498e336907ca4c31ab4352925f8c661a2292ecb95152a496e0ea8bc0a4b32a5c92bcb9903aa2f1292ac5e7178145d635c82e50c453b6e23b8eda90c745d443152539fbe12c24b4c64912d145d6057851102f6066a431c86322e949462b085ef0ba5493e0f7858aa49b017c22c524b87be1162924cc5f19b648d60ea8af4a42348447af522b99f2309457e903385e204c48194e8b87d2089c2c54e8787ba10a2431d12b10c53a0e7418e8b0d1a3a1a895c6b70a2215627a6c2e51db5218e91588630a2210f404a8f4d246a0b448958946a46b09cc0c18511006e48ce1f484589e9b09cc0c18511087210f404a8f4d24692766097813113b1218e9158863246522fe16888bea48f086c2c6524584361622921c7e30ce949060e78a28a44f0b0430f4e859d0a1544743486384e6060c2888459087a025491383dd07d200dc35c82d110c60754487523f85a2218a913c51108b210e421e8095247e09cc0c1851108b210f404a83df006e1ae4913493f85a224fa91fc3ed0032017c16f922ea47b30f491dc5e7188148e60ed89cea46f197c3525233a45614042888439087a02540c182730d1248cc91ad22f006e116402f82df85be0a72919c63300da01c426b522b88720254148844b014e48ac917898f0bce16344c15231994a179c654522f84e206040734bb59766179c5da522b85221634147922aa45b3efc255522b8c46025435c82710302039c913d2290bce489a914c92303aa21c2913c92f03aa)) (q (ReplayFast.packedGroup 6 0x4d56945812f13994d4e97a875725a64d349a7ca710bd22a5a9a6c51102f6141432086451f1e162c225819aa67f14441ee933f0b0e16340bd93498c863e3a3abc5111e8a1d5a9a1c5e916f94a4617e866f06891d5e28892f50c9644a49a4875725224d0c9a5c51110ed4d0e2f48c66a5234b4c288864b225221dc59a4757a69604c4969851126924d0c0ea934d269e1acc3ab86b30bd24c6460747578cb60dd47d892911f9a17b43ab93519f9218729a7c5e919c14d3643b8b68a68707549a1534ba5a614449a4934b0a2217a443b8bd6a69721dc5875349812a4b4c28892dd25ea061c99f93478ce6139a9a2cb110bd22f6299fc3dd08b2161c36386431d0e01c499f534399c617a45b553418c86161a99fc64b07ba11642c3858d0c8218ec02b90e2a6774c1c2f3933aa60f4cb457852f5a5ea14449699307266221dc99cc5eb16f14cc643b8ceca60f4bd428892d30bce4c1a995c12f13a54c1e43b9328a5eb4c1c969932b26624bd2541ca830bd62bc297ac51126724bd499d533d840e40de81b8f5ea67717ac5415339a23a2bc2817c2f1205d4cde17580e6a66b17a45975331a6564c1c9699330a667179c99653318bce144499692f582f64bd40cc532d8bd229fa995d2d3263a4b4c98b530182f64c02981c0a526054c1e969931f260e1444976932b0a224cb42f58b790d6607542ac8b66a65b33b435981d50ab2335a995d32b0bd64cb2997c6b90d66319a996cb7912d22cca995cced12d2316a993c6b326314c8e1e69322a60f4b4c99385e70a224cac2f4930703aa15645b1532b8d664ca62f48b6ea64f4b4c992d2ed263d4c8e1a78340a64317a45b1531fa62e4c7658685eb179941e61759078a63707540e68a06a63319941a98680a62f179c2f48b08a62b17b430d4ad795ae17a453c53138592187a988c207261f0bc418551d78a26475a986c6b30c354c2e90285b32613092430f5307965e25a45b753058d02093c30e5303828e0672980c50525ff18dc34452fd86e23e8a97dc5e70bd22d3297cc47701cd4bde3378340a5eb049494552f38d664b92978ccd725df17ac5b352e385e24b8a8e5c5bb23954bb6098928aa5d7090c2da528ba3264a2a967c2e1259d4ba617092e784020a521e1c3c30ae94b9623b861aa5c7080418552e18d6e143434452df88ee188296ec4a30306141296dc2f120594b661c7866b0d493efe7df84aea5af0b8431152d58cda16ba969c5110386475c17252d188ee185a967c21b052943ce80b858c85cb070c172844d21e93c260c290b48a0343cc35242e585ca070c2808f08a4930bf41c683669e13038c22383c11f1a49240dc81bd1e120db2924c0e3088e0f047c6836706d618fc0db84d685cb070c28082e524920dac1b6863905fa1a243fb86ad072e0b5c30f52498a0206140199249088d0b9635c82e505323b6c2268689088e18e4019836d259b0d9c8e7c1b9030914060e191cf0a014b2e1688946a39f14443258095087a10e48e78183030221ec03580711d0e1a2435b887709cd21ee3b592cb04260a52280c1c30a22473c0c0887b22ea1404966806d00e20374967836722aa0e5a967c511239e01c403685011e114b3604a81c3087214448e78181030610f4497503785e240da965c76b006e48a60568298925f1dac14a8299015a082c01b487b8a2210e40e180950e8a49841c8838525963d1443d85e72452260a43dc87b125e07544c752cb8ed61cac07352c98a2e3d12963c131226d3a160678e84a58b48940e152bf8cd2191a78dc1d51e3516e633685b8a44b489495f8e82a58749ec33c52c1826a00da95fc0af04e600a495e851b242a4aee04a83b5097600dc0bb819c9f9f3f3c33d52b584e6025401492bd1eba146c326868904e245d435692b49d0709cc04a922500524af47ae8e82a3f7025401b814123f549069208ab69d074894741851b04e209cc8ba864d0d121ab495e92b580523e3495d92b4a57b146c1f380ad08b14ad60a092b4a5773e3401983051cf6111c1b492b781c60e5a95ac095097a0ed401b8305024639ec6b48368a4cb11dc30f525b83aa277a741c273244a00a404a92bb1eba3a0a910c29108b13a0e8ba922525760d8c139802924b23a0a742c18501a600cc2234e838a36193434486b710ee498495d8e83256a10ac2f392bb02da00a47c6851b012a12f41da80370232488426b91550ca20d747428c4f15ca3c6e0e68a549d0b3c6c33c8e850fc61e5c92d812b03b62ada92dca652276294278dccc919e2306462e85231e354886910925b15294966139851b012a0f9425e8113006e0f0c2c34e838a36193434486b710ee498495d92b725764ac40b680291f1a025421583b5088e00dc23b8113023249648aa835d1d0649945788a6102563a12741cae919c629640958e82a4cb4af40ea8ae315962bf49328afaa57b319c6258c3318d2499689d85c124c94aee00e8021257306140718446a24b146c1f39124a56f12f495ac11302814ac628d83db2562044c25e5225892a146c9128504a5571aac91b5225887210f404a817b030648bc24a80192562146c91283e525554ace1688958921f0b44487495785a2255a958c51b07b64aaa957c51b0c9a3aea955c141097948be0c182730a3648bc01b80a7254f0f9c22c52a381ca111a5dacbb50cf54a769538cbca47b472c5ea521f85e2) (q (ReplayFast.packedGroup 6 0x32fc291904f18060e5c1ba87f51e7616447a1504f85fa40ae87f8edb8a461e643fd913b16c33f440b691308d9b09a40e18cb126de17ac5a841c38eae070c9a286cd16c2070a5adc2e91db51b4e889827c8d9b09a497d41c383861ab43ab935b038609a45ad92fa85cb1b3433b41c38eae0b940e186b726b5070e3ab826905ca3f5436981c30bd22d4a7eacf8d0ac64c2c2c3847707ae111a369cfd504d21d5c0e185e90ca62d2c5a78b490a461b4c9c44fd584d2070c9af46a7872e0d9a172c5e70d4e1d5c35b82690bd22d3417292950c351a9e2f386a69f4b3e548204e8585fa0dba3f9c3750fe510de04a80e501c610dc01b8397177f0c141b346a78eae09a464f8cb5196632942f48b4d25520b92134c75704d21ab49ad82690d5a1d5c01480950d4e48dc92f8391072633d40734745a0562cca353c75704d22efc5ad931d0e8a4ce43ab8269177e1ab45ad931d005210ac7d284470d4e00d41da860f04fa3a1433486a5251604c48274fa58cd206323a2d1cd005202542158cc719da339c976865515e2147c89092610e8a3e94052839101cd2efe5df875704d21ab49ad4bbf84d21ab43ab8f8d177e48dc92f839324fe111a67ac2eb24d92efe5df875704d22d6c67a8029088e00d41da86a70c1e09f474285e7269a4cb2742c6ad1eda147c28086390e8a33448b346a7888e00d43568029012a1a9c3508391072618fc319827d01ce3db4742836c99eb1ab49724cd18a3e3f525dfc269262e2d6e3ab8029012a2d6c9bf87451f4a1daa571c7a30edd09a65718757268a09a457186b30c92495c5df8f6d15052efe5b08ae3a5922b8a5bdc12f09552b8e13492570eae4dbc5bd9293088e11dc30d8f8d16f64a4c223847726160394014809508561a1435c8cd115c62efc2478cf519c24cbc67992770a4619643cc879b0f1e1ff4909869318460dc417e8367095209f41e391138ad2493a67ac65319ea314c30f82c90cf2025421587e30fda1e5c3ad90fd073a05b497e4cf5885644025dfcbbf199e4a2c0928199033e05dc055914b228933462158cd117b233e457e938d19e92dee2158b7b2702444c9c292f10ca649dc291879b0ffa4c54347511396ba17ac6634b7ba2262dec99892ef0bd644045bc53318bd62d72571cae915c6440457d51138d0a331c67793312202335a134c26924ae1d5c8899343268b4a4c9798446a6871acc3248f6d2665444e1348b618d6619243448b5b8a3e0b92134d2c904d126f6170921a8f8b017c1f64269a4ae1d5c21593770c96444c13491290a3e1f149aa89bd220217a453e49bd8bd229ea3e2c5e9150d09a67c69293088e11dc9858b61085609a49c387c50bd22da23e2d2770a461e6c3fe93890bd22dd2134c42b04d226f42f4865316ca3f2c2b0848f0f2e1f143ec90fd26da49424dec5e916ad09a688085e90ca62cac5ad85610bde19e43f187e10f8a3d8c2e992970d2209a458c837113792d86949844725ca1a147c6847726164d149a18b61085617a45bb8a87271b19549458679024a1f8c3cb90fd271705b40cc4b618bd22d829c4c5ef0cb21a3a889d37703870b943ab9113038602bc109829aa7070bc43ec8fcaa5ef090c97b5377a6de1d5c215937727064dec88085e726414e1e2f48b5ea707179c2f48b58a6ff0b940e191b8a6df0b940e192f4a6c304bc94552f585c246e292bc75725ea4d84949844708ee454c949844708ee4c3421592e50d6e4dbc92b813125da333c89a8ce0a6df2f649768cf8a6c34dfc97a875727064c74098842b27024d849b75383a5ea1d5c9bf931d27024e1c215937d271217ac0989382a713316c0ea8cd6a70f4bb49c2cb790bd633b29b7d36f0bd64e0e5ae913516cd4e066778b7b8bd62dea9bfc18705c94dbe663913519ad4db61349366a5eb4bd409881870eae10ac172936f26c24bb49b69293088e11dc98693430bd22da489a8b5ea6c31ae49b05379806209f29b6c42b26ee17a49b6537384fa0d9a9b6c1310bce4db29b7c18705ca1d5c9b9936f2526111c97992e50d6e17a45b481d516694dbe9b9818705ca4bd43ab937926de4dec9bec51710ed4dbe09885e708564dba9bdc5e726514de60c382e526ef179c9bac5e916e14dce97692f4a6e30bf41b6924903094dbe2f4936d96b244d45b1536b825a28429b0c5170ab14b4682492d0a5eb061c3ab92f505ca4d829b3c16d05de0db29b0c6b9262e4d6e94992e5088d3c260c28f08a5eb061c3ab82e50bd24c5c5809293088e4b9435b92d383aa2c1a784cf0906d546468c884b08eaf14443ab86ad221e4bd49699352a5eb1d5c28886ad221e4bd23dcc7b90fc14cd62f39334a69b4bb4994533f8bd62c3256bc2eb0c451d5e9698757267e4d6c9a68ad6a67f14447a287570a224d6c04a92d325ba4cfc9b08439030e10f404a893f26cd4da62f48cbea6cf4514359864b0a224c343119049202e185c22c866107d200dc24d81f0a6cb31049b1c5e916514d86288935b012a4b4c96e933f09cd45162c6858907d245127e4c3711f914d7e2f48b54a6bb30f42f58b28a6b74b4c3ab9352a6b31f0480d5353a6a64d642f58cb0a6b317a49a9cb4d2697179c5a85049a092188a3abd34b0ead4136826862293bf29dc2f48aca8eaf4d4c96992f5269a1d5c4ef8afb26ab17a454249dfa51604bc9aa85e913bd4d5e98782890739) (ReplayFast.packedGroup 6 0x3ea616086a29e8b0d9c7cf86469e871ac41c286a49a13131c684934124ed3a0e329902c9a13192c18185690c8d338e33782430ac616c254bc48d0c5e2a5a3ffc7ff0d21337628e86410ad2159c96084bc99a7161c9a4858c98d3470c33c4b6781c207047d14afd8c963db256fd29706ea1ffa54bcfc309792a0e0b684f290f70dfc684867126451d5e17e838f06d11b360958310838b194c32b8c24812f3f3c18840298386319436681c3239e00a404b8b99178a2f342f58b0d244a071421bc1d5152d071636692f51619025e0e1851b0c9a3aec36681c3038a334c8e78757012e2bec67081d518cd025e0e181c5086e4af43ab887b239e1b3404b922521ea2bf428d84bd024a194c97492c2812f070c0e28437257a1d5c43d86cd15d2338c329922521ea025c7e54757886e02bc0e181c515bd10de01486cd038607149c08cd3270a473c21592f10ca610dc2f58b3316ba148c33c87e10fca3d8c76d921305fa2c8221bc653198e316c21b852305fa19e460b8fa90fc110de329902b198d00a60e2935b0d5a07140e1851b07ca11648e780290eae4af490a90f310f6496425e82952546084c21b84470066050243dc029012a3a0c1398f5c8eaf0f948e79113255249820e2c1c30a1e3d140e247458fc63f3454187450bd62c848cf89f68e8b305c8cf8a60838b071426e81c2838b070c287864d1d7607120e8c3e50b0d071636681c3239e125428790090a0a1d5c4ab8439087a4b7404a887b038a07442258b670e8a07545414b6783021dac917829895fb31a40ea8afc83a3070c804850f25ba12547a184bc838b473c24a850f0eae255c21c843d012a314c6718ce1178a335c5748c870ca6170433b87e31f9a071425e81252295071632986770fc21d2c7b187e30f6a264421c843d092a193404a83c707ce112c01b81e506062d9c66e92b5181e0bc494b92131f2207140e8846f05621fba5b3c55d0b0617ac1008fd516cd452e5e2818122960c443b5922f25cd21ee24a850f0eae255c1f2887b237e12f422c80550162034408086170c3d47ee2f58b32a29733845e28cd722962d9a7ead22f0535334e01486b30c9a146c7b692f3088e00d40198021078247ea366c1c309ba070c63286cc8da7064c85a46cd83864abc92786d3015e070c3668adfa57a146c0148fd524291b4e92781c315be1b3496286d298133024626837519a54b1624981c28da71b4c9bd52bb8a46484a369d26106061b4a95ac66f0ade191a369c51b07ca1b4c25e845903260db2927c5e7249d4ac602a81010161493e56f81c3249e48948e792cf19b231740ea8af2a4b3070c95e802924b24ad2927c1c3239e2b7c366911326512b7e0e1864d0a363aec0e191cf0d9a493c0188035088e03940718adf04e64bd47844adfa49e070c56f92b0a5730f341b352b1a62e0f94954c5690b0d4a9e2f48b10a49f070c366851b0052493c95e92a7015e4aec22c52a78386493c56f8c65244a179c8e792cf24b94a8e17e9371252b044c1b64b9d973a2a6c0ea8bc8a49f070c56f86cd249e498498b527b8a3602ac953527786da0da415f827ca4c3473c28d802907ca4a4c369926108b2111c17e80ab086d498628d83e525261b4c22c844706da02ac0bb8f80a49f070c8e78adf0d9a444c98b4adf83862b7c8e7c64d229f146c894514b8ca6081c9614adf8bce2b7a7ead2bb04e64bd2741c6450932452c8e7836c95bf070c632851b0c9a3aec56f4c658a36453a56fc1c31d061b3456f926124f64cd428d83e51faa1b4c22c8c650ca6493a632cc650caa493a930c1c324c22ada56fc6cd1d06070c56f927724f7489497a52778d9a3a0c56f81c324ee49ec990927f8bd2076c4f9527b8ca6146c1f286d3249e116293bd3750a360f947ea86d308b2493c32a85e916ed493e92786410b0d2b7e0e18029012a10ac93b927b257a489493f8653252a2b7c2918fbd0fc21f947b18edb24260bf455352958a360f9422c90f3052a08041098f5d097a0494961527fa59e2bd293dc1c322264cca93bc1c315ca498688992c5259d1b4e94992a30da5495e17e91c8a49f12f409281930cf20db43f182ef0d813a0e2f38e82a297191424b849925720dba741c6cd1d054486342861a9d07061c0e1864d0a36448434486b70d5a3a0c967914b21ea194c7e58493012d43d622590f4812f3f34387851b08b212f404b8125061a4d9c0c852378c860d9a8a5ccdb03aa317a890c1c30a36193475d81c3030e448488985e9266a2d8e0ea8b62a243146c7a251138a360f949498459088e039406980e30da602c400e8f088d9b070c326850f22521b32827d30f15591b360e186cd0a1e0f9424a84bd25ba40247a1c45900aa050279dc569041e162243dc181245e21ea65fc679040249ea5adc56904261622497c66d0c8d1b3636681c3125e070c8049332925f4cd428785e70bd207547a28b628eaf0f6c95884bd00aa1162366c439087a070c28784950a0a060496e92250d9a179c3ab487185fa0e2c1b34757812a248c49746cd8a1e193421c843d25c21254282818125ba402436681d50bce0254438892e8d9b179c04a8983125d09a6287849500be016c25e41c38eae09a40e186cd16b64d1465e4b5b8eae1b34949844716b609a40e187570d9a3f5465b86552526111c23b80e301ca328c7c6842b18824d6c35b86ad1952))))) (q (q (q (ReplayFast.packedGroup 6 0xd9a0e1c1c50386335c0e181c504f2150c28e864d14c244a40ed8c5a8a87070c97981c504f233b43548cb119de194c2e68c1705fa150c663848f16c1150e17e87c90a8517360e192f3038a09e467686a919de194c65885cd03864bcc0e2827919da1aa46778653196205ec28987c9179a0bc497847c985ee228a2e6ccc71e662f349568a6084f33f5413c8639161109e613c864d23863f5213ccfd510f63f5413c86a90f9207140e185cd038607143e486a91faa09e45994b4d89ae100427345cd8bd24c5c5a68b1d16e22d6424791010b9a4bba7eac1c5038649fc99a4b618a462d82599c5e9169a2dc47998b58931f193499047c9838607149799328838b48cc7ea85e70f924c0c996898f0a3a0bf431c81c3257244a40e2867921fe17ac3f08b5d16662c847b192baa5733f5431c9320931f147417e82ef0c8a05ec284934d024a40b492781c48f934c0c7ea82fd0f92179c35481c505ee0bbc4c786790fc63f343c6923d06164ae42c083f0a6073f5417b9302a6ab17045c6534d8a3a12f4225819ca69719b43238efb8ada3bea99fc3db08a14b862b792e09fab3f54919500982f60da27eacfd50f92179c804934b0a46194c99f8678a69717ac59981db13ed2d865b08678a68b123c5b0c7e30fc21e5c7b18b6109dd4d0607d86eaa67f1ae43f08f631fa20dc481a53038bce4cfa7eacfd504f24ae28e1c51d22510e8e1a786b907453f569a086711faa19342498f8102f64ae27ead34123864ae42a1cfd502f64474289836924ee151c2a1838b003e009c9819166a683402434592b9232b05ec9a0911ca013465432681c3264243fa13cd00902f63e3c93b836d079a09e29a0c547133d470e8e187c9232a4d0491e51c3827a0c641aa93450d1604f418d8f8f02ea0c6428e8fd5041a08741a691c3092e4d261ea84bca68b04f418d851d1faa40240e185e709b6255c87f821d041a193c9a18f5d097a19a47fa5343841a087401b534191463ccc95c48a38ca605ec1b48f8f06e20c6c09286790fc61f843c68f630956228c7e851958d52070c87f47c9a5e6070c9968b6e87070bc432d87c884f305ec1b681fd06d20e0c88e85431f3a09e24c7c51302f60c144c7502b893a15b4497500d893a40327dbc523230e40fc7da4b098d723db2451c521091a44ba354d3412666070c9a193450d522c24945812f13e51aa60e1919505ee2c747af87e30f1a1e5c9278b59091e12ac092866906320c6c7c7816d1f6e14843548521114640aa9a2d34103864ccc9a1932f0bd22f34945812f14c144162f48c5a8d53483488286a8a0570bdc7ea90090c9e409c106821d205612741de84d6a6872d342f48cb0a32b0e3c3359194a6834ccc97981c316df2dbc2f48ceca67341142425333a47a4cbc99685eb26664a2c09785e713ed4cce2f38b0ca6631ab4303861aa65f193c9904b798bd62de2996c5eb25e62de62f38b789d6f0a8475b5195869a4652990c6ad1ed94bbe32b9382a57317ac2f38b5ca4b30bac30f523d8bd64d2a66bd32119ad48ce2f392eea32b0bf495c83409fab00c47ea517b85e204bc18650ff8bce4e02871d37519dd41461829276a04b484c7d9930e9f0345ec93b4f6787920fc266ec07120a1334e1ac8f929937188c12b8428931f06640cd8055028d085617891948387085428981c3042a05ec17b90e2838721dc0e148b39ece19e210ad23d042922660ed89ee87f712741fd83c4842b08541ee923319a63e042c347ab893a191a10ac7ab25e6070c44c898f042922663d592f3038608542f4889e8f571eac97981c319ba24fc10a47aba5e6070c3d58899204a31fa44cc899204a326a44ccf33137e08523d5d2f303861eac2f4889904291eae3d585e911660852812c2d1042b0bdc87181770452402492c85870b120f5c10a47ab9e6617a43d58b449e67148c32990ff0f321fec8c38fd102da0dc479947ab8a460bdc114900921c605b48c387990f2e1e3c3d583f10aa60f1c20c8587204a49625d4cb030bd22ea28e1c2f7201200dc8e180dd072e4832114c13904520c6a991c05903394c7629084d6a6170f1c1f852fd87c6161a4cfc36d133e0da297dc12f06214bce28f88769f470e147d152f1a05a04940cc52e9825e4662973c60d0c354af633692bca5c308fc2da52c588024b5295fc66f257b10042da52b58cd23d0a954c65725514a262ad9288a5533f7c1f84f959f2a19e2951c05304c1438e8718f8f0b11461e2479186a4c308842c652598ad2159c815524f8a8a44720e1c1c3247b147c73652338a3e02ac919522585e2195c1924f8182ee05d40bd80910ad2159c7c092252055070e66e81c307ba139a871c6430ad249da0e1ccd30a3e33740e18e5f08a1070e0bb80910a3e192c0e184570156161c2c686410c8618ec84c90e296cf03545b3482385a2208a011c0910046444a917cfcf06cd09e601381ff04f2039a8e1d1c320554026048802d24ed342632986570caa308266ec3e50a3a39b466e8495201205ec6844cdd8a3a124c25e813d21a6161c28e8493097a04ec09a85690ace33747c080db244b153484c51c381ba09f28a5d0412479444e1b4836b01263f3a87ac09101260daa879c493257d40ae7e780371fab05dc93b4fcf86060c1401b4fcb8122023c0ce4fa386d60da4049863f1f453f0e15a827c9f471ac41c28fa306d6) (ReplayFast.packedGroup 6 0x73452e49e383b607544f153d78bd217e2571c59107f22b8c2fc455388de118c2a953cf80ca019c194425d809a097296fc6fb1cb94b2e22090f68a6f143429b8504a41315f481b51838c0e16ba8a7c45d090d435602f822aa0c704b4258502f8ada100c2da4fa7a3061a4a780c51b08b13a962b585b09d234b7c30185dc9cff0d5410b8f8286970d2c7e24e67869643326f3c05f270131a60369113023200da4e4c5990b263caa4dac65b1f4e3ed2060c0fd090d005e06380c1017a005a4cdc06320c5265604982bd01cd262623283af07e5260e0d9815892f715942ef496d8c02177a4a3c50f1e01242632690d491f703d403c48eb8b1620ea472c5ed22a5215636d80768b2f230c1a4447190aa23ac47d859702522394037806b0ce219a448484711391165e47585210cc61944338866d0cd24acc4da84db0b2d23ee331893291d7215401280190ce623ac40e890f0ce2136c1ae81471ccd23ae47586a9128e2584416852311f525860ed86a8928f23ac31e85210d52076c0ea912f10112476117859c91d719c442a88eb05a219cc012801906ba399c0a384db040523f675281671bcd23ae4758855103a3f6c1ba8671102d23ee334884c91d719a435488551272076c42648c988561772461c3711fb5227e0988fb091030bc488d485590aa18cc8a748558cd219b433886630ca2131c42a89b50b2f239448482f10d5227244b6807100de009400c8847028e165c4bd911d039e22022cbc12f0a464ba42478e7f1d22165c3c54855898e19a4328863f0d52227c46188eb0cf2215488e88c9119f148c9a2485590261aa40e78854913f19c444f88fb26c2205a44fc6510cf21f8c7e6889f0c662c2244fc8651f6121be334807100da126c4c148338ce24f62354c6a911fa19c49ec883309b64b2a419c961119e4f3c4ca936110651aa644f82d1128e4f3c4ca920913121954037806b09b620cc4b086a904c20804437891d06aa233c09782f118d1260e2a284d690df0c7c9e7839913060d72354c2d1128e20cc26d93cf132a0b2417482e1123a3d7c3f681cd0eb621bc451839d13360dc433486ad0d461804354489fa79e265490489890caa01bc035826504c60b84100889f205e233c10f93d6a41319b475791ef24114f661a691f09307087c10b89830bd6227a9ebc5eb13054f56037806d27a7190c31d8344a7a3143c34453cf85a2138c4a350c58ac601c403790c4a79b442c13b9236a79744a480a400988be00229e3c163278d150e3568542a16702bc8594ced8a2633b299fc51b267d4f2635d91c4813b03bc04e41798a2605e20a7c065029d401e03290068fe302243f8476d80ca1db29e3c1a51cb94f1620c804100ed43a60b3800908263e143e88013000a43a27fdc0891ff54f0e0288fbaa7830b8410b8266a7771abc28693baa77f013c04153bd8b0e3cec1f141c58d460b040e2836b023e061288dc12b20590e26306911a870f0e241c380e6a77714dc2ac504da09a186a8d3c563234d4ee62918fb48b6f16dc9dbc0af04364a6a2dbc64b1b5a16da9dac08f012a115a9d9c091012a14229d8c90508a10d0e1a1824b06914ebe9779332a75b02440478196a757101430492d4a7530fa493050b585b2181430f45b7838615942db85868047024404980d501ae42d401143d98ace0f642c350918a2642421f5c3eb24c14e9e19f82490b12190c31d8342a74b16a432344af891e12ba848d0910a12439c0dd80e6a74719bc2da52fb9f9a4bea9b3c51d26ce00da9d0c05d028d4e7e01b817722251eae33887aaa73b2ec41f88bba9b0718142ef4d6f9aee360c6b7539b87e22caa9ccc4070a9a135a9cbc5ff0bbd498e3369262a72b0244049836ca7274bc430f5381812a4e029c8c54d1cbe4e3e0e083689fdf4bbc8e3417982f23fba8e3c49b238d4e368428506a70f017c2c3521d808e48729c2c2f706314e0e0db811902c14e061da80368ea717ec3aa8752a6ff0404311523d8d263ed491e537b82be0d129bbc2c70c2d453632d914ca6eb0bd48e35371887a11429b7cbdf0a462f829b6d0cf0c3d4d9e09a935f82ee06620fcc65303f23ef29adc66f25de191a9a6c411083a378299ac4bf098e07c2999c67124c54cb62c486430ace15a418d9329826600da981c3f116ad0bee17c82fb006d4bbe17f92eea5e303440698616a5df0c0401b48b38ca622ca35ec6530d79189e31384a8a57319c424f83010c8d49fe2908ef6a2af3ca42a681bf22ad1a5634a916f199a148c66f51ad815e46b291ec659183d1bbe03486eea467057c8aa4c4d989a148c62a51c38e9e1fea87fc115022e191a862c6610b6942ce28f8456a123144c2814fef894614122cbc5970d913f5634e864687030e0485947c980561f227d4c309095d3e7633685b099db05ec2844027804e335e3268b0c979b0344067839696cf14648484b6184ca45b412f4b5d86aa3fba013c0270c722c366d681c2804f4ccc99685e7247a2d7c01390ff0ca617ac5868b5d255a27da5afc1c316b31adc28c90d68a7f473430386d10a7e187c1c8933696674d0c18b48a386ea0e7243dc53b23991f2600d81471f9514e61c290c48a6714cc88e453582ea2d9a013c1c30d6e05ec29a802724ed14d628c817b26020da41b68f9d0a6a14e489c45cd872605d41b445438722183c35142798bd62d7a0e2c3911f52)) (q (ReplayFast.packedGroup 6 0xbf49ca4017802e05bc1df810b0b2a26842868431012a024c2f0450d81ae036404980910a19042e06b80d901260244085850d8c2e1fc40a6410b81ae00b412380951b76024c0858dc30b2217844d943bf81ae00b4123809501260efc2868dbb0216370c2c890bb136514362ca89b90b2a0254017801b0126138c26e895507da10346e48df51bf60aa423283af0ba22b8a1dfc3bf0b2a26842ca91890863179c4d943bf81ae00b412383bf137200bc00d84e309ba25541f6840d1b6d0efe06b802d048e035401583bf02c235f21dfc0d7005a091c34583bf1b7e1a7c0498daf0122364c6da82ab0356043c04a8dbb08ca023c6ae8069010a10c4286840913124064076901a8a1b00bc00d850d0b7a10344d482971b6d1436049895b11f2483426e8825118208544a14431812a36ec1d784650122364c0b9870b0ef610c21dfc0911b2606ac04a8dbb075e119427585310f3e1dd4218414d812a024c2f1410b9b5e17446e140178126024400b863f06d9005e00b83bf021605349ca864509ad005e04a80930122005c8d8850a802f005c28680d901aa025404885112109143604a8093012214348d885088217042c1df80950122126c87b43bf802e05bc06c80d5005e006c2a683bf09b2137c1f68eab12b5042e87a8095012602440858d951b9a35fc6e884eb0e51042e08590f501aa00ac3688161012a0cc46f1472981aa00ac0b08095012219bc198833b274619042858fc112fd1b460b7858f0da243d42c7816f01aa00ac04887770ede3fb439481608eef0ebc232858f07f11ca618f833b1e26364c2758dbe8da30ebc23290748217163c0b78095011e00bc00d80911af6355c6c68d8909d611ac0d783af08621ddc3bc90190e120fd40858409081a35ac6c2861189760fb21dfc0d901aa13842a6429789ba0fb20f4c2e1052d005e3688611002e3e4c4e180950126371c6f186070ba237aa04cc093012244b200bc16f10420e1404c86490c22199c2c7808f012602443948017077e092c127829703d21a7c94186410c863e020f4c011012220dc0f48d910fa636aa41bc093012236546e887d38fa6204683b91de8e530efc12780ef811e03bc6b080fd1acd03be07780f11bb1005e04c83af08ca01a406a808f0056024c04880171b2a357c40891cd0d3e16cc6e9824b1b46093c02281611b8a35fc15387289023163c18f832f066216cc6bf869f021e43c46e8401781320ebc232858f002e0efe30385b2802f01a406a808f0056024c048832f0496093c0b08297077e365c6b08da51b02011408780170e510efe04783bf05060a046ad43bf9022224c0e38eb68133025404780931aca373441b83bf049636a47e9824f008a07a414282971bae204444981cd01310efe04980951b9a02446cd858f010a36ec2d982a903d61a7c1df8e08906f02540478d6501e2381a410c611284519962f389c2850f357c6d182871b891846333856b0c2105be0b786651042199c30380931b9602546fe8e050b5e17442b589c2904346bc9f246658cc23f0433080931b96023c410824f049619946ea82971b4e0a0440848218122024c2da87f18c860db2332c0d500560d4c0b08d8706b2024c6e5808f049e092c6ea82971b4e0a04452857f104237ca0b7c0d701aa00ac016816f284a1994a13835b06b20d4c0b082471b0e36e42c98e050fe22086015801b02c63f946b947f18126372c0f582a901aa00ac0b08d870122366404a8dfd208e20848d78ded106e405470081dd08ce1fc2a13c095011e114aa12d1af27ca4624a11c9c30bce26a29f2c0d901aa025404893e5210a14442a653e58122366404a93e512fe421e24d850a8ccb3e4c7e080d901ae00b484386650c2e091c38fce050b2636e20b7c9b9012236640498dcb01ae0354015802d264e091c6dc871d0e3e1c1442181611b0e043c0d584e1131a073c0b750618a360f9483087aca8430a3c15c836d0372039aa0fd41d04e648baa0ec0370306444a851c093012a428a82fc21705290bce2a2905e824f0bcc093830c9a97340c6a58d4ea5d718d4319840125d5506e34186229a97104c6a541098212350a810c65720424c3a9e2c0f72789360e31a8d82a83300a4281418d8a920632a0bcaeb026232aaa0ac0e30d063df2a09ca0f040e298aa08cad9025e2a62a07c1250d0e19343278fcb118d183e307861ca81b0bac082540b8cde0d22a04c6012619501e7778ea706423c7227dc36523fa3d121e0c3c109f6111aa02d17d04f9500e139836c8c2318442d753afa75e00da8f2c44123c95006334854b0d494ffe1ae825ea71f06ec9c753fd80c601940348d8683c315440f053fb80c603d415080c8a7a319349e8459f8a46167a90cc27706d60d9c321811f2432178a9cbc56b272d4fe639c82cea7ef044c08b8504a7eb147425e53f3869a4332876c5ff21d94fc678b85951dc5315e2ca8c56a7df19b4970902f006d47de23691f6a7db03ac03c53eb834e03ec37a4e759cea3892738ce711c3139d60c58e749ce3062c73853e9935222c410388e8a7cf043c0aa53e59c0213ac6fe53e3807601da9f0c08b011238d29efc58521a90b360f4828105994f760b18e1e8ecb1d943744ab995ce27740ed8ab8a7b72b3c562852315854f66027814698af43ec1fa8aed801e28c600a87ee93c7278c62b8a31039e2afa4f1c9e315da) (q (ReplayFast.packedGroup 6 0x37c41758f7a8e531314224871f082637a433286b30c4613142248555052e1c7c20980fb08be0bac1278f7d1b8206ec3ea8d9e8e3f1994359861b0c46155414b8e0f01e63cbc67a8f7d1ef606fc0dd8f411d723b440b3871f04aa3b7401f8fea8e3f188c190824f1df1155626284490aaa3aac3688f4b081e383a368c413081637e22aac6b30c461314224825b0aaa3cbc2058f248aab10342088f228893112433286b30c36180c82486230aaa380c3ef82970da24cda14bc01b005e428c14b46d188923d4c2aa8e0301ee1acc31181a1037e070475a8f3d02ce3cac1278df68aab1124359862304b63caa224c6b30c461124081808304b6014c79084171e4d1126359861b0c06412431180170bfe50243688dff082e37cc22484e101f6153479481bf037613746f68d871b32199c0878db90e3e0c8422e91dd1bfa1be422587051ac6062c85b44498d665024311861b2092180c2ff8dff0cca112425b81bb05d63df225bc4412105112607d84b70aaa11243338dfd1b721174288871f8a9a3ca40df81bb1bda361c3ea8d988da31acc30d86032092188c2ff94090c921f7c20e80f30d1212dc2aa86671dea14442a68f29034206fc79c8f491d61199e12491092632091c00f803507d9199627094090cc604a429086a900e201b4168895d0a46135c24d89448b9f124c497450d8d0a1152135c13d04d50c8e121826484d714747e540ef891e04b4255401784d6005c33991af013203bc46d85310646139a077c26b002e024c2dd88df01de4e5c445426b802e0254135850d0a624cfc41e85c1104914368d7850d003600ac18381870282173c0e780170126264c8519397130e16ec4c645cf82561b42286c26b0a6209ac04780910a1a065c28e84bb2769143604988750a1a4e5c2f3887e84d70c1c00b808f0056006c0488147032e231c3328091060e023c00d802b028e065c46380170ce61c7c8d784e70122023c3338e73012a114c394842108ba09ac4c483af0ed21dd42e784328e53023c0488e79031638a238fc0170ce610248d784e68da3199c2e78e728ccf02540478091211639da332d28b10d114c628d83e5276910c600d802d0861143600b88790b7621d200bc0170a1a221404c90d28a1b005c42591af039e2662218c2e1045510be356861a8647025404783dd08a50a1e320814c8507036406a809501224e3200bc017005e00ac00d802d0506138c8f1428382de3f4c00b80d701aa13148e6839721e903be170918c802f02640b7801701de23a406a802b0036212c0b090d3110a0504095808f0122059c73140efa1a603ba085c4150fbd03be07784dd118d03be00d802b0282023c04880ef04d6105408584e31049042e0858415039a138c48840ef803600ac0a0885902de203406a802b012602440b0885d01de0bc4186873f0e960a0c1b8836a850701cc04a828301e6059c1918e6b1cd23a3c15484650d7d0a0e32e8167064d042e06a802b06a20d6c0b08d7681df024c7398e6502ce203200bc16f002e03bc08592050492199a085d0f5002e192c06b828701de042c8518b0d01320a0c016824701aa00ac00d8397085e09540a08431125a21e40e688428863023c04980910da214342ca8dcb1b4e10c46b9450d811e024c0488daf1b4235b4218c2850f52214a217c01701de0a0c06b802d048e3e4c4dc8db30b2a3782085c01701de0a0c049809121ea0e14085428785c203ba141c09301220a0c3f892448507095c12d82e90b12190c85180d701aa024c048836f072e3e4c21740ef802e428c049809121ea0a1c8c680ef05060db431f91c1085f46cc4e14283a31a02641b880d701aa0e5c29880d7005a091c0478093121a23a445889b90cba0bc49ff820104b24c3c39f874b064a165477e8e5284d738e473a40ef802e10c4143850d01ae00b412390a301aa0254042802b012602440b080ef085e22a4332826b1baa375c6e28d971b62360423282a903d606ac3f7426ba7fa005c8518577012a0214049809105960a0c1358d951b9a35fc2e181ab08ca4d62332c095011e021404980911abe35946b18d591ac235746ab81eb08ca06ac8f6442f811e199421786d19ac616546ae46659baa16546d8442fa7fa02540428093012209ac2ca8daf1b76364c6be828305421194478426ba7fa025404980911bfa372c6cc8db91b0e0aa40f582830356043c456826b1d6e1cbc217870902e5143606b802d050e091c87a8371002e023c04980990a1a0e1447a88bd125a0bc432e843104c2224c100830b0e7e1d2c19285951b96358c1418dd48a1b0a1c87a80d701aa024c048839702170db4085863f238226e2143d0f5002e035c06a86650cce10c428682871fae0e5a143c385126e224c7c9824b050d199e04980910b8e0db2332c0170ac643d406b80d507320e5c3339182850f023c04982870cca356c1408d608ccb0a0c1428da48217035c00b90a301b2185c01682470e3e165408545319f26032c00d82590106109c2c6450d849a4812218c08f0126468200bc0d70196006c0168017086214c40418665048e02644748409109600ac00d90d3110a0504095850c8ccb14c44d48093272e19922e3c63f1f3114c600d80cb09c6020a286c08f012239cc7388e750b2a1c742e387a70e4d10c699380950126508c2f1864327290efe0498091071e3a1200bc01702df) (ReplayFast.packedGroup 6 0x2036714880d1c2603ec0db8e150112068405b8e1900ce06f471082af037e38ac6b58d55082626326b5c0b71c32019c714880d1c2603ec22f81b71c2a02240d081bd1c420abc80d9019019e35ac04180531c4635b620590ae9ad738a44068e13036e385404481a1016e386403380fb037a388415781bf1c5610244c6480d9c5203ec22f80b71c32019c0d08d6b1c4206e470a80891ada203480d901912aa0fda406c0b71c320a8c70e8e2908be03ec874880c9adb02dc4888e189ad738a422f80fb016e38641578911047120364068d549acf3fcc03d4d65899a384a6b0c1bd1ab3059c70941ad856206b2422c0b71c3206840df81c11c263d24710424b883a358205bcd5f016e06840b380f31c26387c0de81b7037e092c1278e211c2a38ac7168e171c3a0a94044803f099a389420a846b133502de70f82531ab202dc37b81a1037a06e4709911f02a902de36a80b71abd16ae15382d2816f38b46ad8d6501c203d403d9053082a385c71288450b5638bc26680b71c2535964748e171ab633d46aa803f063e03d403a86d50dee35641a3c1bd03720d1c70945578aae38826b1c41d01ee3586230899a9abb133471240b79aba02dc0b38d5f99ea35526aeccf51aaa059c6ac4d5b95c6387205bccf5038238ac23781b91c2a355407980b71ff50d1e1a38e149ab335540798e2115c638743eb873911d21b648298e1695c7093c70f40b79aaa02dc15982a71c4238740de81b91c26447c0b382491c2e1cb601f872c816b01c400b80e722720b0c15c8e1b1c32387404581eb15c603d48f680b5083a38a22fec2b108b611e423985fd1c5638a4713841d01ee1714293848a9aaf03dc4cd4235882a165411a4d2f84a21f0470e4cf584a6387a63cc4090836101c1d98e2295c7005c2ca85931c4a415c71747a39c5e118c07e858f053e13347098065036208e470c82bd1c3645e43d185fd0d1a28d211cc1b100ca0c8454d901b20161c8400882389537002c0068d70946b131471549b39c260cec710428185420a021cfc39f202926a60b389a182c2384a4c9c2c31a0e00c408f89930c8e4ccc3368246932700c416185a30aae091a4c6c46120b9262e035810301cd261e7fa910c92ff387c19a8e1292ab1044716492d87ea24462ca8e2c921b00fc47cc0f700f123d61528e2091e33874406c25b1c3d1f3607e848a8f830304716428185020b3a3c3c3351c3d0f0623a83c08aaf0cbc70f40c58116384200ac0150aad02d605a85930e3a1c9c3aa87870ba203147134787a14a1cf62318e2883cb164c0f285f98116022470d83631c29079615180670fde1bcc80981e503d61e8c13f8e1b0bf20d8c2e4835f24ed06b62c9873d101903160628e29018238943c381ad0f8238820d6c1b5035a38ac27f8e148f0f0eec23984470b92121c85287a30f0d1f0671480c11c4a0a8c3e08e15035606bc70984d31c551f062c980c509fe38ac1b18e1b0e3a1c9c3c487550916149c2fe473d800600347f845c5811a117483840c1854e03f406082cf0b22117c2e287cd27ad171615380fd01820b3c2c884110f8217ac2e240c18822117c060873c91bf387415380fd082647dc70c88df11d3092c70f48df9c3a104c22f80fd1c2e00fc03c86df01831e2406048bd823238540d788a5899238aa449c1a327063852445c3171f8a016c0a146958d22194c34a487f85c2417a43cc4cb0982191a43ac84504cd21a67af8c1a90bb310c55e8131173521663948a4c90a7214c42c8a79025e29c242cc12b025a2c12429c9ed139a04c44f2484b8d5a5002421c51f08a120de7518dde904b13340b28d16904301540a4480d856241c23f8c43105351f7e3ef85930b2a35323efcd2f0b22349a3ead045090d1f4e1da83ec855b0ab489e47a98cc21e9e2ff8ea48f3f3fe43b6877980260fca3bbc36d03720d9a397c27705311ca6940936b1535199e32185d706d919961708201100112de2478fb909d911262f583c927350d6e2a6828301cd0d5e2f58b26852f138422485210cc6137414b940906ae322c52092f3039e2b3a1abc6b30c3617fc2f6835b06ae28dc6428c790cb2123c34787f90f1a12ac09692f315890d5e359861b0bfe17b41ab8a3b146a1964247868f0ff21e343cb84ab09de062497989d286af1acc34083570d1e196432d8bf306a2076c61843578d661fe43c681cf03b60d5c6158ab125d23d3c5c6435786ae4bcc56192e915190d6e6368a33039e4bcc56042979f2e1acc30d86032092188c332829706b606ec99b435b89c21acc30d90490c460f1c22485ff0bda1484a0484b70cc640a47948681037e137433387290eee1de4347872f18da076c1ad8c288ef3322c0ed835b186d1dde3bb8c8b192e19745fc835103b630da3bbc6590cb647d45f9472f8ff21e341f88c790962076c0978c2b06ae2e82394ca3b1466290451a86590d1e1c7e4c583f0896f144425b45558bd62c52224c6b30c46155422481030e03014c04144498d66186c82486230bfe131422485550e3e1ca420a84110e5e07040dd8def1b3a13743338dbd0b2a0abc19091dd0dfe1c047f687711e2608e46e780150bb20fe42328e068e5f1acc30d86230aaa0a5c30190490cca4cda38fc4c9098a112438f84150822362a38fc4c9098a112438f84131b1d1ca633286b30c36188c26284490aaa0a5c38f84130e52)))) (q (q (ReplayFast.packedGroup 6 0xaa40838d070366118480580891536385470c811f0e0d001e0ac8f850db610946aa80071c3202e470e8421046e388a05cc02b016e41ea003c4251aaa05647c286db0dfe3fb420482a909ee001c70e80b90679001e20482a9000e01e227bc8fb000f001c1184159802a384c26a8158816b02d47174159802a384c0838158867b005470980650552041c27b82b9056a388470d81b101160cf4361901a89ef005470982a9020e009401580b701ce262c0748e291aaa059c0d28153200e3e1400186db036e01da26ac1b314690fd65718e18867b1bec0ac42cd88f211cc71584eb1c4d08de8778e2c835b0c841184015802a06b471782c1058e046480741ad802a06b470e811905720ad480741ad9aba06b470c82371aaa018c08c8e15002a0b0c71080f9117a0224154846d0de61cec1cd80f90b5508de00a81ad1c320b0c15e8e1b1c420e6c07c82cd049a385a0d6c0f9099238ac23788bd00ce046470a80890552211208ec1ad1c5902d605a8e2c802b357408e8e2f0056009405b801501ce03a42ab8e190232385404482a90b3211b40d190fb1021047608c811d0236341c11b833d0cce191a19ec3f5002a02dc08c811b11ea388411b84f71c4e00ac01280e701d238541548107067a0e5c1cc82db1c3a0b4c39b870523be135471544f78bb20db211bc3f50056009405b801501ce03a447a8e210aae386408e811b02320aa40198d0726ee163c86d8e251c5a1754713892d088e13dc9e58e29063e117c2088487203e08da2eac02b004a02dc00a80e701d2155c70c81191c2a0aa40838465114a019c04481af0ba90fd60158025016e005407380e911ea38842ab8e1900ce046470a8089023a046c15481070066341c34e869f0c8e38ac0d783f51c4e119c2eac0c90e12477a1fac5d51259005636188f51c42005470f83311125005622d85571c32019c08c8e1501120aa400e80c90de6406c3848fed20321fbc717898308e638947148599002a116c06983f50f9625524c1c1191c2a0224154845b0aae386403380c90e121fbc717901b2032034c083801d1c4e477c71584791c4a38a42cc83af20ca0fd44aacd550812020a3f7c10708fa11dc3f7492d888e144428248f582320dc408d8368908b406c80c84cd1c4a1664408ca3107f120362c98e2c8aaf1e1c08e811b0062341c12385571c4a1c1e2d285ad0c8d155e08e811b0062091c08c8e150552155c361c0fb1c51155e67a8d551a0e10d4717846d0b1e0224716841511261b0a154c29f0e0e203471780310552155c2ff82468aaf0aa45718e1d054a155a406c80d05511c1e15487071c5e20361538d5a8fdf38ac8ef8e268e1720340ac470785520a7c08380310e0e11ec23e84771c5238947158e270e16091c18f89550fde384c4c1880d9f0e26223f7c03105520a7c385824702320cec8f4470b8e0e11ec71284771c4e0ebc23e8e2b1c520aa4063810700660074012802b1a0e163c716841107ea1da43828fcf23be10d40908e148e0f00ac14f8025016e039c1548033003a00c46838fcf093e10d4123861705d60e3c47a8e1c886b168c9d242a9853e00940158031016e386415182a91c3a386c38384350ed609f221ace190552386c1578e2106c600cc0158025003a3f3c1588e2f0062341c2eb84351c56127c93984d5024510d670c82a91c360ac471785d91c4e17241578e2106c63854063810709d6477c385877b08691c1e70c82b11c5e11dc713847b1c4a0ebc23e8e2b1c520aa470d82af1c42031c08383631c2a477c383901912aa24b2267c5211a0e382c8138e15020e046c24f84cd099e389432384130fde389c40889888fdf409c0198e0b0fde38744068e2f0562093c70c480d88ee17548bb47ef854e0a847178e931c351df60da8893066238823afc7890f991c9e0d4898c8bfb164c15882330e4e1e243aa85fc8e471f6c71543ad854603e423d81a500ce1094391858f080e241426283a90766389c7158e2322e61d7c1d64723854603e40d281e704661c8c7f6877d098a38ac23091db0aa203140468e1b1c4e17647c684e90a590eb60258e2c868f022c83f428d8eda0fca05bc28d1aaa02dc2048e29019e020c0298e23082e38b2146c0b71c5206de20e8e2c816f38a405b84611c5620340d0c4c51c4902de4228d55101a38942128e291ac238840e08e2b0aa203ec1a381b7016e38640d080cf22da020c70b805303ce388c3f782b11c5e38b41d6828c9ac338a407d8347101a38946b280b71c3238a407d81b703420abc80241b79c5203ec05b8e19011202f470a81b70372384c11c8e20908b38a407d80b71c3221140448003001638540db81b91c2638840b38f3721c1211671480fb068e02dc70c81a1108a41c471582af1c42358403d8d6b8dbe359e3c487da868f163c4068e25068e35542128d66875b203471283bb016e386415782a91c42386c0dc81c11d250a3671480b71c32019c0d080e11c4e0eb424287830f021dfc3b187750f62012c21982a90546385c2e48e1b1c3a07bc146827c9acf203471280e3019e101c0108082868f163c4068e250342038c1a38d71080e24141d98e271c4602346b54347816e3864157822f1c4235846b383469ae3163c4068e25016e38640d080e301c210847168e23035a0104717899b011602340448e1b1c4e38542ec81b91096185a6b5c0411335) (ReplayFast.packedGroup 6 0x2dc3c38160800b08cc7128005016a11e40608e2a816b08cc71281e51aaa001411c8e13036238840d080b7035638540488071036638ac7bd80b4800b38a40d082331c4a01c408e80051c320a8c0f28d5501f2001c05b80c51c3605cc71180410832092c4cd86d5011a00347ff8e27046211cc18f9139048238820b9c0c51c36024c71481a104663894038811d000a386415181e51aaa03e403180b7076605cc80d808d1c4e11cc89c80e71c420b0471787a3000a3864406870c82e7031470d80931c5208cc7128071023a02dc1298173080e44e40738e2105821e8a0b9c72103ca3554031811d01f206840028e19054608cc71284731c4e0234376870508f238ac8b9873505a60e6407280c51c3602dc0f58e2104da1a2c1cb831f06c608c470a8011059a05ca136c11d000a386415180f903ca355403181a1046638942398e27011a1bd43aa847b1c5e404c13f80e5018a386c68385fb0b921304265940483d704740028e19054603e40f28d5500c608cc71284731c4e11e471591730e6a1f5a062ce29034208cc712811d000a386415181e51aaa03e4031808b03d603148bc901b0b1e1cc436c824b1c460ecc1298905219e389c1378e2e84a707946aa8e290db2092c711823308423892125c041083223e2120c321134106860d08e2b08c238a20d0c233034108e66ae82339c5204740028e19054607946aa80f90826117c48886be820f018c835407989f20612002c11d059207946aa8005058a38bc714807911be389203cc233000a047471482bd1c3603e40f28d551c5a107403c82411c2e24140834233800a0b14717811d1c52118c15e8e1b01160b0c710829f01ae01bc07c81e51aaa102403c8e1703da1f047128e2d146a07946aa8063000e06d412587b100721dfc11c4079807e01e436e873b0501041e0f6811d03ca355400282bd1c360b14717829f01ca035c03780071c4e174408390ef1c46017c01b83b3077238942f284150b22090464a4005800a38a2060c2331c3d0016037811d059207946aa80b71c5a005c20e80e7055a094c71280c11c5e09b423e8477048e38ac713831f055225fc3858989000a1dc436f81ae855b38b415684051c490ab62c781e51aaa107408e80c11c5e11f423b8e2b1c4e419411ad0190f061f6a119c77d0366384a08ec11d1c3906be20988f8823b38b41fa811d002e02dc2c985951c5e389415d8cdc823b07946aa811d00de01c43618e191c4a105470f82551c2e079c01f80790daa1d9c7ff8233018e0fda08ec2351c5e005c05b81af055a38642d9811d20e6039c70d86c30572022c38e8e210e42131439e91711c550ab60d78017016e41bc2028e250492385c36182ac835f06bc1fa42ad83ca355420a803f08b60caa0d7c2351c5e07946aa80b7056204748398e1b0d861c747ff86d5035e389423682ac835f07946aa8c7903ca355403c80411c460ecc2108406823b0ac40f28d5508b61b0c1568e2508f211cc7148e2b1c4e10742e285fd035e06d40f58e15023a3882156c4150d7d08d600b81e51aaa02dc15d8e2901ce03ec20e845b08f611dc7128e2720ca1dbc3b88fed0dbe240c01f8e17049238640f28d55000e02dc11a807b063e26a211cc03707660eec7118e27046f105c8a741e591e238a411b8e2d03ca384c1568d5d0546117c20885950f9a1e0c80c8721214d079615180f91c5a06940f28e2508be104462b41e5834a0a8c0338e2d01f208e419e86f30e761f5c7108e1f03ca096471783ad1c2d0cf62308a348473023471380891c2a022c70d80bf054603e421289050b1e08e41b18e20855b1544452426d9c5e11f4715806901f6116c0f681f51c2e386c15081a9068d094e70e80f908f611cc7178e2704a607b40fa8e1704da386a129c4731c4e11e4715847b1c5e091c1548d5f083a094a154c1b3036a26ca129c063011a0a9c22d9278823f15942c54107816e01bc4ca8e1b0dba1cec36a875d00c6005c073906f058a0b0c70e8e2f1c4203e423490f90b560ddc15640159e6a3862003c0071c4a005405cc45f1c51005636180b91c32001c71280151c260aa40d28158817302e415e8e1b01160aa415b8e1d01f200547098065058638840d8901b0df6041c7fc87d127ba094c6aa40b981723854090811f002a384c15481070062341c36184d51c5e10d419e8247063e402c0d889931c41135671484d51aaa001c7128ae311bd13560038d2f1c490cf605c8e1500660cf20acc91102b10cf6045808d1c36389c23b85d90306111a0acd0fb15da0fe205cc02b004a00540b68033003a3f3c19e40079a0e02e40038e190b5a16949344007802a384c26a80330056009400e80151c26001c1908e21055202e42c781591f9e38a407d80c51c360d8c19ec49f024508de67a8e1882b302e4019801d004a00ac0188d070e7a38bc2d385a124e502e67148a3501f600cc05c8407002a384c0d9846102b210946aa4159806602e42038409002a384c154810702b205547fc8f85000621520acc0151ab104761b18e1a8173001c18f80151c260aa4083801d00620394069845b08f211cc23d82471c56389c7148e2f1c3206cc04680fb1ff202e404181671aa902e62048425023a3552003c0151c260aa4083800708b611e42398e2b1c4e38a40d9808d01f6402a003ce29146a03ec0198007080e163c24f80151c26)) (q (ReplayFast.packedGroup 6 0x237e52589e10262283a45ec1231df51f3e7618ebf1d2e1f3c6ca48a59472179c51e48938bce31ca43acc3f0bde3102431d26f18a50aae15782ab1dbd1cc63988c5315d2073452c42f38c020bca2a4c54922c9215694f8cce8ccf196433346d188221b422e7c64d0b9d211604593fa80f703d403d483384d6434a013c577004d1e9620887a488cb11949004811883a2432406c6b927a11fbe22f8d6c857b1ab415e42538cda094a3f3c51b269107ce0f993de8faf03ac9f147d180764fb23e6c66d205d008e01780228f97143c88847c1810e4f820e2c39103891ec603593c28f4711d49c847879fa248f23bec47d22ad1dc692791948edf007480840238036008a3b2c51126e11d7632793748eab1ab4973473d8142492a39dc87504c90afe02d8fba835706ac9f341e580da024c0f7811100b600dc15f81bd22060d7c0f28ff680f306ec089819500f11cde27f8f7e8e6b0b042ec91028c7b18f47a34733827604d477d47318e62073c0ed8aba8e63496c516472d8b763252376c49b28311b767ec8b990dba1bb45e244ed89da10ac42144378d6610da372c50f0dc910de3248f6d086d1c8e1f283d90b0e19042b493f5224a4b02390c74f064910de7ec8b990dba10dc5e2471d86ca48a47e7470b8d723eba383c51326011c162f6861e848b09140ff46ff891e4664277812527151bd61ee92468de7192c7b546ed83b62832372c02922211b7696486b70c3613845eb85210bda1b7435b88e111c6150456b83888dbb1af45ec46c387ca46fa35fc2c31eb20d9a34ecea902ce37aa345c5e723f5199e2b085ef0b39113e0d4844e888731140988abe800f4244221800701cd189e2b288410b6d184602e86108c1f09ec0ff45fd9d36059c6d942c38586091a2fdc1b9072d17e62f38b428bcb06248cc45d5893645222e8c78d1f521f622d5c45f090d169e02383cb0eca026a2d2c0cd0c824b2a16dd08d0bc5067e23e81c10b4e066c04885ab033e044c2e885a50baa193c32682db27b204122eac5a7225216aa2e8c5a703361484907869f038217440bd90288ba31a7c1b8852109be0b449598fdb12b916ae2d3819b202a05ec0bb819f1e5216ac00c84d91066051a2e2c45f21d116b60d281de8b57169c0cd817b1e5216940cf81771b5a193c32693d92819169e28985191e51169634f81c11ef602440cd919b0a2640a22ccc64306020bfc97e458b846615d47d0801f0281120624085251f49155e1c3884b071114be1ee858c89f316ec32a9022847311d411c44f7803e00c40a144d5827204cc77d44cf8c4e19e223cc4590a22111c229447388ce458a0d7c1af08be3d52234c19b00aa066220fcfc713110fd608b886287c741f49bb83668773044c0c243ad8d0a46aa1cfc6690d5a1a8a1bbc5e308960a6a1a3c44121750d062b980cc82e3011c076818b0dca05c219ec27703d10cde28d8876865b1adc7b5432b8d6e254a169d10900be42f2166c21925350af630086a285771ab416c860e855b4ef479d912307c64982154d30f1f664a5a145c60521590a0617d831a84df0f9c20f426d88024a12129c56d080616ba120c21727e508e61da8446846700cc010814083eb07b4568812b175d07b6096812f152107ae04a806f058a4be20f2c5710f5506de28890d683630a2c399830a835b3ef41ba87ed11661d6c2f681a1a6260e720b9c277272d05662f58b6a82af09dc2f1411d806e15cc13d80cd8882178a062c223027e0c6a061c0371eba0f549fa40b98d0a114205bc51d01560f9c22b40b58ce20d0201cc21b2409005602790ca802303ec86440078a8e44ba002c0051c322b8c0f28010800b387c00382af1c420ac471780051c520a8c70e80b51c2607946aa816701d2005470b90530dbe1e24716841d00720e7c3914039800e02d470981e51aaa059c00280e9002a385c82986d50dee030c18f8156802b001c15182551c3900460828004800f001c71480b9067a3892006c2f70635001e05a8e1303ca35540b380070bf202d47098005034a03a40f28d5500c63aca003c0b51c26001407481e51aaa38840d88167002a356c00280e903ca355403180b51c2638840d8800d20361c8437d80071c320c840d6801123a9001e06280b51c2638840d881e51aaa018c00280e9001a1ec436a811d1c4602dc01c803f1c2e07b400280d1019a032c0f28d55000e091c2c7803727020ecc7138e250fce38b205bc0c5016a384c71081b103ca3554031800501d2003400380b713523fa208ec1e51aaa01040ac400d818a388405a8e130006003408e8e1702b21b547ff81ad11d238620acc00501d207946aa8007016e26a403a411d83ca355400580b51c26001407481670e59031605a8e131c4206c400280e9019a07946aa8007063e031470c811d011602340058e1b1c4e07d40ac8e231bce385c0b3815382a63fcc8294159823a002c001831f016a384c0d8800501d207946aa8e290832059c8bf8076823b02d470981b1000a03a40f28d5500c61ec436a8e29023a092c711411d816a384c0d881e51aaa001407480cd0196001c6838e1f065a0cdc08e8e17007e06dc4cd411d83da261a062c0b5045a485a060c5510a5d02d605a83f51c5207946aa84cd09923894715845f035203041578e1f099e388205acd5d1c3a02d470c88a5054611ac0d480c1800a03a40ac40b5800e) (q (ReplayFast.packedGroup 6 0x14ec32786ad1eda20b440e85eb14ee075459e481d8c9e1ab47b686890a2220b404c842f103a208c3c685e718fe03bc452482380321d5435687e31ebe472c411854b03aa1dac64286070c4120762f3881c905b320c413c1d5158d208e35691cd25b22fca40ec6ad1e9e10bc565453b8a764b2240bc64f0659204e098812d1401203e094910a901350242f4843690074c9c5f8475d8bd62c0a377cc910dd717ac5a246d18b72224a354c0af216606742158a828cfb1b442fcc5eb0bf118f636e8acb25da32622dcc6ad0c0249f22dacf03251515e628f8968853702bc14d45338bce3262217c601085d149600c85650882178c13d852505a628c2292c019088215942f1827b08e23e5c1f483d7283912361f3811c88e300649658183229211041b182db0bc23dec0508804885b09dc91b815687e72fe499e8b46867f11f4842411d80324b2c0c1811c840704a43234153860a0bdc0a0415183aa28da094c019211903d600c8b3281bb006410693430ae228d206dc0f502a501c600c8139265101be1d583ca80333f6400c406d80e20c6a035c151036a241a030c50f22b100963428620803301ac26f86a90032080c0128061107e195433c87e11ec619cc094806f00da036c09287b3105a03741ae847105fa3ab41a4884d06e21a4a06ec06105ee037418d40db825201ac03084db104e00641018025107e195433c87e30f1a036c8cc928b105a204c437817b069a0bdc4cf406180d6137c4b08060864f117c1f942d1811a022474c420380d6138c03580611006211a094c06b00c2137c35481d500d6137c354806103b6202206ec21f042e20ec2f5880e80d7006403583590c9e080c19684e680e3191425e406b80c2208c4b084d905a201ac4ac88bf10464d8449f406b803222fc41182d100e201b433e91f309ba23dc49f917b025e1d1c3c89199128a138424d8128804b0b44038806f004a01ac95990c50cc2252c2da856b01b90ac6178865b06ea4a5c3fc87fb1f9a1d3c81e832683bb085c88c406b804a138c3368eaf23de15ac03540258b1e01c403785b30bda47fc0ee8eaf2132148435e85e7004907768ff806f00e216cc2f6842d1d5e42644d585210d790726100903681bb179c4ab406b937e179c4d2402580e201bc4e28ed91375006640e8019004a209a00cc81d0dd6211c00c85330d51006600c93d500da01bc31e833f103a1d74409401980c20cfc40e81dd0392204c40b8f5f0fc61f843c68f630e96006409293848033207440b80190812018406e80db00e201ac25591990c5e20b4437884d072e484c94b852506ea3e446ee82b10dde3c5a19fc81d00321bac030885f09be0c1c23884a500e201bc036884710ca123429085790ca6195c32a884d102e20fc19f93d50d3e16e22bcc6790fc61f843c687971ec6223c426886f105a123c276c3f1078e13b2246c07100da20dc26b9099102e123424d865705e240dc7af882d04021f8c95487d9078e15e4475488f80de01b47ed921306e20cfc40b485f903a1bac9458846906f01c4037806d0c7a455240ec0610032200e26f89608a67137c00c402589b600663758061103a0f1c42f8019106e48fc0e688228033139c49f8803024a4acc16880250032050c44787e30f1a46642998944911f0b447af88f70ce247c242fc803024a1bac95988bf04064a2c49f420385a213641014837827a4fd43228318903b207440193d500da01bc31e8025104620dc25d875d274120de036806b106d2076036806b1006207449f84bb1bbe3a8c411481d9006049437592b305a223dc32b9252900701b40358d6f10451bae49484e301ba036c7c9839700c23e4c038806f05a223dc4ae83750d661bac340866127e22542094d31d02511bae037806d280d018603089390d5a1bac49185eb25ae223a375c90f00e201ac74341d9a40e19048a4406196f2217c35480610a42148c88e891880c3243c27189330d52194c33c87eb0f5e2074168880300c23f6c35e8f950566154c0d381d90dd5217e42f890f09c624cc329807100d6136c33c881d12261f8c096878d09620f1c2144b7989be243a5b7c27b06d92dae02e932295db09dc8a0836b0c72190c17e81c10d121fdc8854ae9892a3d822abc5571c1e3bcc7a946d1991e17a459f45579e1e1b44701439f872a212a1c3c557070e0e7a571c38f05792afe0198025121a426c9f94a9b8d06186a1d3c683074d1e7e90283ec851b1e7c007828c88db021c0468e3a87ef11b41fb4a599eba12f2521c7ab275d28d63238a318946128401b48bd8c8222f2506c15708ee442a4d9c29127fd26a6210890484eb15cc13a85de846f03f411b49a1812645824cdc64d217126567af8f65252d052e0bf85470295264e79889c91ddd0a1e14393b2931b3f3c4cf498b8ad621e23b2c3d10ec901d67c381aa807b00f4079816900e9260e04580871c9125fe35b851712ab188c22a81010e81254e3569180922309dc4bd490d869a3f122d8c63f0c8616c23a0c4550e821142481cb7916dd23ee1f2924683ff15cc0ff46938cb2148c34948f9a31e46622a4c6690766152420348e191c21f8a360c6290d81074e0e98ffc90b300e461e47298e52216456d812b177123d60ae812291e330ac2e08c4891d3179c36e48e38416086401b41f583ea290c0988a0491c31e348cc48df91be5044096812b176d) (ReplayFast.packedGroup 6 0x1b9426d8ca68dcb16ec0288653095a21ea1dec68b0b76014437284db03b6291c4ee8a0b04820ef24eed2ed13ba17ac2f389f51746299a372c68b0b760dfc02886e509b630fa372c0510b760dfc51585bb06fe01449b086e4900f44747b18371100d23c65358cbb26c223c25d1c2e104ee46e25b2c5eb166123c65ea82410bd62dda43dcbc3048217ac5b246e58bd62e5c1208b308d1701442dd85c106fe30c464281db147516c6164921a8b5f09dc1b8836689a3005c1d1c76b0c450dfe1bf83a2877b17ac4fa43a78926135a1c5cc930b7e33aa1a7c609080a16ba1a5c0cf01a61532191c5ff0c3509b6139829483430e2c1c680e680fb04fc63c40518cde005c12187cd00fa0d3c174834b22ea097c191805111260d1426883a7212901f613683bd00fa16c45d181a103b633d22d8c26d00fa0ef4121801710f633443298fbd0fc23d8c2d885ed0c121a441b882fd2436502c0af895c8b6319bc12185b3080a16c42668349071a1adc00b8918834328042e08a0880fb4cc4183807d03424a64183807d034209b42cb868b0ca617b435e8521225623c495684d909a730a42e08c3c834309b4345866f04861e9c3398c2d034216c42d984d309ce13341a483711fb6148c37288f08b8f194c2918f948b2f28a42e08a20834309b46168fbd0fc23d8c33985ed0d7a167c29088f10b8e139a03ec26d00fa165c0d08fbd0fda1d6c35b8bdb06e24d42683c2c90c392f6e12185b10b66101435b80172816057c48cc95d0c39165e03e826d048619bc00b85ed0c1206844598371243625740af91f4834330dc26c9361199d01f6337824300fa16c42d989191f7a1fb43ad84cd06920dc40d044d38a42134c2cb407d84da090c3e6866f0ce6005c2f686090c162464459837105fa502c0ae815f01ce257426884e70c9a255c03e8261057e09ba268c64109a24e8a48cc26d1916076c61b4607857e12f22e3c2430cde1e9c37243ff80be4a8a136c66f0486100413683ff25c2171c303860b077a24643be801701ce02044ae842904c2435405381048efb14f42a3877c92332f6c320824307fe100400b8e7b246624644ae807f04c2017c2144cf5a6aa2e521ffc60907fe16ca5d1cba30b822f0266ecb9f0b822eca668cbad0b822f421dec34d077930b662785c11859322e66d85c11915333e63b85c1196930de53285c114811a2e61b85c118bd15fe345876e895b04bc33c92c3205a1f8c2bf862f095931fe9568fe1179604944864c79826e00da62bc4a5060e47449454bd986e238323b7d105165d0ef67c1821d0482193c17e80170cde090c1a2876f01ea25641de93a286970bd41a58bd918a704441a24bdb84864afa5ecc88f1ccd2f5e6578bcb25da2bba3e9c8a7235a485402f87d286ab0d549c282f71f16083410e8e7f0c9e0fd4497895709aa15ac09b8bd6925f0fd4497449d893a255a5ebc2f71f160d5410e8f8f270a2f160898142977310fc05c4bb78bda08041544baf8382267a5ccc5ff22a5229629182f127721fd445287f88bcb17948c34b798bd62d1a5b5cac7166730bc558c1cd14712a0e5218bf094b302bc28f819a9487179c5fa43a58d760e92354c51f0d5128d62f6825294630bf40dd8368938b4a341a449bf8d5a188a4ddc2ed0c4126ae2f58b40844717ac4f542158d5a266c10a42118926255a091c12304de00da036c4bd00da126424b8223042200da4d0c2a11dbd077617b81dc914b3f342be830a8ddb17a44f546d1847e47aa367c1bd09ad16d6131825f0206020a2a1d383033113de0dc8198842b08547f184f68a73204c99544f7842a14e4273431b89ee0c6a1c3c755070d14fe2da8ba4886f47342a0853e85e70b844534215842a31bc2f586d1167108561798215185e50241dac5e718650bce10a8c3505e62e341da92ed15610bce10a8c35185e1ab43278f6d0d1214446158ab106ae09045108bdb1ebe1b3c07742159342150c29d86ad042a151428882f30dd908564d585e7264e5024452843718fe08545fa49ab990626960ed8a389343334c2a14019803229624c6c0191341261e00c8a30917b006445e49698032290a15fc019057d238e00c88e292c300644c6473380321cca003c019000d1c8e00c87228e3b006438e495d803241e216dc01905b5166600c85988503006414043f580320fd24acc0191df5255e00c934a89ab006426a428b80320a2a1c3c019070d254600c898681870064061494b803250824a2c019283d24fe00c935a92730064a0e49338032448a1adc01906b524a600c927292470064a0a491980324fba489c019245d0e2600c8388855b0064156490f80324e7a47bc019265923ae00c9366917f00647f7438180320e0229fc0190a7d0bee00c82fa91270064977488f80324d0a437c0191f9d219600c911290bf00648a2484d803241ca423c019227120fe00c91668ed700643b5483b8032426a41bc0191ef5207600c8f7c81cf00640734037803200da31ec0191eb9150e40e854319220ed42f585e7168a16e431e45438032207433485430eaa1ab441683b50bd6179c31e860123120af41c980e70c420b9c2e6ca7725da2c0a1dac0190cd2150c3aa86ad1eda493c28f86390c6a4e542e680e7014a334422a83b5088e0fb415e896d06c62daa416cba510474d8451c481d8d5a193c29d8f6d105a20742178532903b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c6ff4403886e2bc4597922b086e086410582cf05c24cc4028867306ba2fe420187cd049a4d346f284151e4d2fe6249866d0c9a005c437843521b62d840678bcd128a31a481483a6965f0b84028867314ff0a741ae804d04cd10de21b876f8d860b3a21bc01714fe10dc57885c114fe014462b86570cf21fb43ad876f21c61adc4ca88a30bda341a53fc1c314fe205c57885c1260e3c6c3b74a7f859e136457893310b822fe45978b6314fd2fe602885c118ae2fe492e8289206d2fe602885c118ae2fe462f923519152fe632b86790fda1d6c451876e95e3473c1674a438e7e1d2c7c842cf859e3cec00b9205237e017c2b1864b0cda23561a189288e0b17a436e46fd98e617a459c45f3a06e1b722d9c3d7088e25fa1aac375132a0d547ed42cfa6620b3a1aac5f30b2d0b3e167864f06aa19cc00b821705c20a740268261047e0bdc006805507ea10d42d945979ebe1fb43ad899508de228c269c1a920390b3e1678ccf19a230dc269805107e6306a269c0510b822fe41f9c65705e24692167c3550b2e1bf41678fbd0fc63f343f0874b148a2ecc8ba873909a50b3e37e82e122ea0b3c5ca870513290b3e7de87ed0eb61f843a58f630fc63f3413f83f3242645ec16746fd80a20b843298673170a28645ff812f2586080414e804d04ce45d41ae459786aa17047de87e30fc23f343a586fd0b2e3374519917518521ce67d881632299165e37e867305c245d42cb89950bda16ce30e86b709cd165e2cb8cf5025e16ca37ec5c100a2290a167c99508de228c0d480f9054e0b3c39c86fb0dfa236446a90128dfb3ec472e914c87e73ef43f18fcd113e2adc81b8201114d0d561f9801718e20d5437e8b2f13e62d7c472c1cd14fd1bf632785e9161a316c53081cd15e10fce37e8cd121c601442e083f28dfb1bf42c788e518e231e2472c37111ca22ca638c5c10bf11bf663f858f0bf22e9463886fc98ff163c2e08c7118f34c7c37ec0510ca6315c178902d0ede1bf41ba8163120d31c635c90348dfb3ef43f0874b1ec61f8c7e682f1206e0c343b79297242645347c881b31cba1bf48f34c57963a17a460b45b385e23a0a202c609080a16ca616c6ad25ad20ee00b883a969f2ce42df8b4e97b743fc0a149dd814e1152028c9dd00a1269635689a495af2b5c073490d8662099a303ccbf0b1915a62f788b289bf087c9f943d99e76088401b40dd8ace15a403e405181ba137c028434f992a17a45a0415b87b2192c00b85870c8218ec303405181ba1adc96b80dd00a219cc2db834f1e761adc00b92990c4625fc9d48a4705d611dc4869109051609540ad81a1274d0d3e8df83d7240a1adc3119017064646fc02f86710ac60d3c3258017117e3dd44bf45998c96159495c40dd80a2166406e42b584fa0ad49134b739266161a383cfdf095116661ee928f0a5e42f49d492471082159c5648ab11086005c15686410b32192c5b98e7b1cbe1c1a5b9cf8d098a05e2564c45308f2116423b9120956302c480b93928a9b060c2a64a57957207340ea8a5692572b2463892ed174d243600b868a90bf214c2f490428d1700dc499834387ae161a189c0170b1a0f5c42f40dd81ba19cc02885b7002e139c1f2851b1d3e19c42c68587217a4ec402d83131266057473d85210d160d0c1b8882d9fb6278a383c6711f011a2e0ae86710686454c978883681bb19cc028856324ae139a028c01701ba1adc028866b21a220ec256c66b072a1504352405180a2136406e40f598be30f45148b950d7a4ab429087071891014606e84df095a037400b8671156201442df8c9318de1a2c327834d05ea243455f812501ea24ac5b98c7a8d1716fc4164051956219c402884ad01ba005c6758caf0ca61a2c327834d05ea2afc18b8a5f111e31fc6628b73a3b2437a345c68b17952ac6028837f095a299c5b985bf15622b1a5b9c05106fe12b45338aef039a297a533cc590b7e30ba256c5c100a216ec64b865318e2037435b8a670a3212b486b8ba6895b01442e085bb095a28ea533c5c100a216ec6388ac925da2e9c12089aa948f1adc94c92d112fd03764ee80dc93eb17a467349dd8d5a005c4d2c39f119f1d5441dc95d0c451b967d092b8877b17ac2f38b7281bb0ef441d86e50b7e320c26d80dc911740a430d487b92ba098241dc0dd10761b942df83bd09b6269241dc0dd0dca16fc1de837f09b630ba3d9c2e1100103761de801705fa037466d8ca514aa1ecc5e0864f069a3e0c9c28241107608741068125111625a4495887b19811ece9b08ca481bb0bf43728655077a005c06e8a65196a4d8433c8bd10fc6193c1a68f83048220ec3c6821d041a222c57a80ef12d221ec66540dd81ba1b9432a83bd002e1ecc467883b11e3076c504483b85fa193c1a68f83270a090410e820d1076070c2b88968919f201c0ed82fd002e2824327834d1f060904799821d041a222c528887b12d11ece17e867911e2201c9b0928b024a1ecc4678a5091e3315c403c1db1489037617e86710dca19541de837f002e317c61e8807172a193c1a68f83048208741068f3312d2312443d888b01ba070a43dc2fd0ce2060c0ae836d068a3e7c984480794524ab4976867918922adc3f088071c191b961de805119aa0dfc62c81db14bd1a2e9b08a5e877b01442dd83bd11e2136c34543bd8b7601441de8a570d16) (ReplayFast.packedGroup 6 0x2b435442df814e0b7a354c66d02860fd40898111133e4e3c5a646a7828600cc08993f7175e2512306c437042e003417b8099237a04fc10845f38eee1a9a21bd1a7086e0d3404c85f28c130dd478e443796ba205c998857f038610da2fdd1850936255a2f9cf830b670bd4337834d04860d14327815d201a223a11ccf8d0472135a2b4c8e513e50e461c98391107d13561e386a889a317bc4ca41b9837218f21deca6514320dd451441b984e61b420bec3e10b1903160dc87f6804f031426d80c502fa009c90a83d10a3e005c17088a7077a238a23cc4d5125d06fe0df81bd0d490ef60bb830506da0a440cd42c197a215a45e542bba7fe3d6414a428182ee238a11fc0a9059905f601380c500a2005c0be80d1019e034c26891750d0a1ab41cb873d014e116422a83d1128a111a0bec05102fa038c0728027018a1d548ba839705c24b5c932868508a211541e883df047e005c10b828105f6050c0898368847f009c170861f0c12014407180e50eaa45d41cb8673002e244c7ac89b282fb009c616802705c2031430f92d70d0a1a0c00b817d10fe085c83e82c1053a039c05682f7001a050c9c781130066045c496843508a2109c130417d804e0b84062861f002e05f406280271fb20b8430f85ed25ae1a144de8017047e082c10c82ba847f014406280271fb219cc170861f0bda4b5c34289bd002e4ffc14e823f015a0aee4f188b30d7a0dc429080f50052420401b42ad83020ab42838645271d0ab60c0850882fb4ddc30b907d01ea03841b58367030a1d9438e40f580660074489886504e205f40734027804e136c0624027804e031407a87550d5a005c1568f3b057609f456b8305072605f41b7415b8a5e0f744208623202e159c23c40f581ea056c58f802682b7070c07ac15b004e1ab400b86230eaa25741c980f524190b3e1c9884a82b74cec992935281eb0ad40f7817e804f009c3258b0d059d009e01380c509ca17ca013c15b077a0b3c2f985fb00a2056c68480270d6e4a6440b85ed0b6603d22fdd3c905d2148446183a48be7070c16745b3804e06b462b453780a2306c2dd8c20859f056c06282cf0a6e0ef61de85bb21c50ef61de8cea859f3f64028815b018a14dc16745418306414229bc017055a14bc1ee80330a6b2b2402b8ab08657192c8944317862e0874106853682b70cac35b815b002e4a64311860912ba14d48e24317862e0c7409c82fa8a6f01c417d83188657070c0ad42cf865615fa0adc15b234e4cc40ad8817059d0cae0d6831a859f0b3c028832b086f0c6c0d689e286570b3c2bf431b86362c742f38b20863717a42f58c1686270bdc7c183130bf63e3a189c2f71f06440c1b342f980b600da167cb5d02b505fe17c831a82b7031494780c509b64d4c98f815b206e05fc2be930682ff056c819931e82b701449928aa70bd629ca062c2cf0c9e031421b8b0d06560314167843702b61adc52392990c1a087c7b7883b0b120c4c2d9817f0c8214da0adc2cf0656056c0628437043e16243218f690a8217a459e89eb03b62c9a2a0cc871866076c51e432b82b6031416784370cf9056e06282cf086e005c0ad832b043e14fe47b85890c8608a2195c0c5059e0cac21bc051071721fc10b82e11eb20d563e6829c82b70d54167832b0a360f9474f858d026e056a1aad347018a005c1a7c6b7148e4a64311860d12ba150496442cf86aa0b3c062834f174e16ec5d288fb06aa2ea41a7c2cf071610dc1a7438b859e0d3c47d8355018a0144541838b018a1cb4647438b80a2085468486fd0b762b1c178911b14710d3e29f834f0caa0e2a29fc3550cf90d3e1aa80c5069d0d5616780c506aa17042df8bcb11f616fc2f94355818a14fc1aa85bf0b82014433985b7182a195c33c87e31f9a16fc2e08051182a181e17092e3114d14fe1678355018a23ec2df85c100a23054577865705e2446c52f4355865603141aa865707170b3c1f28e9f024a181a1aac5bf13e90cae2df85c1018a1dba167c2cf065614fc33985b704fe0314028821522ea24ac2dd8c8f129a25245f8838b06aa299a495cc950dfb179c646453f86560b3c13f80510a7e2fb4639893d12824b5c35686b918ee0d54614453f86560b3c06280510ce624ac2dd82e10dfa14fa167c32b0b7e170406282cf15e2277c9db8bca95e316fc2e093b7195d277e950928a859f0cac06280510ce60b3c17086fd84364b3c7ac825f1fae0d72195c32b17520cac37e81c30a321adc887867c8dfb0cac37e832b13be0144578432b8b7e03142f985bf0b8203145a786b706561464887876e86570cac2df80c5165d0cae2df80c500a22bdc1954b4f8b7e03140288b2f03862d3c57bc65725b604c454085e915ed2d3e0e1832a965f2d3c2f48cb6963f1adc00b92990c4618348e2854112b927d602889f496172fd42f48b1493bf48444ef81310df92bc69768a9e93eb30742f48b1e8edf27d45b645f38dba17a458544038576091a195d2ed15510b3e2df85c117ad03161958403059e0bdc0628017042e46f4108432b859e100c195843785c2147400b80af114e0b3410588eb07aa1162195c40300720cac0288a8315e22dac2f3857d0be5100e3b7867d06570b3c326832b08050a4e149861e880710dc2018217086e100c1678017237a0bdc06282118c9a08423e6c04d04c1042e0858eab1be6)) (q (ReplayFast.packedGroup 6 0x17a44fc41e381e6078a085c10b0aad0c6e18d834f083a105c6ef434f9bd210647924329a2da020c09f831c85e7193c04c82f7270a0bcc321856d0ade0c6603e831886373cbc6f2841b1e450bce25a8646858b1aa418e42c18f7219da15dc215175909b6170824306a9097616286a2845346641f8812509a90896049808f0fe20a62077c90f01de00da105c03505c2238c13640df81be16da0e5c1cf165906be2b185ce82d73dfc014414f827604d449940ef82ee13dc4b0406b80d603bc5f38a1d02d60974035814f063505ae0e68aaa829f01ac0778be7143a076c4de8c0e81df03bc0a7816b035e3cec35b8517235e4ea44bf921b25320d0c82482eb08ee00dc073814b088d06be035831b02d726f40a7c14f00d603bc3a2891d0ede284a0a7c0ef029e10dc20787f6829f01ac07780270ce619ec3f18fcd029e0aec01c86fc829f080410d85e7154e2e143668a1881df01ac077814f02d6087c2c48643111a08a20b5c06b0636053e17980ee81fb2ff46008c050d262fea077c0ef039603bc035831a81df01ac013867302d603bc26c80fc81df19cc0b580ef01fb179c29f8bfe81df0b848c6823f0ce605ac326898f01de136c4a082010416179c5c2928711d60bbc019849c81df19cc0b5867b0fc23d8c15d82010bce2e1460d8c0b182a4a1c9c482ef0a461dc460340dd875606ba035c0ef102e01ac39880dd16be03be06e80270cae01ac33a87e31f9a1b747d880ef0da22922077ccd701de4c440e5881281df27dc8bd8b5081bb01ac07780dd0c9e0cb439840dd8ce60b0406e40ef85c219cc0b5822501bb037417080270cae01ac33a87e10e961f8c7e6867306ba1b74178930f1f62080402482bb26622504786826704be1004213822d1e563c9479781ad064a0ca41d5845f01fa33bc4e38a6f06e608140a740dd85c2009c32b806b0cea1f8c3c68fcd145a037455d919f0dba10dc43f834f188203bc62581b723a61ab483e861e869f01ac06e8c650e6103760358a2d004e195c33a87e30ce6037421b86dd05e20d3c9b08c40869f136c365894081bb01ac339816b18b60b8463080dd044b085c45340dd8ce61b7415d82f1040213e2035c225080601ac21b840f01ba19cc49584e7235e0d3a06ec21f01b9103e37a838a8807089420780270ce60d7403584030d8615a2201c06b044a103c255867306ba009c2b48f3b0ce60d7432b86750fc63f341f584db09b21cb452b930f09a2080420189e2895719cc1ae802700d6089420786570cea1f8c2b48fcd09b2248c10084aa8ad3051441d8e8889574c3c39e440f80d619cc160c21b00720aea12ec64b0ce605ac58642258ce601ac0b581cb8c962c320b5c21b0072089415d406b80d605ac2f3857f0bd215a20b5c06b02d610dc99785e70afe17a45b684d116e105ae01386570cea1f8c7e6806b04ba179c2f4931722f627ca035c06b042e179c17088a7102e1f32083c64f02d501ae2f3806b1ebe1f8c7e6825d094a041c8e88fb10c0d05ae6d684e6820f179c035802705c226fc4538201035a40845e8406b84ba195c01385e71452249433a87e30fd21f843f5878d0f7a3d8c38182c1086e31642b085f105e62adc09684b1095618bc47b8c5f271217bc333806b22de166c190846b02d6072c207810691ef097401386570bce19d43f1878d05820bcc55b8a2901de312435681b68583009c32b86750fc63f34514917b17290aee17082ba84bb0b0412e88f70bce2914493c1cd15a923de160927084bb097416084370c9e49c42f38a45195e076c6528b6709a232d2160c25d102e097416086fd8bce1f32160ccd7086e136c1c5425d84ba4d4c12e857f19ae179c26c85e916c64cea12ec0270cae19d43f18fcd04ba179c5d98fb1024a26dc8e8425d84ba179c1604607952a073450442c189b21f3212ec8f709b6009c2f3825d0926449401386570cea1f8c7e6867305c225048c693310416181c5e888eb146a265212ec5e70c9a19cc1ae825d0402408499086fd058123de013892711ee195c33a87e31f9a179c5ca919f156d249e01384db0926195c33a87e31f9a44944a282010416179c5ca8927243e04943f388ea928b19cc4a0c2e114fd0976170825c85e7085c1794813996245ec530453f970a4d8450c4225844a14fa29cc8130a722a3249ec21518ed24e615b8246925f17a44f248f78bce28a2114c22911ed24ae10f852e923b1d140e685e913cd1cb698d872c8be315842f8891c8807100c2da425d852a0a747ac825c92470f942c646d18dba1b4481b92110402049483040dd8f5a14c406e90608e8b1d1454e47cd8f9a3c6c9208c4e9227014450d40f5805603d2472c38d1461030623080c083c303ec0f045c581e61712425c0d310951abe10a8c92895b1abc25643438ace0d0a236c08908d91f9e24b87e689f70d8c27d48c3811e252a0e2c0e10389001e24d8006835f104c0d7401183520042060c1a90181218e87a893883c306a40f047238a621c8a425c0d9124520fe87a8912818705dc061483b8bd2214a3fbc7310bce1f3478d924110c51f3655b89db03b62b923b7c1cf17c11d1655281db13a11cf654589ff039e2e4a396d23915251bf61ba8bd08da3009c3a2867a8d530174858460d82ee223a21bc437042e0bcc21b8217001a39fc17b80990482193c339860d02fe0b84998832d053a) (ReplayFast.packedGroup 6 0x367ec805d0a16009410b82e1053a003417b807f032601c203fc07f09b60174012838a80ff017410b800d05c20a7402a850b004a0bdc7ec8bc500e3267c1b480e326ee187a02ec05d16be017417b809900e2147488c813d0332083410e80c280e3017417b8fd901c2181403f85f304f6176404c8fd90a3e210c1ef83d100e203ba03fc07f06b2041a070c0991bb6147c038800d0c1a066202ec0251fb20384090817500b9048617b83e301ca038c209847708fa135401884d102fd017602e84db02423f6403f835901c2181417b85f300ba136c63285d9004a3d640de864f0a3642fc0be831504b21f342f58b7513f22d142de8316824301fc1ac8fd900ba319401280e105ee18142f985d904f63d642f681bd0c9e146c85f817d08a21d0418a8259043a0f545e688630f9a17ac09081af13c604fc35e41af862e073418985bb186104fe2bf832882432a044e685bb062d017603f83591fb204fc02e800d04aa486c10e80e105ee18142f985d70bb209ec2f680990c9e188c34280b90e820f1c1e880cf179a223c4cf88630242191c32881af096a1f3418e85eb13f204b454241af8cf21f8c3e6878d0bd606bc1f88b571656087e0ea8a7a835f17ac58b853f132a2ca202ec81700fe0d6402e8fd9062a049407082f70c0a17cc2eb85d9004a3d642f6864f02fa18649588faf08a60f1c20186510639017603f8fd9062a038417b86050be617640128f5900ba05f613086230d8e143202ecd09024a18142f985d905924ac422983c700ba06bc5e29130827f205c34a40e181c204fc10f858d221205f40bf8354827f3f6403f8359028601fc2ab807f01c2136c8fc800d1fb201fc1ac9259004a0bdc327817f0d7e098416482d9256217cc09292990c361a143a084590bb60f1c02e8bdb178a19441b48371035e04fc3e641af8cf21f8c3f6878d0eb612c41ce935c827f099c25887590bd60e7459a40e1804a0bdc04c807f1fb247e409f821f22123cec070413f80fe0d647ec813f0285038635f841301c221ea09fd29900fe155c04c800d0d2a46f409f840f04f6376c03e4139a4ee03841dc4079945e0b1455e402585ee02643278079004a085c11f813908f2003203ccfd9035e009410b82e110fe26f409c800d053a015430f82f7037a0264327866d093a10041fa856d09ae01f49c7898d00f21a9c1a54025a34e3f64012806b00fe0d6448141b987b63c020d7c2f70132193c36581af042e0b8414e800d009a015413085a9086a168c0dc8bda8d9748ac0d7c817035d0386070827d0eed06be34a807f06b23f6417b802500d606bc481469580fe0d64273455784aa187a012c5ff004a0b562b592c4804b01fc1ac864f0bfe15ac7ce824f004a449c27382f708ad04e6139813884774a9467c4139842e0bdc7ec85f305aa0a52099c5210bda0762038c2f7013201fc7ec8315027204cc0388129047514fe2f58b548a170bdc7ec821704ee200416a85f28477183c13d823b0be506f69c1899f037a0da203cd38f00f2267a26ad1030be513463e586cc88530dd4678441381ca0bcc9b9431789a2104c6bc42fba3b200da0bac21f221101fe03f8b5905ee01fc04c831712ee070c0ba8dda85e7039495b417585e601fc17b89770386026418b8f831fb20bec3028429051605d41b687350a3e420225accab1886076c525442981020bac39d441b8cb61a4439087fa8653289c52e8a17132a296a18ec26709621e2c7b1831d083633c218ec6910d1e30246268523252e3042189c5bf0b82299c675899518290bee2ff860b0625099e6558ad903aa310a0a5c2671272098a0a1c06b120501fe40b82fb09c601fa08bc50b25ca24b207ec0fd197501fe03f821d043e085c1948fd901320bdc9c28143178a045c7c7836902961dbc1b887710f9a278c23886d10bd606b44f3414b85ee0ca403f821d270a2f141b48371042e3e3c1b68fd9063a4e3c365809905f6083432784b50d7e08740a18bc5042e3f9c092814b04ae155c311414b843e3f643e680e10e760b247ec853f042e1ee40a5841b8bd62df20a5c2170c9e10a430d86850296135420d842108b110a62f685d70e6a21e484384290d2a0f1c3fc878d0bd612c45a947b99a1216ec33c87ed0eb60e745b24771905a0dce51789e103aa296a162c1cf039a315203fc32905f605fc162837300fe099c13182b7048e1004214476f94c61d162f589f88653136c17d431d85ee4e145e2899e85f7205c179c099063a1c0c17d8fd905ee0c4c7c180d106520b6410682f30d7e0992179c66d05e505460a88a20863b085c9e0831d009a1cf6081829c85f70bec381d0a109cd0bee7c1821d041a0bec37ec3d51772266a368ca250a46289a366c185133d1b2e9c1905906d11aa652b8a2a869f0d3c536469d829a25a2303c43f0bc517c623a85e08aff27ec29189ee8ad317a467940fd81fa329c9dc8ca08aaf1a14363842708b113566668a6909aa337a29fcde902ce3a9a27cc5e714c50c768b68083009e0c7226ac52311f913460b481671cdd12d62b5849da4c6127401b44ab920a433c8a144578ad6173a209c1631b1d0c662098db285f70bec18c44478a36115a21bc4370b26165479644379dce1644778441b8d3a27242fe44139dce104c775440f8bbe178404a8128880701745ed4373a1620c721aac2f7001a49dc02e8bc4869f))) (q (q (ReplayFast.packedGroup 6 0x1002024cfd900d6012409386ad04ee0f8c85d839308760972093c0491fb201ac1a283f5024e193428d837702e6342433b87e11ec60dac1b884030716075417282c9100208048108aa3155e1a4c554438b80920d141fa81271fb20ddc201806b0c9a146c1b5837102e6342433b87e31f9a110c1c58bea88871fd4291936f1566467c36844039fb201ac326851b06d60dc40b98d090cee1f8c7e6844305ca0b24400820120420c44552812b142d0dae13b849d279a441c1b590bf0805110e0358be107171994810437780d6488c33b87e10fda3d8c0b98b9d0eb60ddc246806b17220e2c5bf437789022e4a093c3f51fb20d14024806b0aee09dc0b98225093a342433b87e30fc21fb47b1875b08e2049c3098d0f2042110c10081d3867a1494056886e824f3f6468486770fc23d8c3f18fcd04fe074c09381d50fc23d8c1bb8ad125762a821bbc7e11ec61f8c3cb8fd900d60ddc291848f268a190c1a643778c0e21ac4368ae1252e484c2fb8596824f19dc3f6875b0fc21d2c7b187e30f1a3f341bb81270a1a2ff44b18ca7252e453445181cd0bee17d476643778cee1f8c5528add15ce2b4c810855d091e16042e841d380d6074c22785230b3e0ddc3fa444f889e30ea238c7970f1a3f645ce875b00d605cc2388481091b075454492bb1521120613f8bbb119a23445c18bc3252e484c45185f70bea14ac80e447197262e3c5c885e51515113e5f0889f15690fd67ec83450092185403543459fb201ac02482e38a2e1adc13b86891b0618e42f9421f84ee17ca0e9cc3917be227c559405da35e1adc17140499fb201ac2178471009217ac1fa4049843e146c7ec8471068a19dc3f187971f9a1f842f5848d092a01241ed933f152e10ac02e902105e215ec364405d963646ec58c40499fb219dc3f6875b092a1f843a58f630fc63f342e686851a1e40841788127009215ec10286c9279e074c8a6921311464a5c0ea81b308de0a9c07c805c83a72cac5938891165a167c2488481114a0acc22781d28b9b2c6c53981d5162512563078a70891b146c0358283092a175c2b8848d1f2d087e238866d043e3f6423883450cee1f8c3cb878d1f9a17ac2e6860d0d0a183c44f8b2903aa2d2a342ca7514fa29ec538867586ea2292307d2d316011736035851108821d947cb874107be2f34431844984f620fa10fc60f1fb211c41a286770fc61e342f58675043e0c565948b4b03aa29e210fc5cd07923d9c224821f062919d67ec806b0aee14442208f9708aa01641f685710942175a337c52103b111c6329865708e10d1626c83448cdb19dc3f18fcd0bd62d545438b11113e2c921a2c6731fb217ac1ae81450689183e2f5860f1621194635d91aa8c2b144414183808c272abc1898c0485c714442208faf0c6e18d428190f7240e06ec4ee828a85bb0b7428b91270c7218d4171460f950e4bb45aa44718bd62c921a6c59f069a46ea1c0c44102ae10b4320847085c709dc8838a0d05c60e02306ca7316362c5c2f28b188c0f2fec9768aa28baf481c8a485ed24fd16ce35b91a90bfe15ac1248f9c8b53016c84e814089ab0c0c26a45a385fa14922bfc0510625155e12185748a7f23848204525a20e3f24400450d82620c442c08fbe8a1701ac5c08071170d14060068bd50c024a6226fd0a30a4913562b9860e841700b410542458ade0912268c64d21e512d635c89ba893b15c430341238fce048a23cc00d27fd10d607d872688270e6452b440f8a961df2201c0910e3905c60d181708803040446143f5964a2a1c588888113f50f8e13b92190a010e2e9dc859f06ef0dc42f693cc86b3024404a850686ab19ac571434d8bda23220fac23d0c1d07b625883f103da07d44eb414f8c82053c9fa434590a63a22122c2ff04890ca628e803709764d7a18ec27b11d50c569818b4a862704c48c9922d0ce90bee2a292b485b718044bd42d584ee0dda167c66d12510b161f1876b0c3d0b0e4e2836884834424013421d8bfe4a62106cff502fd06be48290cf0bc105fe0f890d88273185430980e681c3190c45e40998882144496585070c821a5c903407fa17a009a006c00d01320b0c2d993f2801b01fc993807f19a6003203fc0e10c9e026417b82c30482137c9f9820d043a25a403f8abf0252240a03fc09905864fcc10e820d0c9e0bdc4b4834d1f8a19c426f824100fe1b9409c83c312a2144405c868880ff0b0c04c93f3043a083432782f712d20d347e2824100fe05fc5e28249035d0b0e04c800d04cf1ab416788ce84bb1ab43009189123108fe05c93b505f5085e00f80b0837b032c0414081810204120cac4bb0b19048612382c304b903be86090270d4903860778fd904820382083c66f04861e9a077c0ef0c9e048417a810701323e0c9c28f8f041a087408980370ce247644a8819502721444228419585ea3e0c9c28f8f0c9e070c0ca9126820f03bc9c28099020e0874106812105ea193c34e817f0252092408981af8c3e3e7c1b6417f843a083417a864f0ce21a741a2857102ba0264447417d8516177a0bac2490c3904fe01b844505b504867ec80e0820f03bc7c1407983b601e2077cfd9069a0386070806a81c709544a940e1885e0032061c9ef233227b203fc0990dfa01f203cc1cd14f901c62ff82d480bb228480940078a3e11048db8006804b0b1403c81db15d5) (ReplayFast.packedGroup 6 0x3e242d090fe807b3b7c2088eeb1a4a03fc6d98eef00f6204401e85fd1da639f414881e48497092c77240039dd63bb4230874d1c8a03fc2458db31dd61044074800300c713342fe400380c61e0c3bf86d90022000c03b448b88223bac074848a8e9b3bac7768461082203a404384cd1d3601940d98f70898300ec77584610822424a20bce7d0e9a3ba2208c4091dd6034c69284111dde107420b8db31dca040c07f83b3098a3b847228407099a1304776855103523a6c0328753054a0a9c1508ee31de23b7c1af90da8ea73bac230808701d2419a208ceeb1dce1044777474d830e062c76081131dad1cee26485fc8e6b465c73e46f39b6617f40b48ff71cf91aee68886888d530f1c8594569a5e6189a1c1c17b04ee0e0a29cc00d176512d602887f488fb02640e144138a7228cc560812b173d0c3e20986a881bf037c57c830f18c60734534438395da475a036c51d027a01b206fc38316ea037c3138734870f3ca43d185e087072e8c06f430fa2ea0c3a195c271053104fe0c1813e829f053c2db430fa39e1cec5ba856922d233a4195847d19720e0c66f837f183e26e41c38cf70cb6137c666830f0a4644d43fd842b0aa90e1e1c3860109690e0e5ba87350d761bca187c48f05e21d0c3c78383061e4a24257471f8e3e4ee2195c51f16ea0cac39a40df99e617a42f38b7501be33a239dc00d17a51cd62f58ce88e4f0f8c9cb4721a3a2001c46f471d8cba196461346fd891e04c47ab46e589764e82368c4b307d91b362f589e486fb0acc237837d0d1a1d4a11fc0371fea08fa1a5c8051ef20d2a365cce300d50b562b282d5023d0c9632d832523863ed2353cfcd0f1a1a9a286c78d1f9a1432355c6b123551a9e186862f16f51a7620182c68d2f0dc422141bd803606f234ac6772082195464b4227844e084c01b468b90de0dba342d0cd274115b664181db185d104e55c8413039e31421ffc24327460ecc4ae83ff127d114e229867524ae20cc320856d0ade112233acfd900d5114e083800687bf07bc33a860f07be015c22984590e6a448233ac8410aca0ad2336c00d06b918667e190388c27433c30d43e3a5e607bc15a83e30c4e183e0f7800d0455055e8a0864302ad0d161ee85b6814b144c220834523ca0ab432080a4858f192c1c08565122209dc745849d107e21bc16391410eee087c7b08fd48c1b081c0068b888c0f1f8c3f087971ec60d3222ec45d0fb9177620585aa88d71bdc3b3846b0ef2350a2ebc2330282224c62945d18bd61f322e6d41313f11706018801d045516c6773846b1dd90f860288750829f0f840a7858687fb261c8a843a38c921aac7b6430186020e8a0adc6b907ba14bc7cd8c9b217a0ff40ad450b9e76192c2b2850a8b033cec9d4868a8aab456c8a145378aca481a295c8f11729142e17e85018b0e162402f8968892b1abc2918c7a87af0f5c1f48892891b0a2c30d448195f604c465e447d997204c457c447196a604c45424463a42a46b41e3842b1f5502a617e82e10e5e441c8a0827701460e340be857102ee04a447180a9067902060538080889f08cc3f3423d96d227e40e78a8483ff0bfc11e81f122fa07fa224d12511d5110e17e910688070bf41c7910681eb068407a420b841600da200c51b08a10fee02d822a87eb10ec0d041f585fa07d21e8c47d0c3d0e8e24f88f4873f0e7c3aa86ad07450e4631c8dac800f012400380af1fb201ac0a5c2e10e5d01c693d80fd05e5001e7ec806b009215dc00386b700e216ec94c842f064617b48e285210d7a14dc5bb933d0a0101c633980491fb2001c006835d1a7636b2003cfd900d60124003927b00e203f61ea843f108501c685a842f004621bc18e85f2800f19cc2738fd900d6052c85a800d00923f6403583d10aee10bc2dd801700e20e4400383f507f6342433c87ed0eb61f847b187e31f9a03f41ce82c90c3e17b4459853714d645ec5ea43fb802e0dc417943f58b763f645f29209172d052e33984e71fb219cc006835d00d601242bb840907a242d469d8f2f01f601c41fa814b1ed90fd62048427084a3c94795845f1ee61fba0a5c14b1bd21cec30c8f3108c6121c3c186d90fa2092c72c844b1e49052e00683a504c6052c7ac90aa87c7147c055924c86ef00340cdd215015e147c4db837703350f4628f80ab24950e9611581ef212d02967bc85dd0bc602944c6433f887e00da04cc099068a190419f40998a3e026497f8344813305ec04c4391887e0f442b883fa871718f4101437782264e821abcddb0bbe09ec01b4345888233b219fc51f0882481c8f2817b055a0cfa0cfd2c923360ba48a983a5106e02940cf42f38892243a10ec751026704cc3fa4049801a3f64035842f1fb201ac10e85ff02e64a640388fd900d615ac90380490b823e7411683570aaa1d741798b7905e23e443a681d51f9a4c4459e42f3959e2b0c33a8ac4843b01242dd85c11fb215dc1a282f3043a48240d68bd4843b01ac2858aa9043a30340ed891285e73f6402483450b76170400b806b174e325c5f9837506ee31f445282f30b6232121bbc38113550d162dd801700d642d42f58b3104ee049c10f849d05c90bce2be87f2843b087427292ed18010b9618288e2827309dc19e80ad014e1274047886f107e1ddc1c8813904bb10ec2f0412784ee200419e849d011e02b4437883f05e6)) (q (ReplayFast.packedGroup 6 0x5473e804300ee1b7c3c485aa813b0004380409b800201ee01d831880a71314776844b1c8a014c00a8e7d001206cc72e86f90dc2465a03ad3c520b61172037c00d0281013e20e8eee802b0054692832c80971f5c07586e2800704440278002808f36cc0049002802b3bac03784090026002400080fb00963b9403d8db3002a013c773800d07564f6402381111d823a6c03a87ee80f701ec004804b1dca4f1436d871901f6061c8618e4503263b040d181df0aa2048c776404b8136012c74d409b80de108477384270b8a36ca03dc013002101ce370809a80df004c381406582a2274a020c2f114863ec2009c4db1dd612ec7728065094a00240008a37277e36cc02093c50daa1b5c37b876100de0f2c1e78ee7002615dc10a84c514821334776852702aa3a6a032c0010816106477380151b65014e2668e9a8097003408886e4808b03c43ea809a801300040048db3008a3a6c0b18e7d002a00ec0278ee71dca3bac1d5840b08be003407d8eef008e3b0408780531c8a062c0a9921d0b4e05c402585510dd212dc7708789046d014e0228e9b02c639f40048db3009e000401d8ee51dd6005477383ab0816003407d80471d82043c044845f034a0194025805300e64002025c0451d36058c73e80091b66000401d8ee51dd6005477383ab081603ec777845f04ae3b4c02587630f06121a039cee104be49e414889a080a7121c84f8780808f044c0a08147030e064c25285a71c89011677780091b663bac00084cd007613247738ee51dda103411a87ee8077109c02985b504ae2d82004c0730bfa13340044011801a0512004c0730e7616c477381691cfa17f408880f3001a1b9477291b500823f1c8574003801a051a000c0cb019e000c31f80011c8a03fc6d98011030e00240b486f31cfa0bd402a85d68013000472280ff1b6600247768eeb082235ac82a4011800239140808ee100123bb4775855108c21044008875f0e3500460008e45013a040477080ff00123bb40d48eeb0aa2000c07480cf03c2077c1cd8ee306721bca000c0091dda3bac2a88461082203a404384850f021dfc3c286e10e32011c0f0809b0002011401d80111da636cc12b8ee10596027a023c0c11cfa011c0678187031601ea060ceeb00123bb42a88461082203a4021818f2672026a023c4e90182011c76080dd0316391206ec009000613a402389471d8203040c381891cfa045417b8820808f3bac0048eed08c2000c06783611dc60d9417e81b51dbe011c72280ff020236cc77088450aa20e6c38c86f303c5011e00180c1030e0d9476f808b06c23b8c15580091dda06d406e80471b65037677580091dda1184208803b1aad030608d8e451dd6002477684610006104407480cf0aa206a40608ee301ba3a6c0a98ee50a5a1e8437d93c70495054e99c921c8183002477681a91dd6154408d8e4501d2054c0ef81e107363b840818db30bfa13340608ee682a700247768eeb0822359c38d411b9dd6002477684610006033c0808ee10aa206a404e80dd1dc60e6c0f087130f3a14b206ec11b0672058204eceeb00123bb42a880ff01d23a6c2fe85ad0e2e1b640d34047831e39f40278152801303740d580091dca03fc72280471dd61fbc3b487750dc2027206ec0091dca3bac6d984c51dce010406e40099dd6002422f81ab898a3b9a0d3cdb308224152004c0031dd6069c26284c91dce3a6c0f282651b6600247c281ab06c23b02132c1e51dce000c20880e902063b840d2828d05420d7c76f41e584ca000a0d3cee30006104407481a703ca36cc0818ee1054a13142648ee71d360a34132c163049739f400681150dc907967758123898a0794773409d81fe39148cb8e7d01d2033c04d8265030e062c274807b87723b02001ceeb01d201ec77380031dca177401ec78320321fba001c03d02063b841258e451dd601ec773845f082203a40018ed30faa0272001c03d0006104406980cf019634942138053098e132425f93351fea1ec43238585042a42a430884d90a9a048a01ec24b1c8a3bac03d8ee708be00f46d9426581d2033c8cb809b08ca105a125ceeb000601ec77380ff1b66079626485c51d3501ee2628002807b104477580e922be1f42001c03d0005018e4c589a8807b3bac2a88eec80073bb40018ee7007a391404380691dd6104421a807b1dd611840608db302063b8415282a11dc63b7c24587810eea1b840318ee9075e11cc0f2406381d203442ec809d1da6440c13f836300c6027a060ceeb08c2104407480c10f061212060c07308223bac06780cb1a4a406436c87d70bfa05a43798e7d022219c426187ef064e3b941d484bb057e1a1203dcef100d21044775807b0fb61e0c3bf824b0f3a17dc060424b882240641fb407b810e3bac2088434807b040407f826480073bac7768461000600f4774807b1c8a03fc6d9848b0f061b64225824a80f73bb4775846100f61ba43c4848a80f73bb4001803d1dd20eec06584c11b66040c77082a705423bc476f85d91f1a02748cb85111da639f49fb81ef05f1018e0c58ec0807b3bac230841109161e0c3c086d90eea1b8401e8ee10202040c7228db300c61f5a01ec4111dd6349415282a705423b8c7788edf007a391404e8ed303de0ecc772805f0fa236cc03d873487673b3c27581e586c63b0203dc0d301960ecc2118037080e) (q (ReplayFast.packedGroup 6 0x1444141849b0a8e110421e873710de3e04338899e81d703a4075810f0a2211f40bd80a501f5043e075851121ae03a408784410142137c30783df009609a408d411785fa050a087c117021e03ac074851121ae03cc025873701f703ec0f780f0821f03a4087411b8f8a114208bc0e90a22435c014895481e7144488740eb81d60284079411589924392082c6890c720d9a050c51108820a1c2d28341068e178c2f0813f03021904145850301420d2a079c10501d203ac079810f8a222552079c17b01e62c32084c60d18310416075851121ae00a427f80fb8d1203ce31c836c81d71444075844101e613fc344864f005103ce07480eb088203c40fd843d0a2203cc07d861b0d3e0da207dc0e901d61104288843d01e603c40fe83cd0872188c82692bd03fa07ec00f85110a8e213408085cf0f3e1162079d2ff022d03c630c827c81d7144434488050c6e33b4074851126fe1d02074c51101d203c415680eb05c203cc14e8295014e263431040f381e214440758689221e06dc07480f305222012079c2e10c72089414c8367014e20dc30e40eb8a2203c415686ad0d6e0a0c40280ad01e6060c07d81050ed60a540758343044d03ae34180f10a221ab435b8283100a029c15680e9020a0d6c05780ad01e647f40c180eb12ae182c129886e81d7003407d80f10a221ab435b8283100a0ab407481050ed60a5405680f30306185443b88e3015e1dac14a844f0d72029c35b86ad06b621c403580df0a42042414986b70d7201ac356871d0bda11441e3929d021e1a3c3fc878d0962217407581d506ea2ab2087c06b047504260358451078e4a7411d806b04021e1c3fc8fcd0f1a12c442e80eb03aa413c54c410585c20f4407440fb81e2144435686b70506201415680a704e2439c07340f3a1ee1914a01898681e30b84078843d012a238c14e8295015a09cc01b40f1888203a41e0843d087213fc04a8511006200741828863271e0db4423876b014e0a7422c86230d061ae43568961117e19c40ae81050b0a05fc12c824d252103a6288835901d2144496e83590a06128440280ad041503aea0b8bc681d30e04006802881bb42f40e140cf891e181a060c0550226064c0a0409f813e254c36e86ad25ae24ba04fc09f05d2033c50782e10181033e217806a818320244f2409f85d227fc21786dd013e1cb42f38a09276e24ba04fc66b102a12b4868895c813b0dc41ba844313f9014e36e892f004e41043f08f630fd21ef4329806b0dba205404e85e7141200e40298a0a813b157c2b08a090072282a04dc56b020e026c2c480071411026e4ff93311422041c4fe867306ba4e5c2b585ff1f3a4b540ba8683013618241af88788137009c5cc89ff02e61c9c2d9872c80f720541c089e50bd6137c5044077891e08a203ac3c71f2d01ce9b08cb480d31954160859c809700d4010822a8077012c01d8b4b009f1acc96b404b9956011402580071949012e655804517fa00ec5a5800d1762012c810820105aa32ac0228674809700ec5a5821b04810116022804b195901160228ca9195601444b2865320821fa43f092310f7a3d8c0278ca70ac2014e2f793890b3614841f78e7b0b01013e32582fd00762d2c4b292050ac6084c280404599560dfc61d803b169601444b2840304ee110c656837120820f843f685ed0eb617841ce82c90e5e029c1fa403b80763f6461d403b808a0e640278cab00d600ec2178cac807700345d88045073232ac0358bfd0bd632942b291090076080465387f30bfe4c4a027c04517fa00345d8804b195a17ac2f48ca5195244245db930c80972594133404792ba26fa022c5e9195217ac65289650a1500f62898382807700345d88589040240842df884118d900561ba87fe80132efc0c24001802a3a6c00084cd001200ec7228ee7007a013418c403d807a3ba41d79019064e3baa000c0011dd6154407d803d1dd21e0c7bb4015802a39f40008eeb0aa203ec01e8ee908ce12243c186fb278d00260008eeb0aa200f47748009008a3b9c0238ee500ea10946d94045881200f477483af00023bac2a880fb08ce12143c19019064d00060228eed098a3b9c000804b1dc900067768001008a131403d40459dda1314773803d1dd2005473e84c9131201cc74d403d807a391401dc0151cfa063c01d403d9dd600f4776855108c203ec0279088807b06ac77580451dca01dc7608089034601a404d803d00a60254000829f01ce070477182b305560a947788ee10bb20a3c10b827c8137005403b844d033101a6205845f00d24d0203bc03d00a63bac0228ee50816117c07d8095001200040dd80e7053e132474d81a5051900f677580451dca102c22f80fb1dda154401e848480a73bac0228ee50816117c07d80151cfa002423a84391dda014c0d4855103be12140c381890efe3b04235928d1d3501ce7c393c680a71c4c027c0451dca1d9c37b87ef1dce131403b8eec8097103477740458896014c7224043803a0c148a080b080773bac00a8e7d00860004025804f1dce011401d8ee4808b117c022404f81e2005473e8043098a3bb403b80730df1011620580448097005473e8043001236cc0258eeb009e36ca03bc0151cfa002426681091d35014e0298047881210842138ee71b663bac07b80470f0616aa029c0531dd601dc04e8db280ef3b9c04d80f10012) (ReplayFast.packedGroup 6 0x3e3a05cc0b90c4505562c3805682131664851856505fa192c3d583d90b11039602b80e5153e04248848565217a08041e380a103a22fbc37e8bec82132c2c027917500d62fda072c5b70d662bf202bc0e518de015c6178b5d174a04241a88bf102aa45ec51c41558e8e1e440848057185e2d740728c6f0af20284781919918f504266488057185e2d745d280e5104631ba02bc0e518de1abc02b8bf105fa02840848c7b02aa32449a2813e82ab015c401413f80a24102084c0e518de028424a8c83102e13845d288231921015e02b85212592320c02b80a10929015e3578057167e22e4144800d204a2e92072c64d239e03945638dad0ada28e2072d1cf1665015e02b9175185d015e0aa894f042a0e640278c9100d605cc13b816102d2087c8a0877701a2039430282d7021205f413a880100ae190431d8571101e04fc08c939882d30e640aa804f192201ac3578bf10c860bdc8858ba50bda19941544161842a0e64171806a82ab4c9c17e8c9102c216bc0aa41618d5e324432980510cee05543f187e106e21e5c7b191e902da058435b8c83191e1abc0508c7b092a13c42e5859e82c305541b891e902da1abc32980510cee1f8c3cb81610142266c6418c7b230e31ba0b0c6af0ca60bf46328c6f02d22d648048ba502c231ea0b4c169014231ea0b5c0510ca619dc3f6875b06e21d441ce85ed059245aa0b4cac70d5e194c26c8c6f24d628e20b0d2ad1471055602886af0ea212d42f685211e9a30bc0aa92c9190505562908495223a209a0a9cfd9021d05460d0844280ef1e343cb8076821f05445e1815302e6043a0a9c6dd24aa05445e18039021d05460a8815502a62f1a0aac10f004e16ec13b92cf178105462c78b9302a22f240a98bc722961f847b1815517064a5c2f6810f00d624440038bc082ab163c0a98151178e452c3f487bd1792043c0aa86dd0bde179c3338751178208b41b893b7014219c407d41558b1e054c0a88bc722961fb43ad87e11ec62f245c9810f04fe2334468815507c23f441ce85f50bee134a0aac697021d054e027810e82a32e4c0a883a30e5905465e386550cee1f8c3da810f11a605449db851f015e2f04170829d0aba001c100815282a32e4c5e38655021e234c33b87ed0eb605545e0815111a62f1c087839f00d50556024866b11d20af47e4895282a719ac2c185e7078e1b7415e895308a20e5421d876a82a34edc34e410f82a2043c2b280e3178e1acc3118725214104ce33086b3260a1ea2087cbc10bd62c1a071cb0702aa054409981530aca2f0c30082db06aa21046ed8f5909561624071810e82672c1c0aa8133217a05420add13f0b6d054e583815302ab17ac5e04153a66204cc8df41518e0a2c1a099cb070e0a0f1c5e4865307ca137c7ef939c82170e3c17e8f4509fa1d5a084c2d7065503ce35684070a92451a069c3130075033e0848b22813f07243d6409d814205aa04dc00d00f7027c029ca11013a280c03d8a0901d2281c0298a010136283c06986530cf215940678a0501e614da04dc07b141203a432588150136198c1a1856505a63cec494407b826601ea04ec4dd141e027450480e901a60274504856503a103ce2f68a0f093603cc36e85ff141616fc77b8521229103ce507809d141203a42e480d281371b7407984e31402198c359809b141246fc34083430b1a184c12c810a81e71acc331809b14121a04501809f1422281c1e380f3140a148c1f8878b1ec64e2450585630e4a188a079c6b3013603cc50440d3940e1b7404d8a0902a2280c04f8a1100a6283c2db86530cf21f8c3c685e913ca491c1e383e901a607b20a8c09f1422014c36e83e509ba46fc50785b71416009c4e785ef1dee148c50281d5101a27fa04dc09f142201ee04e8a0f00a6026c28d807a8137027443b8a0e80a7014c26d8a0280a7138c507809d141203a4503864b0ca620540a886b913fe014c33c809b0aca42f406787e30fc2282c08b83c707a628143c6874b095222fc31789fd06ba3e444ca8421139105462718a0f013a28240748a070c9620547de815113fe014c2b290bd019e045c1e98a05117e27f498a899482a3138c507809d02b6282203dca03140e28041e4866314064c9c8e089fd13fe0dd438f8a0500f623a2099c09d09c2283a04ec8e90d9a027404f8a10813b3f644ff809d02a21fd40998521140a148c9648a0682a316ec0a941339fb219cc4ff809d02660542029c053141d054e04d8a0a82a3283c4ff809d0ea105161c9838882470dfc611411b801a2eaa08bd3870b1103ee17e82c281d7035c06c861681d3145c89940a181d2003407d80d301d6007c17e9277014213fc01440a18a22028422840fb81423e5a075c51101d61adc356828301d2046c2c086b30d72050a069c00d014203ac07d80b8814303ac35b85110d5a0a0c34180d30142175413d812300b2261c965818306ca131c11f40d38a22045c069805908a9034e28880eb022e03a435b847d02361ab434188050e82040430f92f101a60c0c2fd40d381d2045c07586b708fa14443a0880502021ab4141811b0b02187c978895901a60ab435986b90d06261c1ff8142822f003407480eb0d6e046c28886ad0506160435986b9087a03ec014801f0e6e045c93b41238a22110422a411b80621502087c437132503ee07586b70d5a1ae434180e90052))))) (q (q (q (ReplayFast.packedGroup 6 0x2240c84157801a222209ec13d0156055c0ea883482af0734055413d89c20302070c5eb00ad02ae05580e110b64c9c06040e18156003442b813d10ce055c4288089011a0384144930f0e7e1e542f590fd0bd221cc43684df10f90386055815710a2003442b82f1010e022c0d88201040e21cc88480e082bb02844364157809e030209ec337018104b600688c4822b02141c040c181da24d40558883039a2122055d2f3018222bc09680aa81834bcc0428089010e022c05793b7134e179c4e08277067a38d424e828081574bcc09e89c1132e02844be80ab115e0304485808701160bf408a89cb0a4609dc2218387015e393209ed2f30156055c4574115a5e603040f1890a815709fc97989970182242c08a897d03860224046810706aa1c344e586592276148c3cd87fd0bd61a3c4d385ed0c9602ac884411584fe11f2060d2f301824bcc4cb813d115e4bcc08a89c102af179c9db89a6822b4bcc0768935007a25f408a85b9139504f613f81c325e6265c0768935010a022404680990a3e25f408a89cb027a1cfc3ca85eb21fa269c0a7896e827b4c4473689a6822b0dd4044808d227640fc9dc41019e320e6c78540ff825e00ea07dc08501ce0c7c044808b0f823b1407f810106620cbc3e740ed81da1384076811501f6179c4e040fb81f622bc076812d8bd6045607489a681f70b74076c0a101f6045442480fb014204544be800d11ce03b44b781cf2346220a08ac00d022a04b409e84dd105104f609686b50c92073c26e8f6d10cd04b689b813d00f604b42bc8856827b023404490fd0f321e3c89b86b50c924ba40988f6d1015045635a8649105e073c7b6886c81f702844cb897316ba13740a9803b106a03b6097913681c317a443e40c1801a239a055cb0d07c625ea048c277085a055c06285e08107147c4218459015607ea036c1d510ad019e5668c3503aa3222009c0130a3a019c057819c80cf12ec90a401385c2020c09e8193255e0a6448486b70026397c13b80288027020c0c9806d0532468c008890909b64abc13f82770d6619b435b8363027604d4048803703264e0c326836520561afc009806725e22d82033c06b0cda019c0708ea906420302070c06b01be164c336940701832fa450f81db1821019e0338ea11ca23c647838f1f034a021c07682a32075020e28e89b080fb009402487cc80db412c14e401180de004403688fb05fa07b433884930c9a47240f8820d078642ca037c01100da23ec17e81ed0ce2124c326817f001a113a008c06d04320bf4037802b00fa004417e851b00da488494a407d85fa4724338849300de090c0ae83490a3600ac0f684bd01c2060c0ae802b0ce208e422a80a7080a0682037c51b05fa4674108406d89b609b417e806d11f607b417082950ce2124c32691c922fa1f9c2ba406d83de23ec17e81ed0ce2124c32691c900fa01b40fb855680db01f417e91c911f607b4041806d05fa472425d856f120a12e4228406d80da19c417e834923924f4c03e88fb03da124c32683a70972070434483a10d36020c018917d03d20a5415c86d300dd020e136857480fb193417e867123b212ec00690b3046500468e48733002101b625d82fd239201b40ae918b11f607b403e90cd0282162c02a81e9053a057c8c584c901060ee48f4833b080a1daa041c94706c64bda03ec2fd02ba07b433884930c9a0cd481380fb06ce143c08a917d23b201f404e406d85fa01b409d929b010603041b68369051e24320fdc095067d07be02a82cc83db0bf400e4083809a1cf4041401d8926472422b85730ae207bc26c84db0f664e548a0840304ee110c3bb81af003a00dc0f68e7a803b007402f826927ea06120fac15300f61cb40e78a8a83df19c400691c90ae2124c3269395228209dc08980c1057e07a20f6c2770c2a0e1a012c02506e5004625d801083cb192c1eb858512d1078e1df89a483c31c840e5cd0d0d1101e603c89cd13d207544f8407980f2072c53a406d84d601b20efc177093a3db4094883f018a177a0e8c64b0c4e2c320dbd1cf03670f9485e806a834f4a847df41a380a219da0c5c0510cf505ae00680a10346179c0c585e90f1a17240d389f302d606ac4f68853233106ae22783e5013a10020d3c07b0142068c2f385c9004e069c4ed8a5125da148c8208a451dee1f948e785cb00d60bf476d41a78ce6153c47d86f5240601920d1c54f0b92070c2f3802701424edc528852320823bdc3f285cb22023b6c52282fd234601aa0c5c6530b92009c921416b8bd227ba032c16b001a01ec05c800d031628f40b580572212080403d8065206e28fa032cfd900c905ae0b58fd9144105ae0b58a3f07320196979937d00c905ae0d1816b0402062c51e85eb0f6627aa0d1c18b147a16ec51d8173044505ae2bb821514820e640c58a3d20821f8c3da8fcd001a01ec2f5902113d60c2c50a862d0886160c0b583c7242a01920c5c18b009e1bb20c5c18b031f179c02b418b831617a49db89ea8317003403d89d3147e062c51086b925da266c519418b8732179c02b80e900c906268ae847c830323e47d841338bfe04ca0bec3b70da105d62b981f482e3029404c416981260c720b0d3b70fa502e60728057264e02e41f2815581d2139a05cc05701ca042499382fd060e05542b385b70142163404e92470172095412493d3251a) (ReplayFast.packedGroup 6 0x2142002c00d001600140518889001e03a42f588d8801f222404f80ab0ce6021407185eb00da053c46c400b800a028c04f8399001a3194087801300d9001609680ab060e028c7e6817f010e022c0028201261e002c1f383e5074a183c05e844b00a2393a005c0a31f9a00141008311024a1f9c185862f010a146c09684bd00c212641ec800a800b028c28d817f025a3f3400283e7023e2a5c007844100171e5c044808d0015003e28d8fcd07ce2a5c3cb8089011a111c02a80610017034c2f584f3113500160428fcd014605740bf864d000a00d40198497087e15c41ea83c509960e2a002c0851f9a028c055815d0a3604b43cb87b502fe1724044808d010e003c316862f05e2018c13d863d0016418400c80bd078e014408e8069000a0c242c18e411c6625d42ec836309ea390c1be8e3e80d3146c042817f00c609ec00c8089011a02cc2258e7706123af2005c08502fe0574031827b006e0bc400580bb0112023409281350226044418880690d8e4ac405882d11b363b240b380da816319340bf85db0f5a43fc33880bc80d302140bf827b006e044c04f8399015619cc044808708da38dc2ed92570cd9018e178862d02fe021403480bf01621f040898129006e1eb403180bc817f05fc0428089011a022c76385e3022604a2058c17f010a10ec225811f017a018c01b8135022602c47f3836f01a203ea05ec0bf015501a6178862d0a3602ac042906100d202f4225801900c602fe0038900817b02340458ed506123a02034c087011638f4184800480c702ac028817f010a00c426a8573048a0d5c116870d0bda01a2007c0a30fc23d8c7e6817f010a0c340929061001e190424c863d06ae09ec2f6817502fe027c055800712024a5c4b689ac801f028c7e6809f01560c340929061010a146c0bf83990ce612f4007827b006e018c22580bd01660c0433640b3810a05fc13d8037089602f404f80ab011a0d8c0bb87730166014478a839b1e7d02f604f8089011a3b2c1b181770ee60402031c08502fe3f34055815d0c9a0224046808700c6395471b85d90bb60d8c72d86471ca2131c72b868d24ae001c26889ac80c702140bf8fcd01560574326808d010e02cc02880630c8e176c73040b3813e0e6405586730cd9018e31d9256801f028c28d8fcd013e0c3409284bd07b602140ae812d0c9a05fc1cc80870116046472387c1001e05dc0ef82f30666080a007c17f0c9a021c046808b1c963f3418681250a3612f4042815d00c6047404580870f824a3471889831f9a40f405580b3001e02fc05d80bd010e022c3b6828d07f216fc727411982fe0214044808d0116112c76385e31e0a15ac09481af02ee046477f86c71d3a17146e6415d8c8a0bbc18681250fce09bc437412d813e028c3f6875b1f9a05fc0428277093a074c0bf899b010a0e0428d809f015609dc1cc808d01160804188830b024a0bbc8a091070eee0dc41ce82c9136e1cbc574928d097a112c2f08e9d012217b434c816307c2213a069c089011a13cc4ba40a382fe027c1cc80ab010a055c0518381025a259c00693b7058e231443380e900a20754069412d8146055c3f6875b12be04b43cb8fcd011202340c1820111ae0c2a051c1570f2e1c3c0bf80ab01120234043808b21fa057408a8975001a028c88b8277000e21b402880af1c9d060e0bf80ab013e168c003415d82ae0234044879721fa1c3c04393b7022a067488b886c822b04540bf415782ae060c006808d01121e5c87e817f0aca1c3c04f80ab0ce6021c0748587068a05740ea911702a5060e0bf81570aca027c055867301d200ec2c381d5068a219a0abc191030606442f58157011a02243cb90fd11361c3c0bf8087222e05c442841918f2e0224046896721fa02844ba41838bd6225a0bfc17f0bce05fc055809f073201ac2f588ab030600444b541838156009c33d87e30f2e022404690fd014225e20bfc183011205fc4e3809f01560e64035813f0fc61e5c4d1808d01d2028488a8990830702ac01381830f8e1f9433d41838156027c1cc806b02fe060c3868089011a06442ad86250c5618b40d187e31f9a1e5c0c99205040213cc18580a1033b0034465419381120234050897521fa495c4b341918156027c1cc806b02fe060c386808d0116174c2f68191135a064c3f1813e832702240468797014225d487e913b12ce31944c241918156027c1cc86ca8307027c046808b24a226b42f480e9116a26749db81d5110d05fe055809f073204f60f1806a82573ef44d6409f9fb2027a060c901261e2362051c089011a231487e88ca813f02ac09580e9124a001c09580e9124a1adc04f88610a32021406085eb11221a241c8863505c23a44397910701460682060c12b01d20304492412b825624c42f38925013e21849db81c28257247c04f8861015604ac49280070bd6224417e8355007a441c49d891b06e2148c25a412b8156027c43080ed8ce6189a04fc0ab001a22ec04f80a112364b1c48a851b01da2244095893106aa24ec2f5813f124a1f8c07483e50aca3f3448f8a970c0d04ae07685e9112103b600688bb0142246c96389150022027a060c5e71261027e00688bb030e02ac024806b11e624942b292ed013e2452055c13d01da207c00688bb0156030409587110e86467c99388f2825704f4076881f001a22ec04380ab0256)) (q (ReplayFast.packedGroup 6 0x3a32060c067042a00cc0708b4701322b3c02b818b0fc6003415d850d002224f204cc03300ce0384060809917460392073c4a7034d0396019818b0fc61e5c3c68215168e2ce459e847d1676038e247852309d90266019821500ae114c0c587e11ec63f6404c802300e20dc407e927b02d24bd45a38b3d16821a4c59d40c180ae017602e806480cf15dc0068067063e16dc05c8a8d01d2054c1bf81d51719019e019800d0aee03042db80e90aca16240338201206e054c0ea8a8c80cf00cc00685770182019c06e8b8c80cf15940e485888067019c1bf80e301d2015c37580e318ca00cc0718c6518ea03a410a8c9d00ae019c0068bab159a14343fc85330d6e05cc22180df06e2196498a869081c730d464480e303aa2b32071c0e3168a16dc07040e380ce256c0548c99005e063a033c11b01c62fdc0338215193a196c0508c8105e2039463a848f0d921e2c5bd806481c7038c03380570abe157464c817301bd03968e78bf700ce085464e8c3501c6015c0508c8101ca322429190250bce08043d98c9881cb038c033821500ae179c1718c9881c71bbc033c06701bb192c1d6912880cf03a42db806681b7001c02b40d381a603242708cb281a7291401d80c919663f8c0ed80be81a30c0c5b740c983c610bc355806a80b300b400d822a808f003406480b3264e0164264865f031a138c2a28047003600ac00b81bd028e0c5c9d6807b1056206c41888c70301032606880a1019103462718059038206ec06a8f3b009e1acc14b80f106864ea434540c980b21acc074888a80b349b402786b31e760ba417582d9264e138c3318fad04aa1c9490291090c82190c2b380f10c26135c9c180591ad20dba02cc6b324be4aac077802b218d00be064864b22ea2d6c6168059005e4e3c01c82e107a20b12064c643248900be049801b005e035c0b780c880b303443258b5b05fa05bc28085630ace491c170821b053a01641058e7b08424db2068d1750072013c96782e104363d6423c40c98be6190c31f8929107e03541cb409d83762072014c0a1013a00a48ec86690f4503060728b80817f030406480bf18850326217813c8183030461f80d1188603249ae80d30aca00348848f3b0442161c5c780db0b7e0f7461440db8402245c81081e517b9034e9b280c9819200ec62280d30a46028461c40d381a2310c0608c451fb61af41b885ed279a21d2068c0d301a230f43318f3b0c96245c2b282d311a9034e620804f26c503460688007188617ac0278b2881a348ec0689327188503462bb935d03161f847b180c90076030461f83550886028462283710d2630e2064c9bd01d24d72060c917018231049cb90ed0ad605cc13d8b290bd630f43259293022e0b3a060d3630bce216205fd3271446030405f8c3c8183502491d40bf8cbe06347c9800d0d664ea427180470056005c0de80ef028e0c5a023c4e30cbe1acc998858101e6127c023854b0d9e500205ec18d0d5a039c1c4861d05721a8a05dc1bb06dd02ce217800d0e4606aa058c15919b500263588669256a3e8c1c282fb038607142a5818526f20022002c0050d8902ae0028596814b00146ab40a3800a358a04fc00527d5025e00280c8811b001480d408b800a404a044cd6f00150176044808b011a0dfc02e820718ca025c3d98577042a2d1c59c8653255a029459d40978f662c9c0e68a7680bb0144046800d18ca15dc10a8bad0eba2e7c1bb805d082614fc5d0408d811201440068c6511d2081c2f38b4318e60b8418981611595022626c8577042a01440068089175a2e7c046853f01422e82046c00d024a104c4db875c8113014400685eb011a04fc3f18089241604bc209894301522ce2046c577042a31dc0978096811715dc10a8051001a0804045808d01121f8c34a408d98ca022c1008577042a0144006808d00661a543f185eb16064bec59c408d81160804028800d082602342098577042a1a543f1920b11822eb45cf853f07022e82046c2010aee0854028800d0d2a1f8c905875c81170804083800d01121f8c0c5408991d2179c905812f18ca31ca043c01109cd01e62e88078810b2cac44c8b5680db01b40e781cd188d01b651281d5149d01a65a485eb193d018e92380dc80c304bc353403385c20582007c2b71eb217ca005c00b1fb228ba005c00b14da13e4007801d81d223ec37a84e6801f0d3c005c00b0ad2298c00782770e89003e00592f50edd002e0058a4b0a3619341cc91270049002e4f0800d00f604c40508a530302466450f879305fa1d6c3a483110402149488485cc800b02ac00287e30316002c05e800b01d223fc04f81db1031002e00287e31ebe02aa002c00d001600140bf80ab006608040078061080604fc17e801d12e101860198201001605fc04f839900ab04e4093403380aa00cc0058fcd02fe027c1cc80ab010a0b1c02480c080ab00cc0bf800b04ee027c1cc80ab0ce6021c04580af0cda391a019c00b000a3f340bf80ab080604fc0d18f5b11d9003e04680890f2e43f4005800502fe027c1cc80ab022a003c4c0813f024d003e005813902fd002e0ab800f000a3194055800b0bd600cc02a870d0caa068c0db4055801e319400585eb0d8600ce04f898503aa21ca007c00f0a3a193400280ab00663aec09540338156472c229870c801f05fc055867302b5002e04f88a103aa) (q (ReplayFast.packedGroup 6 0x32460d8a6507e632d2042c5232772167c2e3837b06f2154c241809f012e1dec384908f227613bc2e58491086501a67de886880cf00043854057800244a2019c001161100c600080330d6600c2025c0011b5900c67b6803080670004018804b00ae019c035862700d236b466080310096015c033806b0c4e01a40198c4880d3019c003804a80cf0004034803100ce172417e8dad235a003401440698002019c2e48b0d0061019e000806700622c34018809300ce012c3138069010a17ac0068bbd26c22942042c0010062015c6d680848127000403380570062147404991270bd60212049c03102de053c663808fa4ae124c2b98571089101b61b8807080cf00c4036806700cb000405781b9001a08946d68ba305fa00a485980b707aa0192036c001006236b4025818b0fc61e347e6800d17460bf436e802919461aa40d34067a76e00c202bc001161200c2025c0310096332402b8ba304f101960009215015e36b428f83ed10de0774014845480af00c442a804b8002189c9db8b0c80830f24002403f8a2e00e600091268063000419680308067076c5284031806200cc56e81db13ad00ce7ec806c80633f640368ab2805714bc420928f07ba0d0c2b28534804315cc018827b0606034406692cc801f003c18f8049001a2e541788ab70cae446c514401b801a2e52007c0c9063e01240d68af51ebe1f8c7e6800f002b00345e8400fa33e2992001c00d17090006a0d82e90002192c319864900060b84007824f0f4e050a007c00100061a0c007832300d5003e000800305c20bac03282d90c6a4eac998801b1a3a34ec2c782c90c96192432780cf00422f3c62e85c3001e33c43df8d330cb61bdc7ff90c7002a479c68b93c7008100862be8d3a8037000417086350c961934327824904ae012c95e87c506360012007c64b0c9210a462e40038006057c00086870c721a0c324864d04864baca0581c10ab2139a001c0010d0e1a0c326864f048610144ae801b0056005ca0787c902921aea000c64b0c6a193c17080010126023c00b814d086200cc6908d311a16032414280eb115a22dc45485ef1aa50006001800112ba212c060867e8003000c01f8103001e1a0c324825b099a34ec69a80010b2a037c2468026800700fc081800f0d0e192c34186490c9a193c12b825b00ae34740008021000600e40f040219a76008438a84251a6a1e9469c40218d0614f433f86f1084a008430940578c6618e49bd403f801e192417480570066037c00580670402098c83480991a5a340c01f80a302be059c68c40a39a0618dc4ae845b1096354406091550662350415781b51a9602946a7409985d2003c32480570066037c00580670402098c834809919fa00fc05180b912ba030623d8a9a8173057c0b38d14814718e431b8d270fbe105469580f7083e34a423b895d081e48ca04cc2e9001e192402b803301be002c033820104c641a42ca85930132057c198895d109602e401f84cd1a7e352415781b50146351a05ccd0108f6341204cc64900ae037c2c98595001e0ba417580330016019c100826320d218cc31c83490132353441b867e81331a0c30d800f0c7218cc174864900ae00cc06f800b00ce0804131906906920bac23d81a080cf0b84033809920d2095467d8d1b0b2a164c68f8d2308f625740af81671a250266343864b0d061934327826319fe00042e085950dce34d441281ca80af003c17480570c9a0bac32482e10d0e192c341864f1536019c00b8051004e19b414582630b821b9c0e5872107c613dc08240679a42095469d405785d2003c100826320d20144696831f03ce340c54d8d4f01ee015c20490dd0daa1b7c7ff87890462031c24340579a9e340c02b800480cb18d40a6806b0065015e02b8d4a802b192c3248c5d183200546784057a0da10646a2403385c2192c324864f002e10c49f48d20801f093c1748251056e1a1c32586390d061924326864f19fe00cc123801f0062051c0e587210072345c0b2800b0192003a01cc6870a8500ce12782510c9233fc1248d1d007e34ec175805101be00cc0af84cd1a6a164420a8d3d03d634e469b80f7083d00ce3248d3b00a2002c0b38d16800b00cc9be8033000a3f4c01c80050066019c02b813307690176291805c8073001401c8033008e04cc33e4039800a00cc01c805700ca179c0998c8680cb076c0324005800a019c02b85eb01322d02002c033009e001204cc04f006501762478fa6800b00cc023805700ba2de402b80b9013200cc07088950bf21acc9938297162a00142f6861d253207641648b3d151e2cea002c37505e219642ae916f05521fe43fd8209040a15f47e687d90e9e1eec2cd8fb1021a45341d88163034a001205cc00d0eb902667ec8b2701c2019e023803280bb00cc02382148067017404c806700660c7c00680c10bd202e458140c181721b72019c03300ba19d204cc06700ae0174017406780ba00cc33a800d03161f8c2fc85e70dba019c565850d002231ca033c675001a1b740c587e30f1a3f3401380af00ce31cc94580e71769019e008867480bb019c01980db0066019c02b80e101323f64060805d00ae08540728b3d164e075453b40e58066062c3f1800d01ca03bc0a9850d002200ea077c03303161f847b1805102e6110c0ea837118621a4c10e8c2a81cb0144050844327b6) (ReplayFast.packedGroup 6 0x347ec90d3000e005400080a9012500067de87e3002e005406482e1114e080404280010075009e0bd8030802f00f400b831f0092080481b8014802f00f401582410442083c1008053019201440138565002e0054031803b180a194c034830b0c5e19e43f086071ec60ff401840698056014406490311809018e01e802b00fe0f1c03187470e921e443f684ce80c700f40158241040201fc1e380c900a200540068069061618bc383402b8056018c0c587e31f9a01ac100801500a6003418881c310bd01ae01e80530a5e4d1a031c03d0056018c2b290a300d60804015806303161f8c3c68fcd002a01c41e38f5080e342f401e406b823e0f1c1eb8e9500d5018e064806316aa4da400a80c900c6062c3f18fcd007a0034038910904021ca4188407181da00f2031c0530076018c03885e906fe02fc055927480e3018c029837f0386014c18a4063807a014c01d818b0fc23d8c3f187971f9a00542b2910904020c2c317834d01b500ae01e802b162e17a460188dd003500ae015803d019219cc0318b250bd2189c612406380a6005401e8049040200ac82087e31f9a1e34185862f09520f1c031402b805600f2029c0e900790126297801a807b00f40038049187a014c403803a80a7001c01e804b15aa012461e81cd1489012601e800700920dfc5ff404980660054178803d0192001c65a865315aa446c522403d8092012c01e8053002a001c7ec809280a7062c3f187970f1a005409780070092070c0298a5501c601c45ec803080a703240038a648093001c00691d1007b4a2c00ac0c9001a001c01e80150ca6012454a8539010e014c93580311f7a4c7c3f1878d00ea418a043c03d00923f644de8007001a4972024c04900f3086c884802e8093005401e800d00f21b749a785e901d22c140a9804901b501e6084803d0057032401540158192003403c86dd254e032403c8007005e005203cc0c9000e00542b2800d007a23bc79d807905fa030203cc007002a1594922802a807b012c7ec800d0192054c00380790a7200547de87e11ec6021c0008007001a2e5446d803d015200c40758b84810f00340a98fbd0fc61e5c3c681c302e2038c0184079a76e03b40e1407789b6006a035c0a5006100060038033014201ac018818b05fa46b43f187e50856000403b8edb03ba32d2024cfbd0fc61e5c3c685e4808b1754018402b8056006a003c0490ce6001c0c587e30f1a029c18380b1000a01e417e8087007e02840008031235a3d9c022837f017e179c93a40878092001c058867318ca021a014c29b04e648541ea80288033146c9da8018811b05bc0b9827702a2023424e81af0876180c23f40e782a2180c30f40b189b6029c18380490336136c05880e70192029c1838007009219cc077872901e21a5c03840f193b20112077c0a7000e062c3f180490cca482a073c9bd009102c602489bd1fb2179c39840a7801a23a403cc007009205bc1c0800700920b847ec807902de254c13b887124921cbc78480a701ea022e145825c81071274471407997460122038c18b0fc23d8c02883e11fa2330c2f680e680933f642bb804900f203bc024800703161fb43ad80510aee17ac078803101e62cb444e89f106aa02c40388371073a1fd43a881c703ae14a4153808a80e305bc0c587e30f1a0bf4339836906ce01c40bb827b008a4c2c04140f381e200c4003816f01de0bf40c580510bd603cc1aa89fb0a46330c9a2837100e227b2079c0f10062001c0b780ef03161f8c3cb878d00a217ac0ed83550a3e2cdc2918cc30dfe0dc403880be81e3012423e40ef809215dc061c1c300f1012602584d9102e02842f580310092062c3f1878d10a6466406180bf039a29e2075c39917a2043c1ba8fdc8007136c00140e78cde00c2072c00b01ca2bcc01f81cf19b10396072803318b903960728af3039a002a072c04b19b2076c53140e1800246b206dc0a1006100a61f383288003000401440cf8002077a066c0010215031e00081fe8183000428040b980020daa05bc001040502be00084fa8157000458640a58002471a051c00121fd027e0009320813700047b64099800207da04bc0010c8d003e0078a18811b05bc221827702a220dc2f84085825e1b04961406d8a2200c2034c6290ca6195c1858b8a8037000c3398155036e000e00380011fb20014006800312422f8c5ca800f0cae0bc404b8c4f0cf21f8c3f087eb0f2e3d8c3d7902d024a062401880852642317a001c0c91fb20034001808d0132006c5e88b71135e003c0358069206e1fb43ad828900da0e7200dc0991fb200341ba809b013e0bc40349211120e1f843f681630e96006a04fc52b021d026e00080991fb236b40074099812e302c0ed8a18812f1364001408d9fb2000c046800f154e13640ea8c0a811b004c001401ba4220bc432b93cf0eb626541ba8fdb03f2228c23782a7035203e496f808c800703247ec8093002a3f64049809b1fb2024c0018fd90126032403487e11ec6006c90981db0a420034964810e80373f6400d8093819201a43f0874b0fc63f34049809904fe025c03487ed0eb61f843a58f63143220e41de8a292426489445182a301550266064809300d21f8c7e687ed0eb6026450c83bd13e64d5c5144099819201a43f0874b0fc63f3404bc097017e1ce45ff4097819201a403087e28127)))) (q (q (ReplayFast.packedGroup 6 0x44054801f0006001c024805903aa014a003c01100263ec400b873f1ec6196c2f585e90002001c00c8fb10e8e1e4425785eb078e17a400090bd000d00261bf800906fe002e0348093039a002a004c0090049006602280430a42155200bc01900d500468e7801709ba006c26c84dd002e004403e40179d3e137426d83e50a6216dc0ca805b16e642f409b81aa8023137400883eb00223a7c00b81350022166400681aa802f136c008800d0b6e0502008c4dd000217ac00884dd002d004626e801109b202c2011c07503a2006e03c8017809600cc03a81c300c6006c0478016803701d403181c3003649ec07e88eb02d2033c068401b8096005e01980750386189c000802300ea000c0e186270002005c00d8037007201a40338523006a014432d837505e240942bd805c806b000c03a8067006a070c00d82fd020e0da405a83710d261fe43c6879701c500e603a81c30c4e01e201bc075006d00d600b8075038605b43138001004600d401bc5eb00dd00d603a80030386189c000801b0bd6019c8c387990f1e4ba400540238bd601aa00dc0270035005e0068187002d006e001802f0036025406580d501ae03640118073033e0d6a00dc04b005e01d40e1803901a20664234886f006e0db400d803500ca176c26380a2807300e401e806480e7009c017807280eb147c007c09b0d66001405c800e803f003400f40318a0a00c2039c50700610196284803080871104018403d888a00c201cc4a1006100d62518030805f144c018402d893600c2015c0d31969007e00f9175007a00862f580dd0001007e0428021007a17ac00080e9003d00864de8085003f054c0ea8017802e008400f8006804317a42f3803d276e000200fc017003e00042f58ba30079007e31380168033024c0ea8068800730b4334842f0d5a007c32186230032096c12b8fc10b12000a00cc6ad0c460bac0169331005e007c3228019060a0c0c29d842f038600d47e08263007202240df80bd004200aa01cc00d07f602cc78840358d5a188c00f86430e4a10bc29d80c3005b1ab4311842f070a3e8c7a182ed21ea027200fc42f003e0ad4356818d0c464e54175895d006a0e4c05d401f8d5a188c175802d006a14ec21781c30d5a186c01c801e806b1ab435081450d49007e01a801f06ce02bc432402f8a7610bc0e186ad0cd60e3c96c91e111ca0332015c0010bd6018a010c53b008e027c04b81d50149006604c8120800b003c002802f22ea266c26d849d005602340488ba30296008404a80ad089600dc00c8113008500ae173872a800b00344de800514b20d840154005801e0014017917511ba089403282df0272049c1c6808b02a1019600288dd044a00bc24e917505ca2374112836d05c2188c040861f01ce0312002c02f000a4b3c0004005800a0284018802f137a45d42f38007272e02d42de855d00ca01cc03a82010b061edc3c88f6680eb0b7c09c808d024d01ce8ba801280cb0f24009c03b017e07540094039872619a405e402f84ee003a015cba301c100a62f38006801f001c01785e70001001e06480750a3600e404380070056028406380750a3600e4053800f00fe01cc0ee802900ca1b74100902500ed01e62f5800080eb036c003802b016e01d403c80c90006118c060408780ea021c0e7800a819300bc063c0b703860306007807f016e01d40ea8086816f26f4074800280030004072408980020222005c001001500960008024816b000406f40b1800208f2055c00108e102a600088de814f00043e140a58002221204fc0011331025e000893681270004542408780022bea042c001173501fe0008c6680f3000465e40778002308a03ac00119c101ce00089c280e300045f4406f80022d4a035c00116d101a60008b3480cf00045be4063800222c202fc001182101660008c6a80a70004672405180022c8a024c00115fd00f60008b0e8057000467c401780022a6200ac0011559004e0008ad8801f00cc00080670062473c65e8013001a1b740c0800e8027000400686dd239e1202007c0010245002600080e90bd60392003c001000e319c00780090002001c8ba8c66801f03a4000800718ce45d4481400783c6000400686dd013e2bec61192af197a120444f87470f22001c67093bb233200c2003c001013e075457d40039206000600080031246004c7ec8007001e1f32001c015000603a400b800d00b100560018015002e1adc00085150026486c94c895505d609541248477034202d200ac0150001000e000802b000600ac00b8013001a16a401e800109b60034015801721aa0bfc0f9805f02fa19c404b403d9aea0002015c02b03161f8c7e680010402004c7ec800d1d3e049418881f480573f640d98000802f0004009806f00ed004e02580170386004c000401b82f200c200bc017003619c4000802b0966000400b801b00560f9c1ea80c711d620cc000402b8002005c00d851d1aea124c338813b026a00f49da802a807b00040098cd680570bf405b401789b6000200ac4e50035003e26c8001800201e400b4001802a001c7ec8001148a00ac007857f13b500ae00a8fd9000e024c00380010192299441e8017015229840b5804b14a9000600a93610002012c7ec8007124e02fa000cfd9002a0034003802b00024744945803b24ce02fa015c0150192001c0394001802e) (ReplayFast.packedGroup 4 0x5c010803f0062009432e87f90d1e148c01680090085005e0098005002e008c50c8019013607345534021804a0ac2003c00700f600fc0ed8152800f001c01080050bd6009a00dc16d00350056008801515b50076008801c804b17b401c4017806a005c2f58007004a00fc58d4025806a17ac00b800713ce076c012402f86ea0bc48129213064a26d410387f9045e069407c8fcd1f6240f496f93f8801f00bc0074035806a011a000c1330001012e7ec830e80933f641de40479f820002022cfd90fed010e7ec87cc807b4bcc0004039a61a000201bc4e3000100d6331800080673f6405f40319fb2313a014cfd91451009e7ec8b94804b3f6458940239fb22f8a010cfd91601007e7ec8c5e803b00544ea401b9f6e009a00cc6b30001002e0088001008e336c01d8041001a054c9938c1305e2297401d81530016464200ac001002a138401d401786a6000200acfd903aa02fa009d327000100262908523005e0022005c0ff02a5001e0278000800b011c000c00722ea00740008029000a43d413b8443220e0c140418054800f008c0034009804e00c2003c00701d2000432885eb0015001e003801f0022002401080aa8013001c0088009004201ba004c00700ae01b400f80090302008402840078012001c00a805f03aa01c2003c01f060e)) (q (ReplayFast.packedGroup 2 0x5c020855d0cba001c1788631091e036a004c03700120044003801705e2000c0028013148a29940148049004a0aa456f92970836080416487f9045a3f341308fb1009a04948e88197003643ac52a40098022005c0028007001200cc010802a8013000c0028009003e00fc0ed800a8013001c0308005000e) (q (ReplayFast.packedGroup 1 0x112001c0110012005c0018007001600cc2f58013149a007401f89ed004a2b7c007803b0a4600ba009c0110066000c00c802101360052005c009006e) (ReplayFast.packedGroup 0 0xd000a00f4000803f0006012a000c03f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32451 : (runProg 6 (evenMask 217) (s32451,get4 s32451 0) p32451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h93 h94 h102 h104 h107 h108 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3895 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R Z4787 u76 76),Z864,Z864⟩,⟨(R u107 Z1799 107),Z5468,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 Z2853 120),Z6866,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u84 Z186 84),Z4114,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1077,Z4932,Z1077,Z1077⟩,⟨Z2035,Z5685,Z2035,Z2035⟩,⟨(R Z3119 u116 116),Z7112,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4347,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5195,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z6002,Z2339,Z2339⟩,⟨Z3430,(R Z7668 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u93 Z641 93),Z4647,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1581 93),Z5315,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u54 Z2579 54),Z6753,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4000 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z4826 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1846 108),Z5502,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6892,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u102 Z286 102),Z4227,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1132 7),Z4956,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5763,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3258 u125 125),(R Z7248 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4445,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5218,Z1358,Z1358⟩,⟨Z2401,(R Z6394 u116 116),Z2401,Z2401⟩,⟨Z3501,(R Z7741 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨Z1639,Z5355,Z1639,Z1639⟩,⟨Z2651,Z6793,Z2651,Z2651⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4031 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R Z4848 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1905 102),Z5613,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2961 121),Z6953,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4268,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),Z4992,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5817,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3319,(R Z7322 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z487 u76 76),Z4475,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1389,Z5253,Z1389,Z1389⟩,⟨Z2437,(R Z6594 u116 116),Z2437,Z2437⟩,⟨Z3564,(R (R Z7789 u104 104) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),Z4715,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5397,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,(R Z6816 u116 116),Z2680,Z2680⟩,Z3795⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4890 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1986 7),Z5643,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7025 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4298,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5031,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5848,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3373,(R Z7578 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z540 u76 76),Z4562,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1485 93),Z5291,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2518 57),Z6720,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3633⟩,⟨⟨(R u16 Z782 16),(R Z4749 u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6841 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3974 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R Z4793 u76 76),Z884,Z884⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨(R u120 Z2857 120),Z6871,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1089 54),Z4937,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5691,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,Z5202,Z1296,Z1296⟩,⟨(R Z2346 u125 125),Z6078,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3446,(R Z7690 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z653 16),Z4654,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1589,Z5325,Z1589,Z1589⟩,⟨(R (R Z2608 u116 116) u118 118),Z6758,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4011 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R Z4832 u76 76),Z910,Z910⟩,⟨(R (R Z1867 u104 104) u116 116),Z5588,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2941 57),(R Z6896 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z290,Z4236,Z290,Z290⟩,⟨(R u7 Z1141 7),Z4961,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5770,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3263 u125 125),(R Z7256 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z450,Z4450,Z450,Z450⟩,⟨(R Z1365 u28 28),Z5237,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2415,Z6426,Z2415,Z2415⟩,⟨Z3517,(R Z7751 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4688,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1659,Z5359,Z1659,Z1659⟩,⟨Z2657,Z6800,Z2657,Z2657⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4043 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R Z4864 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1955 102),Z5626,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6975,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4282,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z4997,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5826,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3327,Z7347,Z3327,Z3327⟩⟩,⟨⟨Z491,Z4489,Z491,Z491⟩,⟨Z1393,Z5269,Z1393,Z1393⟩,⟨(R u107 Z2444 107),Z6642,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3570,(R Z7801 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u16 Z768 16),Z4730,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1726,Z5402,Z1726,Z1726⟩,⟨Z2719,Z6821,Z2719,Z2719⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z4896 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z5649,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7046,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z334,Z4308,Z334,Z334⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5038,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2295,Z5855,Z2295,Z2295⟩,⟨Z3380,(R Z7591 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u16 Z557 16),Z4571,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5296,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z6729 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨(R u1 Z817 1),(R Z4771 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1757 102),Z5441,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6846 u28 28) u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3984 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R Z4798 u76 76),Z895,Z895⟩,⟨Z1824,Z5492,Z1824,Z1824⟩,⟨Z2862,(R Z6881 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4203,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z4944,Z1108,Z1108⟩,⟨(R u57 Z2100 57),Z5696,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7155,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4424,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5207,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6162 u116 116),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3454,Z7705,Z3454,Z3454⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4659,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1594 93),Z5344,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2619,Z6765,Z2619,Z2619⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4020 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z4837 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1893 u38 38),Z5593,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6905,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z294,Z4248,Z294,Z294⟩,⟨(R u7 Z1148 7),Z4979,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5775,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3294 126),(R Z7273 u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z459,Z4455,Z459,Z459⟩,⟨Z1373,Z5242,Z1373,Z1373⟩,⟨(R Z2427 u43 43),(R Z6486 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3524,(R (R Z7768 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),Z4695,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z5375,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2661 u116 116),Z6807,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),(R Z4877 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5633,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z3018,(R Z6992 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),Z4287,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),Z5013,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2230 107),Z5834,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,(R (R Z7390 u104 104) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z499,Z4494,Z499,Z499⟩,⟨Z1427,Z5273,Z1427,Z1427⟩,⟨(R u16 Z2463 16),(R Z6702 u116 116),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3579,(R Z7821 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u16 Z772 16),(R Z4736 u76 76),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u102 Z1739 102),Z5407,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2735,Z6826,Z2735,Z2735⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4098,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1051 93),Z4921,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1998,Z5667,Z1998,Z1998⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7055,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4318,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),Z5043,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5862,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3386,(R Z7596 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z621,Z4587,Z621,Z621⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨(R u121 Z2550 121),Z6739,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3651⟩,⟨⟨(R u65 Z845 65),(R Z4777 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,Z5448,Z1771,Z1771⟩,⟨Z2838,(R Z6854 u116 116),Z2838,Z2838⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3991 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z4807 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,Z5497,Z1831,Z1831⟩,⟨(R u120 Z2913 120),Z6888,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z268,Z4222,Z268,Z268⟩,⟨(R (R Z1126 u94 94) u118 118),Z4950,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z5703,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3246,Z7182,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z424 65),Z4438,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),Z5214,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2390 126),(R Z6226 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,(R Z7735 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4668,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1606,Z5348,Z1606,Z1606⟩,⟨Z2632,Z6772,Z2632,Z2632⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R Z4025 u76 76),Z35,Z35⟩,⟨Z943,(R Z4843 u76 76),Z943,Z943⟩,⟨(R u102 Z1899 102),Z5609,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2953 121),Z6925,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4262,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z4986,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2175 108),Z5781,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7285 u104 104) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z483,Z4466,Z483,Z483⟩,⟨Z1379,Z5248,Z1379,Z1379⟩,⟨Z2431,(R (R Z6550 u28 28) u104 104),Z2431,Z2431⟩,⟨Z3547,(R Z7777 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5381,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6811,Z2665,Z2665⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z4885 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5638,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z3029 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4291,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5019,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5841,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3353,Z7549,Z3353,Z3353⟩⟩,⟨⟨(R Z519 u43 43),Z4506,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1435 84),Z5286,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6715,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3616⟩,⟨⟨(R u16 Z776 16),(R Z4744 u76 76),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1746,Z5414,Z1746,Z1746⟩,⟨Z2761,(R Z6834 u104 104),Z2761,Z2761⟩,Z3835⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4104,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1060 93),Z4927,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),Z5680,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7063 u104 104),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4324,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 Z1270 121),Z5049,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2325,Z5871,Z2325,Z2325⟩,⟨Z3424,(R (R Z7625 u104 104) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z632,Z4635,Z632,Z632⟩,⟨Z1571,Z5308,Z1571,Z1571⟩,⟨(R u54 Z2566 54),(R Z6746 u116 116),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3666⟩,⟨⟨(R u65 Z853 65),(R Z4782 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),Z5453,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2848 u56 56),(R Z6861 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3923,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z869,(R Z4789 u76 76),Z869,Z869⟩,⟨(R u107 Z1805 107),Z5469,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 Z2854 120),(R Z6867 u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z189 u76 76),Z4115,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1079,Z4933,Z1079,Z1079⟩,⟨Z2048,Z5687,Z2048,Z2048⟩,⟨(R u126 Z3200 126),(R Z7128 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4348,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5196,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2342 u125 125),(R Z6022 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3437,(R Z7671 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u93 Z644 93),Z4650,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1582 93),Z5320,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2584 u58 58),(R Z6754 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4002 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,(R Z4828 u76 76),Z907,Z907⟩,⟨Z1848,Z5504,Z1848,Z1848⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6893,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z287,Z4230,Z287,Z287⟩,⟨(R u7 Z1135 7),Z4958,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5764,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3259 u125 125),(R Z7249 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z436,Z4446,Z436,Z436⟩,⟨(R Z1362 u28 28),Z5220,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2404,Z6398,Z2404,Z2404⟩,⟨Z3503,(R (R Z7743 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4679,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1654 u94 94),Z5356,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2652,Z6794,Z2652,Z2652⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4032 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R Z4860 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1911,Z5615,Z1911,Z1911⟩,⟨(R u121 Z2962 121),Z6958,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4274,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z4994,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5819,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3322,Z7332,Z3322,Z3322⟩⟩,⟨⟨(R Z488 u76 76),Z4476,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1390,Z5254,Z1390,Z1390⟩,⟨(R u107 Z2438 107),Z6602,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3566,Z7795,Z3566,Z3566⟩⟩,⟨⟨(R Z754 u80 80),Z4716,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1704 65),Z5398,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6817,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4074,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4892 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1987 7),Z5645,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7037,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4300,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5032,Z1222,Z1222⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5849,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3375,(R Z7588 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z547 16),Z4563,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u93 Z1487 93),Z5292,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2535 121),Z6724,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩,⟨⟨(R u16 Z783 16),(R Z4750 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1754,Z5437,Z1754,Z1754⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6842 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3975 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),(R Z4794 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1819,Z5488,Z1819,Z1819⟩,⟨(R u120 Z2858 120),(R Z6872 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4192,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u30 30),Z4939,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2055 u56 56),Z5692,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3211,(R Z7136 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),Z4363,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5203,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),(R Z6094 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3449,(R Z7691 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u16 Z654 16),Z4655,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u93 Z1590 93),Z5326,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2611 u118 118),(R Z6759 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4012 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R Z4833 u76 76),Z915,Z915⟩,⟨Z1871,Z5590,Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u102 Z291 102),Z4239,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1143 7),Z4962,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5772,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3291 126),Z7265,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z452,Z4451,Z452,Z452⟩,⟨(R Z1366 u28 28),Z5239,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2417,(R Z6430 u104 104),Z2417,Z2417⟩,⟨Z3519,(R (R Z7752 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z4690,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5361,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6803,Z2658,Z2658⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4044 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R Z4866 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1957 102),Z5628,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6976,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4283,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,Z4998,Z1184,Z1184⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5827,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3331,(R Z7356 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z492 u76 76),Z4490,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1421,Z5270,Z1421,Z1421⟩,⟨(R u107 Z2446 107),(R Z6646 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3572,(R (R Z7810 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u16 Z769 16),Z4731,(R u16 Z769 16),(R u16 Z769 16)⟩,⟨(R Z1734 u38 38),Z5403,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u54 Z2722 54),Z6822,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4089,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),(R Z4897 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),Z5652,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),Z7047,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4310,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5040,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2310,Z5856,Z2310,Z2310⟩,⟨Z3382,(R (R Z7592 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4575,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5297,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z6731,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩,⟨⟨(R u1 Z823 1),(R Z4772 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5442,Z1758,Z1758⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6847 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3986 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z4800 u76 76),Z897,Z897⟩,⟨Z1825,Z5493,Z1825,Z1825⟩,⟨Z2865,Z6884,Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4204,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z4945,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5697,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7156 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4430,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5209,Z1322,Z1322⟩,⟨(R u126 Z2384 126),Z6178,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z7713 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z683,Z4660,Z683,Z683⟩,⟨(R u93 Z1595 93),Z5345,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2620,Z6766,Z2620,Z2620⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4022 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z4839 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1894 u38 38),Z5594,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2949 121),Z6918,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4250,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),Z4983,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2164 108),Z5777,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7275,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z472,Z4462,Z472,Z472⟩,⟨Z1374,Z5243,Z1374,Z1374⟩,⟨(R u107 Z2428 107),(R Z6534 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3531,Z7769,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z4696,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5376,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),(R Z6808 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),(R Z4881 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5634,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z3019 57),(R Z6994 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4288,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5014,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u107 Z2233 107),Z5837,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z514,Z4495,Z514,Z514⟩,⟨(R u84 Z1429 84),Z5275,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6710 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3612,(R (R Z7825 u104 104) u116 116),Z3612,Z3612⟩⟩,⟨⟨(R u16 Z773 16),(R Z4739 u76 76),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1741,Z5410,Z1741,Z1741⟩,⟨(R Z2745 u61 61),Z6828,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3825⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,⟨(R u93 Z1054 93),Z4922,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2016 71),Z5668,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4319,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1245 57),Z5045,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5864,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,(R Z7610 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z625 u29 29),Z4623,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1558,Z5303,Z1558,Z1558⟩,⟨(R u121 Z2551 121),Z6741,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3656⟩,⟨⟨(R u65 Z847 65),(R Z4778 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),Z5449,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2840,Z6856,Z2840,Z2840⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3992 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R Z4808 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,Z5498,Z1834,Z1834⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6889,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z269 u38 38),Z4223,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4951,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5704,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3247,(R Z7217 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),Z5215,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6350,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3475,(R Z7738 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4670,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u16 Z1614 16),Z5350,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2634,Z6773,Z2634,Z2634⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4026 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z944 84),(R Z4844 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1900 102),Z5610,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2955 121),Z6926,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4263,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),Z4987,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2177 108),Z5782,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3306 126),(R Z7290 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z484,Z4467,Z484,Z484⟩,⟨Z1384,Z5250,Z1384,Z1384⟩,⟨(R u107 Z2433 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3550,Z7779,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),Z4706,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5390,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z6812,Z2668,Z2668⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),(R Z4887 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1977,Z5639,Z1977,Z1977⟩,⟨(R u57 Z3031 57),(R Z7000 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4292,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),Z5020,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5842,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3355,(R Z7550 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z531,Z4508,Z531,Z531⟩,⟨(R u84 Z1438 84),Z5287,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2507,Z6717,Z2507,Z2507⟩,Z3619⟩,⟨⟨(R u16 Z777 16),(R Z4745 u76 76),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u102 Z1749 102),Z5431,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2764,(R Z6837 u116 116),Z2764,Z2764⟩,Z3837⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4106,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1067 93),Z4929,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2022 71),Z5681,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7092,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4330,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1271 121),Z5052,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2332,Z5974,Z2332,Z2332⟩,⟨Z3425,Z7636,Z3425,Z3425⟩⟩,⟨⟨(R u93 Z635 93),Z4642,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1572,Z5309,Z1572,Z1572⟩,⟨(R u54 Z2567 54),Z6748,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3670⟩,⟨⟨(R u65 Z854 65),(R Z4783 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1793 107),Z5465,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2849 u56 56),Z6862,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3947,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R Z4791 u76 76),Z873,Z873⟩,⟨(R u107 Z1808 107),Z5472,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 Z2855 120),Z6868,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z194,Z4116,Z194,Z194⟩,⟨Z1082,Z4935,Z1082,Z1082⟩,⟨(R Z2052 u38 38),Z5688,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3202 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4351,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5198,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2344 u125 125),Z6026,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3443,(R Z7673 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z647,Z4651,Z647,Z647⟩,⟨(R u93 Z1583 93),Z5321,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2596,Z6756,Z2596,Z2596⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4004 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z4830 u76 76),Z908,Z908⟩,⟨(R u108 Z1853 108),Z5505,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u102 Z288 102),Z4232,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1137 7),Z4959,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨(R Z3260 u125 125),(R Z7254 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z440,Z4447,Z440,Z440⟩,⟨(R Z1363 u28 28),Z5221,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,(R Z6410 u28 28),Z2409,Z2409⟩,⟨Z3505,(R (R Z7746 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4686,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5357,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2655,Z6795,Z2655,Z2655⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4034 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z4862 u76 76),Z958,Z958⟩,⟨Z1914,Z5616,Z1914,Z1914⟩,⟨(R u121 Z2963 121),(R Z6961 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4275,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z4995,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5823,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3323,(R Z7333 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z489 u76 76),Z4482,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1391,Z5256,Z1391,Z1391⟩,⟨(R u107 Z2439 107),(R Z6622 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3568,(R Z7798 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u16 Z761 16),Z4718,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1706,Z5399,Z1706,Z1706⟩,⟨(R (R Z2689 u20 20) u56 56),Z6818,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4893 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1990 7),Z5646,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z7041,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4306,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1223 120),Z5036,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2279 108),Z5852,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3376,(R Z7589 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z548,Z4564,Z548,Z548⟩,⟨(R u93 Z1490 93),Z5293,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2538 121),Z6725,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3641⟩,⟨⟨Z811,(R Z4768 u76 76),Z811,Z811⟩,⟨(R u102 Z1755 102),Z5438,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2771 u125 125),(R (R Z6843 u28 28) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3976 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R Z4795 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,Z5489,Z1821,Z1821⟩,⟨(R u120 Z2859 120),(R Z6875 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4196,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z4940,Z1103,Z1103⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z3231,Z7149,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z396 1),Z4364,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5204,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R Z6130 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,(R (R Z7695 u28 28) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z657,Z4656,Z657,Z657⟩,⟨(R u93 Z1591 93),Z5340,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6761,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4018 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z4834 u76 76),Z917,Z917⟩,⟨Z1883,Z5591,Z1883,Z1883⟩,⟨(R u57 Z2946 57),(R Z6899 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4240,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1145 7),Z4964,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5773,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7267 u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z453,Z4452,Z453,Z453⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨(R Z2423 u43 43),(R Z6442 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,(R Z7753 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),Z4691,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5362,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,(R Z6804 u116 116),Z2659,Z2659⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4046 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R Z4867 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1959 102),Z5630,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6979,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4285,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),Z5000,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5830,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3333,(R Z7378 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z493,Z4491,Z493,Z493⟩,⟨(R u84 Z1422 84),Z5271,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2451,Z6650,Z2451,Z2451⟩,⟨Z3574,(R Z7815 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u16 Z770 16),(R Z4734 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R Z1735 u38 38),Z5404,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u54 Z2725 54),Z6823,(R u54 Z2725 54),(R u54 Z2725 54)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z4899 u76 76),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z5665,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7050,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4311,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u120 Z1228 120),Z5041,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5858,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,(R Z7594 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5298,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6735,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩,⟨⟨(R u65 Z840 65),(R Z4774 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5444,Z1762,Z1762⟩,⟨Z2825,Z6849,Z2825,Z2825⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3988 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R Z4801 u76 76),Z899,Z899⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨Z2866,Z6885,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4205,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4946,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z5698,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7165 u104 104) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4431,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5210,Z1328,Z1328⟩,⟨(R u126 Z2386 126),Z6182,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R Z7721 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z685,Z4666,Z685,Z685⟩,⟨Z1598,Z5346,Z1598,Z1598⟩,⟨Z2623,Z6767,Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4023 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R Z4841 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1895 u38 38),Z5596,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4251,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z4984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2166 108),Z5778,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3303 126),(R Z7276 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z473,Z4463,Z473,Z473⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨Z2429,(R Z6542 u28 28),Z2429,Z2429⟩,⟨Z3545,(R Z7774 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),Z4702,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z6809,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4058,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R Z4883 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5636,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z3020 57),(R Z6995 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4289,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1209 84),Z5015,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2234 107),Z5838,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3351,Z7506,Z3351,Z3351⟩⟩,⟨⟨(R Z515 u43 43),Z4496,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1431 84),Z5276,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2481 108),Z6713,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3613,(R Z7830 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z774 16),(R Z4741 u76 76),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u102 Z1743 102),Z5411,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2757,Z6832,Z2757,Z2757⟩,Z3830⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4100,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1056,Z4924,Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z5670,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7061,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4320,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z5046,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2321 u61 61),Z5865,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,(R Z7613 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u93 Z628 93),Z4627,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1560,Z5305,Z1560,Z1560⟩,⟨Z2556,(R Z6743 u104 104),Z2556,Z2556⟩,Z3663⟩,⟨⟨(R u65 Z849 65),(R Z4779 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5450,Z1788,Z1788⟩,⟨Z2842,Z6857,Z2842,Z2842⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3998 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z4809 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1837,Z5499,Z1837,Z1837⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6890,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z270 u38 38),Z4225,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4953,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5707,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3255,Z7232,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z428 65),Z4442,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u94 94),Z5216,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2393 126),(R Z6362 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,(R (R Z7739 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z703 u94 94),Z4671,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5351,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z6774 u104 104),Z2635,Z2635⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4028 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z4845 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1902 102),Z5611,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2956 121),Z6947,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4264,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z4989,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,Z5784,Z2187,Z2187⟩,⟨Z3317,Z7314,Z3317,Z3317⟩⟩,⟨⟨Z485,Z4473,Z485,Z485⟩,⟨Z1386,Z5251,Z1386,Z1386⟩,⟨(R u107 Z2434 107),(R Z6566 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3551,(R Z7780 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z748 71),Z4707,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z5391,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R Z6813 u104 104),Z2669,Z2669⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),(R Z4888 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),Z5641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z7017 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4295,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),Z5029,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5843,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3357,(R (R Z7559 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z535 107),Z4510,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1443 u76 76),Z5288,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u57 Z2509 57),Z6718,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩,⟨⟨(R u16 Z778 16),(R Z4746 u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u102 Z1750 102),Z5433,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6839 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3840⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4107,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1072,Z4930,Z1072,Z1072⟩,⟨(R u71 Z2023 71),Z5682,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3107 108),(R Z7097 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z344 7),Z4342,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5053,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2334,Z5978,Z2334,Z2334⟩,⟨Z3427,(R Z7645 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u93 Z637 93),Z4643,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1579 u29 29),Z5312,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u54 Z2573 54),Z6751,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3680⟩,⟨⟨(R u65 Z856 65),(R Z4784 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1796 107),Z5466,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2850 u56 56),Z6863,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R Z4792 u76 76),Z882,Z882⟩,⟨Z1814,Z5482,Z1814,Z1814⟩,⟨(R u120 Z2856 120),(R Z6869 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4119,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z4936,Z1088,Z1088⟩,⟨(R (R Z2053 u38 38) u56 56),Z5689,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 Z3205 126),(R Z7134 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,Z4356,Z387,Z387⟩,⟨Z1288,Z5201,Z1288,Z1288⟩,⟨(R Z2345 u125 125),Z6030,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3445,(R Z7688 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z652,Z4652,Z652,Z652⟩,⟨Z1588,Z5322,Z1588,Z1588⟩,⟨(R (R Z2607 u116 116) u118 118),Z6757,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4010 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z4831 u76 76),Z909,Z909⟩,⟨(R u108 Z1859 108),Z5508,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u102 Z289 102),Z4235,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1139 7),Z4960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z5769,Z2145,Z2145⟩,⟨(R Z3261 u125 125),(R (R Z7255 u28 28) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z446,Z4448,Z446,Z446⟩,⟨(R Z1364 u28 28),Z5235,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2411,Z6422,Z2411,Z2411⟩,⟨Z3506,(R (R Z7749 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4687,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5358,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2656,Z6799,Z2656,Z2656⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4042 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z4863 u76 76),Z969,Z969⟩,⟨Z1923,Z5625,Z1923,Z1923⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6972 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4276,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z4996,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5824,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3326,Z7337,Z3326,Z3326⟩⟩,⟨⟨(R Z490 u76 76),Z4486,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1392,Z5257,Z1392,Z1392⟩,⟨(R u107 Z2440 107),(R Z6634 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3569,Z7800,Z3569,Z3569⟩⟩,⟨⟨(R u16 Z764 16),Z4719,(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1712,Z5401,Z1712,Z1712⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6819 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4894 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1992 7),Z5648,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),(R Z7043 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4307,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),Z5037,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5853,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3378,(R Z7590 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z551 16),Z4567,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5294,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z6726 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨(R u1 Z814 1),(R Z4769 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1756 102),Z5439,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6845 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3982 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R Z4797 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z5490,Z1822,Z1822⟩,⟨(R u120 Z2860 120),(R (R Z6876 u104 104) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4202,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z4942,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5694,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7153 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4422,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5206,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2380 126),Z6146,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,Z7698,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z663 16),Z4658,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u93 Z1592 93),Z5342,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2613,(R Z6762 u116 116),Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4019 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R Z4836 u76 76),Z935,Z935⟩,⟨Z1885,Z5592,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u102 Z293 102),Z4247,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1146 7),Z4965,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5774,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3293 126),(R Z7270 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z456,Z4454,Z456,Z456⟩,⟨Z1372,Z5241,Z1372,Z1372⟩,⟨(R Z2426 u43 43),Z6446,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3522,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),Z4692,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5374,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),Z6806,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4047 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),(R Z4876 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1968 102),Z5632,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4286,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5001,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5833,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3337,(R Z7381 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z496,Z4492,Z496,Z496⟩,⟨(R u84 Z1425 84),Z5272,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2454,(R (R Z6682 u104 104) u116 116),Z2454,Z2454⟩,⟨Z3575,(R Z7817 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z771 16),(R Z4735 u76 76),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R Z1738 u38 38),Z5406,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u54 Z2729 54),(R Z6824 u104 104),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),(R Z4900 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),Z5666,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7051 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4312,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),Z5859,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,(R (R Z7595 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z620 u29 29),Z4583,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5301,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2548 121),(R Z6738 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩,⟨⟨(R u65 Z843 65),(R Z4776 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5446,Z1765,Z1765⟩,⟨Z2836,(R Z6851 u104 104),Z2836,Z2836⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3990 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z4806 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1830,Z5495,Z1830,Z1830⟩,⟨Z2877,Z6887,Z2877,Z2877⟩⟩,⟨⟨Z247,Z4215,Z247,Z247⟩,⟨(R Z1125 u118 118),Z4948,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),Z5701,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3245,Z7176,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z422 65),Z4432,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),Z5212,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6194 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3471,(R Z7734 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4667,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1604,Z5347,Z1604,Z1604⟩,⟨Z2629,Z6768,Z2629,Z2629⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4024 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R Z4842 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1898 102),Z5597,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2952 121),(R Z6922 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4252,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z4985,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2173 108),Z5779,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7284 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z476,Z4464,Z476,Z476⟩,⟨Z1376,Z5246,Z1376,Z1376⟩,⟨Z2430,(R Z6546 u28 28),Z2430,Z2430⟩,⟨Z3546,Z7776,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),Z4703,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5380,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),Z6810,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4059,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z4884 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5637,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3022 57),(R Z6998 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4290,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),Z5017,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2241 107),Z5839,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3352,(R Z7547 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u43 43),Z4498,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1433,Z5285,Z1433,Z1433⟩,⟨(R u108 Z2486 108),Z6714,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3615,(R (R Z7846 u104 104) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u16 Z775 16),(R Z4743 u76 76),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R u102 Z1744 102),Z5413,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2758,Z6833,Z2758,Z2758⟩,Z3833⟩⟩,⟨⟨⟨Z163,Z4103,Z163,Z163⟩,⟨(R u93 Z1058 93),Z4925,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2019 71),Z5671,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7062,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4322,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5047,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2323,Z5868,Z2323,Z2323⟩,⟨Z3422,(R Z7616 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z631 93),Z4631,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1563,Z5306,Z1563,Z1563⟩,⟨Z2560,Z6745,Z2560,Z2560⟩,Z3665⟩,⟨⟨(R u65 Z851 65),(R Z4780 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),Z5452,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2843,(R Z6858 u104 104),Z2843,Z2843⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3999 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z4811 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1844 u44 44),Z5501,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6891 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z271 u38 38),Z4226,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1129,Z4954,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5762,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3257,Z7241,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z430 65),Z4443,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5217,Z1341,Z1341⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6374,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3500,(R Z7740 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4675,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1637,Z5353,Z1637,Z1637⟩,⟨Z2637,(R Z6777 u116 116),Z2637,Z2637⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4030 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R Z4847 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1903 102),Z5612,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2957 121),Z6950,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4266,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),Z4990,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5785,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3318,Z7320,Z3318,Z3318⟩⟩,⟨⟨Z486,Z4474,Z486,Z486⟩,⟨Z1388,Z5252,Z1388,Z1388⟩,⟨Z2435,Z6574,Z2435,Z2435⟩,⟨Z3563,(R Z7785 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),Z4714,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5393,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2674,Z6815,Z2674,Z2674⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4889 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1984 7),Z5642,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),(R Z7020 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4296,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z5030,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5845,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3359,(R Z7568 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z538 107),Z4559,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1484 93),Z5290,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2512 57),Z6719,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3632⟩,⟨⟨(R u16 Z780 16),(R Z4747 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u102 Z1751 102),Z5435,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6840 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4108,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1076,Z4931,Z1076,Z1076⟩,⟨(R Z2024 u104 104),Z5683,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u108 Z3116 108),Z7104,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z361 71),Z4343,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),Z5056,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R Z5990 u28 28),Z2336,Z2336⟩,⟨Z3428,Z7667,Z3428,Z3428⟩⟩,⟨⟨Z638,Z4644,Z638,Z638⟩,⟨(R u93 Z1580 93),Z5314,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2576,Z6752,Z2576,Z2576⟩,Z3689⟩,⟨⟨Z859,(R Z4786 u76 76),Z859,Z859⟩,⟨Z1797,Z5467,Z1797,Z1797⟩,⟨(R u120 Z2852 120),(R Z6864 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32451 ok32451)
