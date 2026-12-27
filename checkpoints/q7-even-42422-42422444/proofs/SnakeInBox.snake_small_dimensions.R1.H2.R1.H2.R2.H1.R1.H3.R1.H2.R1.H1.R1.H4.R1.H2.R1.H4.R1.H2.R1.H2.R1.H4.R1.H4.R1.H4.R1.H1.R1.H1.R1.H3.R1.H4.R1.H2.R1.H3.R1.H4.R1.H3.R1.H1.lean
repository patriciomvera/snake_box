import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s15865 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7969885227341442498568) (lf 155653) (lf 155653)) (lf 12148170915) (lf 16175128805) (lf 125353654517856)) (node (node (lf 1187979) (lf 7969885237237047148570) (lf 1187979) (lf 1187979)) (lf 21475369022) (lf 1666396739890462770) (lf 963869282075738164)) (node (lf 1302683) (lf 6375989319) (lf 3293453) (lf 1053947873035288640)) (node (lf 127005875298467) (lf 48933972287513) (lf 3375473) (lf 134702523547656))) (node (node (node (lf 1597579) (lf 7969885229540465754124) (lf 1597579) (lf 1597579)) (lf 1098979476296204436) (lf 1071986469458690218) (lf 864774696976515096)) (node (node (lf 3288473613) (lf 7969876236634862157862) (lf 3288473613) (lf 3288473613)) (lf 13624729795) (lf 8121147479) (lf 8855419039062914973748)) (node (lf 6375858207) (lf 53331750363153) (lf 3162407) (lf 117654187327572)) (node (lf 11745468587) (lf 122060489244874) (lf 3539321) (lf 134704671424600))) (node (node (node (lf 13221798021) (lf 7674737328758622568468) (lf 13221798021) (lf 13221798021)) (lf 136902151184567) (lf 110620845065368920025317422) (lf 1026904284635856920)) (node (node (lf 14161207443) (lf 891817192172601406) (lf 14161207443) (lf 14161207443)) (lf 48933703852103) (lf 25233924214) (lf 100061195862070)) (node (lf 2617548835) (lf 5973385237) (lf 3408193) (lf 1053967664244621396)) (node (lf 1062946280693858444) (lf 122609909481630) (lf 83571943997464) (lf 6051207670890045292552))) (node (node (node (lf 614411) (lf 882806692101259286) (lf 614411) (lf 614411)) (lf 12013887643) (lf 16175194321) (lf 1116987273641623596)) (node (node (lf 6715326495144419672198) (lf 7969885260326791331908) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 14027415693) (lf 141303889133760) (lf 1026920777310273590)) (node (lf 12148056227) (lf 9076798001593970114710) (lf 3490145) (lf 1026940568519573594)) (node (lf 11215908654132681342992) (lf 15772442819) (lf 9060483156) (lf 828759097586614280)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8781623031379431981064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12282388627) (lf 2040039) (lf 136348502524000)) (node (node (lf 1695889) (lf 972878685588357156) (lf 1695889) (lf 1695889)) (lf 12953575601) (lf 2023651) (lf 963869282075836468)) (node (lf 1794203) (lf 14966989007) (lf 3293455) (lf 117653516222536)) (node (lf 1515687) (lf 66526963769369) (lf 3482023) (lf 134702523645972))) (node (node (node (lf 7158066364012550996100) (lf 7231799298206673846292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 135802505339063) (lf 1941739) (lf 83569326751768)) (node (node (lf 5436219409) (lf 7969930279830390702118) (lf 5436219409) (lf 5436219409)) (lf 1613893) (lf 974903) (lf 1080962874132398132)) (node (lf 1826975) (lf 1728595) (lf 3375405) (lf 119853210615892)) (node (lf 11745452195) (lf 794715) (lf 3359103) (lf 5534653800828964536328))) (node (node (node (lf 319495) (lf 7305649325995941199894) (lf 319495) (lf 319495)) (lf 12953526453) (lf 131407411994799) (lf 810742497369554988)) (node (node (lf 10268876947) (lf 972885284000301124) (lf 10268876947) (lf 10268876947)) (lf 48933166948361) (lf 17249018041) (lf 981884780365381686)) (node (lf 6644097059) (lf 1761367) (lf 3547567) (lf 1080990361923141716)) (node (lf 7449485359) (lf 1585320401457315920) (lf 1035911486239457304) (lf 7231799291609604079624))) (node (node (node (lf 1663115) (lf 999900282413105174) (lf 1663115) (lf 1663115)) (lf 11946770586) (lf 16175177937) (lf 981879283209945132)) (node (node (lf 1253401) (lf 8191327255104513048646) (lf 1253401) (lf 1253401)) (lf 14027366541) (lf 3260675) (lf 105558754000960)) (node (lf 12148121765) (lf 66526426882133) (lf 3391845) (lf 1117012562409160794)) (node (lf 106114751783085) (lf 195719848542276) (lf 128651921014868) (lf 882806691161735176)))) (node (node (node (node (lf 1335429) (lf 7969669056758351577100) (lf 1335429) (lf 1335429)) (lf 169328347856932) (lf 136355549855972) (lf 774702704428941336)) (node (node (lf 1302663) (lf 7969930278730879074340) (lf 1302663) (lf 1302663)) (lf 17248559281) (lf 1859763) (lf 1035926877187506228)) (node (lf 1269901) (lf 16040714443) (lf 3211543) (lf 136347495596104)) (node (lf 1515685) (lf 14564376728) (lf 3424627) (lf 1103489670912180246))) (node (node (node (lf 1409392645) (lf 7674593213570546450452) (lf 1409392645) (lf 1409392645)) (lf 9076626847213796245654) (lf 1941733) (lf 83569326850072)) (node (node (lf 1712273) (lf 936849889374634032) (lf 1712273) (lf 1712273)) (lf 125357547602052) (lf 16712130775) (lf 8855464075059188760628)) (node (lf 12819095703) (lf 14698602707) (lf 3309873) (lf 1080983764853276756)) (node (lf 1417261) (lf 6510338139) (lf 3473791) (lf 5534689829625983565832))) (node (node (node (lf 1368199) (lf 7305658333195195957270) (lf 1368199) (lf 1368199)) (lf 16711622837) (lf 1080995317645164718) (lf 864785692092792876)) (node (node (lf 12147925125) (lf 999907981276201030) (lf 12147925125) (lf 12147925125)) (lf 13893198019) (lf 17181868268) (lf 1080963973643927606)) (node (lf 15235113123) (lf 47834326425623) (lf 3457353) (lf 1117024657037197396)) (node (lf 12819243183) (lf 7181492323) (lf 100064618610742) (lf 8191029983444245594120))) (node (node (node (lf 9887652990688889487364) (lf 8781532967083465801750) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12953575607) (lf 16174948529) (lf 1116987273641721900)) (node (lf 10268893333) (lf 129756332376204) (lf 3383707) (lf 981890277923520576)) (node (lf 15369412773) (lf 53332287348761) (lf 3457383) (lf 1117018059967332448)) (node (lf 106114751766673) (lf 15906676933) (lf 136348770959444) (lf 972878683709308936)))) (node (node (node (node (lf 1335431) (lf 891813890684928012) (lf 1335431) (lf 1335431)) (lf 101716973625493) (lf 1630363545428901930) (lf 810731502253277208)) (node (node (lf 1695903) (lf 891813892429758502) (lf 1695903) (lf 1695903)) (lf 13356277955) (lf 2007269) (lf 8043744285419708792884)) (node (lf 2080595991) (lf 1712209) (lf 3277083) (lf 131948912312392)) (node (lf 1515657) (lf 1794139) (lf 3424633) (lf 1103500667773452336))) (node (node (node (lf 9463472261) (lf 972878684514615316) (lf 9463472261) (lf 9463472261)) (lf 101717107974297) (lf 62129856929895) (lf 8043744270026546003992)) (node (node (lf 1812127763) (lf 7969885249331675054128) (lf 1812127763) (lf 1812127763)) (lf 1035941177349128326) (lf 16577650871) (lf 9150666023434607001652)) (node (lf 1253521) (lf 981902380672499858) (lf 3473717) (lf 128649974775892)) (node (lf 1351106279510409228) (lf 122610245099679) (lf 117656804573195) (lf 7305577260705321746440))) (node (node (node (lf 684626317392527492) (lf 7305703369191469744150) (lf 684626317392527492) (lf 684626317392527492)) (lf 136902151184537) (lf 202317723713584) (lf 963864884029325356)) (node (node (lf 84023517438318590189256710) (lf 999917876880851032) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 15772246211) (lf 210014103650366) (lf 8412679167994082541622)) (node (lf 55528894341157) (lf 8191327264458147414166) (lf 3391835) (lf 1026938369496318038)) (node (lf 16040583343) (lf 15369789603) (lf 9060384840) (lf 7969732104954111623176))) (node (node (node (lf 11610988677) (lf 7969930271034297679894) (lf 11610988677) (lf 11610988677)) (lf 12819292319) (lf 974899) (lf 9150404814656219037748)) (node (lf 119309428007061) (lf 5436465223) (lf 3293449) (lf 1080969471202066496)) (node (lf 10847144907794593103878) (lf 53332287332425) (lf 3457387) (lf 1080992560946430048)) (node (lf 1466419) (lf 13208400242012121219142) (lf 1117010364392734806) (lf 7969849198544423469064))))) (node (node (node (node (node (lf 286731) (lf 8191246156226359771144) (lf 286731) (lf 286731)) (lf 12148170899) (lf 16711999717) (lf 126452897726560)) (node (node (lf 1187975) (lf 7305658340891777351716) (lf 1187975) (lf 1187975)) (lf 175926223028272) (lf 2007267) (lf 981883680853655604)) (node (lf 14698143899) (lf 7449731143) (lf 3162383) (lf 1080969471202164800)) (node (lf 8486322024707295297670) (lf 66526426865689) (lf 3408241) (lf 1103490769484300296))) (node (node (node (lf 1335443) (lf 8191246158425383026700) (lf 1335443) (lf 1335443)) (lf 1499191) (lf 1062978719843958954) (lf 8412580072309605793816)) (node (node (lf 5435957261) (lf 7453376409769309945894) (lf 5435957261) (lf 5435957261)) (lf 14161633475) (lf 8121147447) (lf 9150566944242804670516)) (node (lf 1302683) (lf 16174948559) (lf 3227943) (lf 1026938369496236116)) (node (lf 129204361732267) (lf 122060489244826) (lf 3187075) (lf 1103490773510832196))) (node (node (node (lf 1105927) (lf 7969885233938512265236) (lf 1105927) (lf 1105927)) (lf 12416639129) (lf 132507192090831) (lf 1053925882802733080)) (node (node (lf 1220629) (lf 972881985465417790) (lf 1220629) (lf 1220629)) (lf 44535120453641) (lf 206716307161176) (lf 100062001168438)) (node (lf 2885984291) (lf 48933972254741) (lf 3440961) (lf 1080989262411497556)) (node (lf 3288719403) (lf 6510338137) (lf 83571944095768) (lf 6124994647185017716744))) (node (node (node (lf 1155211) (lf 891813891356016662) (lf 1155211) (lf 1155211)) (lf 12752142506) (lf 16175194289) (lf 8043744281021662281772)) (node (node (lf 7895918115861830975622) (lf 7969930296323065118788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 15906463941) (lf 3162371) (lf 1053942375477149750)) (node (lf 15369281699) (lf 1777753) (lf 3514795) (lf 1035947767908532314)) (node (lf 11216124826914795126800) (lf 15772442787) (lf 125353386082388) (lf 7305703361494888349704)))) (node (node (node (node (lf 1106053) (lf 7305577262904345001996) (lf 1106053) (lf 1106053)) (lf 1466531) (lf 1974501) (lf 136348770959456)) (node (node (lf 1302667) (lf 7305766427282834440228) (lf 1302667) (lf 1302667)) (lf 17248559295) (lf 2023635) (lf 981883680853753908)) (node (lf 14698143899) (lf 16040730831) (lf 3195157) (lf 119852807913544)) (node (lf 1368201) (lf 66526426767385) (lf 3539313) (lf 1103489670777962516))) (node (node (node (lf 872488965) (lf 7674521155976508391444) (lf 872488965) (lf 872488965)) (lf 7010591510958326464662) (lf 15906726061) (lf 1116976278525247512)) (node (node (lf 9731940489) (lf 882806693443436586) (lf 9731940489) (lf 9731940489)) (lf 55531042054213) (lf 7986798647) (lf 1116991671688233012)) (node (lf 10671579287) (lf 5839167571) (lf 3391789) (lf 1026940568519524436)) (node (lf 15772016811) (lf 745557) (lf 3383707) (lf 828739306377019400))) (node (node (node (lf 581639) (lf 7674584207470803320854) (lf 581639) (lf 581639)) (lf 106115288703129) (lf 1080995317913796814) (lf 819749695819005996)) (node (node (lf 12147925139) (lf 1071964475802632260) (lf 12147925139) (lf 12147925139)) (lf 48933703852041) (lf 16711884985) (lf 100062001266742)) (node (lf 11476967587) (lf 52232775721031) (lf 3227975) (lf 1117019159478976596)) (node (lf 4228243495) (lf 1859683) (lf 1116976279532273688) (lf 7305586267904576503816))) (node (node (node (lf 1155085) (lf 7305766419586253045782) (lf 1155085) (lf 1155085)) (lf 1564735) (lf 16175177905) (lf 8486484153190006341676)) (node (node (lf 13745439023113) (lf 8781623065464292442182) (lf 13745439023113) (lf 13745439023113)) (lf 15906414733) (lf 3318163) (lf 105559559307328)) (node (lf 11611185285) (lf 48934106603545) (lf 3424613) (lf 1035953265466703968)) (node (lf 12953460909) (lf 195719848542244) (lf 128652189450324) (lf 891813890416492552)))) (node (node (node (node (lf 1597573) (lf 7305658327697637818380) (lf 1597573) (lf 1597573)) (lf 169328347856916) (lf 1925227) (lf 774702705234247704)) (node (node (lf 1433735) (lf 8191327236412815376420) (lf 1433735) (lf 1433735)) (lf 1153027620231119024) (lf 1728691) (lf 1053941275965423668)) (node (lf 10403094669) (lf 14966972615) (lf 3227927) (lf 117654187327560)) (node (lf 1351817) (lf 136354006220952) (lf 3252619) (lf 1103500666968145956))) (node (node (node (lf 2483134469) (lf 7305703368091958116372) (lf 2483134469) (lf 2483134469)) (lf 9076653869361651826838) (lf 15906676909) (lf 1026904284635758616)) (node (node (lf 1543675923) (lf 7305766433879904206896) (lf 1543675923) (lf 1543675923)) (lf 56630687899719) (lf 16712130743) (lf 8855473082258443518004)) (node (lf 14966841503) (lf 14430134467) (lf 3375413) (lf 1117012562409111636)) (node (lf 26941055131685) (lf 6510338135) (lf 3539327) (lf 6124985639985762959368))) (node (node (node (lf 1630343) (lf 7674593214670058078230) (lf 1630343) (lf 1630343)) (lf 136901614280857) (lf 1974385) (lf 94563637723180)) (node (node (lf 810731505810817156) (lf 1071965575314260038) (lf 810731505810817156) (lf 810731505810817156)) (lf 14698537163) (lf 210014640652382) (lf 1116992771199762486)) (node (lf 8338730055520019054755) (lf 52232641372183) (lf 3391829) (lf 981902372954128470)) (node (lf 11745452199) (lf 6913024067) (lf 1080963975187660854) (lf 7305604282303086018568))) (node (node (node (lf 11611021453) (lf 7453376400973216923670) (lf 11611021453) (lf 11611021453)) (lf 12953575599) (lf 9445818464107209818288) (lf 819754093865517108)) (node (lf 14563877015) (lf 129755929673868) (lf 3178761) (lf 105559559405632)) (node (lf 99517413499013) (lf 66526426882121) (lf 3359083) (lf 1053968763756265568)) (node (lf 132503030833297) (lf 15369543845) (lf 117656804655190) (lf 999900281473581064)))) (node (node (node (node (lf 1597575) (lf 936849886958714892) (lf 1597575) (lf 1597575)) (lf 1098979476296319140) (lf 1630361895557480490) (lf 819738699897421848)) (node (node (lf 1695919) (lf 936849888703545382) (lf 1695919) (lf 1695919)) (lf 13624713411) (lf 2007221) (lf 963869282746941492)) (node (lf 4228112411) (lf 53331750412361) (lf 3178789) (lf 136347495694408)) (node (lf 828759099600830600) (lf 6376087627) (lf 3449251) (lf 134703329247300))) (node (node (node (lf 13221601413) (lf 7674701299961603538964) (lf 13221601413) (lf 13221601413)) (lf 136901614297269) (lf 7584211051) (lf 963853889584152600)) (node (node (lf 10134659219) (lf 7969930285327948841008) (lf 10134659219) (lf 10134659219)) (lf 1035945575865442438) (lf 1117028512710705334) (lf 864791190456238134)) (node (lf 1581209) (lf 5704933445) (lf 3522869) (lf 131948912312404)) (node (lf 1062946280693907620) (lf 122610177982670) (lf 810731504870522904) (lf 7674512142180183867400))) (node (node (node (lf 106507) (lf 7674638250666331865110) (lf 106507) (lf 106507)) (lf 16711622809) (lf 1657386792661942320) (lf 981879282807242796)) (node (node (lf 84023517546404981246148614) (lf 1071975470918910040) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 15772377291) (lf 17249018097) (lf 981884780768084022)) (node (lf 10773132750418740527108) (lf 9076798002144061571222) (lf 3490139) (lf 1035945568885276758)) (node (lf 8781505959783715651750) (lf 15772475619) (lf 117656804573256) (lf 828753600028393480))) (node (node (node (lf 1155205) (lf 8781623039076013375510) (lf 1155205) (lf 1155205)) (lf 864796144030826654) (lf 811091) (lf 864790090139303988)) (node (lf 14564139161) (lf 6376005711) (lf 3178765) (lf 1116998268757901376)) (node (lf 10847144912192639614982) (lf 66526963769429) (lf 3506539) (lf 1117021358502264928)) (node (lf 3691421747) (lf 16040911075) (lf 119855827910746) (lf 7305793433487435923464))))) (node (node (node (node (node (lf 548875) (lf 7969930263337716285448) (lf 548875) (lf 548875)) (lf 1499315) (lf 1892581) (lf 128651921014880)) (node (node (lf 1302673) (lf 891813892295540772) (lf 1302673) (lf 1302673)) (lf 21475369008) (lf 2007251) (lf 98962489540660)) (node (lf 1269907) (lf 14027448523) (lf 3244303) (lf 1116998268757999680)) (node (lf 1368229) (lf 66526963769417) (lf 3441009) (lf 1103500665089097736))) (node (node (node (lf 1597587) (lf 7969930265536739541004) (lf 1597587) (lf 1597587)) (lf 34638307581975) (lf 16175177963) (lf 83568521445400)) (node (node (lf 3288473609) (lf 7674737338654227218470) (lf 3288473609) (lf 3288473609)) (lf 15235375299) (lf 974951) (lf 1026919677798645812)) (node (lf 1302679) (lf 16174948497) (lf 3309863) (lf 1053959967663112276)) (node (lf 11611234467) (lf 122060489179290) (lf 3219847) (lf 1103500669115629636))) (node (node (node (lf 73735) (lf 7969930269934786052116) (lf 73735) (lf 73735)) (lf 16711622839) (lf 132507192090799) (lf 1116976278525444120)) (node (node (lf 46732801155093) (lf 891820490707484740) (lf 46732801155093) (lf 46732801155093)) (lf 48933166964745) (lf 25233924184) (lf 1116992771199664182)) (node (lf 2886000675) (lf 5704818709) (lf 3473729) (lf 1117018059967332436)) (node (lf 3288719399) (lf 53332690018385) (lf 963853892201398296) (lf 6493929528659879837704))) (node (node (node (lf 1269899) (lf 936849887629803542) (lf 1269899) (lf 1269899)) (lf 12752142490) (lf 141303419363537) (lf 963864884700430380)) (node (node (lf 7896026202252887867526) (lf 8781623064364780814404) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 13624713357) (lf 3195139) (lf 1080963973644025910)) (node (lf 99517413499043) (lf 53332287348821) (lf 3539297) (lf 1053962166686449754)) (node (lf 11216124835161333678096) (lf 8634112179769926238370) (lf 125353654517844) (lf 7969786148149640167432)))) (node (node (node (node (lf 1138821) (lf 7305586270103599759372) (lf 1138821) (lf 1138821)) (lf 1466515) (lf 2040037) (lf 1117018060974129252)) (node (node (lf 1433739) (lf 7674737337554715590692) (lf 1433739) (lf 1433739)) (lf 12953526449) (lf 2023603) (lf 98962489638964)) (node (lf 14698111123) (lf 13893198023) (lf 3277077) (lf 6443139144)) (node (lf 12416589989) (lf 136903762043033) (lf 3359091) (lf 1103490770289606676))) (node (node (node (lf 1409359877) (lf 7305649324896429572116) (lf 1409359877) (lf 1409359877)) (lf 9076653869361651925158) (lf 1974509) (lf 963853888913047576)) (node (node (lf 1187981) (lf 882806693846089776) (lf 1187981) (lf 1187981)) (lf 15369543875) (lf 7986667575) (lf 8486529193584326639668)) (node (lf 12819095707) (lf 6107603027) (lf 3178801) (lf 1035947767908483156)) (node (lf 15771984035) (lf 794709) (lf 3408255) (lf 7305541231908302716936))) (node (node (node (lf 1122439) (lf 7969732112650693017622) (lf 1122439) (lf 1122439)) (lf 136902151184565) (lf 1080995317913796782) (lf 8043600165833586163756)) (node (node (lf 10268876933) (lf 936857586492899398) (lf 10268876933) (lf 10268876933)) (lf 12101460473106039095364) (lf 9445854497302812229816) (lf 1026920777310175286)) (node (lf 11476983971) (lf 52232775720983) (lf 3293511) (lf 1080992560946430036)) (node (lf 7449468967) (lf 6913040483) (lf 864791188308672519) (lf 7674521149379438624776))) (node (node (node (lf 9887652990688889487364) (lf 7674728322658879438870) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 35738356211743) (lf 17248952529) (lf 1053936877919010860)) (node (node (lf 48929945346057) (lf 8781623070961850581072) (lf 48929945346057) (lf 48929945346057)) (lf 129756332376260) (lf 3449251) (lf 1116998268757803072)) (node (lf 15369347237) (lf 53332287348809) (lf 3457381) (lf 1053967664244621408)) (node (lf 11879686289) (lf 1603336999258325028) (lf 131950455947348) (lf 909828288926007304)))) (node (node (node (node (lf 1138823) (lf 828759097855049740) (lf 1138823) (lf 1138823)) (lf 1387137825643986964) (lf 1630363545429098570) (lf 810731500642664472)) (node (node (lf 1695879) (lf 7305703377987562766374) (lf 1695879) (lf 1695879)) (lf 5570601027) (lf 1108019663920054450) (lf 1080962874132299828)) (node (lf 1220749) (lf 16040714439) (lf 3277079) (lf 1117010363385823304)) (node (lf 1515697) (lf 136354006220952) (lf 3375481) (lf 1103500667102363686))) (node (node (node (lf 2483200005) (lf 891813891221798932) (lf 2483200005) (lf 2483200005)) (lf 9076653868811560468630) (lf 1941677) (lf 1053925882802634776)) (node (node (lf 1812111379) (lf 7969876242132420296752) (lf 1812111379) (lf 1812111379)) (lf 98531217821735768159698950) (lf 16577781975) (lf 9150620987438333214772)) (node (lf 1302681) (lf 14698569923) (lf 3391797) (lf 125351037239380)) (node (lf 26941055082509) (lf 6376087639) (lf 83571943604235) (lf 828743704423596040))) (node (node (node (lf 40133852274697) (lf 7969741119849947774998) (lf 40133852274697) (lf 40133852274697)) (lf 12953526425) (lf 62129856716849) (lf 94564443029548)) (node (node (lf 47832447000599) (lf 936859785516154954) (lf 47832447000599) (lf 47832447000599)) (lf 15772278987) (lf 210014640652350) (lf 8043744286519220420662)) (node (lf 1351717) (lf 65426780905495) (lf 3473749) (lf 8412697199984778100822)) (node (lf 12819226795) (lf 15772459235) (lf 105562176749632) (lf 7969687068957837836296))) (node (node (node (lf 1187981) (lf 7674737329858134196246) (lf 1187981) (lf 1187981)) (lf 12953575583) (lf 974947) (lf 819754094670823476)) (node (lf 12416393365) (lf 129756332327052) (lf 3211529) (lf 1026926274868314176)) (node (lf 125905692565637) (lf 48934106505241) (lf 3391851) (lf 1080990361923141728)) (node (lf 16174817457) (lf 9003074083391570215076) (lf 1035945571099918422) (lf 1071957875511640072)))) (node (node (node (node (lf 1204363) (lf 7453376395475658784780) (lf 1204363) (lf 1204363)) (lf 1098979476296319124) (lf 131407411765419) (lf 819738700702728216)) (node (node (lf 7600842271574581133446) (lf 972878685722574886) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 14161584323) (lf 991351) (lf 981883681256456244)) (node (lf 4228112407) (lf 62127843434569) (lf 3195173) (lf 1053968763756265544)) (node (lf 1400875) (lf 6107586635) (lf 3473785) (lf 134703463465030))) (node (node (node (lf 11074183301) (lf 7305793440084505690132) (lf 11074183301) (lf 11074183301)) (lf 12953526455) (lf 7584211047) (lf 981868288093667352)) (node (node (lf 14161191059) (lf 8191327243009885143088) (lf 14161191059) (lf 14161191059)) (lf 44535120453701) (lf 2039929) (lf 8412580088802280210486)) (node (lf 1581201) (lf 46734814781461) (lf 3359031) (lf 136347495694420)) (node (lf 1062946280693907596) (lf 122610177982622) (lf 819738704125280280) (lf 7969660047360073564168))) (node (node (node (lf 221195) (lf 7969786155846221561878) (lf 221195) (lf 221195)) (lf 9150449853405433594008) (lf 202317723467824) (lf 94564443127852)) (node (node (lf 84023517546408279781031942) (lf 7969930293024530235454) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8634058124478159274122) (lf 17249018049) (lf 8412697182392592056374)) (node (lf 10773348923200854310916) (lf 9076770979996205891734) (lf 3318163) (lf 1053959967663194198)) (node (lf 1450033) (lf 15504007363) (lf 9060483144) (lf 7305658325498614562824))) (node (node (node (lf 1417357) (lf 891813891624452122) (lf 1417357) (lf 1417357)) (lf 1581121) (lf 811059) (lf 8412580087702768582708)) (node (lf 1269787) (lf 7449747535) (lf 3195149) (lf 981890278326222912)) (node (lf 11745419427) (lf 53332287332377) (lf 3162479) (lf 1117024657037197408)) (node (lf 12282405043) (lf 16577847527) (lf 1117012563684425818) (lf 7969876220142187741192))))) (node (node (node (node (node (lf 286739) (lf 8191327221019652587528) (lf 286739) (lf 286739)) (lf 12282388643) (lf 1974503) (lf 131950455947360)) (node (node (lf 1433745) (lf 936849888569327652) (lf 1433745) (lf 1433745)) (lf 12953575609) (lf 2007219) (lf 1116991671688036404)) (node (lf 14698111123) (lf 14027448519) (lf 3260687) (lf 8855464081656258527296)) (node (lf 1450151) (lf 53332287234073) (lf 3457393) (lf 1103500665357533196))) (node (node (node (lf 1597603) (lf 8191327223218675843084) (lf 1597603) (lf 1597603)) (lf 11437512780695877238806) (lf 15906726117) (lf 963853888912949272)) (node (node (lf 5435957257) (lf 7969885243834116915238) (lf 5435957257) (lf 5435957257)) (lf 8338874188302428700867) (lf 974935) (lf 1053941275965521972)) (node (lf 1564831) (lf 131955422773392) (lf 3195179) (lf 1117010363385823316)) (node (lf 15772000427) (lf 120410617757850) (lf 3416479) (lf 1103500669249847366))) (node (node (node (lf 188423) (lf 7305604289999667413014) (lf 188423) (lf 188423)) (lf 136901614297241) (lf 131407411994831) (lf 8634103130781108699160)) (node (node (lf 10182981044251920580612) (lf 936856486981271620) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 44535120437257) (lf 17249018073) (lf 963870381587464246)) (node (lf 3422871587) (lf 12544182333624451366932) (lf 3522881) (lf 1053968763756265556)) (node (lf 4228259887) (lf 6510288977) (lf 83571944194072) (lf 828744803935240200))) (node (node (node (lf 1400971) (lf 972878684648833046) (lf 1400971) (lf 1400971)) (lf 12752076954) (lf 132507191877809) (lf 8634040091381441675308)) (node (node (lf 7896026205551422750854) (lf 7969930297422576746566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 15906463885) (lf 3227907) (lf 1116992771199860790)) (node (lf 125905692565667) (lf 48934106603593) (lf 3375461) (lf 1080983764853325914)) (node (lf 11879702701) (lf 1876069) (lf 126452897726548) (lf 855785093397463048)))) (node (node (node (node (lf 1204357) (lf 7674521151578461880332) (lf 1204357) (lf 1204357)) (lf 1482805) (lf 2040049) (lf 1117019160485757030)) (node (node (lf 1695883) (lf 7969885242734605287460) (lf 1695883) (lf 1695883)) (lf 17248559289) (lf 1859795) (lf 1026919677798547508)) (node (lf 1269909) (lf 14966972619) (lf 3162391) (lf 131948912214088)) (node (lf 1450149) (lf 16644776150) (lf 3391859) (lf 134702523662358))) (node (node (node (lf 2483101701) (lf 7305658332095684329492) (lf 2483101701) (lf 2483101701)) (lf 9076653869361651925142) (lf 16175177901) (lf 981868287690965016)) (node (node (lf 1450129) (lf 891813893100847152) (lf 1450129) (lf 1450129)) (lf 15369543813) (lf 16712130791) (lf 8634103146174271488052)) (node (lf 14966579355) (lf 6107619411) (lf 3211569) (lf 1053962166686400596)) (node (lf 8633859947400709554314) (lf 1826911) (lf 3441023) (lf 7969624018563054534664))) (node (node (node (lf 1237127) (lf 7231871356900223533078) (lf 1237127) (lf 1237127)) (lf 12416622745) (lf 1080995317913600174) (lf 819749696624312364)) (node (node (lf 12147957909) (lf 972886383511928902) (lf 12147957909) (lf 12147957909)) (lf 1663051) (lf 2105581) (lf 1053942375477051446)) (node (lf 12013887651) (lf 48934106488855) (lf 3424585) (lf 1117021358502264916)) (node (lf 11879702699) (lf 7181475939) (lf 864791188308672523) (lf 7969669054559328321544))) (node (node (node (lf 1206973497100812292) (lf 7969876227838769135638) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 4362592311) (lf 17248952497) (lf 1080958476085887020)) (node (node (lf 48929945329673) (lf 8781650096957661364312) (lf 48929945329673) (lf 48929945329673)) (lf 114362766885004) (lf 3482023) (lf 963875879145603136)) (node (lf 12148056197) (lf 66526963769431) (lf 3539301) (lf 1080989262411497568)) (node (lf 16174686381) (lf 195719848296484) (lf 136348502523988) (lf 936849886690279432)))) (node (node (node (node (lf 1204359) (lf 7305703363693911605260) (lf 1204359) (lf 1204359)) (lf 169328347742228) (lf 1630363545429098538) (lf 7896017195049270280216)) (node (node (lf 1433759) (lf 882806693175001126) (lf 1433759) (lf 1433759)) (lf 5033746499) (lf 2040053) (lf 1116991671688134708)) (node (lf 10335977612) (lf 16040845519) (lf 3293463) (lf 119853210615880)) (node (lf 1450121) (lf 16644776088) (lf 3408249) (lf 1103500667370799146))) (node (node (node (lf 4630683653) (lf 936849887495585812) (lf 4630683653) (lf 4630683653)) (lf 12416639157) (lf 1957999) (lf 1116976278525345816)) (node (node (lf 5570207763) (lf 7674737344151785357360) (lf 5570207763) (lf 5570207763)) (lf 963883583311200390) (lf 16577781943) (lf 9150639001836842729524)) (node (lf 1581215) (lf 14698569875) (lf 3424565) (lf 126450683084884)) (node (lf 1351106279510458404) (lf 122610245099727) (lf 100064618266635) (lf 7231790284410349322248))) (node (node (node (lf 9739988966106397196292) (lf 828759098526138390) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16711688377) (lf 202317723713616) (lf 1116987273641525292)) (node (node (lf 84022336846697872777953286) (lf 972891881070067792) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14698504387) (lf 210014640521278) (lf 963870382258569270)) (node (lf 55528894275619) (lf 9076798002144061571270) (lf 3539285) (lf 8634058128869695373398)) (node (lf 16040452267) (lf 15369789635) (lf 1116998269764829248) (lf 828752500516749320))) (node (node (node (lf 11611021453) (lf 7969885235038023893014) (lf 11611021453) (lf 11611021453)) (lf 12819292335) (lf 974931) (lf 8412535051706494795828)) (node (lf 14563877013) (lf 5436465227) (lf 3260681) (lf 1053947873035190336)) (node (lf 10846928735012479320070) (lf 66526426882073) (lf 3441003) (lf 1117019159478976608)) (node (lf 8855301943827497320592) (lf 61029808136231) (lf 1080981567373705302) (lf 7305766411889671651336)))) (node (node (node (node (lf 1335435) (lf 7674737324360576057356) (lf 1335435) (lf 1335435)) (lf 1098977826827436180) (lf 1071986469458690250) (lf 864774696171208728)) (node (node (lf 1140957193) (lf 7305766428382346068006) (lf 1140957193) (lf 1140957193)) (lf 15235326147) (lf 8121147495) (lf 8486484157588052852788)) (node (lf 6375596055) (lf 62128917192777) (lf 3227941) (lf 981902372551442516)) (node (lf 90068884478223274941366282) (lf 12765570287405265141786) (lf 3506553) (lf 134704134553680))) (node (node (node (lf 13221666949) (lf 7674728321559367811092) (lf 13221666949) (lf 13221666949)) (lf 106115288719513) (lf 7449960551) (lf 8412697165899917639704)) (node (node (lf 10403111059) (lf 8781650074967428808752) (lf 10403111059) (lf 10403111059)) (lf 40136939708425) (lf 206716307161176) (lf 8855301946572114755638)) (node (lf 105563720712336) (lf 5973385285) (lf 3375425) (lf 1035953265466703956)) (node (lf 1062944631225090188) (lf 122610177917086) (lf 864774700399067160) (lf 8781316786604770230280))) (node (node (node (lf 352267) (lf 855785094336987158) (lf 352267) (lf 352267)) (lf 12819259547) (lf 17248952559) (lf 1053936877918912556)) (node (node (lf 118209782161559) (lf 7674737355146901635140) (lf 118209782161559) (lf 118209782161559)) (lf 14027415749) (lf 17248952513) (lf 8634058111277509328950)) (node (lf 11611185315) (lf 9076798002144061472918) (lf 3440993) (lf 1117010363385905238)) (node (lf 62126769446957) (lf 15504007331) (lf 117656804573268) (lf 7969741112153366380552))) (node (node (node (lf 81605370723245044590002182) (lf 972878684917268506) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 175926223028272) (lf 679987) (lf 98961684234292)) (node (lf 1270031589404983306) (lf 6375989323) (lf 3244301) (lf 1026926274868412480)) (node (lf 15503646887) (lf 66526426865737) (lf 3285391) (lf 1103464381204840456)) (node (lf 1482931) (lf 9076870067985174806694) (lf 125353386082400) (lf 7674737322161552801800))))))
set_option maxRecDepth 524288 in
private def p15865 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54413444e38092050427142ff80c20bfc281415b8282056a4dcc413035d26de25284d4815f02bc093809c91e704a404e48b3851a0a1c4594543850215042a185350b3223ca2d4c5a90b2926d61f789b391fe13024d2c04f134926c61988970935f0f3c1f649ad934202740328268935711644d4c4ef0b3925b64b688f4934f03ac077885c934b014c15c40ad815a04fa4d1c087027d143601b850c9343019c0ea809c933f10a42104057808a13d427e80568a27011c289499d87ba12dc24a41e588aa0792073c12b017e039a4cdc41704d60674131499984e208141314997863e245a4cac3cd07d5264e067821c932305a410d498f89ba13424c6c3310745262e2b984189313075413d44db892e136c4ad4987884a13424c2c3e91307158c2bb4981842a11f41f6497f8a7608424bec49107e925ee0ff8268873f0ed41cf497983fe087a4bbc07d0212045a117c4b9045d25d608482db074d25ce0d38268883310ec20c497182120e8a4acc49912b125be26f84d092db252c140496b84d60a024b4c1a70841259e0d3826280bf018402f85048a9b16642bb454b8b32130a282c3cf0835000e024854d0a9624e4282800302f115fe09480b10afd22d615f82c51169255e1db8331074116ae21a82f281af047411280d6833f109c2d541438366050c0cf458f80ba01240e5811b0b1d0f8e1f1895685230a44268496580fa07da290c141129a14840bb496392be09ea4b0c4cb072d03fe08d80fe92bf0814134495d84ea02724adc42d09a10ef609983bc9233110c04e429f853e0ac21dec1d9077916ae1ea84228b4f1094211455d8aba01122d2c32b0385168e10885350a8209fa2cdc593015a0c9a2c9c46d08d21342293c0cb02c200a2286c343018d0c560ec8450801314340044299862a0a620e1c4810a65067e0e18527033d164621484d08b1b0fcc1584589885606f22bec54705010a7e14f829d092915e60ec827a83c30714019c0a1006606d40f042338466038a01ec219007a034a2aec4f509f713f40374233897208b2115c22b091a08ca0f0c05b03c10ad602d84fa8173072c05c405780b61572022c04500ad03fe02e80fe82ef01240bb419f80be067a036c05b00d9012e02582b482f701240bd40d9808e036206dc04701b5035e02380d680df016c037456b8b3616422a7c59b0a9d158e2cd856a8a57169c295451f8b26147a281c5a30a05138e2d184e28a93168c2be45478a92151a29dc5490a7515862b185608ab7158c2ad45738b1215e22b8c5890ae115462c485508adb16242b644818b56120228ec5ab0ae513962d284e489d3169428e44818b1a1202004c4e900111396272800889c7138c004491180ce24621acc0b106b1087e24d821e835f019c0d740e1809e0382073c04f01cd039602780e481c7013c07143f589320fd210ec49b0439088624d82208437126c10d44cd892e133215dc05305750ade02982b6921b126c48842a1854224320c1c0510305256621884d08177049402780f10175255e1f08028928702944a1495588c20c9a4a9c3bf0782254619883a6929f0ecc331450786260ffa0bcc04902f10166026805880ff141c03f4307860e02722bfc3090139139e00484e709fd14362bf850c9277162c2a485470509073e03381cf0139144e03f851301b10b7603482dc8173046c02e80b9044a037227dc4fb00d9163e49d807e89cf164c27345038a0601fa292c5a70b1e1202280c5010a492536022802f00ad1576015806c89f713ec03f45018aba14024a5c5990a8515662d385588b33166c2cc45098a1201fa2a9c5a70aa524ae49582109293129c1d984d6928f127426045a98b5616a4498494586160272291c5930a45250e024894281bb011c03f851301b901c602d81b500e114be49584c08a4f149c29781e2928700b402b492d925a130227ec5a509f9250647b8566828b01240a244fb8a06168c27d45058a0a01fa2a5c5930a9505160a2817883c301b40f084fd0a5f1694297493d860a0272298c53100fd144e28985930a0914c6283851501ad13ae27585308a1f168c28745198afe1462290c93d0a4124fe2d18520927724ec28440bb8176038249ec5a309e5142e2d2850a927705dc49cc4eb0a49161e2d685758b4e15d2296c1e100fe14b42d1850289df13bc2c34937893a13c426a493582e2244a47cc49d11f113c627885a8926701d417a4931893a135a497c4c3125b084c495c5970a6b169c29a49278936249a276c59909da24a62a1827e89e313c42ca84c2924f07f410e4925893a130a491c4a909ad094e06782528a7b16ac29e4253892e07fc129821c924316a42d58532923f07ec109491d86da0acc47545918b22120248dc26504ce082c0d745378b3614da241c48309a124660e981ae922f134c22b85a90b56160248ac26504d2019c0a581d5035d0c36034830d05420b72489c49b0492086a28ac57f0a2924460ff821a921f023c04a8028921b014c18682b69217132c484c0fb072d0ef618b809c86bf03dc1cb435986120c9a15cc35f09160d6214cc05305320ae21ddc3bd01320eea483c307064d241621a8903890a1342480c4c107d623fe2cb85698b4e15a247ec4930916090c0bf823091f712741ff843711f3130426a859511ef16ac2d448f58946130a479c4c308f208420c1c14d03a6060a478c1df036d) (q (ReplayFast.packedGroup 6 0x163401e87b512121ef201ec58d0b8211b4029804d007a1fac4fa8800807b17044fe846d0a9e179c3c485c1072e013400b803d0fb11e262f385c108da01341cb87f08bcf046423680950106014402687890fde1f6c19385570bce1fd23c4c0f90a9e11b402681910fb1153e04a808308da153c19385c108e21e244fa815500a201340cd42b5836a0ad2412c0170016270c0694789812a020c236854f064e155c2e089fd00a2013440487df0bcf0fdc20385e68a9f04642e0804d0a9e27f4402454f809a04644ab87ee88db17043c4854f13ea04644ff82c5110227fc162854f0f1204642e0809501060144236832711520644448802f0282065445d80a5038a183c2e580450a42095412184f30af224fc0bc460f80a222a40e28091010603a409f811504fa00cc412446d93fe0b1415f81190b82006c00584070c1e11b44aa88e591c6155c472446d858a01441fb879508da22a24ffc5c113fa046404a808300a6239c3d389ea93e7101c19349578b8227d23e8c96f10f918364b7813e8abf14d410b454f8232170404a808300a61f44420832713fa2204205860d0792157c2a782cd055617ba440c4c50b3e15841e447d18f1204643e8487d8122020c4f947d1858a0afc3c589ed121621123c5c01b00161264158878a8f13046404a80830fa220dc3c489ea8fa31f44190c0f706411f4608c8095010616343d088d7064e11b6234846d09a116362e089fc864317041cb404b919a0afc46340058036002c2c640038006001402541198b82014c02685ed0fa21fac16588cf02320d7c41a41198fa2014c2f6804d0fd60b2c467804f10c60c842e080eb0166220427984f50a1e13f44ab8819022221f408c89fb01b1255e02680530fd600b40374881809a014c3f5802d009e218c07580448fa327e444085c1071e0b2c04a809107821f42440c9f9058e0b2c2f6888101d217040488083027e0a3c4ac80530036002c1cb82b111c122064fc82c7059617b419080530036002c4ff895711020ac4502488191020b1c1658053140b03ec470488185960d241f980fb00a6013c43b8843111e00b4059894d09e613d428784fd01b20464440811100de2082501c49d09a5280616d841e93ff03d44ab49f98b8227e44fec38506f217ba4fcc5ed009a014c40080fb13f127ee1a4838e93f3014c2f6804d100201443ee804f0f960c6c19085c10122020c1ca8349027e0a1c3fb811d044a072c05c87d30222043c3d687b900b602cc06e49e9886a01f417a45ed863e27a42f649f7850e04fa2f6c3ad0bd927d607c839693e703ec09f49e9857a0b0c02689810fd2013415e82c30582242c3fe49818036002c4aac40b05611fce048808301d204fa231c04d00b601843d582e50fd907360e681c50fea118c3f045c18fe61704265898100a6013400d800b13d21fac4aa88e893d3013400d800b05860af44f445d38ba617424f4c9550fd1270602687e88f6f014c3db82c3058e20f23dbc053009a1ee415e87b68bef103c2fb45d3863e174a474c2c3058e23121f8c01b00160fc415845c3886613422e0c5c30fe617044fa87d180a6013440382c311d117062ed8091010617044e08257027d176e2e1825b13ea23622e1c7f30b86014c027825b13ea0ae446e85db0fa20b2c2ec45db8bb60b044f449e5896608ec4f245a383f6168a476c05300a2013416082cb0fb9237646e836506f2176a46ec5dd06ce17ca401c1c304211fce3f9825b100515be2b7899490d3014c026880907ee20022bcc09100a6013c43c88e7044a0fdc46e857911d9200e4018091010604fa2e1c8690b8e17041bc85c293c702540488053009e0f044f983be86eb278c1ba85f3070e176a1bac37106ea17724f1c5c70b820db42e2486990d20e041be85dc90d317841c385d89007095c3f947d180a6013c02688070fa20d3c40147f393c601344fa87f313c627d40278053057223644688869058a0d3c2ed49f5812a0244029804f07820efc25889f386620d724e0c0950122020c02780e913e627d407689c110d127d607480950122020c46c89c1827e13744e083c093e703a404a80910106013409f84dd13820f043f949f181d621924f7c4d108d30254041846893db020c04a89eb8b260c9a2f3c3ad0bcd27a602988d093cf09fc2a385b293c7132c4f1497d92fa086a4f2c051009e07f411849e38036002c207840d05620254041832700a6013446687ef118e0afc4c0c5d9075a17724abc3ad0b85255620682b08aaf02540418954800707140014555840a0992055c141039a05e201cc03901560162079c099011203cc09f4509808e047c28440f181e2038a29dc2d312ad11fe28e853288f70aac29d834708f611fc1f689d1042514ee2aa85570ada14ec4c049e185560fa61e783e8847308e449349df824e26824eec2db05e5261626782d505e125fe21d83cf130a105221cc43907a210520dec43500fa06f2469c26f0501232e46587f5057e234a2b7c97f0add276e29b821093b30354434446988d20c9a4ebc8f709a9275621b84d4925f031449749d3894624024e8c56d0a71273e0318065022d2736047808b00d201944e283c10749272e0ac890087f70fec24a49c9879e0faa4e3c32705e12716034806512a1270e24d84d0938312c426649bf8ad616ba4dec4b1071a1374266414f829e054424a49bb892a) (ReplayFast.packedGroup 6 0x444406426d83ca0bf41368502859b014c0278849111602cc06b42c9850e25e412e400780a6013c2de852102ee08f411b8849000e16fc2dd80d70a85037601e805301720d1c15584cb01f6172c1b182a9032a014445288b7059a071405285510b3a064425f888d0946148205cc03d00a6037448580b8858f077c14240dd80a603744f642ab812a020c23487d1064d03764858554817302e416582c911bd02e647082c711cd00f6029804d00021fac01e8053009a0aac400804f0f9602cc3c1887d051e02e44f787fe817321f40268053009e1f2c14387f7023a01443ee828d0fc6071411280a90636037405c805b0fa604443d6431b809a014c3c1831b063a181c21687d085570aac029804d06861fec1f8837f06f20d8c02680530f061344147834d075e269446e434d8122020c09f85db0c110aae1b18053009e177c15c83af0b8203de2f083850bdd00f602680530fd600f412d804d00a6013c3e580f713f6200207bc34d01db0db41b985c10c1100f61a48053009a0dd41c88800800303b44858095010600f41938001009a1e042c9403d800203dc029804d007a1fac3f482bd0fdd00f607b8001055600f40764301809e01343e482bd0f990aae02687b70f7503e64d48456800303e4076890b0002014c3ce89ec81f303e4163800101da014c466803d108103e602980f700022314076883d007b03e44b040038b3a1312000c00101d20b0c15f80f701da2584029804b0f3627b2000c2c3057e00f418080f701da0254041805300a2013402182ab023e0d4c1a8804b112e0c9c2ab8471119622b41fb80a5000600021a8c0ed01ee0afc161836101f20d421b0c96101d90d463c589ed107d0aae04a8083009e21844368829064e03e40278051109e118443883f70556172207bc0f7121603b2190c053009e123c244836081ef03dc15ac01b00160ac404a80830fe903de07682b501ee20da15ac2b5009a03b416180f70f690ad60768053106a03de07b8321098e0e5a076c03d075e2694028804f009a1e8c2fa83510a9e03b415a8301078a1f9440287cf0fbe02a40e283530b72064428487d9127205040bb82250ff2024404180f513ed0f161d789a50f650ad6029804d075e269402787ff10021f2c1e2834d0be503b61a883af134a014c027860f056a0b2c43a80ed069a03d42e242b580a61e3402788e7117221dc05382fb038a047c0c8846d005e014c0218115056a2082307c351075e2694028804f058a0b0c4548879117606443dc860f112117d601e87a50bea0ebc4d280950106014c19387b10f7a1e9c2c947bd875e26943d88553812a020c19382bf0aa6164a3dcc3010086047c1a985b9000302940e285030a2613cc00080448f630dd42fb836d06e6096c30445f58f4a00f41d789a5012a020c029804f064e155c2fa82c510c60d342fb45f5875e26940298051009e233c433889d11b60d4c1fb84070be91e9601e83af134a014c02687a50fd61fc41a585f68f4b1e9401e83af134a1ec43d9c0f506e91ec6026878513d91e9601e83af134a014c027804d0f721ec43de83530bef025404183270be6114c1c285f70bf1153e029854f0f4a210c16588408f4b0b1416188448a9f014c026854f0f711e8e0ca8351012a020c3c4c471064d0d4602983510b5316a416282c311ad16a646782cb119915563d382c90f45154e1a387a488ef0fc42684455814a014c0288883102600bc0da805686bf088c13d435d8b52251a1a8c053009a1fac3f882c10fdd0d1e00d800b09320ac2190c3f1104905260848554807b00f42e0835f02910aae04a808313e500f6190803d0b82182404a808300a201342f0837f08aa1f7c1a387fd057a0aac40287b30bfd0d1e028803d0b8218242f0837f009a11543ef804f0f9e0c8402982a9098a165c2ca855311ee0d1c194847706a217cc1ae84b90f12135a3d9c3270aae1004434860288ab00f42e086090bc20dfc19082c308aa006c00582b1012a020c028840b064e181c45484c50b3a1014277860307ee115a22ac2bf05860254041805111c6228447287b3064d0c8601e85c10c12052404a808300a6013422a85e106fe0c8440088e1058e0aac47387f50bfd115601e81490f7e170430480950126014c00d800b0bc20ac41bf835f119e102c20281950c0e22e422a845111d51efe01e81490036002c1588095010617043df87f588160c9a3dfc60900a623344fa87bf11cd1e360298051114e23b4452446d911e0b2c44641498292014c2368841106a1edc3c68051105e024404187f50322065409f882d106609f414781e109a20bac40547f58292014c2368841106a014c02687b9059603ec421446d807a052418c80950106170430483270816101c2ff860308da1efe1bf85e088db1704304849f097e16742a882cd055617820a4c149057e00f4236878b13d91ece1fb84070c0511b616282c30122020c028804f105620dc418884508da04fc143823d10761e2611285d088db095443e41498b8200f4026814908da1ed43c487bb0582242c3de4789809a01443d98053009e155c3df83f701f6180c25a83ff091e0d72236c46d0b8e0e2c304446d809a0e5c3de4149809a11b42e08375072a1ef20a3c149028e12022f3c4bf0b1b12042ca454f8f7a0b043dd446d809a013c3d887b5007a03ec3de834f0be500f6026846d0b82))) (q (ReplayFast.packedGroup 6 0x254041800b13020c9a005c001006203ac00382c3057e0b140028053009e238c02182b9075e22042e380511152006c00582b104aa090c20285d10af2180a021c00700620b0c16282bf11c6006c005804305660d4c1aa84bf0b3e158415883c9080a180a021c001006203ac00382c3005a0b1405985f3098a167c2b083c9008a0152018c00700620d3c01b85f3070a00141ba803d84b617e201bc053009e0ae41d785c101ee0de41bf8608806302440268001000a02cc01b80070062201417c80610ff200f4049835f000a001c018804d100a0004059803705f200f402e80910106012c09f805b008614c408f89f90486174202dc051009a1f7c0e2805a80bb013402e4061809a012c02887df0086072c112811d0a620176054805b832a1f92025c05b00ba1ebc08887d4807b014402687df00860a3414387e50ff207140548225023a14c42da823f0b6d00c60268785012a020c193803109be27ba018c0950106000401b832700a201343ef80b3000a00f43d7803100960d2403085110a2e13f449c806f01421f94233880910d2063405587d880c3013402887df0126024406b80db06be1fe2025c04d012200dc04a803d0f5e012c1e088068097000401880b3000e0d4c02a85f3008b144428583ad018d00f60268785009500de0268785000a001c048808301d200dc3fe82bd100a04fc14789ee806f01340748785000a0244041813f051e11da002c001007a03a40268007009e00143e3878f058601844f84005800200f40758005009a1e0401e80e9000e270415e80610fdd001601e87f300a2013401e800101d61f6c074878100c21fbc00287d7028200dc01e800101d6118c0598007009a010c02282eb05c61eac3f680a300de0a5c2734045807a000402680eb0f020112030c0950122020c234860d064d01164b78051009a00f400080eb0fb61e0402784d10516011201bc051009a00f400080eb0fb61e0407480910106013c01880370f561fa417482eb09a21fbc09f828b09be011611587e7044a174a01ec0070002013c026803d0f8e02cc02287ef057a0be43f480b9023e0d4c06c87e100c203fc026803d0002013c3e380b3008a1fbc00382f9057a1fa405c811f06a603643f080b50a2213f402887db0f02024c041804307e200143eb814109ca0a5c3f682e505221eac051806d0a2606c40e681f681ff00f40268007008a1fbc15e84630fd10366026804f0f8e01443ed81c50152118c28940b9807a013400380450fde014402785ed0b82182405c85d1045609ac1ae40b98b821824026804f0f8e01443ed822506b902d601e804d000e01143f78001009e1f1c05980510fb6035c02a85ed0b820d743044061806a063c3eb404b812a166a022c04d007a1e044f6403d807a029404f800705860afc02288b1115a0ba440a4045812a020c3c4800705861e7c022846b08de1342022c053000e0b0c025803d013e206c3cf809301060bac1488964807b0004016804509ea00f405a80610002001c16184fd005a0b94037881a80c3000400382c3009e21940598051113613cc01688d500c20a5c2718005110d02d615a803c80ab047c1a980d8807b001c15f8051112e0b0c46384f909d613cc2a4893f012a024c0418053009a0064193855708a611c446588ad06060fdc0e481e3028a11040d889b91155001e04a808300a600f4003879d00aa23a44f588cc80ab001c01e8001009e014c43180eb0166015405c88d1023e02d406c83490036002c158840d071d02d601e800700a60004016804f10c603ac05a88cd014e145427b894d000a221205cc00700a600f4000802d009e218c0758055016a23341b1805111320ebc2e081190c1202e407f826b044a08ac2e840ff80a622bc46082890baa03be14180dd9296131205cc00700a201340ee8005033502d602982e91032027c2ae4055807a014c003879d13da16a2003c03d0002014c02781950172001c02a89a711720b2c45b805305d2205c04f802d016a13d402240b5813e00b427d4055800e02e41a38001007a006c005805505d60ac4268828f099201fe20584e080ab015407580a5005a014c03f878d128613d427e806f103e0b2c410407f85be03ac0528347005a011427984f509fa064422a81c500de01fc2c9835880ff014c0218823103a047c17f4055814a00b4029804f10ee0b2c0778875008a13d427e82e9101a01b40da81911091001e05c8001007a0654029804f0996064400380eb00aa2164424817910d60374406807f022202d442340dd809e014c02880eb10a203ec0168033836a05040e2803300e209f427f851f0a46056c0bb820f0446097203fc04f00a6014442881c5068e0aac43a804302220374423851900ba046c03f82f705ca21ca06ec04f00a6044407f8846800f00f4000819500a602e426580fb06c600b402780dd014e0114279850f03ca001c42c80b301ae22cc43e41e580a606440ca802d00a22254027805300a2214405380fb0b6a010c02284f302f2227c0e3811d0a060bdc22a82e5114505e6143887c800f029c2e585b5005a030c029804f038a250c27984f509f2143c49f84e909d606440038223094612fc2ce85a10ae2151c16482cd028205e4136886b0166138c1e983f905020792136c93f038a05040bc85b500a6013c021822504da0fe41e983cd09c6057405a81b5108e) (q (ReplayFast.packedGroup 6 0x12bc08489b100c20b5c16983a3007a02e42478176898f122425ac4310691122623f847a83e71cbc0f9874688ff0eb41d4872e88f70f9439c44778cda1db4239c15906c312741b041f3876207ca238c1590b450d861b08946857b0ec415e446f846a016c12380e287bf12dc1ef849488db00f41314181891e122c0c0446b84d209940ea81ae830306041ff446984d6099a1adc8ff097d079625a849481470d6c4d7405d80ba0794051872f07521ce20f2c40f03c9119e24b820509661252231c5370609052e0a581ae889f1b241d486ca8897196c1d4865c880306840de43f989da13020f2c40b03c90a2613d826283cb01740f280a305120fe2170c3a90de10a261fb83cf085a100422582e107521274480815502b20a2432e444b875212741e7844b089d1186365845582b209bc2d1444f93d211364e5865c88030f3c216849d08020b84480815502b20a2432d4401893a0f3c200844b855211064d983e8880327a44e5865a87f3028c02e83f087ef1ccc1d4873c87e31cac1d4873483cb028c02e81e486030c042c383d282970f640a5405d814601741f2c3ab075a1d9202ec40f00b9010602082b080bb028c02e8401059e0eac1d687630ed2090c18043d3887e129426942fd83f6179a07bc17f05f9017602e80a307920eac1d687690cd203dc3b0405d814601741e2c3ad07561da202ec0a3059e12741d683ab0ec20f140ce805d0a090f261d583ad0d390f160f781bc814710b4051439f882a11fc1084391870211ea120c205133209c42598241007a08b21bac4b3048208b21b5c1fb0b490d960ac83cd093e24020e2c265098609ac0e2859486c3165c29a821108fa24021afc1f505250d6e4e8821686b3197407bc159079e03da1aac9e704f90d2608682d3021201841d1848f0926245413283f503aa0abc1a481ae86a70eb4382433b879e07ec25483050a7214cc2b68481067626ba166c2cd11e90d460ac834f83f624ac261434b875a1bfa051c0a305a60d2a1a6c4c30b2e15a429a89af068a085a1a5c10d021201841d1849304ca07540d780110693006409c89de80ab0154282413980ea04e408b4343807a0d0a1a3c4b901be0d6a1a1c23d00b50c7621f86b486370564182c1fb04210c0e1b4837b0eb10c061e8843f08290bfe102827104c90bf625b805a8147018416982d700d2028a17cc26f0d950bde4e8821485d710fc3bb42a5854a0f92174c305062211ca086c337021a0e8a172c20513390b8e498857d0b650b7613786c8800300042ee42cd83f624aa165c305064d0b2625783fe858b260c4ca42c385ba0c1417a42c1813209ea15fc43b076a010a15ec3b30ea90ade24e854a856b09bc4b642ab8de20ea4379425b8036096a14bc17f04590a360ee8284851307bc0e0428385520c644f4427d895209bc26a426d824e099209cc13901a5096e04a82dc800b0f4424f800483cb0794345425986f60dfc38c425581620c9a121c49d00bb01742bb42398b06115a0fbc31f08ad07ce252843d09a507961d4868c83c714dc10b41e1887610fc3ba41cd887610fc3a441cb87620ecc38f40c78876031a0e4c36f070a1c2206ec0dd0509071647b894881af1c443a580d70e4d063638d87690ebe1ddc1b383b5087e23ba07fc3ab0ec103d61e78900817b125c4c740a3834204240d2897713620e8c05e80a3090a122c24980ff12de09944ef8127027e014413d80f5046105e621d80428297052c1fa4177856e0ffa0adc1eb0381051621d8936824b010417a411f89e2252208ec5730b62135207fc08300ee03fc014411b8246027208cc2af05e903fe19281f305ea01040e040fb93161d0a07bc49d120103c600085d881db0de41bd83650e29036e1b7862c81b307b40e040d7887e2472063c43f0d6502e60eb844e816b0de41bd8686816705bc293400b8856002a057c1d1015d02ae197839e8147049407840a184de248a048c1ff04c501c6067823880df09644de406d82120e92030c1090746124c134405d8b32130202dc2050459015e21c85750b061162007c00f004a0ac202ac54d0985014e22e89a9098901360ff8264809710f421d871c806f00ac01b40458282072c0bb4043893a010a01ec14d122100de04f8056806310a41f082d9083d00b6225809b0899002e0d381ba800f0dac1b883770e7900162c684c0800301440278001000e00140058031006e0b1401682bf05862154437887905d20654408885d013e155c43d83f7032221340388501015500de027804d0f9e0b043e680370bee0d2c0764031809e01340058005000e0144022877f0f860aac01e887d006209f414687c503221f0426881e105d61ea2022c2bf008a025404189eb057e012c022803105d600f4268404b857e011404a808313d60b0c027805110a6203c0c8887d032a212c13e81e110b5011602783470f2100c60278301057e0b0c436400b800a002c0188960808713c4269403d851e21f2018c00b01f60012005c001006203ac00380050016010c1d78353134a00f42e24043800e002c0218031058a000407582c30166001402885c10b960f242b28547008a22a412a85d7032a22ec4a184f30a1e035c1404045858a154a021c6090b820ebc1a989a50be5002e04a808300160c9c000803101d6001c15f82c5016601442388043116a22844a184f30a1e015406b835c8087) (ReplayFast.packedGroup 6 0x124c19b846b0022076a078c3d1060215ac1678329074d02e62c185810aea23dc26984d908ea266a053c43b0952134a04dc27b1235025e078808e81070dec1bf83830c51012e1d583ad0db5006e1e283f6800b01fc002813d093210c44b7801b12b2012c198853b074e0c9c16b80a70516064a025c431093201fc4b780050036004c20280f901060ab40c9826b078a09b412c837f009623e2041c431093225bc0318013027a082c1fa8083122a124c24684e70232246c04b809b027602e41df8397061a0d5a08cc27304ea0274168825e81f310140a3840501f1029e218807b023100160848005002710c4009807b055e0b0a002c10900ca1264218807f12de006c12d8261014e0ab42028177000a02d40b181f30d721a1c35586a30d6e0c74159867883e724942ce84ef07561a8434e86830d3e0c7c2574005800a0f140a3c74b0ea21cf4399874f0e22129421f83b1132d001607c800506f60dfc0a3400581f2127425f85970aea0eac1d6800509ce098c0ce87630eca0f4421f841681f303e40f9838504870ea438541f384860aea07cc49d097e165c2ca857511ee0aec0f981cd00860ec438580f90e6107ce0f9874c85771cec39b87290e720f4c21c41638d2a1a2c34986970d1a10ec1d8804281e30df41c0871a814f04240328499086225bc1fa8163010613b408880f1014d0ace18f84a90762245a151c6e706f21b12136c3ad07ca0eac0a2876684c32564145807e84bf097c17982a700ea0c1a12fc93305da0b4404e425b820a0404084806507b20f5c487832109d9082e24883d908d507260e486f28327099413380150416064a0edc0d3015902d605a86870d560de434b40b583b602d41c2867e83b71a141bf868c83930e1437440d78d960dfc3614095875a0eac37e408f8c8a18ac1bc86368037006c04a810903520f0416983a7011e124c134848b06260c5c247803d07fe026c48d826b075e015c1c7835d01ae0eb438d877b0ebe1ddc159843f11d5035e1c7873d01ae1d3a0d4c08b05b903b618482d305d90256218834900d9020618783c080c7018c0348081011e271a02ec05d00a30f241d4868a8037006c15782ad12b201fc04a8050802b019400a84f4812b04ec145810f01a6005c27a4057812a03b40e4805680b30ea4398405180fe2564147801b07e6273c24c843100fe0abc156895902760a4409e828b00b2066c028803d031b139c131414b8032054c0d4809c800f025407684f10c6e001c3934095831a052c04a41af87521cca0c9c1af09d90636390873d06e61c320a5c36906fe1c4a0a3c3ab0e2d01fe03f8958803f019400f846a81e302c4499405d87921a3200dc38f003610c402e83d708160fd40788191028e09b41b886aa828f0eec15f84f711b101761dd805d04b5025638d83670ebd020e0418094814f02e41bb82f4800b18242f085fb0c0a1744301832d03f6001202bc72706da1c4200dc3bb00ba029c4ac84e10862008400d813d0516015c05cc2f305da0444193809b1235015e1dd83ad00ad029e1dd805d12b2138421882c300c601ec03a814b012a139c145826280370eec02e80f112b213841c784310932096c010802500260f5c06983f5080a06440c2818f032600b415184f901ca12ec24a801b02720a2c48d809b05760c9c15380570172051c27480a6828f0eec0c640a789ca12fc46c88d71192230c433887f113a1fc441c859505f6029c19e8147044a163a00dc01b0042040412f826103b604f4088809d05a20bca27cc2ff04e20404071822a8547009c24982a308d60444179425b88620b0c031807b00ea025427c84ec812b025412d832705d913e61ec816307e9052e0a58093035213b2078c9590276138202ec431093201742c982ec800300041d680f086e313e430a83710d0113e61c3836d0c2d13de1d983b10d310dde168832686430efc19041af812606ba136c26d0c320ddc34d426d87120dbc30b40ad84da02b215fc69d0d361a9c35582bf0d5113d6132826700ce139a279c06500ce099a278c38906de0e1431344ed89ce00a4275c10508d513a6274837707161c4a274c62906e618ea273c20b041a00a2056c0ad022d0b0e16182f289cb128425186d689c7248410944cb8876280a263c3d1087e266c4db423f93ce135211ac271040a08d402d823f01c512d64d58946895f10f422b43d3928e165447b839b07a50b7604b81331235015e25a844b0172017425784c700ba0ea4398843b00ae0b7437884dd12b10b7636481df05ba0d5202bc05d0e620904378840300ae1cb2263c05d017212bc1d487310e6610ec38580f9863e03e44a344af859e1ca426384ae899309f413789e6898f10c405e82ab0e76015c201873680af077c21d82cf00ad12be39e873b0876126421884d109c212bc36581fb128e165c2ce85350aea13bc108841903661162257c2ff133203f40ce84190af6156c05581770e4111a60ce846888df12cc102826304ca00f4080810508dd0d0e21d84a709a9078e0f181df125105de138899909720d0a05cc0b9098e0eb432f874102b211fc2f4865f00ba1d3408489b100c20b4c08683a30e4a0674249826508d609ac0088949027216b44d0852b04ea23c437b40b980ba131c39c876d08ee1dec336815907ca1de408489b101720e8c3ae87730926129c21e899504ca159c13589d68173)))) (q (q (ReplayFast.packedGroup 6 0x1b2c0ef84c881ab07fc26d84970dfa17ec3b381df0876035411d821b043a055403580b306660b943b1811d858a131a06ac6db023a0d52055c1fb1005009e073802704820f3c06384db01aa04d40e180ab0c91070e0638027048203540e186d70d3607ec0ac856f08121d6a0e1c0c701ce009c12084db01aa04d425383b5038605640ed837109a5076e20481e08387031c07380270482035409a81b987561a3209ac69d0cd21d4c36d8159094e07ec39480fd879e0cac24085670a6626bc1a282148157199432780ab0cdd035612680268047008c275406b879e16b42d885690a5615d427789af03721054035845a81731a7436d811d08e102ae253832f076a0dca013c0d501ce0f3c06380ab004e081409a40ab818e07da013c0c701ce035426d81db092e070c259846f004e09ac07e81e307561c84346873b04260ed40ac81df087616b405c85690a56156422d89af037201ac05541e38d3a078c0ac837084271c841a1873a83c71d4c1a1876683870f3c09ac1c30269039634e87290c7a1d9c0ac80c503c5035607380c701ca03540fbc66903a30eac32e40e583fe094c24b84b308de08ec13c80270436041407181850461035606380e704a6136c0ed80e5057604040e88091033a035408e83ab05f1047613786da81ab04743a986db0c7a0354128885e823b0eac39083b50239074626d83bb04f607640e881f70ea61b6c31e876701aa077c128885683ef0eac390873b076a09b20edc6fd03970eac37941c387920eac0ac87530db60c14256836a826b1ca434687210d9604d419784ad03f6070a09ac65d06361b2a073c10901ce27144d883af076e0ee42e080f309ba095a079c9b1075e170424b8331021212c40798205076e0ee44a989c50136021c09f84970662042425880f3138a03ee08482d7019a139a073c109018e039c26d8321091e124c09e801f04ca09a4235826b04ea09cc0ce803d00320274169806d075e0c5c18982c90269039e073820f0212031c190848f09260cdc07c84db003e0994134846b122a0334135819d007a075409c80fb0136052c169806d075e0c5c1898181026b0784170411d8e7610ec17040fb8642039c107813501f1039e08480c70642124c26d826504d209ac0ce81db04a61a6c35484a708760472063c00501ce031c078c3ad0e81031e0738005057e001424b82c709ba039c063824d0962090408489c513620cc407984d1075e0edc1dc83a703f2170416784db027a0b9c04e811704e6030c133819d06ee084c1d680fb0a71039e163824101ce03c423f83a9075a072c26d85850e6210ec0fb8242839b07ec06282128397196c1c386c881e3039c163824d00a1039e163837d018f001406382bf018e039c1638241000a0424190848f0926007c132891504d211ac09e826b04ea00f40a582d300da0ebc18b831305920db41d684d70d1e1d04366873f0b5e07ec07840c7839a11fc06381cd07520eb422581cb09b6056402c82ef0b5a15a420489950e59073606382c7048204241908329091e124c00f8265122a09a4235826b04ea00f41d684db039a04f439286cf0296129c4a481fb05a616bc2b5806d079a0c5c18982c90e8d07360848269007a0674132827504d611ac48a801f027a052c169806d075e0c5c18982e1059207321c3c15908c50e060fd84ad0ad5031e1c08051058e0e040848321091e124c00f826504d211ac00c84db007a067413a826b027a2684169806d075e0ef418982c9075a1a4c06382e087030934163437383f60dca1bec4dd021227144d883af076e0ee42e08257827a02741398267039e095c14943778d5e19dc35884190b0e029a126c1ff049a07cc15ec10f0439039e1638241000a094c12681f301ca04241dd83a90dba18fc3aa82bd13b1039607380e5004608342354373937e029a1b8c94113910bbe05382ee85c3091c2c384d8858f136c076805905c203b41d48357075a1cbc21d82c703ee1c2a163c2c70b150b8607682e085df0bbc3ab86d5087611bc13584d885df129c4a484d304d610ec23786de80d701ac15482cf05dd0b1e2a382c686db129c25486d886cf0eb42274357875a196a1a4c3b1129d0cf6050892106090ce61d883b30c7109b621d81df117d047608e8247879e105a076c109092e03b425889c513620cc41dc83af074e170416b80f3040a139c04d80cd134503ce4dd846a81db042400283210916124c19a846b04d2004401e82b103b609b40d483c102c603b4123833901e608c2136c1090642124c2358011066e076c129813904ca09a400c83a505a6277a0edc1090642124c2358011122a0cdc13681da8673124c24584cf0672091c26640cd819a01ec08b4339821204d40b1432182120e9c4b882d303520f0218ec10903fe0134093c12702c5090e1d68242857f0eb415f430d875a112a170c3ad05c101661d68058860f0c144e889c8860324ec22e42ef86320bba16ec3ad0d250ace0ff810905650b0e16983a48233046423542bf87521caa013c46b04d2008c0138339029d0aee0ff82b3922a09b6128890c83e707fc12681f284c30e1c388425f8706190c12dc24f1325092e1258992800b1034002807f83fe24d403f420b8666125203fc40d00fd07ce48a821a81f3042407c403b8076045a0c9c43b04f9058e134898904c9051e0ef84588233004401181da81f3) (q (ReplayFast.packedGroup 6 0x165c2b489e10e2d01560aa80b880871274084826504d209ac0ce80f480330ea400c400380060faa00cc0190086026c063805507120dec09d862e80ab00640218177018e127402a80190086029c04d811f06ad02a60e380a90a59047e0ac834f06cd029e04d80508087006406380550046029c028811f13320bfc01e8101046a12dc23f81a9093a03141a480430cd506061d6872c823f11fc0d483cf023e036e32d864d0cc60cac06d411f893a06a406240ab89be0d7a021c43f0085029e063849d00aa042419082ff04ca09a419480a7023e0dbc1bd81af0d8e1c940ac83cf0155047e135811f0302199c4a482b70b5d06060ce826b021204e606a8924823f09ac24e8159075a02e439283b306b9029e08482ff064212140ce83ad0ce61a2434981db07660f3c053869481eb130c06ac5970b2a15d447b850512620b3c1d783a48033047c06a80c700aa00440288357093a056400c837b01ea1cba00cc159093a02e423f4011804604244d8826508d60ee41db82770022006409c89ac823f031c24e8181023e0d5c0ac80f508fd06a61b7837b0e3d047e063810904ca09ac0d483ad035e127408f8658835f0dbc1bd8658835312740ac83ad03520dbc1e182e30ddd06a62a180b90ded060606a805500a20154084832104ca122c247827704f20424134803d033a11ac00c801104ca09ac01183ad0d261a2409c83b3135a0b841698437087e0e94283869081ab031c0d480d5027e01ae1ab8159075a01ac22786f107860cf206ac0c703020eb4035836f01a904fe084813f136106a602a818107921a2a0c0c1090297049c132409b803e042448a846b04d200f404d413f8772058a02ac3ad00a903f625084a30da9039e0b0816f0051015602a89130492039a076c49d01f9039e15e891480ab015423f8055018e1274076807107521bc431783890986165c2ca85a10aea23dc2a384c705021cb413584b701cd03b60358389075203b2035c3a906ce0ad43784055818e04241328915121a0a1c0848915043e033c48680550dee18d41c482b5046e1b3a02ac109122a087c067890d04d2067424e8055035208dc0b14055821226c41d2806b059e015207ec0b902aa244a063c027000a06e401380c7038606bc3bd86710d5603f40ac820506761b9a07ec13f004e06bc0e186ab018e0f14013867102b2182c3bd810905fe09a448a846b0dce00f40fd84a9013603f43af413f804e031c1e281af004e1c14011877b079e070c35586710c1604240ea826504d2245423586e704d609e40ce803d0022054409c814b05a60e9c03683af06260c5c170818105d5026e084826902a2099413a89b1076e04f40a540938212124c102832112e20e9c4e283b90136024c04380fb027d070e06381e3004e070c1e241e3804e031c1e281ff0212245448682370639078619983dd03c9070e0ff8118835f0eb406340cd86662672063c0270e7a03340e18697035e1b4c06382fe835f1d3c0d783cf0212078413282670926121c0ce8971075e029c0ed875083c304242f785f104d609d4139813d013a0b4c29d83a70e4e0ca41c085af1291070e013873d038606ba053c43b014e161c20b41db89be256a0e1c1ff019a0466084891512250336013873d035e009c39e81c30d2e1bec3a783cf0bde19842f8810903aa1b4c102802302320994134846b019a09ac13c819d007a054409c89a105a60e9c036848b075e0ef418982e107fe10fc3a541d582b20c6c0fd84a9067a14cc24083af065225c20e1c1af03fe1bec3a78109009a09a4135819d0502150429f857511ee14144a482cf12a21c9a0dcc771075a1d120dbc25b0c7904d619680da800715b400140f982de087a079c3cf13a501be03784c481db096c31740e7846e0472072c3ab0db5036e25182fc81ab0ea438f40a3869a0cfc1a080a2818f04240d740c582b202e625f806f91fe2722035c38901b5009e01380c7000a1cd40358027018e001407f406b818e001401384db0ede01ac12086e10eda04240f986a5095210ec0fd80b9136201bc1d7864109a6031427140b9800a042409e876d0bfe1d64190832b0916123c249826504d209ac13a803d1342135416985ad00da1494189831707a20ffc3b5406b818e001401380ed0ec20eac39a402781720904063802700d61a9c33686e303f605642b784090ee502e6063802708f6031c01380f30eba0424380866d00d61a9c0ac860509b61de40ef8321094e124c19b80f904d20994066819d03aa09ac09c81b70b4614a437188f704f2135c4d683af058501ae01380c70e72009c15983e4804f009c07380c709b60354035824103ee02e406fc1350ecd02e603783cf017206e40ac83ab089e10ec25481fb13b608442bb8533082a0e7424040b98d3a18f438b872902b203141c8406b81ce031c0fb80c709b6039c035873b09b60eac3b3406b81aa009c07380c7017212c41e780df0396077c1d5843b0d1a05640358245023a09ac26a84d908f20e6c1cf40df8396077c1d584610d1902e626d84b10d3a1bf40ac81df087602e40358245023a09ac4db84d90ec60ebc072838d01be23f41a3411d840a11b402d40d5804e039c06381ff049a007c0fb84db01aa047409ac3ab0e75047606a81ff092e04d44f2823b043608740aa83ab08761bcc0ef806b01660ccc172811d0e6d04d61d5843b0de6) (ReplayFast.packedGroup 6 0x72e08482fe8367061c149419b88560f6c210417783ba06ca097c2db00d9038e0978176809302fc0714047808e012411340398072066a008c43b00222722090c2e90886107a054c2fb024202a20d9c3cf0ada15cc0d983ea83931bfc1d686f4835706ac0d080048163048c03280b11279071e14584d0838b227411288c2838704242498264836f137c4c341b5846e24320d9c24702aa06740dd41af885625a2083c07d0b55027e21489dc8067027c01940eb83e207a404e40d781622512046c43509a1022e41c87f101d6219a00ac06500ce022c04689630029031606b80c48193041c0648116835300a408284f482f312e4105411980d204620bbc13304c9054608280cb022d053e4498827036a22f209cc951074a04d618483c081c704ac071411f83fe0872070c12b017e038208cc29b005103ce118822d0262038a06bc0d7070a03ca081c2d705d903f6119822a81eb040c1d140f38d821b0c1bd86c481e30d4c37d40c18462030424a40ed819600a2072c65506f6194a06dc201040600a206ac6570ce20de43304097812e18941c4870c812f0e0c1bd8628811f025c04782610e79034e03e82f0818f033c11040c585461b4a053c0a70dda1bec1bc8704814f07241bf837b0dd5028e19c863d076a18ea04dc103074d024e34b83ad0d5501ae137893680af09cc4ae4055893a010e19f84408033007400c4027833a009a01ec109074d009e167841a8047039c10d401f887626ac4924019801a034c4e740118ad208e2002c0230032001400f85ff0c02009c3b8873506060e0c1d586410ec2042419883a701f60042011c019000a007c2ff8601004e1dc439a83ab093a1d840848023092607e40ff83a70d4a03ec49786408023026c00840238032007c002873507561d840848269007a11ac0a8826504d6009c3b8849d0eda130c2cb85950aea23dc26384d70ed60ebc4b8806d1362122c15088fa803f006400280f100320014063801f00460e241d68493057e17942f180d50c65008e02183ad003e121c01180c70032001415f89b1093a076c1d784c30e86165447b84ca8087007c2498019000a0c8415f401f8046031c00c8005075a0afc04d8321003e1c8c24283b303b605e43a14023803200140118093057d008e0118019000a0afc008c109066204fc008846b04d212e424d814e8047031c1d68019000a007c15f8723021212740e2401f86060dbc3914019803e00640ff802300861a9a011c06b018e007c011849d00ae01540ac81d080af12741e780a30899008e0358057018e007c00c820503f2029c0ac80f30d960cfc1a08022814f00642498109074e0c844e2848d00ae0d8c4b889e3018e007c07d80a680d7007c00c81ff0d1a0f2400f801903fe031c02b868d0706186409d809280af031c00f8019040a015c03583cf018a056416680e50d95031632e864f026a19a2035c057018e007c00c8205090e124c084809312e20e9c1d782cf00d605641668179018901ae32784a300d5015e00f801903fe1a341e480c7003e00640ff84870926024c4b883af02f2076c354401f803e006424980c700ae0e241bd86350bd617a423f80d5821203ec1d3405780320814063801f093a015c1d686cf06a2197a02bc01903fe007c16e402382b20bdc4d7401f80ae007c063802307120dec239813b0c21008e02b8023018e0064102830d02b20b341b3405780ae008e084801909260e9c01189b1075e2714063848d01aa0d8c1c2838906f6278c07d862481ab042424983a7059e1274035c4c30b2e16542ba88f70a0a11a44984023804600642498321018e0f3c102806b035e0ea406d406b875203f40d4811e8047006424983210045007e00f80c70032081406a83a900d5035600f80578032008e0ff8050803f024c00cc01f0032008c021c0c7000a11da011c023079e031c00f8019093a035422640238086008c0638019013604ec27440438086031c00f801900ad010e02180c6818b076c37240238032007c0638023093a031406ac3ab00a9031600c801f06b2031a02bc49d00aa0eac062865c80ab1ca433481590145008e01380c7003e083c084801104ca09a4135819d00ae04e200fc019003e1a9c39c802302320eac3b240238032007c3538739018e097c3808739093a130c2d083e50a8e04244b58264803f031c00c801f0d1a015401183690d36026c1e440a18212099202ac019003e1a34063805506d21a6c1e48011802204fa02ac01f00321a34011c0c7093a130c1e4810904ca09a4135819d01a9007e06380190046007c02a80a1049613a404d8249043605544e4856711ee147426380ed07060eac31e40a78cba0e0c30940a180aa031c00c8023003e029c050821b1326055427489c90ace23dc28e84c7075603b624d85e10e6e078407340a1818e00640538399079e12740e882370396251c48085970b2a16841d5844f0aea23dc2a3826f014209fc1cd81b30835029e02a80c70032029c10d8993122a042407640a780aa126c0638019014e03a4067821f122a04240db40a789d2029c076c729070618f2053c109066204fc132846b04d208a40a7405580aa03b40634055818e127405380550435029e05380c70086127400c84c30b2e16542ba88f7098e1274261859511ee08dc0e583ab089e1cdc13e843b080e1cea053c0c70086127400c87290986))) (q (q (ReplayFast.packedGroup 6 0x7c00484a30982165c2b480ab0391002600284bd00d6053c00f84a301d213042cb857500120d2c02180b8801319ec0fd84a30982165429e80470b2e14d433d86f50de624b41828009006900561988014812b0254155406b800a102c25184c10b2e07242ba84bd014e02e202fc3f1057e03fa022c213003d00d625184bf0b2e15d429a80b9075a08c200fc01f006a011430e837f0c35011600f838b044a00d608d8044801300d426085970aea0f3c02f844102ae149405b829500121432013c4c10b2e15d41e78441004e2402022c221003d00ce4f4811901a5007e019821b032a007c0024039898a165c2b4823503822724017c3ad0401007e019801f098a165c0d884bd04ba01ac1f3816d0866101401c839703ba22240cb81870fe22274017814102ba146c49f817b008a127c1fc406b8aea15a40bc8234803f06c401985cd0b9e01ac35f84c50b3a165427788f70876007c0a284cb0152115a035c40b0d7a0f3c25e813f000500ce0028033032605a425184bf04221682019c19300d6128c25f85a10a8e165c29a8032832701ac37b83ad0e0104fe0aa840703c101ae09f806b000a060e25e814f89c2053a09fc40b00d700140ca8183046623d42ca88f70b2e14d410e806b097a097420381ee80d704fc03581cd032508ce10e8183032a128c25f85970a6a188c0e6867c83c309740f0421d832a128c25f85970b4214d42a3821d11a608c637a8651063619ea10ec4a3097e16842a385970a6a08740c181c50d1d087625184bf0b2e15d42b481790de907be0f0815503aa09bc10e41838946060a0f0c1ef085e00e20e0c6730d9a11cc32541bb897a104205cc0b9079e009c0f04183846212fa072c02707d100e60dd81c1030600e2019c1c502a500ae015803281ab039406a418d89e60632118c5970aea15a40bcc3cf07d22724013c2a902aa06fc013810680d719dc358806b0cf903960728179070a1972110c22107060dfc30f42218c420e2c37440e7820a039a0cac00501b305a40ca890c80ef10d403b80d8840f04b414440fd928e05dc2ce40f9893603f407c829e836712f40d94023819a079401140ab840e02aa025c04b089d04fe383813f0d61064e32381930c4501ae21d806a82171b941d686d08203040408586ca82030dec1b786c6812319d41bd8672809b013404881010356027210ec2330d59042e1b486d68137042c04d83a50926038a101c2030461058606d816f02c2087210dc6e3075a1b3a06dc21b0442034406d421d81da036c10e423b83de08e60b680b2842705c4055413f91ea084c1664015807a005409f42358d9a0eb437041f7861a07da119c43f126d06ce1c281b282e703b40b9418187520602118c64106f618ca07ac33101e908be13b8279013908a611486a4845b1be41d68702845709ac0a44229875a1a3a093c06901e502864b88493024e0282099c91f02a5046e137812080c3055408d403b821207fc01d80610266058a113c6c1075a1b0a0bbc43b02ed089636083830c35087e2238449013908560f381ed0139071618281550389084e2d081550423151c0e2c28d016501be037815280cb05540e24001800201920c2c001030903ee00080fa80930004024408b8002022a0c6c001031903ae00080ea81af000406b41a9800206a208cc0010231015e000805681b7000406d401580020052073c00101cd073e00081ce815f0004057420f800215fa04ec001013900a600080288413126c4c3420782aa2722058c00100fa27a408380b1022d07ce0aa815a837f10d403e81be82ef13bc0bb84588387070c01e41e3862e254a0a3c583028d075e00083e280c3013c03040238002008a039c07301310186000806112e206940c240ed8002034407641d1885a07ca0cac195016507160f780b282370774059c07d086a070201fc1c510cd00ee0ff80a0804b00fc01d4017804a005c0b980b303690196032811a83671df412c873a83171d8c1d58736830b0cdc19a80288133069c2c44085810a0264193417986fe0dec32a4173846e249a090c2811296251a07dc15f02d600a2046c5910119030621281208043093c0f1400d80420032034c2090181005603480fa801b003400a4159840e0f7a046c08d0009054e16e86a6829f12642e1414d88620b5c15682f281eb0ee407a412b8846107c0eb8450823b06b40a94097884e025a088c1590ad214d40e883ea821f0f2c23a89d5084103f601f829e818f10ec12340bf88522802055c24f018d028e21581a7037d013e068804e8117111448c408382d206d2027c17312f10126034830f11e500de10281b3009208bc1158187030a062c0878111072a0eec041808b0146201c413814f006d012610780ab09320194027812b009202fc25c80fd133205340c281870526133c088815b023a0f540bc83f5055e00a2107c4b7052d02ae0d980ab082106ce26e81b306e902064b8803d01c60202105c429086a0012069c43501a500b601684510622108a04bc3d507e9023e1fe83fa8107023c04b808307160e14318420387060e2439a412d84d204b413142018cea193c0ac86e080cf01a403385a680c710c403141f980ce01944af41f389be270a0f8c5fd075617c20f2c06700ca25ea0f1c169018d07861ad83e883b70bd417882a9059e25fa0cfc06700d2067a0eac4a30a5e0c120e8c47d0421) (ReplayFast.packedGroup 6 0x5541b08017004b131447f802a801300741d68003004e02cc0ee8009045a029c26280530b2e0c642b489e901a60aa416d83e90ded002605981dd004a0c04004822b01dd009e04a805d003e0d84030802680470034007801d0046000c01480f100360074005801912ee024c3bd802d81860c1c48f81550a6a02cc2a0828c80470034007802d002303c40088022805b0034007801d086a07e4102802d001600c40d3803302aa02cc2708905006a0524040853b015d00d600f80fd091100b6102802d0062069c032803386c2010c346805502a500c60df826902aa04241b0805c805b07e403e8151009e00b4019816500ae06fa016c323064a08bc026402b87de00d4021401d805a07240dc801d005a017c0a4826b0241007601681b9003a017a013c301004b0f1c06e4011803604244bb8149040a030c135827904d20a042a08535042e055400840238016024a007c01503ed0036007800d002b0064002400f801a103c03e8435139a00540078085026a04340118027007203ec03b402385be01b2007c02d13d2034c007829b05a603ec15881bf016601dc0128123039d00564e6801501ea14ec10a81bd021202840d081a50212273421a81290296083c008820d006200ca00ac015139a008a00ac01502da057c0b589cd030a119c01e8409054900560848149040a09e41348011816601dc0e782d30272034a006c40f03ee0254016805f001a007c008826b04de012c25982050056098c244819d018e15dc2b1824500b627240aa81870165004600f802d00be01f421a80150912076c0bb83190a8a0044030827e802b007c016805f00fa10d405181a7013205540ee827f0a82151429f856909de23dc08783ed050601f404c81dd034e116c21b80230336005202cc1f700be025402e8455009500b611d8041093210340164057834a06b4002403785fe08f413881cb027600da009c2af012e004a023c111028d011612280f680870d840374015834e10ac0f381eb002a1244103404183d608e201cc2d7007100ee04a81df03ed00e619a8103026a0e8201ac2a9013d008e102896712e609dc01a802303da01ca01ac3e1020a075c07d8079014500ae1028966802f12f405a40038056000400580030032005a018c07b024900ae03e8001000602640c780a2803b000c00cc975091e007200bc1f708e60172000c00b07ce000400b843500fa07ac0ad81bd02aa251c2cb85691392054c2af80c3093a06ac05882a91369005e09d8019027a04dc21a807d03d6056c0de81a3013a0b5408380d301ae00c40204001800a12f400083e7002e0f6c20840178276006409b813d002e087c20840178852267c20f81ab002d007616d80bf025e042404d81e2800310a426f848300ce06dc2438453082612f40fa813b003a03041cb87a10f3206440c481990f261e543c2802b014a1e1c0a180750f2e015c0d5800104c900be0d481ad0319008e21581a7035e04b410f8014803b12f405a847301a9005e16a809c801700d42048035002e126c005801d066205640f2803503fa126c0668172803b00d400581fd0936005c11b80cd004607c40b04017801601c401a800b096e07f4017817f01e6007400b4035801608dc493808303fe079424d8039085a256c0b0800500620b64221846505e2044c03a80348073002c0da816f046e249c04181e50936005c0b08005085216440eb803105b204ac18581151309008e06c807f000a008c01781e50936256c0b0845f006100d611782648047002c0fe802f093606ec25b817f032a0f6c03480710046049a017c237001500860c0818a803f016406f400b80420944017800b003e000c0f2803b003500be017840b000a00e400f81ff005e1114103841d00420944127849b084a0e5c021803503ca256c23282ed05e203e414c80750976022c07182b8807307fc0f28021049e007c018803912f2039c0564043880e00ba01cc1ff03ca008400f821901a2032c07681d70071002e0ff801f02d2069c00581e7040d00e608e81ad02fa081a01ac0e102c604c4132402f8042094400f849b0059009e16582f2804307940ff8161132200140188021081e07fc4c88005023e079400f849b0812009c0178265009a044c1858985011900be18a81d9058100860ff8991003e126c016845f004100b6270808c804f021c044845080430824002401f8042137400f402180420744124802707e60ab403180da804f092401081d1082207940b08195053a126c01881ff011d00860108249086205c44be402183a2092400f84cf03ca058401082ed13d20b640024021882209240f2816107ba02140108169004e0012014c6d3075a1b9a013c4cf05b200c41798075043d008626789130926008417982a700ea241a010c2d104a9007e24d808c802b00b4210400984b206cc38740038012086c00484bd018a000c004801f000a012c205807d00c6053400a817502ce032401440158816042c26285a10a8e02cc0ee8053044e0c7c14286ba800706540048003002a08d404881c1005e0d8200ac003001200e2001c009003e000c02580150201000e26285970aea15a411a83cf01ca000a004c0050012128c00f84c10b2e14d401089770911008606180cf0265002600280090306102c00280098012007c25184c10b42151c2cb8535038a009c0108228801300d40228008806b)) (q (ReplayFast.packedGroup 4 0x9ac022400d800a00040d8803b0016017425a8473087a0032007c007081e000400d800b00ba11cc205805e801b017c2028020801312ac137843d047d001e0038000800b0004002800783620052002c20b00160174000800d00360014010840508e6017a002c00b00ba003400d800700020014244836500be004c205819f012e007c156843d11f209ac0174005800206c42098004800f001c05e801a800f0554005805d03aa00dc025400180160044000801b0012003c020805f00fa10d402e81f306c1000600081cb001100060038009001e0104008801b0002017a003c9cd0012005c00089cd001e00440048109027a006409d8137000e14ec0758401013900660088029139a003c03e8009027a045c09d80bb003200740f48400803b012410780d2802f00240078041002206e411a849d002e080c25f859511ee003c4bb8109001204f405d8019075e248c1358267038606840244019801204dc09e800f086a00441d183a5131a121448182d307260a440e3828f013a00fc0e981bc802f04ec00440118012003624b84dd01190026006800f003a008c1d68009003603c400886d30016024c00c8977005a1d3a008c00d00120044007400980460034007801d00fa002c004801700ca0d840128050802f01941b080168013007403e80270012) (ReplayFast.packedGroup 2 0xe088c002800103620054004805f0006006c26d801f0076002c02c4009800e00040d88015000a02544ac840b003e138401d800908060082003c00d000e012a006c0010362003c00a801f001a006c0028001036200ec005805d012a103402f8047022210f42a0802104fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15865 : (runProg 6 (evenMask 217) (s15865,get4 s15865 0) p15865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h78 h80 h84 h93 h100 h102 h106 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s15865 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6865,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1270 121),(R u116 Z2693 116),(R Z4652 u112 112)⟩,⟨⟨(R u71 Z318 71),Z7379,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5354 u100 100)⟩,⟨(R u93 (R u78 Z628 78) 93),(R u7 Z1995 7),Z3378,(R Z5634 u112 112)⟩,⟨Z958,Z2257,Z3826,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z7018,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1340 u94 94),(R Z2767 u125 125),(R Z4828 u106 106)⟩,⟨⟨(R u7 Z337 7),Z7608,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1698 65),(R u57 Z3021 57),Z5394⟩,⟨(R u7 Z725 7),Z2048,Z3498,(R (R Z5754 u106 106) u112 112)⟩,⟨(R u93 Z1051 93),(R (R Z2342 u110 110) u125 125),Z3864,(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7153,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1427,Z2848,(R Z4883 u112 112)⟩,⟨⟨(R u65 Z428 65),(R Z7734 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1823,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5444 u100 100) u106 106)⟩,⟨(R u1 Z814 1),(R u46 Z2149 46),Z3615,(R Z5775 u106 106)⟩,⟨(R Z1128 u94 94),(R (R Z2452 u112 112) u127 127),(R Z4002 u100 100),Z6750⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7249 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u93 Z1490 93),(R u116 Z2910 116),(R Z5275 u106 106)⟩,⟨⟨Z540,Z7799,Z540,Z540⟩,(R u102 Z1954 102),(R (R Z3315 u112 112) u127 127),(R Z5488 u112 112)⟩,⟨(R u84 Z892 84),Z2241,Z3762,(R Z5817 u112 112)⟩,⟨(R Z1203 u20 20),(R u121 Z2550 121),(R (R Z4562 u106 106) u112 112),(R Z6829 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6880,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 Z1277 121),(R u116 (R u84 Z2701 84) 116),(R Z4666 u112 112)⟩,⟨⟨(R u71 Z322 71),(R Z7527 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u80 Z1640 80),(R u121 Z2955 121),(R Z5373 u106 106)⟩,⟨(R u93 (R u78 Z635 78) 93),(R u71 Z2012 71),Z3388,(R (R Z5663 u100 100) u106 106)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z2261,Z3830,(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7045,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1374,(R u126 (R u102 Z2806 102) 126),(R (R Z4842 u100 100) u112 112)⟩,⟨⟨(R u7 Z344 7),Z7623,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1712,(R u63 (R u57 Z3031 57) 63),(R Z5400 u112 112)⟩,⟨(R u80 (R u71 Z740 71) 80),Z2083,Z3527,(R (R Z5761 u106 106) u112 112)⟩,⟨(R u93 Z1060 93),(R u62 (R u46 Z2351 46) 62),Z3880,Z6714⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7208,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1431 84),Z2864,(R Z5201 u112 112)⟩,⟨⟨(R u78 Z467 78),(R Z7744 u28 28),(R u78 Z467 78),(R u78 Z467 78)⟩,Z1833,(R u116 Z3115 116),(R Z5465 u106 106)⟩,⟨(R u1 Z827 1),Z2189,Z3620,(R Z5780 u106 106)⟩,⟨(R u7 Z1139 7),(R (R Z2479 u16 16) u64 64),Z4030,Z6756⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7254 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u116 Z2916 116),(R Z5285 u112 112)⟩,⟨⟨Z546,Z7827,Z546,Z546⟩,(R u102 Z1963 102),Z3323,(R (R Z5588 u100 100) u106 106)⟩,⟨(R u84 Z901 84),Z2245,Z3776,(R Z5821 u112 112)⟩,⟨Z1210,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4574 u106 106),(R Z6840 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6913,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u116 (R Z2713 u100 100) 116),(R Z4774 u106 106)⟩,⟨⟨(R u71 Z327 71),Z7557,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u80 Z1652 80),(R u121 Z2962 121),(R Z5377 u106 106)⟩,⟨(R u80 (R u78 Z680 78) 80),(R u71 Z2019 71),Z3424,(R (R Z5670 u100 100) u106 106)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z2290 u100 100) u106 106) u112 112),Z3837,Z6202⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7102,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1391,(R u126 (R u102 Z2815 102) 126),(R (R Z4861 u106 106) u112 112)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z7692 u28 28),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R (R Z1762 u100 100) u106 106),(R u121 Z3047 121),Z5405⟩,⟨(R u71 Z748 71),(R u121 Z2121 121),Z3550,(R Z5765 u106 106)⟩,⟨Z1076,(R u63 Z2404 63),Z3884,Z6731⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7220,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1435 84),(R Z2876 u127 127),(R Z5237 u106 106)⟩,⟨⟨(R u78 Z483 78),(R Z7751 u28 28),(R u78 Z483 78),(R u78 Z483 78)⟩,(R u102 Z1898 102),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z5470 u106 106)⟩,⟨(R u65 Z856 65),Z2204,Z3656,(R Z5786 u106 106)⟩,⟨(R u71 Z1163 71),(R u57 Z2518 57),(R Z4342 u112 112),Z6761⟩⟩,⟨⟨⟨(R Z270 u38 38),Z7271,(R Z270 u38 38),(R Z270 u38 38)⟩,(R u93 Z1580 93),(R u116 Z2923 116),(R Z5296 u112 112)⟩,⟨(R u80 Z573 80),(R (R u102 Z1974 102) u110 110),Z3341,(R Z5609 u106 106)⟩,⟨(R u84 Z905 84),Z2249,Z3789,(R Z5841 u112 112)⟩,⟨Z1222,(R u116 Z2598 116),(R Z4584 u106 106),(R Z6844 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6994 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1328,(R (R Z2743 u54 54) u61 61),(R Z4792 u112 112)⟩,⟨⟨(R u71 Z331 71),(R Z7590 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1689 65),(R u126 (R u121 Z2996 121) 126),Z5382⟩,⟨(R u7 Z716 7),Z2030,Z3446,(R (R Z5690 u100 100) u112 112)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z2295,Z3860,Z6518⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7133 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1423,Z2826,Z4868⟩,⟨⟨(R u1 Z398 1),Z7714,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1814 u100 100),(R u121 Z3060 121),Z5415⟩,⟨(R u80 (R u78 Z795 78) 80),(R Z2131 u106 106),Z3568,(R (R Z5770 u106 106) u112 112)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2440,Z3939,Z6741⟩⟩,⟨⟨⟨(R Z189 u100 100),Z7241,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1439,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5268 u106 106)⟩,⟨⟨Z515,(R Z7763 u28 28),Z515,Z515⟩,(R u102 Z1903 102),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5475⟩,⟨Z882,Z2237,Z3735,(R Z5796 u112 112)⟩,⟨(R u71 Z1175 71),(R u121 Z2542 121),(R (R Z4474 u100 100) u106 106),Z6802⟩⟩,⟨⟨⟨(R u78 Z290 78),Z7283,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u93 Z1591 93),(R u57 Z2941 57),Z5325⟩,⟨Z588,(R u7 Z1984 7),Z3357,(R Z5614 u106 106)⟩,⟨(R Z940 u20 20),Z2253,Z3806,(R Z5847 u112 112)⟩,⟨Z1235,(R Z2634 u52 52),Z4614,Z6852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6866,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u121 Z1271 121),(R u116 Z2694 116),(R Z4654 u112 112)⟩,⟨⟨(R u71 Z319 71),Z7494,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u121 Z2951 121),(R Z5355 u100 100)⟩,⟨(R u78 Z629 78),(R u7 Z1996 7),Z3382,(R Z5635 u112 112)⟩,⟨Z969,Z2258,Z3827,Z6002⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7019,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1341,(R Z2770 u125 125),Z4832⟩,⟨⟨(R u7 Z338 7),Z7612,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1703 65),(R u57 Z3022 57),Z5395⟩,⟨(R u80 (R u71 Z733 71) 80),(R u102 Z2059 102),Z3501,(R Z5755 u106 106)⟩,⟨Z1053,(R (R Z2344 u110 110) u125 125),Z3866,Z6602⟩⟩,⟨⟨⟨Z88,Z7154,Z88,Z88⟩,(R u84 Z1428 84),Z2854,(R Z4885 u112 112)⟩,⟨⟨Z440,(R Z7737 u28 28),Z440,Z440⟩,Z1825,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5447 u100 100) u112 112)⟩,⟨(R u1 Z817 1),Z2151,Z3616,(R Z5776 u106 106)⟩,⟨(R u7 Z1132 7),(R u46 Z2455 46),(R Z4010 u106 106),Z6751⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7250 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u116 Z2911 116),Z5277⟩,⟨⟨Z541,Z7808,Z541,Z541⟩,(R u102 Z1956 102),Z3317,(R Z5490 u112 112)⟩,⟨(R u84 Z894 84),Z2242,Z3763,(R Z5818 u112 112)⟩,⟨(R Z1205 u20 20),(R u121 Z2551 121),(R Z4566 u106 106),Z6832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6894,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 (R u93 Z1279 93) 121),(R u116 (R u84 Z2705 84) 116),(R Z4668 u112 112)⟩,⟨⟨(R u71 Z324 71),Z7532,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u80 Z1642 80),(R u121 Z2956 121),(R Z5374 u106 106)⟩,⟨(R u93 Z641 93),(R u71 Z2013 71),Z3413,(R (R Z5664 u100 100) u106 106)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2262,Z3832,Z6138⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7048,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1388,(R u126 Z2807 126),(R Z4847 u100 100)⟩,⟨⟨(R u71 Z361 71),(R Z7644 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1726,(R u57 Z3033 57),(R Z5401 u112 112)⟩,⟨(R u71 Z742 71),(R u57 Z2086 57),Z3528,(R Z5762 u106 106)⟩,⟨(R u93 Z1064 93),(R u62 (R u46 Z2354 46) 62),Z3881,(R Z6721 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7210,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1432,(R Z2872 u127 127),(R Z5212 u106 106)⟩,⟨⟨(R u78 Z472 78),(R Z7747 u28 28),(R u78 Z472 78),(R u78 Z472 78)⟩,Z1836,(R u116 Z3117 116),(R (R Z5466 u106 106) u112 112)⟩,⟨(R u65 Z843 65),Z2194,Z3645,(R Z5781 u106 106)⟩,⟨(R u7 Z1146 7),Z2507,Z4042,Z6757⟩⟩,⟨⟨⟨Z247,Z7258,Z247,Z247⟩,Z1553,(R u116 Z2917 116),Z5287⟩,⟨⟨Z548,Z7829,Z548,Z548⟩,(R u102 Z1969 102),Z3326,(R (R Z5591 u100 100) u112 112)⟩,⟨(R u84 Z902 84),Z2246,Z3778,(R Z5838 u112 112)⟩,⟨(R u84 Z1219 84),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4576 u106 106),(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6964,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2719,(R Z4777 u112 112)⟩,⟨⟨(R u71 Z328 71),Z7561,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1654 u94 94),(R u121 Z2963 121),(R Z5378 u106 106)⟩,⟨(R u78 Z683 78),(R u71 Z2021 71),Z3425,(R (R Z5673 u100 100) u112 112)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z2291 u106 106) u112 112),Z3854,Z6386⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7121,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1392,(R u126 Z2816 126),(R Z4862 u106 106)⟩,⟨⟨(R u1 Z389 1),Z7698,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1773,(R u121 Z3048 121),Z5409⟩,⟨(R u71 Z751 71),(R u121 Z2123 121),Z3563,(R Z5766 u106 106)⟩,⟨Z1077,(R u63 Z2407 63),Z3886,Z6735⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7222,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1436,Z2878,(R (R Z5248 u100 100) u106 106)⟩,⟨⟨(R Z490 u106 106),(R Z7753 u28 28),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u102 Z1899 102),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5471 u106 106)⟩,⟨Z859,Z2207,Z3708,(R Z5789 u112 112)⟩,⟨(R u71 Z1167 71),(R u57 Z2521 57),Z4358,Z6772⟩⟩,⟨⟨⟨(R u78 Z287 78),Z7272,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u93 Z1581 93),Z2928,(R Z5317 u106 106)⟩,⟨(R u80 Z579 80),(R (R u102 Z1975 102) u110 110),Z3351,(R (R Z5610 u106 106) u112 112)⟩,⟨Z907,Z2250,Z3801,(R Z5843 u112 112)⟩,⟨Z1224,(R u116 Z2602 116),(R Z4594 u112 112),(R Z6845 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6996 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1336 u94 94),(R (R Z2744 u54 54) u61 61),(R Z4801 u100 100)⟩,⟨⟨(R u71 Z332 71),(R Z7592 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1692 65),(R u126 (R u121 Z2998 121) 126),(R Z5383 u112 112)⟩,⟨(R u7 Z719 7),Z2035,Z3488,(R (R Z5691 u100 100) u112 112)⟩,⟨(R u84 Z1017 84),(R u46 Z2297 46),Z3861,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7140,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1424,(R u63 Z2827 63),(R Z4869 u112 112)⟩,⟨⟨(R u65 Z415 65),Z7723,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1816 u100 100),(R Z3069 u127 127),(R Z5436 u112 112)⟩,⟨(R u80 (R u78 Z796 78) 80),(R u46 Z2141 46),Z3570,(R (R Z5771 u106 106) u112 112)⟩,⟨(R Z1124 u94 94),(R (R Z2448 u112 112) u127 127),Z3986,Z6743⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7243,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1440 84),(R (R Z2902 u54 54) u64 64),(R Z5269 u106 106)⟩,⟨⟨Z517,(R Z7765 u28 28),Z517,Z517⟩,(R u102 Z1905 102),(R u126 Z3301 126),(R Z5481 u112 112)⟩,⟨(R Z885 u20 20),Z2238,Z3739,(R Z5797 u112 112)⟩,⟨Z1177,(R u121 Z2544 121),(R Z4478 u100 100),(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),Z7289,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,(R Z1604 u127 127),(R u57 Z2945 57),(R Z5342 u106 106)⟩,⟨(R u80 Z591 80),(R u7 Z1986 7),Z3372,(R Z5615 u106 106)⟩,⟨(R Z941 u20 20),Z2254,Z3808,(R Z5848 u112 112)⟩,⟨(R u57 Z1239 57),(R u116 Z2640 116),(R Z4622 u112 112),Z6856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6874,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u121 (R u93 Z1274 93) 121),(R u116 (R u84 Z2696 84) 116),(R Z4658 u112 112)⟩,⟨⟨(R u71 Z320 71),(R Z7524 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u121 Z2952 121),(R (R Z5356 u100 100) u112 112)⟩,⟨(R u93 (R u78 Z631 78) 93),(R u71 Z2007 71),Z3385,(R Z5636 u112 112)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2259,Z3828,Z6014⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7027,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1358,(R u126 Z2800 126),(R (R Z4839 u100 100) u106 106)⟩,⟨⟨(R u7 Z340 7),Z7613,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1704 65),(R u63 (R u57 Z3029 57) 63),(R Z5397 u112 112)⟩,⟨(R u80 (R u71 Z736 71) 80),(R u102 Z2072 102),Z3505,(R Z5757 u106 106)⟩,⟨(R u93 Z1054 93),(R (R Z2345 u110 110) u125 125),Z3868,Z6614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7163,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1429 84),Z2855,(R Z4887 u112 112)⟩,⟨⟨Z456,(R Z7741 u28 28),Z456,Z456⟩,Z1827,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5452 u100 100)⟩,⟨(R u1 Z823 1),(R u46 Z2154 46),Z3617,(R Z5777 u106 106)⟩,⟨(R u7 Z1135 7),Z2459,Z4014,Z6753⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7252 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2912,(R Z5278 u112 112)⟩,⟨⟨Z543,Z7814,Z543,Z543⟩,(R u102 Z1957 102),Z3319,(R Z5491 u112 112)⟩,⟨Z895,Z2243,Z3764,(R Z5819 u112 112)⟩,⟨(R Z1207 u20 20),Z2556,(R Z4568 u106 106),Z6835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6910,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u121 (R u93 Z1280 93) 121),(R u116 (R u84 Z2707 84) 116),Z4686⟩,⟨⟨(R u71 Z325 71),Z7547,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u80 Z1649 80),(R u121 Z2957 121),(R (R Z5375 u106 106) u112 112)⟩,⟨(R u93 Z644 93),(R u71 Z2016 71),Z3417,(R (R (R Z5665 u100 100) u106 106) u112 112)⟩,⟨(R u84 Z1007 84),Z2278,Z3833,Z6142⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7088,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1389,(R u126 (R u102 Z2812 102) 126),(R Z4859 u106 106)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z7689 u28 28),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u102 Z1744 102),(R u57 Z3034 57),Z5403⟩,⟨(R u71 Z745 71),(R u57 Z2089 57),Z3545,(R Z5763 u106 106)⟩,⟨(R u93 Z1067 93),(R u62 (R u46 Z2360 46) 62),Z3882,Z6724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7211,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1433,(R Z2873 u127 127),Z5214⟩,⟨⟨(R u78 Z477 78),(R Z7749 u28 28),(R u78 Z477 78),(R u78 Z477 78)⟩,(R Z1839 u52 52),Z3120,(R Z5467 u106 106)⟩,⟨(R u65 Z849 65),Z2196,Z3649,(R Z5783 u106 106)⟩,⟨(R u7 Z1148 7),(R u57 Z2509 57),Z4317,Z6759⟩⟩,⟨⟨⟨(R Z268 u14 14),Z7267,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1559,(R u116 Z2921 116),(R Z5294 u112 112)⟩,⟨⟨Z555,Z7845,Z555,Z555⟩,(R (R u102 Z1971 102) u110 110),Z3333,(R Z5596 u100 100)⟩,⟨(R u84 Z903 84),Z2247,Z3780,(R Z5839 u112 112)⟩,⟨(R u84 Z1220 84),(R (R Z2585 u54 54) u58 58),(R Z4578 u106 106),(R Z6842 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6982 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2740 u54 54) u61 61),(R Z4787 u100 100)⟩,⟨⟨(R u71 Z329 71),Z7581,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u1 Z1668 1),(R (R u121 Z2964 121) u125 125),(R Z5379 u106 106)⟩,⟨(R u80 (R u78 Z689 78) 80),(R u71 Z2022 71),Z3427,(R Z5678 u100 100)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z2293 u100 100) u112 112),Z3858,Z6434⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7130 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1393,(R u126 (R u102 Z2818 102) 126),(R Z4864 u106 106)⟩,⟨⟨(R u1 Z392 1),Z7708,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1791,(R u121 Z3058 121),Z5410⟩,⟨(R u80 (R u78 Z785 78) 80),(R u121 Z2126 121),Z3564,(R (R Z5768 u106 106) u112 112)⟩,⟨Z1088,(R u63 Z2413 63),Z3895,(R Z6738 u28 28)⟩⟩,⟨⟨⟨Z159,Z7223,Z159,Z159⟩,(R u84 Z1437 84),Z2888,(R (R Z5251 u100 100) u112 112)⟩,⟨⟨Z503,(R Z7754 u28 28),Z503,Z503⟩,(R u102 Z1900 102),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5473⟩,⟨Z864,Z2209,Z3712,Z5790⟩,⟨(R u71 Z1169 71),(R u121 Z2538 121),(R Z4442 u112 112),Z6775⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),Z7273,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,(R u93 Z1582 93),(R u57 Z2939 57),(R Z5320 u112 112)⟩,⟨(R u80 Z584 80),(R (R u102 Z1976 102) u110 110),Z3352,(R Z5611 u106 106)⟩,⟨Z909,Z2251,Z3803,(R Z5844 u112 112)⟩,⟨(R u84 Z1226 84),Z2611,Z4602,(R Z6847 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7016,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1337 u94 94),Z2761,(R Z4803 u106 106)⟩,⟨⟨(R u71 Z333 71),(R Z7593 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1694 65),(R u63 (R u57 Z3019 57) 63),(R Z5390 u112 112)⟩,⟨(R u7 Z722 7),Z2036,Z3489,(R Z5698 u100 100)⟩,⟨Z1023,(R u46 Z2300 46),Z3862,(R Z6542 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7145,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1425 84),(R u63 Z2830 63),(R Z4876 u112 112)⟩,⟨⟨(R u65 Z422 65),Z7727,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1819,Z3071,Z5437⟩,⟨(R u80 (R u78 Z798 78) 80),Z2145,Z3572,(R (R Z5772 u106 106) u112 112)⟩,⟨(R Z1126 u94 94),(R (R Z2450 u112 112) u127 127),Z3990,Z6744⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7244,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1443,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5270 u106 106) u112 112)⟩,⟨⟨Z519,Z7787,Z519,Z519⟩,Z1923,(R u126 Z3303 126),Z5482⟩,⟨(R Z887 u20 20),Z2239,Z3756,(R Z5798 u112 112)⟩,⟨Z1182,(R u121 Z2547 121),(R (R Z4486 u100 100) u112 112),Z6811⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R Z7355 u28 28),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,Z1606,(R u57 Z2946 57),Z5346⟩,⟨Z599,(R u7 Z1987 7),Z3373,(R Z5625 u112 112)⟩,⟨(R u84 Z944 84),Z2255,Z3818,(R Z5850 u112 112)⟩,⟨(R u121 Z1265 121),(R u116 Z2644 116),Z4644,Z6859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6878,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 Z1276 121),(R u116 (R u84 Z2699 84) 116),(R Z4662 u112 112)⟩,⟨⟨(R u71 Z321 71),(R Z7526 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u80 Z1638 80),(R u121 Z2953 121),(R Z5361 u100 100)⟩,⟨(R u78 Z632 78),(R u71 Z2010 71),Z3386,Z5640⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2260,Z3829,Z6086⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7031,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1365 u28 28),(R u126 Z2803 126),(R Z4840 u100 100)⟩,⟨⟨(R u7 Z341 7),Z7614,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1706,(R u63 (R u57 Z3030 57) 63),(R Z5399 u112 112)⟩,⟨(R u80 (R u71 Z739 71) 80),(R (R Z2081 u100 100) u112 112),Z3519,(R Z5759 u106 106)⟩,⟨(R u93 Z1058 93),(R (R Z2346 u110 110) u125 125),Z3875,Z6638⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7181,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1430,Z2863,Z4890⟩,⟨⟨(R Z462 u14 14),(R Z7743 u28 28),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1831,(R u116 Z3114 116),(R Z5464 u106 106)⟩,⟨(R u1 Z825 1),(R Z2160 u58 58),Z3619,(R Z5779 u106 106)⟩,⟨(R u7 Z1137 7),(R u46 Z2465 46),(R Z4022 u112 112),(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7253 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2914,Z5281⟩,⟨⟨Z545,Z7823,Z545,Z545⟩,(R u102 Z1960 102),Z3321,(R Z5492 u112 112)⟩,⟨Z897,Z2244,Z3775,(R Z5820 u112 112)⟩,⟨(R u84 Z1209 84),Z2560,(R Z4570 u106 106),(R Z6839 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6912,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1288,(R u116 (R u84 Z2710 84) 116),Z4702⟩,⟨⟨(R u71 Z326 71),Z7548,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u80 Z1651 80),(R u121 Z2961 121),(R Z5376 u106 106)⟩,⟨(R u80 (R u78 Z679 78) 80),(R u71 Z2018 71),Z3422,(R (R Z5669 u100 100) u106 106)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z2289 u100 100) u106 106) u112 112),Z3835,(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7100,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1390,(R u126 Z2813 126),(R Z4860 u106 106)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z7690 u28 28),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u102 Z1757 102),(R u121 Z3046 121),Z5404⟩,⟨(R u71 Z746 71),(R u57 Z2095 57),Z3546,(R Z5764 u106 106)⟩,⟨Z1072,Z2401,Z3883,Z6727⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7219,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1434 84),(R Z2875 u127 127),(R Z5215 u112 112)⟩,⟨⟨(R u78 Z478 78),(R Z7750 u28 28),(R u78 Z478 78),(R u78 Z478 78)⟩,Z1871,(R u126 Z3201 126),(R Z5469 u106 106)⟩,⟨(R u65 Z854 65),Z2198,Z3654,(R Z5784 u106 106)⟩,⟨(R u71 Z1158 71),(R u57 Z2512 57),Z4319,Z6760⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z7268,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,(R u63 Z1560 63),(R u116 Z2922 116),(R Z5295 u112 112)⟩,⟨⟨Z561,Z7850,Z561,Z561⟩,(R (R u102 Z1972 102) u110 110),Z3335,(R Z5608 u106 106)⟩,⟨(R u84 Z904 84),Z2248,Z3783,(R Z5840 u112 112)⟩,⟨(R u84 Z1221 84),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4582 u106 106),(R Z6843 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2741 u54 54) u61 61),Z4790⟩,⟨⟨(R u71 Z330 71),(R Z7589 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u1 Z1672 1),(R u126 (R u121 Z2992 121) 126),(R Z5380 u106 106)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R u71 Z2023 71),Z3428,(R (R Z5680 u100 100) u112 112)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z2294 u100 100) u106 106) u112 112),Z3859,Z6478⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7132 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1422 84),Z2825,(R Z4866 u106 106)⟩,⟨⟨(R u1 Z396 1),Z7713,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1813 u100 100),(R u121 Z3059 121),Z5413⟩,⟨(R u80 (R u78 Z787 78) 80),(R u121 Z2128 121),Z3566,(R (R Z5769 u106 106) u112 112)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2438,Z3915,Z6740⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7238 u28 28),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1438 84),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5256 u100 100)⟩,⟨⟨Z514,(R Z7759 u28 28),Z514,Z514⟩,(R u102 Z1902 102),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5474 u112 112)⟩,⟨Z873,Z2236,Z3715,Z5792⟩,⟨(R u71 Z1171 71),(R u121 Z2541 121),Z4462,(R Z6796 u28 28)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z7274,(R u102 Z289 102),(R u102 Z289 102)⟩,(R u93 Z1590 93),(R u57 Z2940 57),Z5321⟩,⟨(R u80 Z585 80),(R u7 Z1981 7),Z3355,(R Z5613 u106 106)⟩,⟨(R Z938 u20 20),Z2252,Z3805,(R Z5845 u112 112)⟩,⟨Z1232,Z2632,Z4610,Z6849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7017,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1339 u94 94),(R Z2766 u125 125),(R Z4826 u100 100)⟩,⟨⟨(R u7 Z335 7),Z7598,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1695 65),(R u57 Z3020 57),Z5392⟩,⟨(R u7 Z723 7),Z2047,Z3491,(R Z5753 u106 106)⟩,⟨Z1046,(R Z2321 u61 61),Z3863,(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7147,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1426,(R u63 Z2836 63),Z4877⟩,⟨⟨(R u65 Z424 65),Z7731,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1822,(R (R (R Z3092 u52 52) u58 58) u64 64),Z5440⟩,⟨(R (R u80 Z809 80) u112 112),(R u46 Z2147 46),Z3614,(R Z5774 u106 106)⟩,⟨(R Z1127 u94 94),(R (R Z2451 u112 112) u127 127),Z3998,Z6747⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7248 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u93 Z1485 93),(R u116 Z2909 116),(R Z5273 u106 106)⟩,⟨⟨Z529,Z7798,Z529,Z529⟩,(R u102 Z1951 102),(R u126 Z3305 126),Z5484⟩,⟨(R u84 Z891 84),Z2240,Z3760,(R Z5800 u112 112)⟩,⟨Z1197,(R u121 Z2548 121),(R Z4554 u106 106),Z6814⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7358 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2947 57),(R (R Z5353 u100 100) u106 106)⟩,⟨(R (R Z620 u14 14) u29 29),(R u7 Z1992 7),Z3375,(R Z5632 u112 112)⟩,⟨(R u84 Z952 84),Z2256,Z3823,Z5962⟩,⟨(R u121 (R u93 Z1268 93) 121),Z2665,(R Z4650 u112 112),Z6864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15865 ok15865)
