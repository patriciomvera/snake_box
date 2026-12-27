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
private def s27345 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136347495497739) (lf 155653) (lf 155653)) (node (lf 130304007577771) (lf 8855473083357955145782) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 6494001586253917896712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7969903258232626429990) (lf 3293443) (lf 3293443))) (node (node (lf 1138699) (lf 1080962874132037656) (lf 1138699) (lf 1138699)) (node (lf 1098979476296319124) (lf 1117021358502264904) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 17248755921) (lf 7969660049559096819724) (lf 17248755921) (lf 17248755921)) (node (lf 3522861) (lf 8781587036667273412678) (lf 3522861) (lf 3522861))) (node (node (lf 47830836387863) (lf 8855256905078282829868) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235375299) (lf 1103489669972656136) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 7969741118750436147220) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457381)) (node (node (lf 12148056227) (lf 1080962874132201524) (lf 12148056227) (lf 12148056227)) (node (lf 129756332376204) (lf 1103503967650562116) (lf 129756332376204) (lf 129756332376204)) (node (lf 811091) (lf 7969930271034297679894) (lf 811091) (lf 811091)) (lf 125353654517784))) (node (node (node (lf 1204359) (lf 1080981567373705302) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 128649974677568) (lf 4228243495) (lf 4228243495)) (node (lf 9076770979996205891734) (lf 7231916385199915925512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 7969876242132420296752) (lf 3195149) (lf 3195149))) (node (node (lf 1417357) (lf 128649974513688) (lf 1417357) (lf 1417357)) (node (lf 105015642742935) (lf 1117018059967332436) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007363) (lf 828755799320117260) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 48929945329673) (lf 1080958476085690412) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687948871) (lf 1103500665357533196) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177957) (lf 7305793440084505690132) (lf 16175177957) (lf 16175177957)) (lf 3408241)) (node (node (lf 10847144912192639614982) (lf 8634058110177997701172) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966989007) (lf 7231754255613330292744) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 972878684917268506) (lf 2007269) (lf 2007269)) (lf 1116987273641295883))) (node (node (node (lf 2483134469) (lf 1080989262411497483) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605713) (lf 1080989262411497536) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711885015) (lf 7969849198544423469064) (lf 16711885015) (lf 16711885015)) (node (lf 3162391) (lf 999906881764573252) (lf 3162391) (lf 3162391))) (node (node (lf 5435957261) (lf 981902372551442456) (lf 5435957261) (lf 5435957261)) (node (lf 12752142506) (lf 8634112172065223917654) (lf 12752142506) (lf 12752142506)) (node (lf 1892455) (lf 8781541968785162420236) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 4228112411) (lf 8634058105779951190060) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 134702523777060) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833871) (lf 7453178242589612261398) (lf 61030076833871) (lf 61030076833871)) (lf 3506553)) (node (node (lf 12416491657) (lf 1035927976698970166) (lf 12416491657) (lf 12416491657)) (node (lf 16174948559) (lf 7674512142180183867400) (lf 16174948559) (lf 16174948559)) (node (lf 16577781943) (lf 1071957877390688292) (lf 16577781943) (lf 16577781943)) (lf 1035927976698888203))) (node (node (node (lf 188423) (lf 963864884028997656) (lf 188423) (lf 188423)) (node (lf 1482931) (lf 1035945568885194824) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 8191291192222633558024) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7969885257028256448574) (lf 3162407) (lf 3162407))) (node (node (lf 14161207443) (lf 810742495758942252) (lf 14161207443) (lf 14161207443)) (node (lf 21475369022) (lf 9150621013826612281444) (lf 21475369022) (lf 21475369022)) (node (lf 135805189808295) (lf 6272586620770541846548) (lf 135805189808295) (lf 135805189808295)) (lf 3359063)) (node (node (lf 15235113123) (lf 9150404814656219037748) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 1103489672657010736) (lf 15772246211) (lf 15772246211)) (node (lf 202317723713616) (lf 7969759134248457289750) (lf 202317723713616) (lf 202317723713616)) (lf 125353386082315)) (node (node (lf 15772000427) (lf 1080963973643927606) (lf 15772000427) (lf 15772000427)) (node (lf 981902380672499858) (lf 6125012661583527231496) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105581) (lf 882806693175001126) (lf 2105581) (lf 2105581)) (lf 128649974513671)))) (node (node (node (node (lf 286731) (lf 125353654517844) (lf 286731) (lf 286731)) (node (lf 1062946280693907620) (lf 5637734464) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511405016791359471638) (lf 7453232278088559411208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 7969786166841337839658) (lf 3449251) (lf 3449251))) (node (node (lf 614411) (lf 100061195714584) (lf 614411) (lf 614411)) (node (lf 34638307680295) (lf 1035945568885194836) (lf 34638307680295) (lf 34638307680295)) (node (lf 140752388292816) (lf 6272568601973985820684) (lf 140752388292816) (lf 140752388292816)) (node (lf 3309873) (lf 8191327257303536304202) (lf 3309873) (lf 3309873))) (node (node (lf 84023517438318590189256710) (lf 963864884029161516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55530236715075) (lf 1103500665089097736) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307900137643) (lf 8781415872393642328084) (lf 130307900137643) (lf 130307900137643)) (lf 3408231)) (node (node (lf 11611185285) (lf 1026919677798547508) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 1103500669249847366) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 7231871359099246788634) (lf 2023669) (lf 2023669)) (lf 94562295316491))) (node (node (node (lf 1335435) (lf 1035947770123173978) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 1026938369496236096) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603593) (lf 7969786148149640167432) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326221) (lf 8191246178216592326704) (lf 3326221) (lf 3326221))) (node (node (lf 385031) (lf 117653516124184) (lf 385031) (lf 385031)) (node (lf 9076626847213796245654) (lf 1080992560946430036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8634112179769926238370) (lf 7674638245168773726220) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473729)) (node (node (lf 1261056275853246472) (lf 1026915279752036396) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 98531217821735768226848774) (lf 1103490770289606676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 7969885233938512265236) (lf 15906676909) (lf 15906676909)) (lf 3539313)) (node (node (lf 12282290339) (lf 8634103146174271488052) (lf 12282290339) (lf 12282290339)) (node (lf 16040714443) (lf 7969624018563054534664) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 8781559990880253329434) (lf 8121147479) (lf 8121147479)) (lf 98961684070411))) (node (node (node (lf 4630814725) (lf 1053968763756265483) (lf 4630814725) (lf 4630814725)) (node (lf 11215908654132681342992) (lf 1117019159478976576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087627) (lf 7969876220142187741192) (lf 6376087627) (lf 6376087627)) (node (lf 3293463) (lf 999907981276201030) (lf 3293463) (lf 3293463))) (node (node (lf 1204243) (lf 1080981565829988376) (lf 1204243) (lf 1204243)) (node (lf 104465551409306) (lf 8486529214475047567450) (lf 104465551409306) (lf 104465551409306)) (node (lf 65427854647335) (lf 8781623033578455236620) (lf 65427854647335) (lf 65427854647335)) (lf 3195211)) (node (node (lf 6375858207) (lf 8634103141776224976940) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 1103500666968145956) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090831) (lf 6272631657866327261206) (lf 132507192090831) (lf 132507192090831)) (lf 3416479)) (node (node (lf 1515697) (lf 963870381587365942) (lf 1515697) (lf 1515697)) (node (lf 6107603027) (lf 5682272789415183171592) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 8781532974780047196196) (lf 206716307161176) (lf 206716307161176)) (lf 4832362507))) (node (node (node (lf 1237127) (lf 1053936877918584856) (lf 1237127) (lf 1237127)) (node (lf 12282388643) (lf 1026940568519524424) (lf 12282388643) (lf 12282388643)) (node (lf 12913148743045081579550) (lf 5534689831825006821388) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 7674737355146901635140) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 8412526040109193527340) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 9150639029324633423974) (lf 4765294659) (lf 4765294659)) (node (lf 16712081639) (lf 7969687075554907602964) (lf 16712081639) (lf 16712081639)) (lf 3342681)) (node (node (lf 55528357404707) (lf 981883680853590068) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027415749) (lf 1103512762401538096) (lf 14027415749) (lf 14027415749)) (node (lf 16175194349) (lf 7969786155846221561878) (lf 16175194349) (lf 16175194349)) (lf 94567060045848)) (node (node (lf 8633859947400709554314) (lf 8634040096878999814198) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933397) (lf 7231817306008113594376) (lf 5704933397) (lf 5704933397)) (node (lf 210014640652382) (lf 972878685722574886) (lf 210014640652382) (lf 210014640652382)) (lf 9060384840)))) (node (node (node (node (lf 548899) (lf 131950455947348) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 126450682888256) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 6494019600652427411464) (lf 135804653084887) (lf 135804653084887)) (node (lf 3383707) (lf 8781623050071129653290) (lf 3383707) (lf 3383707))) (node (node (lf 1663115) (lf 1053942375476805656) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578662) (lf 1026940568519524436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6778806307) (lf 6272586616372495335436) (lf 6778806307) (lf 6778806307)) (lf 3473717)) (node (node (lf 118209782145171) (lf 1080958476085624876) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953940559313576148996) (lf 1103464381473275916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071986469458690218) (lf 7674638249566820237332) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359083)) (node (node (lf 15369281669) (lf 1116991671688134708) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 1103500669920936016) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7231889373497756303386) (lf 2023651) (lf 2023651)) (lf 94563637493771))) (node (node (node (lf 1597603) (lf 1080983766396960858) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 1117010363385823296) (lf 12819226795) (lf 12819226795)) (node (lf 48934106505241) (lf 882806691161735176) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 8781623053369664536624) (lf 3260687) (lf 3260687))) (node (node (lf 1433739) (lf 136347495497752) (lf 1433739) (lf 1433739)) (node (lf 136901614297269) (lf 8486484176279750525014) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603336999258325028) (lf 972878683977744396) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178821)) (node (node (lf 1269907) (lf 1116987273641623596) (lf 1269907) (lf 1269907)) (node (lf 963883583311200390) (lf 1103478675795738646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211051) (lf 7969903248337021779988) (lf 7584211051) (lf 7584211051)) (lf 3473779)) (node (node (lf 12416508069) (lf 8855491096656953032756) (lf 12416508069) (lf 12416508069)) (node (lf 1712209) (lf 6051198663690790535176) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 7305676355290286866468) (lf 974903) (lf 974903)) (lf 1053941275965161483))) (node (node (node (lf 13221568645) (lf 1117021358502264843) (lf 13221568645) (lf 13221568645)) (node (lf 16174686383) (lf 119852807913544) (lf 16174686383) (lf 16174686383)) (node (lf 12765570287405265141786) (lf 7674737322161552801800) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 1071967774337515594) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 1080983764853276696) (lf 1812127763) (lf 1812127763)) (node (lf 4362592303) (lf 8634112174264247173210) (lf 4362592303) (lf 4362592303)) (node (lf 15504007367) (lf 6493929535256949604372) (lf 15504007367) (lf 15504007367)) (lf 3211601)) (node (node (lf 2886000675) (lf 9150666019036560490540) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 134702523793446) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 6494001593950499291158) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3441023)) (node (node (lf 1400875) (lf 1053942375476953142) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 7231799291609604079624) (lf 6107586627) (lf 6107586627)) (node (lf 16712130777) (lf 8191327236412815376420) (lf 16712130777) (lf 16712130777)) (lf 9328820288))) (node (node (node (lf 40133852209157) (lf 98960341893144) (lf 40133852209157) (lf 40133852209157)) (node (lf 1482805) (lf 1117012562409111624) (lf 1482805) (lf 1482805)) (node (lf 122610245099727) (lf 6272559594774731063308) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 8191291225207982391364) (lf 3244331) (lf 3244331))) (node (node (lf 10182981044251920580612) (lf 9150395803058917769260) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97322144410151951708749891) (lf 1103463281693196296) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2040037) (lf 828752501322055700) (lf 2040037) (lf 2040037)) (lf 3211615)) (node (node (lf 55528357404677) (lf 1080962874132135988) (lf 55528357404677) (lf 55528357404677)) (node (lf 13624713357) (lf 134704134553680) (lf 13624713357) (lf 13624713357)) (node (lf 16175177937) (lf 972878684648833046) (lf 16175177937) (lf 16175177937)) (lf 4295163915)) (node (node (lf 24741897609229) (lf 8634058111277509328950) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 7969687068957837836296) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018097) (lf 7674728331454972461094) (lf 17249018097) (lf 17249018097)) (lf 117653516124171)))) (node (node (node (node (lf 1204357) (lf 136348770959444) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 117653516222528) (lf 7449485359) (lf 7449485359)) (node (lf 118211661586583) (lf 7674611221371986198536) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 972878686393663536) (lf 3260681) (lf 3260681))) (node (node (lf 9887652990688889487364) (lf 117653516058648) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091751) (lf 1117012562409111636) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772459235) (lf 6272640659568023879692) (lf 15772459235) (lf 15772459235)) (lf 3424567)) (node (node (lf 117659959222406) (lf 981879282807144492) (lf 117659959222406) (lf 117659959222406)) (node (lf 1630279) (lf 134702523580428) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 891813891221798932) (lf 16175177963) (lf 16175177963)) (lf 3539307)) (node (node (lf 56628540137507) (lf 8855401024664405458996) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7969786158045244817434) (lf 1859763) (lf 1859763)) (lf 1026915282100977708))) (node (node (node (lf 1409359877) (lf 1117012562409111563) (lf 1409359877) (lf 1409359877)) (node (lf 16040583343) (lf 1080983764853276736) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 972878683709308936) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195157) (lf 891820490707484740) (lf 3195157) (lf 3195157))) (node (node (lf 1695919) (lf 126450682986520) (lf 1695919) (lf 1695919)) (node (lf 12819259563) (lf 8486529212276024311894) (lf 12819259563) (lf 12819259563)) (node (lf 15369789605) (lf 7453376395475658784780) (lf 15369789605) (lf 15369789605)) (lf 3162439)) (node (node (lf 10403094669) (lf 8634040091381441675308) (lf 10403094669) (lf 10403094669)) (node (lf 8486466157489704943750) (lf 1103496267982045206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856897071) (lf 8781623037976501747732) (lf 62129856897071) (lf 62129856897071)) (lf 3408249)) (node (node (lf 1515687) (lf 100061195796534) (lf 1515687) (lf 1515687)) (node (lf 12396716465226540187664) (lf 828743704423596040) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130791) (lf 882806693040783396) (lf 16712130791) (lf 16712130791)) (lf 100064618414134))) (node (node (node (lf 13221666949) (lf 819749693805658136) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 131948912214088) (lf 3691421747) (lf 3691421747)) (node (lf 122060489179290) (lf 7674755336560062316552) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326235) (lf 1071975470918910040) (lf 3326235) (lf 3326235))) (node (node (lf 12013707411) (lf 1080989262411497496) (lf 12013707411) (lf 12013707411)) (node (lf 11732417495893667069982) (lf 9150639022727563657306) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16577781959) (lf 7453160227091591118868) (lf 16577781959) (lf 16577781959)) (lf 3391829)) (node (node (lf 12013838499) (lf 8043600170231632674868) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 1103500667102363686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 7969741119849947774998) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9059893259)) (node (node (lf 10994736874783047434250) (lf 981884780365381686) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134467) (lf 7969669054559328321544) (lf 14430134467) (lf 14430134467)) (node (lf 141303956054201) (lf 7969759143044550311974) (lf 141303956054201) (lf 141303956054201)) (lf 125351036977163))) (node (node (node (lf 9740205138888510980100) (lf 981883680853491736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 169328347742228) (lf 1117018059967332424) (lf 169328347742228) (lf 169328347742228)) (node (lf 1827033) (lf 7231790286609372577804) (lf 1827033) (lf 1827033)) (node (lf 3375405) (lf 7969903275824812474438) (lf 3375405) (lf 3375405))) (node (node (lf 1237015) (lf 8043600165833586163756) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 1103475376321282056) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801067) (lf 828753600833699860) (lf 61030076801067) (lf 61030076801067)) (lf 3514795)) (node (node (lf 10773348923200854310916) (lf 981883680853655604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906513037) (lf 1103500668712976446) (lf 15906513037) (lf 15906513037)) (node (lf 16174948529) (lf 7674737329858134196246) (lf 16174948529) (lf 16174948529)) (lf 9060384792)) (node (node (lf 1351104630041640972) (lf 8634103147273783115830) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232775721031) (lf 7305649318299359805448) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7674737338654227218470) (lf 3187075) (lf 3187075)) (lf 126450682888203))))) (node (node (node (node (node (lf 286725) (lf 117656804573268) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 9150620988537844842550) (lf 95119232770189) (lf 95119232770189)) (node (lf 65427317907479) (lf 828753600028393480) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 8781559997477323096102) (lf 3318163) (lf 3318163))) (node (node (lf 106507) (lf 1116991671687872536) (lf 106507) (lf 106507)) (node (lf 1098977826827436180) (lf 1117024657037197384) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777873) (lf 8191020978444014092300) (lf 1777873) (lf 1777873)) (node (lf 3178801) (lf 8191327255104513048646) (lf 3178801) (lf 3178801))) (node (node (lf 47832447000599) (lf 9150404810258172526636) (lf 47832447000599) (lf 47832447000599)) (node (lf 8338874188302428700867) (lf 1103490769484300296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 6494019607249497178132) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506533)) (node (node (lf 15369281699) (lf 1116991671688036404) (lf 15369281699) (lf 15369281699)) (node (lf 129755929673868) (lf 1103512763743715396) (lf 129755929673868) (lf 129755929673868)) (node (lf 811059) (lf 8781623039076013375510) (lf 811059) (lf 811059)) (lf 128651921014808))) (node (node (node (lf 1335431) (lf 1117010364392734806) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 131948912214080) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061472918) (lf 7305703361494888349704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 8781532981377116962864) (lf 3244301) (lf 3244301))) (node (node (lf 253969) (lf 131948912050200) (lf 253969) (lf 253969)) (node (lf 7010591510958326464662) (lf 1053968763756265556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007331) (lf 7969759128750899150860) (lf 15504007331) (lf 15504007331)) (lf 3375425)) (node (node (lf 1261056275853262868) (lf 1116987273641525292) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 98530627489893313900199942) (lf 1103472078591655956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974509) (lf 7674728321559367811092) (lf 1974509) (lf 1974509)) (lf 3441009)) (node (node (lf 10847144912193109417990) (lf 8855419039062914973748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040730831) (lf 7305541231908302716936) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 7674728324857902694426) (lf 2007221) (lf 2007221)) (lf 98960341893131))) (node (node (node (lf 4630618117) (lf 1117018060974129252) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446957) (lf 1117018059967332416) (lf 62126769446957) (lf 62126769446957)) (node (lf 16644776150) (lf 7305793433487435923464) (lf 16644776150) (lf 16644776150)) (node (lf 3211543) (lf 1071964475802632260) (lf 3211543) (lf 3211543))) (node (node (lf 3288473609) (lf 1026938369496236056) (lf 3288473609) (lf 3288473609)) (node (lf 12752142490) (lf 9150621006130030886998) (lf 12752142490) (lf 12752142490)) (node (lf 61029808365607) (lf 7674755338759085572108) (lf 61029808365607) (lf 61029808365607)) (lf 3342663)) (node (node (lf 6375596059) (lf 8855419034664868462636) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 1103489671851704356) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833839) (lf 7969687076654419230742) (lf 61030076833839) (lf 61030076833839)) (lf 3539321)) (node (node (lf 1515685) (lf 1053942375476887606) (lf 1515685) (lf 1515685)) (node (lf 1974481) (lf 7969660047360073564168) (lf 1974481) (lf 1974481)) (node (lf 16577650871) (lf 7305793448880598712356) (lf 16577650871) (lf 16577650871)) (lf 1080963973643681803))) (node (node (node (lf 319495) (lf 981879282806915096) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 1053959967663112264) (lf 12148170915) (lf 12148170915)) (node (lf 6376087639) (lf 8781587002582412951560) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 8191246185913173721150) (lf 3211559) (lf 3211559))) (node (node (lf 12013756563) (lf 810742496564248620) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 8855491123045232099428) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 6493947549655459119124) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)) (node (node (lf 8338730055520019054755) (lf 98960878862388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 1103490772168654896) (lf 15772377291) (lf 15772377291)) (node (lf 202317723713584) (lf 8781415873493153955862) (lf 202317723713584) (lf 202317723713584)) (lf 126452897726475)) (node (node (lf 11745452195) (lf 1116992771199762486) (lf 11745452195) (lf 11745452195)) (node (lf 5973385299) (lf 6272586614173472079880) (lf 5973385299) (lf 5973385299)) (node (lf 2007277) (lf 891813892429758502) (lf 2007277) (lf 2007277)) (lf 128649974513675)))) (node (node (node (node (lf 548875) (lf 126452897726548) (lf 548875) (lf 548875)) (node (lf 1062946280693907596) (lf 117653516124224) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215052822) (lf 7674593206973476683784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3482023) (lf 891813892698193962) (lf 3482023) (lf 3482023))) (node (node (lf 1155211) (lf 963870381587218456) (lf 1155211) (lf 1155211)) (node (lf 30239992635415) (lf 1053959967663112276) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859683) (lf 6493929530858903093260) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 8191327260602071187536) (lf 3375413) (lf 3375413))) (node (node (lf 84023517546404981246148614) (lf 981879282807078956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55531042054213) (lf 1103503963624030216) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962027) (lf 828759098391920660) (lf 131407411962027) (lf 131407411962027)) (lf 3424615)) (node (node (lf 15369347237) (lf 1035926877187506228) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 1103503967784779846) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 7453232287984164061210) (lf 2007267) (lf 2007267)) (lf 94567060275244))) (node (node (node (lf 1597579) (lf 1035947767908483083) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 1035945568885194816) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 8191147077034557440008) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 7969903263730184568880) (lf 3162383) (lf 3162383))) (node (node (lf 647199) (lf 119852807815192) (lf 647199) (lf 647199)) (node (lf 9076653869361651826838) (lf 1117021358502264916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 7969786150348663422988) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 1269787) (lf 1035922479140995116) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 1103496267847827476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941677) (lf 8191246162823429537812) (lf 1941677) (lf 1941677)) (lf 3359091)) (node (node (lf 15503581351) (lf 8855464075059188760628) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 8781280757807751200776) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 828753601907441700) (lf 8121147447) (lf 8121147447)) (lf 981883680853491723))) (node (node (node (lf 9463472261) (lf 1080990361923141643) (lf 9463472261) (lf 9463472261)) (node (lf 11216124826914795126800) (lf 1080992560946430016) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586635) (lf 8191237149027105013768) (lf 6107586635) (lf 6107586635)) (node (lf 3326231) (lf 1071965575314260038) (lf 3326231) (lf 3326231))) (node (node (lf 1543675923) (lf 1117010363385823256) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 8634103167064992415834) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219142) (lf 5682272796012252938260) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244363)) (node (node (lf 1335331) (lf 8855464070661142249516) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 1103503965503078436) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090799) (lf 6493992586751244533782) (lf 132507192090799) (lf 132507192090799)) (lf 3359103)) (node (node (lf 1450121) (lf 981884780365283382) (lf 1450121) (lf 1450121)) (node (lf 5704933395) (lf 6272568599774962565128) (lf 5704933395) (lf 5704933395)) (node (lf 25233924214) (lf 7674737337554715590692) (lf 25233924214) (lf 25233924214)) (lf 5637668871))) (node (node (node (lf 1368199) (lf 1080958476085461016) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 1035947767908483144) (lf 12282388627) (lf 12282388627)) (node (lf 14967070935) (lf 5682263784414951669772) (lf 14967070935) (lf 14967070935)) (node (lf 3326247) (lf 7969885260326791331908) (lf 3326247) (lf 3326247))) (node (node (lf 29138736029715) (lf 8486313016404165951532) (lf 29138736029715) (lf 29138736029715)) (node (lf 5033730115) (lf 9150666050922397696102) (lf 5033730115) (lf 5033730115)) (node (lf 1974503) (lf 8781343814799604269076) (lf 1974503) (lf 1974503)) (lf 3391835)) (node (node (lf 55528894275619) (lf 1026919677798383668) (lf 55528894275619) (lf 55528894275619)) (node (lf 15906513099) (lf 134702926594110) (lf 15906513099) (lf 15906513099)) (node (lf 17248952559) (lf 882806692101259286) (lf 17248952559) (lf 17248952559)) (lf 98965106622488)) (node (node (lf 1417261) (lf 8855401025763917086774) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 7305604282303086018568) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014640652350) (lf 999900283486847014) (lf 210014640652350) (lf 210014640652350)) (lf 9328820296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912214027) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 128649974579264) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881943) (lf 7231889363602151653384) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 882806693846089776) (lf 3178761) (lf 3178761))) (node (node (lf 1155085) (lf 1080963973643681816) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 1035947767908483156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (lf 3522869)) (node (node (lf 100065692762246) (lf 1116987273641459756) (lf 100065692762246) (lf 100065692762246)) (node (lf 15369543875) (lf 1103472078054785036) (lf 15369543875) (lf 15369543875)) (node (lf 1071986469458493610) (lf 7969786154746709934100) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391851)) (node (node (lf 125905692565637) (lf 8043744285419708792884) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 1103503968455868496) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 7969759136447480545306) (lf 2023635) (lf 2023635)) (lf 963864887317676076))) (node (node (node (lf 7158066364012550996100) (lf 1080983764853276683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 1026940568519524416) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882073) (lf 891813890416492552) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 882809992917844030) (lf 3293455) (lf 3293455))) (node (node (lf 1695883) (lf 117653516222488) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 8634058128869695373398) (lf 16711622839) (lf 16711622839)) (node (lf 195719848296484) (lf 1071957875780075532) (lf 195719848296484) (lf 195719848296484)) (lf 3195205)) (node (node (lf 1794203) (lf 8043744281021662281772) (lf 1794203) (lf 1794203)) (node (lf 1035941177349128326) (lf 134702523662358) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929871) (lf 7969930269934786052116) (lf 62129856929871) (lf 62129856929871)) (lf 3539315)) (node (node (lf 1368229) (lf 9150639001836842729524) (lf 1368229) (lf 1368229)) (node (lf 62127843434569) (lf 6124985639985762959368) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798679) (lf 7969759141945038684196) (lf 7986798679) (lf 7986798679)) (lf 1116991671687872523))) (node (node (node (lf 10000375941) (lf 1117021359777448042) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 125351037141064) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 7969885227341442498568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 972891881070067792) (lf 3244315) (lf 3244315))) (node (node (lf 3422740499) (lf 1117012562409111576) (lf 3422740499) (lf 3422740499)) (node (lf 4362592287) (lf 8855473103149164445786) (lf 4362592287) (lf 4362592287)) (node (lf 15504007335) (lf 828744804740546580) (lf 15504007335) (lf 15504007335)) (lf 3244369)) (node (node (lf 3422871587) (lf 819754093060210740) (lf 3422871587) (lf 3422871587)) (node (lf 12175256455500754599946) (lf 1103489671985922086) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1080995317913796782) (lf 828753600967917590) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3473791)) (node (node (lf 10994466657705893576714) (lf 1080963973643829302) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107586579) (lf 7305586267904576503816) (lf 6107586579) (lf 6107586579)) (node (lf 16712130745) (lf 828755801064947750) (lf 16712130745) (lf 16712130745)) (lf 117656804573248))) (node (node (node (lf 40133852274697) (lf 98960878764056) (lf 40133852274697) (lf 40133852274697)) (node (lf 169328347856932) (lf 1035953265466703944) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610177982670) (lf 6493920523659648335884) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260715) (lf 8191327254005001420868) (lf 3260715) (lf 3260715))) (node (node (lf 12147925139) (lf 819749695013699628) (lf 12147925139) (lf 12147925139)) (node (lf 13356277955) (lf 1103464381204840456) (lf 13356277955) (lf 13356277955)) (node (lf 2040049) (lf 7305649324896429572116) (lf 2040049) (lf 2040049)) (lf 3277151)) (node (node (lf 55528894275589) (lf 1116991671687970868) (lf 55528894275589) (lf 55528894275589)) (node (lf 15906463885) (lf 134704671424600) (lf 15906463885) (lf 15906463885)) (node (lf 16175177905) (lf 7305793441184017317910) (lf 16175177905) (lf 16175177905)) (lf 4832034823)) (node (node (lf 26941055082509) (lf 8855419040162426601526) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704818709) (lf 8781343808202534502408) (lf 5704818709) (lf 5704818709)) (node (lf 2105593) (lf 7969876236634862157862) (lf 2105593) (lf 2105593)) (lf 119855827861576)))) (node (node (node (node (lf 1335429) (lf 1026938371845161046) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 119852807913536) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 7969759126551875895304) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 1071957878195994672) (lf 3293449) (lf 3293449))) (node (node (lf 1206988890263601156) (lf 119852807749656) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015777091735) (lf 1035953265466703956) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 828753600296828940) (lf 15369789635) (lf 15369789635)) (lf 3522871)) (node (node (lf 13745439023113) (lf 1026915279751938092) (lf 13745439023113) (lf 13745439023113)) (node (lf 56629748359235) (lf 1103489670241091596) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726117) (lf 936849887495585812) (lf 15906726117) (lf 15906726117)) (lf 3285391)) (node (node (lf 56628540203047) (lf 9150548929844295155764) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 5534653800828964536328) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 882806692369694746) (lf 1728691) (lf 1728691)) (lf 1026915279751708683))) (node (node (node (lf 2483101701) (lf 1117012563684425818) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 1117012562409111616) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 999900281473581064) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227925) (lf 909834889216999492) (lf 3227925) (lf 3227925))) (node (node (lf 113261375733894) (lf 128649974677528) (lf 113261375733894) (lf 113261375733894)) (node (lf 12819259547) (lf 8634103164865969160278) (lf 12819259547) (lf 12819259547)) (node (lf 15906676933) (lf 7674737324360576057356) (lf 15906676933) (lf 15906676933)) (lf 3211591)) (node (node (lf 1220749) (lf 8855401020266358947884) (lf 1220749) (lf 1220749)) (node (lf 44535120453701) (lf 1103500666028621846) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211023) (lf 6125012669280108625942) (lf 7584211023) (lf 7584211023)) (lf 3424633)) (node (node (lf 1368201) (lf 963870381587300406) (lf 1368201) (lf 1368201)) (node (lf 1513271052884099088) (lf 7231790284410349322248) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130775) (lf 891813892295540772) (lf 16712130775) (lf 16712130775)) (lf 100064618512438))) (node (node (node (lf 13221798021) (lf 94562295316504) (lf 13221798021) (lf 13221798021)) (node (lf 3557187619) (lf 136347495596104) (lf 3557187619) (lf 3557187619)) (node (lf 120410617757850) (lf 7969903241739952013320) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178789) (lf 7305793463174249873470) (lf 3178789) (lf 3178789))) (node (node (lf 14161191059) (lf 1053968763756265496) (lf 14161191059) (lf 14161191059)) (node (lf 12819292335) (lf 9150666044325327929434) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 7674521155976508391444) (lf 15503777959) (lf 15503777959)) (lf 3473749)) (node (node (lf 15235063971) (lf 8412535051706494795828) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 1103512761730449446) (lf 14698537163) (lf 14698537163)) (node (lf 1076488969238724782) (lf 8781397859094644441110) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 100064618266635)) (node (node (lf 11745468587) (lf 1026920777310175286) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 8191029983444245594120) (lf 14430134419) (lf 14430134419)) (node (lf 16711884985) (lf 828759099599880230) (lf 16711884985) (lf 16711884985)) (lf 126450682822663))) (node (node (node (lf 9740205143286557491204) (lf 1026919677798285336) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716973740181) (lf 1053968763756265544) (lf 101716973740181) (lf 101716973740181)) (node (lf 17248805073) (lf 7305577262904345001996) (lf 17248805073) (lf 17248805073)) (node (lf 3391789) (lf 8191264204709729747014) (lf 3391789) (lf 3391789))) (node (node (lf 30238247673875) (lf 8412535047308448284716) (lf 30238247673875) (lf 30238247673875)) (node (lf 13624729795) (lf 1103478674856214536) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 7305658332095684329492) (lf 61030076604459) (lf 61030076604459)) (lf 3375461)) (node (node (lf 10773348927598900822020) (lf 1026919677798449204) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906414733) (lf 1103490773510832196) (lf 15906414733) (lf 15906414733)) (node (lf 9445818464107209818288) (lf 7969885235038023893014) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 117656804573208)) (node (node (lf 1351106279510409228) (lf 8855464076158700388406) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232775720983) (lf 7969732104954111623176) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7969885243834116915238) (lf 3195139) (lf 3195139)) (lf 128651921014856))))) (node (node (node (node (node (lf 548869) (lf 119855827861588) (lf 548869) (lf 548869)) (node (lf 130303739125901) (lf 8855491097756464660534) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 7231871349203642138632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326211) (lf 7969930279830390702118) (lf 3326211) (lf 3326211))) (node (node (lf 221195) (lf 100059853537304) (lf 221195) (lf 221195)) (node (lf 1098979476296204436) (lf 981902372551442516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2105561) (lf 8781316788803793485836) (lf 2105561) (lf 2105561)) (node (lf 3211569) (lf 8781623065464292442182) (lf 3211569) (lf 3211569))) (node (node (lf 30238650327059) (lf 94562832351276) (lf 30238650327059) (lf 30238650327059)) (node (lf 1613893) (lf 1103492968507588616) (lf 1613893) (lf 1613893)) (node (lf 131407546245347) (lf 7305676346494193844244) (lf 131407546245347) (lf 131407546245347)) (lf 3539301)) (node (node (lf 125905692565667) (lf 963869282075836468) (lf 125905692565667) (lf 125905692565667)) (node (lf 129756332327052) (lf 1103492972668338246) (lf 129756332327052) (lf 129756332327052)) (node (lf 679987) (lf 6494001596149522546714) (lf 679987) (lf 679987)) (lf 131950455947288))) (node (node (node (lf 1597575) (lf 1026940568519524363) (lf 1597575) (lf 1597575)) (node (lf 7449600047) (lf 136347495596096) (lf 7449600047) (lf 7449600047)) (node (lf 9076798001593970114710) (lf 7453277314084833198088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 7674737344151785357360) (lf 3260685) (lf 3260685))) (node (node (lf 647185) (lf 136347495432216) (lf 647185) (lf 647185)) (node (lf 9076653869361651925158) (lf 1080990361923141716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772442819) (lf 828759097855049740) (lf 15772442819) (lf 15772442819)) (lf 3408193)) (node (node (lf 10330573011789929414664) (lf 963864884029325356) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 98531217785703672605851654) (lf 1103473178103300116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 7453376399873705295892) (lf 16175177901) (lf 16175177901)) (lf 3457393)) (node (node (lf 88859811120685952352403462) (lf 9150566944242804670516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 7453115184498247565320) (lf 13893198023) (lf 13893198023)) (node (lf 991351) (lf 8781532969282489057306) (lf 991351) (lf 991351)) (lf 98965106786356))) (node (node (node (lf 2483200005) (lf 1117018059967332363) (lf 2483200005) (lf 2483200005)) (node (lf 62125695672337) (lf 1053968763756265536) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 7453367386077380771848) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 936857586492899398) (lf 3227927) (lf 3227927))) (node (node (lf 5435957257) (lf 1035945568885194776) (lf 5435957257) (lf 5435957257)) (node (lf 12752076954) (lf 8855491115348650704982) (lf 12752076954) (lf 12752076954)) (node (lf 56631493189671) (lf 8781559983183671934988) (lf 56631493189671) (lf 56631493189671)) (lf 3457353)) (node (node (lf 4228112407) (lf 9150566939844758159404) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 1103490771363348516) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 8781343815899115896854) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3187075)) (node (node (lf 1351817) (lf 1080963973643763766) (lf 1351817) (lf 1351817)) (node (lf 1728595) (lf 8191020976244990836744) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 7674728330355460833316) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 4832362503))) (node (node (node (lf 581639) (lf 1026915279751708696) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 1080981565829988424) (lf 12148170899) (lf 12148170899)) (node (lf 6376054863) (lf 8191327221019652587528) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 7969930293024530235454) (lf 3227943) (lf 3227943))) (node (node (lf 14161240211) (lf 7896017206044386557996) (lf 14161240211) (lf 14161240211)) (node (lf 21475369008) (lf 9150639028225121796196) (lf 21475369008) (lf 21475369008)) (node (lf 16711999717) (lf 7231817312605183361044) (lf 16711999717) (lf 16711999717)) (lf 3424599)) (node (node (lf 1351717) (lf 98961684168756) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 1103496269726875696) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792661942320) (lf 7305703369191469744150) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 128651921014795)) (node (node (lf 15772016811) (lf 8412679167994082541622) (lf 15772016811) (lf 15772016811)) (node (lf 48933972369429) (lf 6493947543058389352456) (lf 48933972369429) (lf 48933972369429)) (node (lf 17181868268) (lf 909828290939273254) (lf 17181868268) (lf 17181868268)) (lf 131948912050187)))) (node (node (node (node (lf 286739) (lf 126450682986507) (lf 286739) (lf 286739)) (node (lf 1062944631225090188) (lf 119852807815232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110882003) (lf 7969741112153366380552) (lf 122610110882003) (lf 122610110882003)) (node (lf 3514795) (lf 7674737340853250474026) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 981884780365135896) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 1080981565829988436) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 7305586270103599759372) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 8781623070961850581072) (lf 3391797) (lf 3391797))) (node (node (lf 84023517546408279848181766) (lf 1026915279751872556) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 55530236715013) (lf 1103512759717183496) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407411765419) (lf 7305703368091958116372) (lf 131407411765419) (lf 131407411765419)) (lf 3457383)) (node (node (lf 12148056197) (lf 1053941275965423668) (lf 12148056197) (lf 12148056197)) (node (lf 6376005711) (lf 1103496271471706186) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7969741122048971030554) (lf 2007251) (lf 2007251)) (lf 94563637493767))) (node (node (node (lf 1335443) (lf 1053962166686400523) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 1053959967663112256) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603545) (lf 8781442887394336833544) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 7969930285327948841008) (lf 3211535) (lf 3211535))) (node (node (lf 647215) (lf 126450682888216) (lf 647215) (lf 647215)) (node (lf 9076653868811560468630) (lf 1117024657037197396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 195719848542276) (lf 891813890684928012) (lf 195719848542276) (lf 195719848542276)) (lf 3547567)) (node (node (lf 1270031589404983306) (lf 1053936877918912556) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 127008023044291) (lf 1103500665894404116) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 8781541973183208931348) (lf 1957999) (lf 1957999)) (lf 3391859)) (node (node (lf 15503646887) (lf 8634112153373526245428) (lf 15503646887) (lf 15503646887)) (node (lf 16040714439) (lf 5534689829625983565832) (lf 16040714439) (lf 16040714439)) (node (lf 974951) (lf 7305658340891777351716) (lf 974951) (lf 974951)) (lf 981883684142137396))) (node (node (node (lf 10000343173) (lf 1117019159478976523) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 1117021358502264896) (lf 11879702701) (lf 11879702701)) (node (lf 6107521051) (lf 8781532959386884407304) (lf 6107521051) (lf 6107521051)) (node (lf 3490073) (lf 936859785516154954) (lf 3490073) (lf 3490073))) (node (node (lf 1812111379) (lf 1026940568519524376) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211743) (lf 8855464095949909688410) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219110) (lf 6051207677487115059220) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342667)) (node (node (lf 2617548835) (lf 8855473077860397006892) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1103512761596231716) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411994831) (lf 7305649325995941199894) (lf 131407411994831) (lf 131407411994831)) (lf 3383707)) (node (node (lf 1515657) (lf 1026920777310076982) (lf 1515657) (lf 1515657)) (node (lf 6107619411) (lf 6493929528659879837704) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 7969885242734605287460) (lf 206716307161176) (lf 206716307161176)) (lf 9060384832))) (node (node (node (lf 1630343) (lf 1116987273641295896) (lf 1630343) (lf 1630343)) (node (lf 1466531) (lf 1053962166686400584) (lf 1466531) (lf 1466531)) (node (lf 14967070927) (lf 6051198665889813790732) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 8191246189211708604484) (lf 3162411) (lf 3162411))) (node (node (lf 46732801155093) (lf 8633886968994110799916) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033746499) (lf 9150666053121420951658) (lf 5033746499) (lf 5033746499)) (node (lf 2040039) (lf 6272631656766815633428) (lf 2040039) (lf 2040039)) (lf 3178845)) (node (node (lf 29140078338053) (lf 1035926877187342388) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027415693) (lf 134703329247300) (lf 14027415693) (lf 14027415693)) (node (lf 16175194321) (lf 891813891356016662) (lf 16175194321) (lf 16175194321)) (lf 100064618266648)) (node (node (lf 26941055131685) (lf 8412697182392592056374) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973385285) (lf 7453178234893030866952) (lf 5973385285) (lf 5973385285)) (node (lf 210014640521278) (lf 1071957877524906022) (lf 210014640521278) (lf 210014640521278)) (lf 117653516124167)))) (node (node (node (node (lf 1106053) (lf 136348502523988) (lf 1106053) (lf 1106053)) (node (lf 3288719399) (lf 131948912115776) (lf 3288719399) (lf 3288719399)) (node (lf 119311441649815) (lf 7305676339897124077576) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 891813893100847152) (lf 3211529) (lf 3211529))) (node (node (lf 9887652990688889487364) (lf 4832362520) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512780695877238806) (lf 1053962166686400596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181459523) (lf 7453223273088327909388) (lf 7181459523) (lf 7181459523)) (lf 3359031)) (node (node (lf 117657878806662) (lf 94563637723180) (lf 117657878806662) (lf 117657878806662)) (node (lf 15369543813) (lf 1103473177566429196) (lf 15369543813) (lf 15369543813)) (node (lf 1062978719843958954) (lf 8781442893991406600212) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3441003)) (node (node (lf 8412526040113556504708) (lf 8486466143189543338036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731147) (lf 1103503968992739416) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7231916395095520575514) (lf 2023603) (lf 2023603)) (lf 981879282806915079))) (node (node (node (lf 1089541) (lf 1080983766665396314) (lf 1089541) (lf 1089541)) (node (lf 12819226791) (lf 1035947767908483136) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 909828288926007304) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 891817192172601406) (lf 3326223) (lf 3326223))) (node (node (lf 1433735) (lf 119852807913496) (lf 1433735) (lf 1433735)) (node (lf 16711622837) (lf 8855419057754612645974) (lf 16711622837) (lf 16711622837)) (node (lf 15906676963) (lf 7305793435686459179020) (lf 15906676963) (lf 15906676963)) (lf 3227973)) (node (node (lf 1269909) (lf 8412679162496524402732) (lf 1269909) (lf 1269909)) (node (lf 1035945575395639430) (lf 1103489670912180246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856929839) (lf 8191291198819703324692) (lf 62129856929839) (lf 62129856929839)) (lf 3252619)) (node (node (lf 12416589991) (lf 9150666023434607001652) (lf 12416589991) (lf 12416589991)) (node (lf 62127843385361) (lf 6272559592575707807752) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986798647) (lf 7969786163542802956324) (lf 7986798647) (lf 7986798647)) (lf 1116991672963498036))) (node (node (node (lf 13221601413) (lf 1117024657037197323) (lf 13221601413) (lf 13221601413)) (node (lf 131953275027628) (lf 126450682986568) (lf 131953275027628) (lf 131953275027628)) (node (lf 122060489244874) (lf 8191246156226359771144) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277083) (lf 999913478834339920) (lf 3277083) (lf 3277083))) (node (node (lf 5570224147) (lf 1035953265466703896) (lf 5570224147) (lf 5570224147)) (node (lf 4228309039) (lf 9150621008329054142554) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 7231799298206673846292) (lf 16040911047) (lf 16040911047)) (lf 3342673)) (node (node (lf 6644097059) (lf 819754093865517108) (lf 6644097059) (lf 6644097059)) (node (lf 12175328513094792527882) (lf 1103490771497566246) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 7305658333195195957270) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506559)) (node (node (lf 90068884478223274941366282) (lf 1116992771199664182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 7453160220494521352200) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249018073) (lf 7305676356389798494246) (lf 17249018073) (lf 17249018073)) (lf 119852807749643))) (node (node (node (lf 9739988966106397196292) (lf 98961684070424) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 169328347856916) (lf 1053967664244621384) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967054545) (lf 828743704692031500) (lf 14967054545) (lf 14967054545)) (node (lf 3309867) (lf 8781623064364780814404) (lf 3309867) (lf 3309867))) (node (node (lf 12147925125) (lf 819749695819005996) (lf 12147925125) (lf 12147925125)) (node (lf 13624713411) (lf 1103472077786349576) (lf 13624713411) (lf 13624713411)) (node (lf 136355549855972) (lf 7674584206371291693076) (lf 136355549855972) (lf 136355549855972)) (lf 3318163)) (node (node (lf 10773132750418740527108) (lf 98961684234292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906513093) (lf 1103490773108179006) (lf 15906513093) (lf 15906513093)) (node (lf 17248952529) (lf 7674728322658879438870) (lf 17248952529) (lf 17248952529)) (lf 9060286488)) (node (node (lf 1351106279510458404) (lf 9150566945342316298294) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12544182333624451366932) (lf 828752500516749320) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105585) (lf 8781532975879558823974) (lf 2105585) (lf 2105585)) (lf 125353386082376)))) (node (node (node (node (lf 1597573) (lf 1035945571099918422) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 125351037141056) (lf 4228243499) (lf 4228243499)) (node (lf 8191327264458147414166) (lf 8781415865796572561416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326217) (lf 7305793455477668479024) (lf 3326217) (lf 3326217))) (node (node (lf 11610988677) (lf 125351036977176) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 1053967664244621396) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 7305658327697637818380) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 48929945346069) (lf 1035922479140896812) (lf 48929945346069) (lf 48929945346069)) (node (lf 56630151028807) (lf 1103490769752735756) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941739) (lf 972878684514615316) (lf 1941739) (lf 1941739)) (lf 3309935)) (node (node (lf 10846928735012479320070) (lf 8412697181293080428596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448523) (lf 5682227753418909384712) (lf 14027448523) (lf 14027448523)) (node (lf 1108019663920054450) (lf 891813891624452122) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1035922479140667403))) (node (node (node (lf 4630585349) (lf 1035953265466703883) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688749) (lf 1035953265466703936) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691760790363645214744) (lf 1071957875511640072) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277077) (lf 936856486981271620) (lf 3277077) (lf 3277077))) (node (node (lf 1140957193) (lf 131948912214040) (lf 1140957193) (lf 1140957193)) (node (lf 12819194011) (lf 8855464093750886432854) (lf 12819194011) (lf 12819194011)) (node (lf 15369543845) (lf 7969885229540465754124) (lf 15369543845) (lf 15369543845)) (lf 3227975)) (node (node (lf 10335977612) (lf 8412697176895033917484) (lf 10335977612) (lf 10335977612)) (node (lf 48933166964805) (lf 1103473179177041956) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584210991) (lf 6272586621870053474326) (lf 7584210991) (lf 7584210991)) (lf 3449251)) (node (node (lf 12416589989) (lf 981884780365217846) (lf 12416589989) (lf 12416589989)) (node (lf 12396716465226540187664) (lf 7305577260705321746440) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130743) (lf 936849888569327652) (lf 16712130743) (lf 16712130743)) (lf 981884783385329718))) (node (node (node (lf 1105927) (lf 94562832187416) (lf 1105927) (lf 1105927)) (node (lf 3691405347) (lf 981902372551442504) (lf 3691405347) (lf 3691405347)) (node (lf 745557) (lf 8781559980984648679432) (lf 745557) (lf 745557)) (node (lf 3195173) (lf 7969876249829001691198) (lf 3195173) (lf 3195173))) (node (node (lf 10403111059) (lf 1080990361923141656) (lf 10403111059) (lf 10403111059)) (node (lf 12819284142) (lf 8634112179761805312100) (lf 12819284142) (lf 12819284142)) (node (lf 127008828350631) (lf 8781325800401094754324) (lf 127008828350631) (lf 127008828350631)) (lf 3490133)) (node (node (lf 11476983971) (lf 8633895980591412068404) (lf 11476983971) (lf 11476983971)) (node (lf 15772278987) (lf 1103500667370799146) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 6494019608349008805910) (lf 1974385) (lf 1974385)) (lf 9060286475)) (node (node (lf 129204361732267) (lf 1035927976699134006) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569923) (lf 8781325793804024987656) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812229816) (lf 8191147093527231856678) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 126452897726528))) (node (node (node (lf 9740205143287027277830) (lf 1035926877187244056) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101716973625493) (lf 1080990361923141704) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827025) (lf 7453151215494289850380) (lf 1827025) (lf 1827025)) (node (lf 3440941) (lf 7969930297422576746566) (lf 3440941) (lf 3440941))) (node (node (lf 47830433718291) (lf 8486322023603420708908) (lf 47830433718291) (lf 47830433718291)) (node (lf 14161600707) (lf 134702523547656) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 7453232284685629177876) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391845)) (node (node (lf 10773348927599370608644) (lf 1035926877187407924) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 129756332376260) (lf 1103496271069052996) (lf 129756332376260) (lf 129756332376260)) (node (lf 974947) (lf 8191246163922941165590) (lf 974947) (lf 974947)) (lf 119856096296984)) (node (node (lf 97318390292645) (lf 9150611981338590085174) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 8781388844198808289288) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 8191246172719034187814) (lf 3227907) (lf 3227907)) (lf 131950455947336))))) (node (node (node (node (node (lf 155659) (lf 125351037141003) (lf 155659) (lf 155659)) (node (lf 792728653582860428) (lf 9150639002936354357302) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 8191327237512327004198) (lf 3350935) (lf 3350935))) (node (node (lf 352267) (lf 100060390408216) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 1026938369496236116) (lf 1499191) (lf 1499191)) (node (lf 2105553) (lf 6051207673089068548108) (lf 2105553) (lf 2105553)) (node (lf 3244337) (lf 8191291228506517274698) (lf 3244337) (lf 3244337))) (node (node (lf 84022336846697872777953286) (lf 94563637657644) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 46734143692867) (lf 1103496267042521096) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407546245291) (lf 7969759133148945661972) (lf 131407546245291) (lf 131407546245291)) (lf 3359079)) (node (node (lf 12148121765) (lf 981883680853753908) (lf 12148121765) (lf 12148121765)) (node (lf 1695823) (lf 1103496271203270726) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 828753601236353050) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136348502523928))) (node (node (node (lf 1204363) (lf 1026940571136852058) (lf 1204363) (lf 1204363)) (node (lf 11879702699) (lf 981902372551442496) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 7674638242969750470664) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7969885249331675054128) (lf 3293453) (lf 3293453))) (node (node (lf 385035) (lf 5637734424) (lf 385035) (lf 385035)) (node (lf 9076653869361651925142) (lf 1117019159478976596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772442787) (lf 7305703363693911605260) (lf 15772442787) (lf 15772442787)) (lf 3440961)) (node (node (lf 1261056275853262856) (lf 981879282807242796) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 98531217821732469624815622) (lf 1103478675661520916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 7674737328758622568468) (lf 1941733) (lf 1941733)) (lf 3482023)) (node (node (lf 11745419427) (lf 8486529193584326639668) (lf 11745419427) (lf 11745419427)) (node (lf 14966972619) (lf 7674476113383164837896) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7969903251635556663322) (lf 8121147495) (lf 8121147495)) (lf 98961684070407))) (node (node (node (lf 4630683653) (lf 1117018061242564708) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446929) (lf 1080990361923141696) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376087635) (lf 7674728314962298044424) (lf 6376087635) (lf 6376087635)) (node (lf 3277079) (lf 972886383511928902) (lf 3277079) (lf 3277079))) (node (node (lf 5436219409) (lf 1053959967663112216) (lf 5436219409) (lf 5436219409)) (node (lf 11946770586) (lf 9150639020528540401750) (lf 11946770586) (lf 11946770586)) (node (lf 61029808136231) (lf 8191327223218675843084) (lf 61029808136231) (lf 61029808136231)) (lf 3162443)) (node (node (lf 6375596055) (lf 8486529189186280128556) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 1103496268921569316) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090855) (lf 6125057705276382412822) (lf 132507192090855) (lf 132507192090855)) (lf 3219847)) (node (node (lf 12416589961) (lf 100061195862070) (lf 12416589961) (lf 12416589961)) (node (lf 5839167571) (lf 8781316786604770230280) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 7969876235535350530084) (lf 2039929) (lf 2039929)) (lf 9060286528))) (node (node (node (lf 1122439) (lf 1035922479140667416) (lf 1122439) (lf 1122439)) (node (lf 1499315) (lf 1117010363385823304) (lf 1499315) (lf 1499315)) (node (lf 6376054815) (lf 8781623031379431981064) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 8781623061066245931070) (lf 3260711) (lf 3260711))) (node (node (lf 7748434236364146507923) (lf 8043591158634331406380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 9150666049822886068324) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 7453178241490100633620) (lf 1892581) (lf 1892581)) (lf 3490135)) (node (node (lf 29140078338083) (lf 963869282075672628) (lf 29140078338083) (lf 29140078338083)) (node (lf 8634058124478159274122) (lf 1103500667773452336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723467824) (lf 7674638250666331865110) (lf 202317723467824) (lf 202317723467824)) (lf 136348502523915)) (node (node (lf 15771984035) (lf 8486466144289054965814) (lf 15771984035) (lf 15771984035)) (node (lf 5704933445) (lf 828747002958528520) (lf 5704933445) (lf 5704933445)) (node (lf 7449862207) (lf 936849888703545382) (lf 7449862207) (lf 7449862207)) (lf 136347495432203)))) (node (node (node (node (lf 548883) (lf 128649974677515) (lf 548883) (lf 548883)) (node (lf 1062946280693858444) (lf 125351037042752) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881991) (lf 8781397851398063046664) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 7969885246033140170794) (lf 3547567) (lf 3547567))) (node (node (lf 1400971) (lf 1026920777309929496) (lf 1400971) (lf 1400971)) (node (lf 65424633159703) (lf 1117010363385823316) (lf 65424633159703) (lf 65424633159703)) (node (lf 7181475939) (lf 7969669056758351577100) (lf 7181475939) (lf 7181475939)) (lf 3424565)) (node (node (lf 84023517546408279781031942) (lf 1035922479140831276) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953868501719538221060) (lf 1103463281961631756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071986469458690250) (lf 7453277320681902964756) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539303)) (node (node (lf 15369412773) (lf 1080962874132299828) (lf 15369412773) (lf 15369412773)) (node (lf 7449747535) (lf 1103500669518282826) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 6494019610548032061466) (lf 2007219) (lf 2007219)) (lf 94567060373548))) (node (node (node (lf 1597587) (lf 1080983764853276679) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 1080981565829988416) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 855785093397463048) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 8191327243009885143088) (lf 3244303) (lf 3244303))) (node (node (lf 81605370723245044590002182) (lf 128649974579224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416639157) (lf 8412697199984778100822) (lf 12416639157) (lf 12416639157)) (node (lf 195719848542244) (lf 936849886958714892) (lf 195719848542244) (lf 195719848542244)) (lf 3457347)) (node (node (lf 10404368998033136959498) (lf 1080958476085788716) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 127008023109831) (lf 1103472078725873686) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929895) (lf 7674755343157132083220) (lf 62129856929895) (lf 62129856929895)) (lf 3424627)) (node (node (lf 8486322024707295297670) (lf 8855473082258443518004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 5682263782215928414216) (lf 16040845519) (lf 16040845519)) (node (lf 974935) (lf 8781397866791225835556) (lf 974935) (lf 974935)) (lf 1053941275965161479))) (node (node (node (lf 11074084997) (lf 1080992560946429963) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 117653516222536) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 7453376393276635529224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 972888582535184458) (lf 3162395) (lf 3162395))) (node (node (lf 5570207763) (lf 1053962166686400536) (lf 5570207763) (lf 5570207763)) (node (lf 4362592311) (lf 9150612001129799385178) (lf 4362592311) (lf 4362592311)) (node (lf 13208400238163494748198) (lf 6272568606372032331796) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3178833)) (node (node (lf 2885984291) (lf 9150638997438796218412) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039095364) (lf 1103478676869480486) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411994799) (lf 7969732112650693017622) (lf 131407411994799) (lf 131407411994799)) (lf 3408255)) (node (node (lf 828759099600830600) (lf 1035927976699035702) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5839151171) (lf 828744803935240200) (lf 5839151171) (lf 5839151171)) (node (lf 25233924184) (lf 7969930278730879074340) (lf 25233924184) (lf 25233924184)) (lf 5637668875))) (node (node (node (lf 1122313) (lf 819754091852234776) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 1080983764853276744) (lf 1466515) (lf 1466515)) (node (lf 14967038159) (lf 6124985642184786214924) (lf 14967038159) (lf 14967038159)) (node (lf 3195179) (lf 7969930296323065118788) (lf 3195179) (lf 3195179))) (node (node (lf 10182836929063844724740) (lf 8855247897879028072492) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 5570650179) (lf 1103458883646619656) (lf 5570650179) (lf 5570650179)) (node (lf 1974501) (lf 6493992585651732906004) (lf 1974501) (lf 1974501)) (lf 3195229)) (node (node (lf 55528894341157) (lf 1053941275965259828) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906463941) (lf 134703463465030) (lf 15906463941) (lf 15906463941)) (node (lf 16175194289) (lf 936849887629803542) (lf 16175194289) (lf 16175194289)) (lf 9060220952)) (node (node (lf 26941055131661) (lf 8486484158687564480566) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973385237) (lf 7674539163777948139528) (lf 5973385237) (lf 5973385237)) (node (lf 210014103650366) (lf 7305793449980110340134) (lf 210014103650366) (lf 210014103650366)) (lf 117656804573256)))) (node (node (node (node (lf 1138821) (lf 136347495596043) (lf 1138821) (lf 1138821)) (node (lf 4228259887) (lf 136347495497792) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 7453250292487068925960) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 936849889374634032) (lf 3227913) (lf 3227913))) (node (node (lf 1206973497100812292) (lf 5637668888) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107957911) (lf 1080983764853276756) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 7969732107153134878732) (lf 15504023779) (lf 15504023779)) (lf 3408183)) (node (node (lf 963870385950048390) (lf 963864884029227052) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125357547602052) (lf 1103478675124649996) (lf 125357547602052) (lf 125357547602052)) (node (lf 1071985919098699946) (lf 882806691967041556) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457387)) (node (node (lf 1368103) (lf 8634040095779488186420) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1103512765085892696) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7453277323980437848090) (lf 1859795) (lf 1859795)) (lf 981879282806915083))) (node (node (node (lf 872488965) (lf 1117012563415990362) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 1053962166686400576) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 936849886690279432) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178773) (lf 972881985465417790) (lf 3178773) (lf 3178773))) (node (node (lf 1695879) (lf 125351037141016) (lf 1695879) (lf 1695879)) (node (lf 136351858475188) (lf 9150566962934502342742) (lf 136351858475188) (lf 136351858475188)) (node (lf 15369789637) (lf 7969876222341210996748) (lf 15369789637) (lf 15369789637)) (lf 3342661)) (node (node (lf 1269901) (lf 8486466138791496826924) (lf 1269901) (lf 1269901)) (node (lf 1035945575865442438) (lf 1103490770423824406) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584211047) (lf 8191327227616722354196) (lf 7584211047) (lf 7584211047)) (lf 3375481)) (node (node (lf 1450151) (lf 100060390490166) (lf 1450151) (lf 1450151)) (node (lf 1513254010252492816) (lf 6493920521460625080328) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986667575) (lf 8781442902787499622436) (lf 7986667575) (lf 7986667575)) (lf 100059853537291))) (node (node (node (lf 11074183301) (lf 810742494416699416) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 128649974677576) (lf 1466419) (lf 1466419)) (node (lf 122060489244826) (lf 8781541966586139164680) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293467) (lf 999917876880851032) (lf 3293467) (lf 3293467))) (node (node (lf 10134659219) (lf 1053967664244621336) (lf 10134659219) (lf 10134659219)) (node (lf 4228309023) (lf 8855491117547673960538) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 7305586274501646270484) (lf 16040911015) (lf 16040911015)) (lf 3342675)) (node (node (lf 11476967587) (lf 7896026217641687826484) (lf 11476967587) (lf 11476967587)) (node (lf 12175328519692063694858) (lf 1103496269055787046) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1080995317913600174) (lf 7674593214670058078230) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3539327)) (node (node (lf 10994736874783114616842) (lf 963870381587464246) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14698602707) (lf 7674521149379438624776) (lf 14698602707) (lf 14698602707)) (node (lf 17249018041) (lf 7453250308979743342630) (lf 17249018041) (lf 17249018041)) (lf 119856096297024))) (node (node (node (lf 79791760533807327459983364) (lf 963869282075574296) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1387137825643986964) (lf 1080989262411497544) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17248805081) (lf 7010429357724455305228) (lf 17248805081) (lf 17248805081)) (node (lf 3326251) (lf 7674755370644922777670) (lf 3326251) (lf 3326251))) (node (node (lf 98966046916740) (lf 7896026213243641315372) (lf 98966046916740) (lf 98966046916740)) (node (lf 14161584323) (lf 1103473177297993736) (lf 14161584323) (lf 14161584323)) (node (lf 1925227) (lf 7969732111551181389844) (lf 1925227) (lf 1925227)) (lf 3342687)) (node (node (lf 10773348927599370608674) (lf 963869282075738164) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14027366541) (lf 1103496270666399806) (lf 14027366541) (lf 14027366541)) (node (lf 17248952497) (lf 7969876227838769135638) (lf 17248952497) (lf 17248952497)) (lf 4832034827)) (node (node (lf 1351106279510458380) (lf 8486529194683838267446) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1761367) (lf 7231862342004387381256) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 7453376409769309945894) (lf 3162371) (lf 3162371)) (lf 126452897726536)))) (node (node (node (node (lf 1138823) (lf 1035945568885194763) (lf 1138823) (lf 1138823)) (node (lf 7449468971) (lf 126450682986560) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 828759097586614280) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 7674728336952530599984) (lf 3178765) (lf 3178765))) (node (node (lf 1155205) (lf 126450682822680) (lf 1155205) (lf 1155205)) (node (lf 135802102669463) (lf 1080989262411497556) (lf 135802102669463) (lf 135802102669463)) (node (lf 15772475619) (lf 7453232280287582666764) (lf 15772475619) (lf 15772475619)) (lf 3309887)) (node (node (lf 48929945346057) (lf 1053936877918814252) (lf 48929945346057) (lf 48929945346057)) (node (lf 56630687899719) (lf 1103496267310956556) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726061) (lf 1071957876316946452) (lf 15906726061) (lf 15906726061)) (lf 3375473)) (node (node (lf 10847144907794593103878) (lf 8486484157588052852788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448519) (lf 828739306377019400) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 936849887898239002) (lf 2040053) (lf 2040053)) (lf 1053936877918584843))) (node (node (node (lf 1409392645) (lf 1053967664244621323) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446959) (lf 1053967664244621376) (lf 62126769446959) (lf 62126769446959)) (node (lf 12691900403601495359512) (lf 7305766411889671651336) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326229) (lf 972885284000301124) (lf 3326229) (lf 3326229))) (node (node (lf 3288473613) (lf 136347495596056) (lf 3288473613) (lf 3288473613)) (node (lf 12013887643) (lf 9150611998930776129622) (lf 12013887643) (lf 12013887643)) (node (lf 9003074083391570215076) (lf 8191246158425383026700) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260743)) (node (node (lf 2080595991) (lf 8486484153190006341676) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 1103478676735262756) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960551) (lf 6493947550754970746902) (lf 7449960551) (lf 7449960551)) (lf 3473785)) (node (node (lf 1450149) (lf 1026920777310011446) (lf 1450149) (lf 1450149)) (node (lf 1712335) (lf 7453151213295266594824) (lf 1712335) (lf 1712335)) (node (lf 16577781975) (lf 972878685588357156) (lf 16577781975) (lf 16577781975)) (lf 1035927978913873974))) (node (node (node (lf 73735) (lf 94563637493784) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 1026938369496236104) (lf 12282405043) (lf 12282405043)) (node (lf 23354622036) (lf 7969930263337716285448) (lf 23354622036) (lf 23354622036)) (node (lf 3227941) (lf 7674737351848366751806) (lf 3227941) (lf 3227941))) (node (node (lf 12013723795) (lf 1080992560946429976) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 8855473108646722584676) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 6125012668180596998164) (lf 131407143297191) (lf 131407143297191)) (lf 3539285)) (node (node (lf 12013887651) (lf 8855256909476329340980) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 134702523875376) (lf 14698504387) (lf 14698504387)) (node (lf 62129856716849) (lf 7674611229068567592982) (lf 62129856716849) (lf 62129856716849)) (lf 117656804573195)) (node (node (lf 11611234467) (lf 1053942375477051446) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 6051225685288554807304) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 855785095410728998) (lf 2105589) (lf 2105589)) (lf 126450682822667))) (node (node (node (lf 9195012228) (lf 1053941275965161496) (lf 9195012228) (lf 9195012228)) (node (lf 1098979476296319140) (lf 1080992560946430024) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2105567) (lf 7674512144379207122956) (lf 2105567) (lf 2105567)) (node (lf 3457325) (lf 8191291226307494019142) (lf 3457325) (lf 3457325))) (node (node (lf 30238650343447) (lf 8633895976193365557292) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235342531) (lf 1103486371437723656) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 7674593213570546450452) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424613)) (node (node (lf 11611185315) (lf 1053941275965325364) (lf 11611185315) (lf 11611185315)) (node (lf 114362766885004) (lf 1103500669115629636) (lf 114362766885004) (lf 114362766885004)) (node (lf 974899) (lf 7969903249436533407766) (lf 974899) (lf 974899)) (lf 125353386082328)) (node (node (lf 97318390292621) (lf 8634112154473037873206) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470487) (lf 6272640657369000624136) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 8781541983078813581350) (lf 3260675) (lf 3260675)) (lf 136348502523976))))))
set_option maxRecDepth 524288 in
private def p27345 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ea2fec7350bf9197e39a865e8c771cd431d46c78e8a3d422fbc7450bed1ab63a286c68d571ab435546938d5a1a4a340c6ad0d011b9e37c86e68dbb1be436e42f18e4e0bc2383c7270e2d1c06393870c8d8b1c9c36246f78e4e1c02357c74d0d5d1bd63a687108d431d3438343d58d420f52379c6a10ded1ba635086e88dab1a8436a46b78d421ada377c6f50e391bb638d86f28c0b1d1c30245fb8e8e17ea359c7470d6519763a3865c8b0f1ccc2c346d78e62161a357c72b0b0d117e376845e8c0b1bbc22f43d58dae0f52178c6af05e1004e30280128bff17fc00945fd8bfa004a2fdc5fb002517de2fb80129de3018c7784ecb811e3b2a755c06d1d550a0e2d18282835f01ac0d741e9811e07a2199c06d066504660348118822f01a408b411580d2045225fc5a1097d0a062d18280850b168c142427f8b4609fa2eec59f0bb90cd60368334866f01b419b433180da0cc275bc5a31d6d3ad617d8eb49d2701ac7494f838a4e17927c0c0d701ed3dfe25280328cff1c9c33f4f2581863c927bec3791d65044e03481129ef714ac1044c9583de07b464a433980da0ce234fc6f50d3d3de60a286488d9b1a843664f778c3e193e3a2864e8cd3020c05f81f300820252300c0130c0219a27bac06b053a044a7b9c2f3062d18c6028807e833f018c0cf40af8c6202ba7abc0131eae02527b8c39f01753d5e7ab862284a3094405d463d8e3618f27b7c47908413db635c861285c70b8c35586ad0e523a527b5c6ad0d560b927b2c6510d753c36045809107013c2e78580ae9de3086c77846c98e8e1b22315c05f015e18ac3a2861300f2000c77946bd815e3c34084462f815e18ac31787450e6a184c35e8f6506450d9e04883669ed30d241db4f5f828202147af4f678abe0ee27b2c00500f13d8e1d084729ec30a343244f5f81a20a347954f599eb20d9a7adc38900be0bb47ad4f5d80be3d6e1a18324929b253404a4f59804a02ea7a3c05f0076053c7a381d88c6b18d40574f578e6a17f27aac0af0c561d1430980789ea7185c3694f518c5602ba779cef3033d1cb63a4872d0b0d3c4e02f8f1280fb017c03e4f13807601d277fc0370129192602f86490dea19a40ce800d00063bfa324c05f0c3619247894f0b9e16068a34ec71b0d39191632286529e03004c0578f010bf519d637a86749e9f01a420981148d6b1cd435a46c38d421b0a4a6c94d015d18b631680ae9e0702bc781812c9e9b3d241724f4b80be02f404a80770c2e188a0e9c08703a53d2639d86a68c07180c36a4f478cea004c300c6f50c01183630686dc8dd71d24375473b8e7a1cea319c633015d3d1637386f90ea91b663a486d89e8713ac2ad4f418386083a79fc0a1041d3cf60e482a89e7707241524f3993e211744ef4f379dca09ca79ac3c30af53cce2d285ca8e971d343a58eea8c7318e43a386149e630e8c05d4f2f80d20a6c089466d8e8a19b2796c4750841199639a86648c2f1cd430b4f2580c63c92795c061015e3c340874f2985ea0e1204cc08303e60262787cee50b9519be3378f0f04953c9e026807e9e4b00e403a4ee79dce172a310c7470c413c8e74f86fa9e4312bc77cc5871df21bea78bc08700c6054478b81d50cc63c7e3a3866e9e173c2c3324f0780c63c5a4a6c62b0e8a187a330c04b009a04f2303c5311299180e05786070c6917e633086690bf2180c30986c11e0d3c7631780ae9e0f3c1c03c4f1b8e6a1af278cc6690dea1b0278bc151033d3c56176840106553c4e03a8001020d3c463108f0f8e8e1a12784cf09015d191639a86449e1b1914785c7350c5d3c263188eb9020d1a2630186889e0f001419248eb8a7e23aa320c7450c811c9603a80af0e4a184a32ac71b0ca93bf677e86609e0b1d1433046518e8e194235cc7450d713c0e3288f018e8e18b2323c6470e36199a77fc10700ea190477ec7450c253bee3a386389df31d343954ef78c0619a277ac74f0e271d243894ef38cd202bc30186329de305440ce4683849202bc34187258e8a18aa305c60b0e493bbe2d286110bd53a8622e89448d371694750460f8c1e1a6a306c60d0e811846308874a9ddb169c2e44eeb8b4a17b2774c5cd1dcf09d4772c7390d1b1d243464edf8b463b7a304c73b0c121a9c16f46118c221cdc2e64ee384760b7a770c5b3063e101276fc25f05013b762d285cc9db716c42f646958e9a1a52347c68f05c218243534ed98e961d343454ed784b209d276ac10305251cbe39785868c9b183432646e18e9a1b82769c2c3058a09b40f44ed18e7a1a3a767c02d005e12a2766c24705c93b2e11781e89d930f241e9830f00261ac43a285f69d8f14741b1837c9d8b17a42b0874b0e9a1c7a148c5b1059e0a42761ccb703e63882760c2c3058e023c0ab823103d13afe20d841701cd3af604883a505f60d9a75dc06d066616fc1984eb98e36191a26cc33309a3134426c859c9d6f098413f415b816602dc019415982b2056c2ce4eb580da0e941984423875e02ea20ec4230b261072759c4870bc93ac623d85e49d5f0e7c756c06d05e60cca03fc06700fd3aae1cf83309d5314ac753c58d0bc93a962e584af1d471ce437ec7490df93a862e585eb0e6e3a7e3a6874a9d3b16a421985cc9d3716ac2e64e998b9a3a5e2bf82729d2b090c2b34e9382ba08bc0d74e91848607d2747c31f069d) (q (ReplayFast.packedGroup 6 0x364a178c0c301960f9479286130072018404381510cee0bc42fb8da905d636921f2c0391b1a36241a583f10c7201da178c0870072032c03084f909f6362c6d38f25051e054430986150bee3bec07883f107ca0bc231cc63901e13516043815100c601d43098f050bee3c1c17384c1066535066688c6904563fda307c03900be3c940a886130c2a19b47828efb1e0e16d4149860f03b2021c27b84931d7a350427d8d450b0e033417785f69a8335046bf8587019a0f940784d5f9ac211f46af834d0abe0e3c7e88d579e4a01dc6ab834d1ab13c5603682fb013e00ca0ebcf1503ad415603a86150c421c4235ec0610d79191609f812d0c8a0422829c15103a5414608f8d0b039a2eda250c4a1209f17042ce41d58426053c0f681d49e2307cc04a8f110495413606e8116a097103c824c3ab066d40de1d29036a08f16f415885dca08b13fc821c2cb03a20b02820ced10d4d40fe13382c0a07b1234257503b899a400e35086fa9e431234790484d87ae115a3cec5310bd51d8e3b1884d0b3e1e74425c5f30bc91f7e11882dc8f3b14ac3ce90032076212c38c8681206a1f7a81dc763109a17c62cf85f11f7d40e628c85e4a06f0bec1995025895a408637c8714a02b17c42f24ec784ee160c258483d8e321a04748482b8d2609ca40fc30b095920361b183bc8ec71d8c3e0c7391e651d8e3b1883d0e261f0481247f984c20b1a3e0c7c11019114623184508f831d8c41e87132006117441583630f820c2c3fc47c18ec620f42d2845d10560ef440f842b0b921cdc74f86fd095a122c287852d0f8217aa3b1cf330e7219ec389876290930c147634763a04216842f28089010e17d43ef884b203e212481a879d0ec602040428083010e405281ac083010e402a810c089010e148428d9021109540ce1308282a0630284099813ca05f170c212502d8bea1792815c259059e0a4a814c133204f0d8c22d5025a0022122811c1e1058d4086424901f8a62140280ec4990a1d1f0616581330586099c3e082cf0fbd406e1b18454a03304cc22b50178b423e0a80ac499014217840f08515041a32441b08193030a04c40195011a02209d2809c49d093600ca808c57f0b99403e04480870a01093e12780baa01b3d24170500b848607da804c2cb05c1401e0f08510a00b078416050038a3a149c424883d200302240438ffc9fff1cec38a4ffd891e140a7fdc0630d823c6c77b8f1d0012067a7fcc089072a1b1a7fbc08b01753fd617983309e533ca41b34ca9818a02f40618ca89fe70c947b680789fe3127c2874fef817e010c3a24fed9eda01da7f5cfe91c4e0d2c70e4fe9867e0d147104cc5998a131c65c4fe781ba044a7f2c52b07053e4e2b782549f17051414681068cef086c0a88f251f16184a1dec3d708d61152194c6710cee3c6c36a8329077a1304263855d1f253eae179841b1f553c5e10d81511e2d3ece28d8fb29987031c05f8cc29e97188478f8f4a8cdf07b40a7866e9eff12142f24e87807601e273dc4a71efd39de73d838d072e39da73dce87071639ea7f1c44508e534c6698811b024235fa698ccd9023e34c27f0c22b04a93f7e17f82fd0b393f763618322843b021c10e8f029fb73c7c0ec4fd9814209527ebc39f06653bf60a68f131dfa06727eac25f04fd3f4e01b8349129a01da7e8c61d0daa0ef27e7c51d0a293f367e082dc9f973bdc7784fc98c3e025a7e3c06901753f1624684b09f8702f401b80749f83099c1634fbf8a4617927dec5590aae3eee24f85149f730ba41914fb78a9202ea7dac115005e0cc27c8c2f7062d1b5e1d78f9085e30bc436b44238472108a7d9c4990a293ec628c85149f5f3d4c1db4fad897a3dca7d5c3ab06613ea64a680749f4f07bc78b4fa5862e149c1c04fa384e61a3435282de9f4315d42b885e49f3f0d3403e4f9d8bb6110a7cdc1090c8218da7ccc02d03293e5e079818100653e561f880f09f2731747c8c2390ab13e3e1c3838b071e313c62e806d1eb918f620981188bff03c431e85fe992b0bcc19c4ba583de32540e08ba49f1b05447c5c66d03b13e260618f2500ea00dc63e4f8782b206527c2c61700f13dc6357868a9ed30ba4192466f842619bc0ea4f5f8a3a17927aec23901753d4625e83169e97025400181d49e8f147c1054f1783aa3c5633a862701290be635582e085ef0be417b859c9e1708e416e4eff9e5e037c1634ef384fa3b2602b80f6929b18543a6c621012d1d2605f8215008205340f9819d0cc6188404a42ab8b860a92151c2a30b2a0aaa3a3cf1906491d16041894c8e7b018c779473580c63c2a399c3d11d91136603684d88e63021c7a345f980ca17e2397c0c51ed11cae1108f5e8e4f0e4c78a471d81063d2a38dc06d1ee11c5e1c58f5c8e23020c77f470d84363c5a03cc05f00f101d602f807480f7017c03d407780be01da096c08502590676031819c8137020c04d41d5810e0752097c085025d0c9e0328326864b01941924095810602521aac08906a90c8e032832286570194195432980ca0ca20d0c0630341069603181a48347018c0d1410f80c2043a084c0610211042e030810a821b0184086410780c2041a1a9c08906a50d5e0448356812f020c04b41d9810e07621acc08906b1075e04381d68e171cf439746ff8e7a1c2a372c73d0dc91a6639e86988df31cf437f467b8e92) (ReplayFast.packedGroup 6 0x2440478fba998b374c6f284fb1bd9330e37c87229983123c257882b90561c1264fc091011600ac00b8fa506fd3266048808d08b1323e2208bf098cf3a7c2f54c5b8a42179262cc43901da3ba2608c523182130962d58ea4983b12bc60dc6f70d213066045808d0279305e0b78ea49823024404583c3070130262db8ed49803123c2574bff8b4617925f8c5bb0bb90586385875082bf057c0b0859c97cb021c109863297bf018c0a685f697bb0e5417684c706552f5604483930d8d2f3611081491e392f2e0a68174821b047c0864bc98b5a17aa1b7c36f0bc92ed61d68336975f0b8435286a70d1a1cec74c4bab809e01fa5d4c4df15552e9656a845d154d1d2e3a5873697371174538473189661c7675185ca85e301a417846bb87ae4062337c48f0961195e5f480bb011a0b1a28bc105056e09840e18283026a1f7c16344df88ba2b6221fcfff09fd0ca62b182ff8c161cfa15cd00d1d35075e29384f4820b16ec22085f30bba1f7c0eb859b0b32041413082bb04de3bfc0e484ed083e108481b83ab1e1611ac28b8333003a03dc15c82ff0d763ce217fc2bb039a2f945f88bc9023a2eba15cc88d08ba22220ebc7df0b7617cc2cf85e5088217742e383f7058e023409a8137026604c408982dd017208d411582390572108420e859707b211f4271851d06ce07340eb82ff18462f346088c01185a2edc6148c25098e047427d88da85ff0fdc65482ff09be0ca401c843f1c62382427d8e2a887f10fc1a2834d1c4910fe21f865700ed0ca66878d1509f6340a17fc64519a2414468941d788fa0b7411c822b046a084405c81d705fe0ca4654871d0cde38046eb8df719fa2e9464f466f8cde3e240a886130cda3c140e98f0703de331238ec5c70e6213ec5cd8d2d19823a04742803903de0d3438e4b9b97523a346648343006e2e6a5d4c345087e195c03e4ba5868a00e45cdc1ef0e391cc63378c991baa376401b82ed07220d147f683228cdf171c3988e0d1a0a383c1a6866e8e63171c3988e111a120d14337c66f1e491cc6263853109e62372194c2ff06521cc45cd8c1d17fe306460a855f098e148c46e4b9b80c2022427d8bab18ae303c5e380bf007e07bc176815101963d5a194cc1718b23e3c5d28c4f18b6302466183410652414a17fc6bb05fe2efc62d811d17a90bfe35d873105fe2ed427d8bc685ff047417f4731979613ec5ee46bb9a621aec08d81211b0613ec6b046bb8d76047c66784fb19b91aee68384fb1a71075e26f81d70e6200dc01c860f9902047c63441d78c1e0bfc08e8b9b179600fc0eb460f8c1e2ef45cc8bb5178e2f045d98005071602fc0f784c706563d2c35d473197be1cc408f8ba897bf046c0908bde89bf233c22e88ba857311042f9811309be122420b82b897bf323c0eb8d60975331a40eb8cce8e6332040eb8d068cdf10fc32bc6e90c39191608d81211ad1075e05f81ef03ad183e5cc8bb519c22eca26fc5bb088211f420f83d909da0cca17fcba9181a319c60d8c5b017e00fc0f784fb1e2d0bc6036841c857316ec2cf859d08420bfc26c410587ee0a1c165859b04ae16542cc82b904c20aec13782b702262fbc17881050882107c21083ab1e1611ac23e8677038606e427682dd0666084400e82e701ee04f40498bdf0c1e0344096864509be195c08f8d071a0233dc33a815103da074a307c0c308fa183c66d8ccf19ba333466c855f09f619ba307c085019a183c69881211ac2360c6a784fb0e61183e01c80c308fa017c6ab8cdf1abe184c30785f7029e351a5efc06d17be03146658d5d1a8235446b48039019a04846a24ccb81a2191426f811f1a252f7e6b384df1a212e76227835289bf033408d864487cb137c0d7410585e20a1c2cd859504c20adc137811317de09b415d82b9039a166412b82cb0882107c21083ab1e1611ac0dc84ed0cee0b741998211003a0bcc07b813d020a350c6658d3d1a7e34ec090860e820b0c641f28ce919c6047c08243e58632046c01c810507c90bc6143859b0b2a098415b826f02262fbc15d82b9039a16642c78bdf17ca2e745e4813b175e11042f985e517e2107c210837b023a3c2c23581b90cee0bc25f7c22b05b92f960e685990b2a166c15c826104de0adc1fb8441083e10841d58f0b08d611f40e184ed0cee145c199801d05ce0bcc07b8be517de2f2c5eb8bd117b22f745ea8bad07e20d1c27d8a5697df0344322812d0cae196433a86cd17de04745da8bc7177e2f041c78bf389f60d525f7cc6717f6306c62d84fb03a92f965e68c29176e034408e864497bf16642ca859b050e024c5ef812b0572098477f82b70882107c21083ab1e1611ac23e84ed0cee0ccc179837e97c7189404b412d827e03440964bdf839a16542cd82b904c20aec5f18eff056e110420f8f0b08fa07240e18bf317de2f945ef821f19cf03042af8ce580823c42670c151017e3e9a66fcd6319ba183c6ad4bed808e3e525f4c08f17c308c405d46779d7a18e628e851089f30da463e43e5811601846c78be51b0a338c6cc8d95010e0544065834b00f6184c2fb82eb1e2a365a178c061175e2fb45f18bf117c22fa4065808902a2011c1f882eb0bfd0416061806105e233946748ceb19c2339c66f803d06960bac043815100ee184c7fc81050bed0bc606180cb00720f9479286151df60bc46c880f107e2))) (q (q (ReplayFast.packedGroup 6 0x1a4033805d176e2ef45dc8bad17662f0c1cb81470802085419e8bbb0fa60f0c4108377048e090c5cc8745038601045d844c980da13246998d29069a349a699c345068634ca264c06d00ce13245de4e8380da019c0e48e6d1d063a2e6198c3915fa0cf47388c309d0739b473fc06d1cfe391c5b7834b1ce238e273fce6d067e0d1472f8e3f1ce30dd47594e6d80da39c4731ce63068a0d0c7294e639c8e0d347224e2f97120d2c5bd4843970e0d245bd47bd8a56095223dc1c91c7d0a3e147884308f61ef26d6c1510e7911ee19f83451cbe11ec7178dac9cbf2fdc5bf4e2f868a0cfc2f2837508fa39ca6d6c345067e0d0c5c88e6f178b12ec2f247bd978a0a3c421847b00da01a43de8dad06960d347348e451af22e1c0e1811f1b9617940e48e250a560dec3b481f3197536b60368e7d069214247354d8984363c1a3dec28f108611f43de4d7d8f9a090c4084c9d818601b40358dad193a00ec0f990548f7b11ec0368e8317160d2c1a68e6d0f7a39fa23dc06d1afa38bc6c48e5f08f607247144e5f80da0724712834d1c4d38be1a183451b9a11ec7638e529b9b395c0e48e2e9afb35f41a1834508fe121c7454d7d80da01ac6c48d7d1bfa11ec69a4d899c8e39241a6847b1c8935f66c482151afa030c0368e5f0386373272fc11f1cbe05147b04e5f8be61d2c3c34d89842a35f406180b500da397c08f834d1dfa0a1c14682dd1b1135f603680691af635f41a6847b1af1397e23f8e829b13397c23d8e6290870a3c5e2806d00ce210c6c48f5118a631441a38eff18853d4603388431ea2317c19d8eff18913d46033884306820cf46238eff88fe14223a5c74b1e6539c60368067186630e41a08c369b130a3c23e88428d0b19743424c618a4a179218ec215029a07cc3a28095063a188c332819e989701b40338b0916060cf45804c458b563c3c76b4c2b804a005418b4c1390421f4c121879297ef009400a85a1062d210e036806718ca30ec62a82f11b120d0419e8c611896070c42185e10bea07243e9882118560ddc121820f0f25210e033806d18aa319419e8c4b0682318458587bd86ea1792147c4831ce22f14033828f08f2318419d8c4b01ab12ec24280d48a1312ec06a42058716019c1028c13010e149c2918bf6840b02d40338023040a07a428c851b0a122fdc0448c44840b14a4292820517ee020c5d044b5804200542d180f6881b04cc6a8428f80ce39c40368c55004a008477f84b5051e10341f044b59ce211de033806d1866176c208c3f708850a3e738806700da30cc2ed8c5508ee2f145818021002a0a3c411841101ee20542f2827b0976167462184b50616210a147ceff1ce2019c0368c55178a01ac603806917a6109c3de828f051a3d2e3a585c88f7b019c0368c33016a008400a87bd187e03dc15782dc8f7b019c0368c33059602dc035806900420054239841101ee09ec15687bb08ba1ef277fc0671ce201b46198c550bb611ac2214e719ce20cfc1a4848300da11e473f4e71978a11e401280151dfe0d0c2428e711b1e0c5a738c4831ce13bfe0368025002a39b418b84851b1f149c06a4d5f8b86357a69bc7390d1a3b5a69ac06d00d637ec6c78df89a5737341a68dca978b2f140368067177a34d4693834d1a5211e46954d3580da2f1423e8d2a978b2f141a283431dfe34dc2418d349dff11f423c8d32978b019c5e280671dfd2efe041808917320dc45df4f1780ce01ac5d9821502ab07245db415382aa054c3574f158b923c4635787369dff11e423e84c997860d045e044c58b2e164421040fb83e61d1206ac021002a2ffc07b40d3842a017431686331aae17ec77b84c9098a034c06a819d0d5e03ec39b85c90f0d3b561a986c90cc53b1e0e48e2c9b17067c1438d8a9d8b1a3413c4cf5838633d274cc0370e493a367228e81867e38f2732c025002a3d42715c5850afe1012708c5a50bd138361b1850e9c0314ac050838497ef13d40e481c3098230845fb8df7829a355a6ecc2ed06a5375e24684ac9bab05bc2594da980ce020c0448b9f06e230d26d3c223042a30f42b78c1e9b4b364c6194d998022000c7f94d97869235ca6cac06d1b2a0d0c1a48d209b2b01b40338bbd06762eea07dc0ff01f63c026c9c343069238e225dc025002a12ec18b4d9184b23e8a6c7c06d00d6019c1a0834d180d3636415903c9b1701b40348d811cfa0a342638e651e163a326c4c06d00d2019c6328bdb07fa31526c2c5ad0a6e3b12087c1a50c8e043a6c1c11b1add1f7616787dc9aff0b3c76d8d6785be358e35587569ac31a3413a4d5f84ce0ab26adc4f1062d355e10a873c8bf317e40cf4d5184ce0b0a6a3c415022935160a68d438446067a6a0c3b71a7f3e14369404b809601fa69ec15b066534ee1d683329a73113c0974d31827e03440874d2d80c2051c319430187b20c042ce4d1584360692687c145021d342680685ce9a0f1ce437e84ac9a0b170c2ce4d018b7a33f615985dc8dbf0c2c36f83f50b0216142588c1b04e91b7e36d86df0dee1a4c7634cf7861633ae24784ac99d30f5c22a90370849338e67186f7095e15f42c185cb1dca09da671c6910e7e09dc670c57f0b95337e27e8ef50bd133762f0835d07013366298848f204a13f2668c5310cde123c37d86f509f9333e297849309f9333629580a10415332e16782e09993) (ReplayFast.packedGroup 6 0x6f45fc440380d2019c5e8833b17ad075e0338d95178105560338021002a168c07b8af081ab000403880fb00da01ac0338c07180a0cec2418c0a800303ec036806b000203541a48155090637e20aac0fb09060554000807101f601b44218f7e82ab00040aa81d702a2053405a806d0046070c295851d03d236c20aac0d5069201c407d806d02a90f2e309807483af03ec2ed81c3039203541a4800101f601b42418dcb1c4a03541a48069000201b407d84831af200f4213828f08c2030c10a852303ae1304273819f0cc63bdc31083cb1a5a0e4c73b8373013232ea1e5c7670ec2173c39c851d0e2640043b240d5800201c407d828f00da01ac0348e391a422dec6b98def028e192473480c5071a176c24285e501aa100c0e485231c3a08541e5819d033e0a1c14684c11cb613d429485171825100e036806b080637ba06ac28f00e200040368e391a421924734838d018a01a46b9814700d637bc06a81030392387410a83cb033a100e0a681c31b850f2e036806b1bde085402e86651e3a020c09d8cb481ab01c4000806d00d235cc14783ff080603ec71c86491cd22dec24285e50bb60e340a3806b1bde109c3c385c90e6e054c291875900da03140358def039238746ab8527098213d2069c73f0b9d000603880fb00da0d0c0aa80d500e60d0c19f828f072e01c407d842700d601a43248d751be2348c0a384010bb6034c3af81c3039200020aac4831d19035614780fb00e20cfc1a180d508020e5c3bd8147084e11043c387790b9e1ce436c83f507960f2408484690de6192a06ac42708c201a46b58b351aea33542ed87870786173c24087390db203542138021002a03dc221877904f61f342df83f5078a167206acd8f09e900066e28e1f029a0002069c343067e01c40358df11c7a0fdc010801501ee09f46e2814d051e0d0c19f807100d235d40a380fb1c7a176c0358df1072e109c09a813b0392368c6548e1f010a0006000831b1aad01c607d80d501f60554033807109062f02038c0fb0992176c147850902aa01c42008147072e109c03581c901a60c741bb837119fe3444697808905da000218ec48318fd034e03881470392120c18e8d1080e301a42418cda80030854061805d00023c740388f1b01a60cac00681991e550c7605e803700d633fc02e831d19e905561478509072e13241a18c2b00ce2efc25e8bb11e2e01a45d6814700ba16042ec80c702a9176630183ba8b030ed4033806b1766053478b8069175a051c39e855d016e02d403384c10a6e15645e34509899203ec147806d0c921424693806d00ce2ef42ec85db00d2335c0a3838d018a01ac67d805d0b023c7431a865f0cca1b5440283bb0aba13d426081c3033e05346794805895612f4679803b029a05ec0ce8271050e0ada3ddc14d03391766035806d19f608540e48d0c8b0301b4041808918f60dc46924509899203ec14784610a12176422186bb099203ec147846100da14242ec84430bea0c1421380690f7620c441b88050b4a172c39c873f0db21c041fa83c50b0210942df88290fa714dc265460d8c1a173a3e6c06d00d2165c2c884248f7703ec26485090bb21eec22e88148f77132401280150a1217d401080f7062e16942e5845d0e6e20443e68e9f09ce0abc40587bb0f2714dc1678bc88c93120c07d44c9899203ec1ba8bf70aeb12042f244c981f6132406a8d1a8993132403380fb068603545dc44c981f601b406a8d18896b16a42e640fb851e1184178806b00d2019c74184b51cda132407d8649072e15d46148c5f17b23034063821508021d7c0e18d2d17f63bdc0a6819d050e0a345e18c408aeb192423083f905e215d2324c06d00ce1184178806918a62f4c1fd85759dfe122207dce6d08c20bc403680690aea03ec1a68d79023e34a207dc06d1a6a01a473e8e271af603141c68215028e070c695803b00da017409d80fb197915d6736846105e201ac0348397068a0d0c7028d811c5a070c0a3840101862edc6e7875f00e205346ab84890636175c06944b580d212d42ba833f068a397c3248e711aed192614785751d0612d43e9833f068a19242008147068a0cfc72f846105e201747d088210f263fa40618bb700e2070c6e38f7d063a32da324ce5f08c20bc403580691ab237cc20086488aeb0a3c74184b50fa61184178806d00d601a42ba8dfb1aaa2d541a583fb1bde19267d08e0e8aeb12d403680690aea2cdc6bd834b1ce235ca2bac28f1d0612d43e9846105e201b43248feb1c4e2d8c1ba83fb0bca15d4707c793104119261478147096a02d4036805d00460854324811f17123acc1ba8e6b1efa0dac7f28cbd1cf214741c981e91fde312e0f78e0e8c93085425a80c3051e051c23082f10c923d841438c4b1a530fec3bd4c4b80da39845e1c0b505b92ede1cb805d028e10043af80018186085436386bd0c26000403a47d39cfe12d603680671d163a0c147846105e201b40348067096a2c246148c5317b210047d087d300ce2c2475944b5851e2edc7418bc3096a3e825e1c46105e201b4034806718962c0c6118bd307f6121c5e14c4b88c20bc403383f9067a20843c98c4b184234a477fc5d7104634ce21a88029a530bc45e1c5e50fa714ac609479387622fdc1ba81c306ee083c3c985e50bae208c3e98e9505fe3cca5dbce83051e1184178806d00d6)) (q (ReplayFast.packedGroup 6 0x1c603884bb008e019c62f838b161201ac6068001019601742f281c90bae11fc2fa8c2905e2319410a80c7028e1004410875f1046157c795828d0d3501c60338b091ce10176000806700ba01c404a811b023a30e204ac071008e01a40338bcf068a35c2038c00100ba019c023806900e22f3c1a184831b0501c6000805d02361424033805d0002046c57e806b1cca12142f280d5039d0176023800100d2019c0388bcf0196041c61b833b071630c40bd81470802081460f8155069e019c038800100d22f3c0658107186e011c1c5833b186205ec0a38401040a307c0eb86430c4201ac60180b500ba39945fa814d0bf60bb461a8371173e030404a86bd03d6369c12a434f80e2019c0238107186e0cec6d48c30840b019c0348bcf00d6300c10a80c71b521af20bdc07100ce041c0bd8e6c83af01c40338047020e39b40008069179e032c039817b88f230ea0aac045037e2fd2083c071008e019c241847d18720bc461d83f90ef501c603880c3017a011c1a1833f020e385c70983771949041e03880bd008e0cfc1a2810702aa0ddc2418e3e82ab120c6584107808e0d0c5b881070ae615dc2f24107808e0d0c03880bd195e02d47ec4071800200e403a861500e2041c0aa8001008e0d0c310803906e2025c65741558002011c1a180691ade032c0358de70c2600e4726808905da2f7c7328dbc820f011c1a28069020e120c6b84107808e0d14241804708fa0bc472b84010ef501ce0a38401021101c60238343067e0d1471f84831c79011e036804700e201cc0838d9309063912083c00100d201b40388d6d008e046c01c81071c8a03141e58071008e0004034806d1ada046c065803900e6041c72280c508f239240a3838d02aa12145b7817b1c2a03542f2417b80da01ac6f1805d042a1b1c04380851c160af46ce415580d201b46b6806b1bc601741518e3504420a343ad8f08820f01b41bb8cad013302f47d44073808e0004034806d00e235b408d8e631c8e11f41788d291c9101c6023800100da01a40e4807100e602643228e27069a38940368377194e02f401c81070c2a01d2083c0bd00721d3204cc07300e22fdc0008047007201b401280150186026408d810706ee34d410a8f250c2a19740e18d2b029a3bf4143837b062e12ac0bd82710bca175c15b41078132046c061803900da041c69a8f250c2a188404b8cbb069a32f2083c3690236030c01c80750c26185431081c3193a085404b847d00da017465f8cb9028e2f5204cc0c3007201b40348d7b069a04846bc80750c2a18841bb8c8d012a07cc0e18d4c80e701c40008047039200e403680e900d2041c08d80731aca01a4036806b1aaa070c6a6814d042a176c5fb8205050e06743318621013232341bd8f7e820f011c00081c900da070c2ed8427007203a40348155018a01d43098641069e075c6b280cb040a11e41438e29028e041a1a7c06d0386176c01c80e900d601a46aa80cb018a01d4309864100d201b40358d55040a0a1c23c8107028e37f20ebc0c50f0e03a410a8f250c26190478281c303ae0a1c102d033056d075e03680690eda3bf40ce82af1a9a00343b7876b1f162eba0aac04700da01c424185db0f0e109c18281c900d637e4712834f042a030c362873f038617246e585ab1df901c6023806d02aa01c442184850bca011c036800102aa01c42ed81d702361e1c213876f0ef2148c3c285cf0e721d0c37e86ab040a1da4147c24305c90816294851f0efe33dc3c141d780da01a46cb8d7882ab072403680b50046120c7f5847d05e205541bc85710a4e14ac28e81e91826075c3cc878f061610a473541d780da35f42148c4b1979055603684831c5e3aca06ac0b50a461ef2038c071069a0d2c73440719cd60d2473e404780da019c0008c3300e2019c036804718a6176c221806d00ce011c629848300d22f4c23c8c55028e31441c680cb00d6301c06a8beb010a05540e48c23018e1cac7958c3f050e145a0aac06700da01ac60382150392308a06ac06700da31440358c0700ba04dc5d18083007e030404b81c90c3e308c10a86c6808f011c036806707e2310c25d806917a60474213806700da2c0c2f280d508c20bc43bd40d580da019c23f8c54808f019c036806917a6047406a8ba3008e04dc5f5404780ce01b40348bd3023a032c09f81090c863bec32880d5174603c4097804718860dc4627844f18aa0dec033806d160603ee23f85e481ab019c036806917a6032c06a8beb027e3e6c07d40d5807e019c036806917a6032c0358c0701e218dc31d86410c463e2c0848c3f01460af404a8481182901c6033806d00d22f4c0388c5108ee314c1fd834718aa310c23f80d481f700fc07840d580da019c5818bc480e3019c036806917a611f42418c5507f6314a000c00100e203ec14780b500da01a4033805d004603542c0815503ae310c5e98bbd09063dfc0a38c5102760e345d18083008603040e48c23042a17643a2855f03d607bc62b8c150a0e07a20ebc15500d2019c0eb8bbb17a2051c2418f7f188e04ec2ed8ba1018208120ebc48305d20cec1cb8155016e02d4033805d03ae100c0a384011efe04ec5d381c9184e180c361832b0982131c63185690ab1180e0418215017e18d22c0c00100e203ec284c06d00ce30cc618833b090630da264c5e1070912060f781f11846) (ReplayFast.packedGroup 6 0x1be4700830519d5365616e82c09a5f140424783c30bea0d442918489084e16942e687390e861c4c6974bad8a5a08ec2bd450199fe0f0c2fa8be11a520d445508a1d0b4a148c24484270a02173449487430d5602841728bad047632a26c7c16f1b170b3c6c8471d8e3a33aa694cbe113220f0c2fa83510912109c6944805900a33526c1ccd51dea35da5fbc45d14752f8629184f309de2f8467f8bf70bea0f0c22e894113422b2c56c816f0b4a122421388cf1afb03b45dd4bf799fe2f841e1845d0bea268456c85a50912109c46780ed0b9a1ce4050868d17ee09e25f0c4f309de33fc1e18d7d17c217d41a88489016e109c654845d1b0625145678d650a7e2b562758ad49b0708ec76e87390e861bf435582e5141a33dc5194be18bea33fc1e18489084e02dc654823b08ba269476e87431ed625a205bc0b701223ca42f281370b1e0b1c5f082c29b03016c18b4d7d8bea33fc0508bad04a632a26bcc6bd19a935de29f85ad0bd135d612c8f14997f06b465f4d739da23a5a36fc4370dbd353618f842f1a993596247816f09fa40846004d5b9ffe13f26a6cd4d0b99355635087369a9b1cfc38084ca9a8705bc2468c1d983a335a6a0c48d0b4e3a9269cc2590b6a1aba69bc4930a7e2e7a69ac2cb1dc534ce39c868d04e6160c7524d2f8d5613f42968c150af514062d285cd0e721d0c38986ab05ca08ec2bd852d09fa14042c181ed17a134ae275892a9a533b7439c871319aa349e275898a9a4b306c13c4d2382de348624788029a2b359c5ef4d11891e09642d88cd70d221a2c37b86af07ce19ba686c16f191b323474d4cff97420d6c67f4d078b9a1ce437e868d0cde0fcc13c4cff82661d7c22b859b058608c40f4802317d1331e0998cc699f70f0c2444cf582de123412c882b096133ce2d385ca99b705bc66bc25904e53356249853f09f9331e7538456997f17043254cbd82ca3a9265dc0010f7132e660d8276996f0ec42444cb585960b7a654c39d075215ea653c2f90ead327616789d8991f0f245194c8d84b23cda632c5b909c5318e2df84e297772eec2e64c61826204f262acee50b9d313e1b3839d0709312e38a86f919d5310600087fe8f8f00043e342b9859e0ae261fc0010ff530ae017801d01ed309e700823b076217e205bc025016d212e2cf884a982b08ec1724c1384762fe67a685c897ef05945f5c253041d2f7e2d882cf0bd502de05b836680bb124c2d3805c97b72f1440ac8150ea12f5e29b8eee97a70b3c4ae4bd19e6e173a35ec5a50d7a1c525e6c30106cd2f2e3898bc78e4215825e2c5ad0a6e17a25e0cbc115512f0e525853714892f0629b8aa2977f3b4413c4a7d8a6214fc53e4bbd8a6214fc5524bbb9d8a1ce25dbc03304de2ece1ed859c97631aac16f4baf8b3e40525d6c3c31e512e9e2c485e49747123c7524ba18266115c2fa8ea8973f0c7c26540718a6201c22a8c55114fd29ee74f8810906314c4777482980b60e12411cd371d35208680f853110371c1c3a985ea902b1cec79948118a6e2f22405c31507091e9600087a4900b3ffc77648038b4a3a923f4cfff203d1f4e00087e88f9b08cc7a147bd818a35023d5c18d1f2d08760a0821c8f3316b43e9478f80c62f322a9c5a90aa51e1e28f81d68f0b050c69c478380762f2a3bfc0c1012d1dee11580ba88a30f34228477981823f4a393c0650e4d12061c484808edf03746a343e5846e0f923b6c2cf1db51c4605e87108ed7098416047698a3640723b3c5f3191d1d9626385728ec304cc22c475f8266115c2cd82c68eb70ebc11980ba8eb30eac2078ff48e5705bc0fc46bd8e76172a325c267054919263d5845d0f51191639085628c23006401783168c073f7c7eb45f98ace0bfc2e745d78b360aa22c0c26105850c9e17483268aef0ea4119850d0aa915ce6cc85f88ae3054468a455388560f1c20445518a6e14c453d4509858e07f47604403806e100a283c14d04420672038c5a500e112ee1798eaa89030bac1a9447b89aa34ea23bc0bb08de04520aec15d1d95100e05e905487f3037479743cb8a3a12941b0850e869f17d463042058aa202e42a941d783c208220bdc48d207a14dc81d41558cba198a083c6d3076d02562d3848d1a0e172a02ecf110b95011e2638d42800301740008047012a0d1403483431b020cfc6bb837516763aca04ac06900ce2bcc5ec8341067a2f5c5e8837508fa0bc45ed83f9012a212c411409580d2019c6998bd880bb120c000804700ba12ec000804700ba2fdc7bf405d80d2100c19f83431ae9000602e80011f3a01b40348479012a03562c685890849025602e80011f3a11e43e685db016e02d4036806b1efe148c293851d09ea16fc2ab84e280e318442f44001808e01c41a18345012a000402e8ec700d6381408d80c31e4a08543098f050386373c77e814d1b15025602380710002046c065847d05e203541b483770ef6100404a40d588fa0bc400080710236011c19f834500d637cc739847b176e3fa204ac047000200e41a2805d00d6381c6638e891b9a020c1768f250c262f7c0e18dd080e3011c038833d0682019c04a8c470002047406a8787004a00546ad40d580e2000408e84350ef102560008071023a011c1fe806d00d21dec23e841c80e3019c584804700e2312419d8c5f090e11f41788c650802200c1858f831035)))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c23183cd061210140b2816f20aa2632202ca8b0b5e24b4121857d13be372c16585ed0e9e1d443a986fd0dca182c25984050676159a2bed02111750c2622e8a5685f311742f882f9144624bc546846306123e740b2816f20aa263a184ca8d0b5e1db42f68df313c10be6247845d0a620be425885630ac20c2455389250b5e118c2f4874f0ea21bf439686e519d60cec71543098612090c50c44b18a6215f42248ce2861314c42d784630bd215f43a78f9d0ac61c4c7f542f988ba282452789150b5e118c81d816502de41544ba415fa0b217c40af8ab3128228dc54a83c714da0c2c17c80e907ea1b6c37b84b31baa059482a89a085f3250437c816502de0a0c4d0415fa0b217c42cf848f0612289c51c8943156a29bc1e3830b096216f46e5815f059604d4528866f05f21c12528c16502de0a0c4d144b18be22ad44a18a3913e60b3c7b889a305c21f7c35281350dfa0a0c0b284b0944f14c4528830b19ee3fa437d86fd03a23a7c39082c10ac60b2c2f585af144e24ca528ca0d14ba24642d782431b9a382c4e546d1859e329c5ef445f8d921b42184c5f108be2a1450d8a970d5a3c1c2988a510ac61c842be8ce30dfa1194675830906a5416609990150586415e16d9052a0ab0ad413f50539cda04cc6cc802301760d6c23687609fa3123c7b84da793ea3f446d34aa787922a9a828c3c9079a2a3a827c3bf017532e61f683ef197141164f88d0d128132e60b78cb90cdd1cc60b78730a08323e422e88f4a07714c41218f370bd140be0b78d06a04b04cc161447188e24052810c5af02061db47a28406a03b20547094f4b83a21c4c7c546578b4a3d2a069c0d3095d11c609986bb0586366423882db0046195a80ac1330fbd20ae415866e9ee305bc12c8f709ff306040c680329f473e8c7604d9d85963672250c67b0d490f661ec84a09fe705bc66d82590b623e5434586af08c20f1480c4fef8d5a187a7f6c45d1281034e37b80d29fd707b47c54fe998963e2a6cec2af1b3935d62d58d749a0f341c5d7c3ed07de2eba7ecc16f1d4717247518c0097472e8c5104c6798ce1c7a68ac2cf0a623452376c0af0dda11a236fc0ed0dbd36761338d9d0c9538b60168e2c9e6f123c3a787530dfa19ec389860b0cde07ec27e8f370ac93f4e0b78259079a3dc62db8f7119ad3f462db82591ee13eee0818431063e35ea7acc0911eb13e9e12c80ed04e93e9612c85b70e153e8e09a82809f33015c7cc4f9d9e4630027cdc6a5051d3cde049830506a23cda7cbc6ab051d3e563b68ed919ad3e3e2d785b112ad206e40d8f8b891e13fa7c4c2431afd181e29f86068d0305bc0fc868118013e160b78dd503f21a0634087049eff2b3422e8a9e9ef329a422e8a529ed7335c7abcc1b18013d4612c8f4382de3302171c24305c53cde1d8837e9e4b0b8482082748df32b2c4a08ad709661be465a415f9b320b1c016803107c2057a029c05301ed39fe2d48e7e8d53182c354476b859607443b54f1787b2167278ac5311bf53c461a8830506f93c2639c87370e263a7c7074f07952e090c4934eff80aa04f264eca97124e286c2988c9c9dfb2b4c4f78a351deb14c45ef47df858e1f7c1614ee58b5a2982771c2430ac53b6e76d85b10eda2f0c2f44edb940a2f144ff4ecb8d421c7a2f7c227058115f6390871f0e263a7c2f485ef0afa4112671c7210e3e1c4c74f901f2086338a763c2dd1da53aa623086ba9d4f14c41218dfa9d2f074427f4e8d9ba20bfc7764e8b8a621582744c5a1092e413a402c243100910fe21f85ca9017149c04f880a989f149c00e809f062a313a741c4930a7e13fa306c60d07e939fe249852f1a991dd60008774803f023400f8e569cf338a41604e778046058c0f180ba9cdb02340148d989ccb21e422e88749cc735c46f48c391c32347471b8221051a046c0618f789cc3096402e4e5f893a060c25f4e5b892614bc27f4e5785860b140478e289c5f023404782c49c5b04c46cc4e2984da09bc0194e258b5616a44dd4c4f989e0e0a70fc24305bd07a611381e89c2714c47084e0f892614fc8228bc8944f090c5134e0b9b960b2c6b3cd670bd5381e29887390e6e1c4c74f901f089238426fec4631c2137ee1948f329be70b2c6e54dd18a6e15826e7c3ad066132764ec8243193a34526e6cbdf059e359a6e5c5bd04ce0b04161815d1b5304c46d441f7812607da671c53109fa15f42f54cb5848619f43538e9103a232d4160457f82de15fc1f98ce29b8b0c7c3cc4dc382de36c62d287309b232b5c51b8941159627c4699c24302de364262acc5504f11cc66998f328aff05bc3988dd50afe20aa6d4c1150559369e4a28cdb13e9368e4fa82cf1475128e2e084a30b3936760ae82c09b330b1c161823103d133fe2cc82c098273a8c2e44be1892635325d7cd250cdd140613382db058102de2918baf17c214045558cff1442148c2d285f50786122405b84270752304c2bd450189e614026cbc53f19aa3bd45e44d658b3e099c2de859c9a5f0b042c785e4954f0f3449248058c12172a280c4ef17c233fc75e83510bea0f0c280848f154e28942d285230912109c4028a1f0bca16342c785890b16173439c87131ffa13f40e8852d058215ec271822b05ba0a84694d02f08852a9e28083c317c234a41a88d2f1aca13ac5534d658a7e33546b287151262) (ReplayFast.packedGroup 6 0x2ace82289a0954f24b468689de896317d42d18fbe84ef041413b905909622a9c56a8b9f0afe05bc2d28d06954f2aa4497898f0b4a3f62258d059020a09dc2588ab3154e10125dfd0431f152e8e12185f0956701c44c68dc3125912c6559845d144212c44834b9f88ba2b5a56ac45d128515fe22e89a2880b11744d0857f1281034e0b780d284ef041482c827680e33b7439f860b0e721c4c24780710a62158c27e84491e0d09de13b845d1566101456b85a50b9a1ce437e8cf714dd27c67fc827e880b117455389411dba090c39f87430c161aac2b1853715a22b1c20289f0958f0b3c16f4ab3946e28e4553c5311dde3b7416587391e960b02493cf970e8509de13b8aa9144224b41218edd0e7e1d0c30586ab0ac614dc5518ac713be10162e08d9d05bd09de2478277124e24bc03885311dba11246ad4277891e101413b45f18a620ca476e440581a6059420244b19436288c25885a50a623b747518aa70ac509de2478ab30be22a5c4f08e9b059e1ce439b82770e263a7c3b684491ffa07b406945f184862b542f889d895ab090c563cf4d1d352ace50d8a23137212c42d585310ac63b745d18aa783da381a304c305012909de3048e9a820b04142c7827714bb17d47df4277820a09dc52e815f04ce09842c3c587154e117451d894513ea2b6c6d18d32954f11744d2458792622aac4c889e3144a2a64247858694bb099c130825702c2137c1af8a5d091e253c5638ad9140e2bb45268a9588c63e221afc26704c209bc2cd81332032116c048835f022e3b1c05a8e29056e00d404f847908fa32c47298d711b421dfc7bb812c89bf24c455589e3144a137c2478ff282c325cc4c889b3136a266c4b0848f0a620f1c2d7816094bb117455b83c71b4d137e54789311556278c26f8a98883b005c07b8c1884ef17cc13382610b1e3efc13b815f083a297447586da94bb11042f98a5191da26c44ae82e312dd107613385f30882057c2c78fbf04c217cc12b883d144e117420e846f91f211bc4a189190a6233dc7918bde944f11744b489a311ce0b8c4ac483d891e17cc64e882b198205bc497890711ea14c416785b109da2f7c495874f1b2e112c396482b931e25944aa82e311c509de13b858f0be63efc13382610db620ac41e88eb88ba28dc4f882cf1b2120f62c785f31f7e212c13382570b3604cc80c845b08c20dcc09e80e904ea13b43458e9f1db520ae13382610b3625bc4cb895d05ee0f1c80c8461204221fa36dca21155224b44c689df0486363a17bc45d134109de2c785f31f7e099c130825705ee09dc22e848f0db6107449988f908de250c1e38a26883b05bc415836f82de34444e54277891e163c2f98fbf1096099c130826f0b2a095c2cd81332032116c230835106de0dcc09e80e908f23b242ee84ed039209dc20e883d0d2209d241ec48f0dee1c1c67b883d09f910764758f8f19bd09de20e830b106e05bc7ab8276906f26044a982e312c51b6e247899312b225e41e385b71df233da17bc48f0b1e17cc7df826704c2095c17b8c9d0db620dc553892f120e249447a8a279f4a14c43a88bde906f123c64e86db02de123c7b58c0113ae1bec2d783cd0d5d1b6e4c7898512ca25547c78531079a05860b08bde8d0314bc5cf466f891e293c7e989c689bf0f347e842f78b1e17cc7df85950b3604cc80c845b08c20d4423c85dd09da072410282f7177a360c7188a1f04862a9217bcd831255057e23586ba820b057c08282f688e31bf45e342f788e20e9c26f83a708e20bdc2fa852317fe11744a289a502de29c4185866f0df63a7c37a8e0f15a90bde1d384711d4211c41d382f70acb2fdc22e83a708e22b6c4d2816f134a234c65a80ed177d0bde75082f707622fdc180c45d15b629c4121853119ee330c2b242f78d0204e622e85c30b4638b47368837055e0a0413f8ec11ff204e418082f706fd1a065fb845d1b4627d456d85b10db50e9e2388a2512622a645558a27155a17d42918bff13220e9c0498680944f24c44908aaa8d2716c416786da8b0f05bc2d88cdb1f2a096434984470b0d248612185f18a6212c42b141058ece0acc082446f88ba242a20ecec31b8d041608284710be611042f8841d08ba28dc4f88ad705c6250220ec10508e238b42dd87670be2167c28b81130fbe0b04276813703a21074237847d179a0dfc1828fe919d61bec74f845d0a7e3bf241ec531124104162f984410ece17c40828aa9144224b417182b313bd0b8e12182cf1afe0b8c301c461196d04163b382b3020a0b040e882c308e216ec2f8859f1c5a044c09b84ed083a11bc23e8bcd06fe0c145de8fe8883b16ec22085f30b3e1224301841c90570c2c4154405855e09fa0afc15f080a2aac22e905915b1101620285f50a462ffc17c83a70bea148c5ff883d08ba024c4988681132120f60498945134a1a0609b82c703a21a0217cc5230bea04cc17c80231b31101620290590e0b117437cca3b128a2adc56d82430b5e14c437c89a502de3cdc2f582cb0582074441e8f8a8df32adc2d78945147638b436d82cb1b460b040ae8115055e0a8a36dc5310afb090c6b34405951e24c45128aad0b5e416454c905108c640ec0b2816f132209fc45f82af2042278a1d3c52307860e0405b8309874e3ca217cc133198e0b0c163846d17d1057e2f8815f08ba0be4510892d1552)) (q (ReplayFast.packedGroup 6 0x23c602c80f691d700cc0988e5691a7170c78b48cb8a961cc42bd484d88d62132460c08d011e0b1a459c8b31cb91be604886f8916b22d47048cab03e236d245ac8b503da07cc65148b5992e07bc6d948b39ce6179c73a481587ae3412398c227045a1442382c0430efd1be617a80328db7032c0844645822a0aa22ecc68f04e505c62cd859902e110162d784048ab708e42ad456587560cca23bc5b1205511be15480e10b3910a62e18bb284cb03cc019426384c6099401943ed84d209ac01943d38b860f6c135859c879b0f342318ee0874f1184171430981420e02181c87908c621da06cc0d901b61672180c51f03c202840c5820c85c720547084161859e3bba09cc071084e05841338e6d1c5a222c09c85f50a460f0c7df84890b120b8c09b82c71b320b0c0ae81e30046108c23b8f3d0af50be65df879c8273058444582f9116601c40b082f902720c0421c888b08ba233a180caa91442249c79942f982c201c409c858705f210e4445846f087210a412183ed19d61bf4298864485f3222c17c86db0602370c4c7430184ce24846e1896485f3099c15783008273058417c85c300e2109c445813906063a842e183a686070c0c4984139861201c40b0813905f2170c44582670aca0e9e2138302861301c40b082f90b86109c13383a7060717cc67e42f980e20584445830305f20f4c5d4430380e205842ec888b04ce0c24181866f091e1b6c37c89210e62263a37cc48f12ca288c50c816f0b4a14c423184af1e4617a236dca1b152e3c1c78a430980e20584445826706121b6c37c845d12611b6e21385028613058403882f906111766445826702720c0c36d83d387a610ac21c88c686130c2413385d90e0a222e13390588613099c18481390db71b6c21584391182232449088988db71b6c4458921151a229621988bc9117286421988968db722d42198a848bb3176482c86f88bb326445128aad151e05bc2d7846320750be603884270a06058209cc42705f204e4498830905f23a8209cc42706120be45d4842705f2099c2c083a702721762180cfa304fd04e618482f902720ec41804139861204e22ecca17086e22922c0c8cb0bb210dc2168a6682730be413381388613099c09990570b010be62f9904682c301c421381610bea148c1e18fbf0912163c17c87df026e0b8e184838082c3058403882830db60b8c44588b39fda24b2445c66f152a241c41e88f485c7057c17146db8506058436d8070907b0b3c34d46db8db619bc691883790ea20ae21d89748e6305bc40146db8db6169421c873110fd19be2d283ed0e39161e2c38435087221722c3c9150876217a26fc4df086a10e445744df94ae10ec45d446f88ba2342214c45d1135107621a843b11650f8e013841c85c70b8c181c303085610e44304303924a10cc42f42e386060b8c24783d3951610cc45d42e385c626144eb816f18490c0e2158439118e21dc7a8888a85c716a42198c1710e90586038828305c60c0c2478161122625444788903059e09642d8879d0e9e1cb41f1893082c305840af858686df0dac2f2416182c2234c1e9845d09bd058618181330fbe095c0b08cb909bd0b8e171828300e20dbc496842902be3fb2214c2e300e20a0c1b7892d127210a448f436f884e266c0af836f08ba11ba1b7c8e311ea096441e42e38be60a0c038842705c6057c1b7866f11d62942337c4270be6057c513816f175d0dbe2f986db193a20ac41e825704b226e449089e085c70a0c038866f130e19bc2f9842706de095c7a18837085226644ab82e312cd0dbe337905912e611741b78429086e23024b9c45d12e5264e214843710ed25ce4bc8429132519be2f984270db619bc12b8f43105519be36d9059193a19bc4c7892112c919be247866f12e60f342188f711111266e4cd8915124a10c442f4987930e231c21488ae952b14c4497499b93362184214885c933710dc2168916930f10dc2168a6292e728644908a8c91972a3c45f843114b51766458842911950a0e13085d90502070c14148d395322adc21688d292c3270c45081031459049619f81248f4f00043c543d183a20f42399c13308b5176609a87de8a6b157c2ec45038be63402202c5ad15850c0e5038a4d059e0c0a1e9c973136a23c44cd8961152a26921e8c3510a050c0e4a789b3140e2bb46998a4c859b05940e74171860638a2082c2f30669034e24784fc80e30414069826104ce01c40b88ab304ee1174553427788ba2632038c07101a6099c1308257020a09dc1e8845d05990f467a1845d091e23e42d58d7507ce1c721afc45d13e50b3624789590b563a6c38e873907ce1cb213bc0d302e204120b4c1031ae101c606981050b1e297412b826104ce2b540b8807102d224ba0b8c5c702be0d7a0b4c9871e86123c4c787a90f4e255412185ab1d363a8c38e85f90e721cfc3a1817102d21cb430586ab07a20f4c399856305be17ec1d983b50a6a0b3431640d384ee04140698bc709620be42024bc7925a169425887311319034e13b810501a60be45e3845d0b4a173439c86fd19ee24625e3c0d308ba041413b80d305f212c42d2902f0b4a173439c86fd19ee25e2069c277020a12c406985a50b9a1ce439b87131d3e383c69540d3820a123c06981050b4a173439c87370e263a7c7078d26930f261c68689d895ab25944838d0d1371) (ReplayFast.packedGroup 6 0x320c2358676821f0514030828d000e3c747958665001a0692003c0070012043a62fc32d18bd1c3604381511aad199e1088229045631bc63b8151051a10860d286471a610566642839907360e5463d8c8318fa056424f863882b311ac75e410d98d2051c641813f18d613041fb81511902043463b822b18e608e464285bf017202d40588b0f08420cb46c18f7718fa13ec3868c6d02b200cc07184d8821b08440a2828d034a199c75c810d1cdd360e26081d1016a02c458784f70a9e127c703870d17ba167463682631f0d34462608c810422014402d8b9918da183c062834d1b06184c7828fb118e208bc6888c6e9f6331b42608fb1035631ba7d8c14f0436067a7d2c11318d13d9e1fb84011f61382e20d8c829a7f157c12541c1838231b25eac343068a31fc23a8c808543053410a80c7075e0ea46418c7d01120e2c0328f971f4a1b0478d8ef71e3a06740a38143050e31a47f38c6a83633e5c0328c73018e00ec03c86130d723c140d88c6f042a05347c4819d190a0a1c1d783a9190631f45ea8bf7028e050c1fb8c69209a31aa0d8cf9718e6031c01d80790c3a1b5430986b9070e3d9c26081b1190a0ebc1d48c8318fa02245fb83f7080231a47058d05054231ac63b81411a7d3d9e1c380c71eb631f41d48f6719093ec608b8c689f4b2fdc1fb8fa519c631a27d2c3fd080232047d1c4791905338e67181149f3b031403c41c7838e31d27cbc34306762e643188c789f2b07b4125429d853a31d214cc29918e936b60438dac9f273e247b84f8f898e0e6478d8665064a3e3600880469f13031c11183430ec91c360f6870c9f030da463c4f7788a63af27b8cb990383070463a4f6198d2183c7b04c259a9631d20d8cc730432031c1a1876518de30940d88c74984b31cc1a1838b018e31b401d80790c3a1b546124f6f837231d2737c07f1731352e08980dd023231ac0a0851718ed322e0238c7a990f073463a4c5f8662312620d85e7190510967b7842483e307c462483431cdd07c619d833f18bd07be0f781f103da322a0f7cc8703de352a7b5c3d7203534fe10b8c18996b031469f8cb49d8f3b1c5c84f3d9e7a08327b2c0551c213d5e17a831698cb127c6324f5587e20cf44534ee58b5e3b927a6c01b00620c5a7a5c0591f013d0e048808f1f613cf600b80291e79363e6c7876c9e7b094c0ca4cef83e207bc6774f379f7a144a78cc39118313c5e047808d1f81206641d845d10311fe6047808d0ff11c9e3938f650f093c3e81b8fd70701304e6098cea99b30e141c0830506a23362783c08f01223eca77ec18704113be681e84cd02ca065c0e74ee186862d1276dc19709993b26065814702113b1e1a18b889d8703140618b649d8316ac750cf0f19ad2cce2c1827287ab0fbc1ea482b80f60fe67b68bf687ab167c2d183d510ea20ac4c843d587aa167c45f85a1116e178c7998dc30e721d0c42f86fd0d56028444b82e50476083c105816503c2300426f43d581d2163c08e812107f2012c57e8af307aa04dc14d82c287f3167c2d1813d07f20a1c59943f9827a3a840e68af315de06e40e181c907f22bdc57a8afb15fe36842834ea195fa2c640e581c503762d7c5a0874916a12cce15b8fe716650f562cf85a3056e2bf2009c3d5002539d61a5834d16f939ce111821516d139b60a68e5d842a067a716c1c315f938ae0a286da944f03145134e118b423dca705c113005a06ba704c5c10559381e28f8df3893e144221fc4930a5e10fa6e6c23b0e0d372e2078eb49b8f030c7894429885200ca6dac3630ec1008e01880290046006c73c4db399ee10d46094da78a6213fa6d1c38f1849368633186210cd136761e1837c9b23023c1198f308ecb0e643b246e5817a01e2204c39f066d0a4e34c86e5052616142044d8f9ac6332a17fc2ff0acd360e01d80769ac303440844d5b84421b1a695c03700ed349e1a884549923021c0428c908d07021c10981ed0d05348e2608d11829a067a686c6b70c51341e28f884a82e305c41604d0581ba045267ec04d01ed338e00c807e99bf0e9417d83388017002c008873c97bb146c5ee4cc380c2018c14a4cc18096073a65cc0d7022d32de0768d60996b0e241dc4cab80b606522f4c5a70a7e17a2378c469025e19443784ca98ac2330c2564549995215242874ca38596065c1524c9d8e021d4a64bc8111e4640f255bc0c7071a1a0a383c48f0dee1c1c55b84ae97972f2c27e4c25818e3d9a60cc05f1ea9240e097890300ed305e047822f01752fde1c882ed06452f7624c8510859b08ec1664bcd9bd20a3471b4bc7818601e25dfc49f154d2ece13382a8975f04cc2cd82c28337066c2664747873205343a342ff85fe172a5d4c06b00d216642c882a895ab0abc75b4ac39806131c61947bd87161ef255bcf8b02ca07441044ab3954e078467f4aa78a3e401a300c14d0c02141a0bdc5ad02f52a660508fe4952b035c08a4a8f845a3e4a542c21b1f1929462638bdd1e32068a3a3c4c70e8e011a513c349007a01da50dc6670c3201d4001819e9337110c5b949878a5617924b9d00d0b95255e68e8c39023635c24a8c08b01220e0a49cc08d0122116a493c1110842159420f442987da10a2073c5930b2a039a00fc08d011e02c47e6801e924312740c181a904d2058a489c49d030606a40b149038ca21852202c5a50809))) (q (q (ReplayFast.packedGroup 6 0x321c5cc856d0746023c1198d911f8e01b40008c6918f6120c640860f07fa01f47b68bf718fa15dc2608369064d038e03584d7182e06cc2aa8c7118da13dc0ea40dd85e611ea054c007014f0fdc08a40a5800e00a400b802b012231f41c88c7b09aa34f2003c007026231aa005c4c71ff6002c1954007800e0294639400781c632140108027045a0a7405d80e3190a02a4634813f010a001c63d8061014e0e1c1d483af074618d463e8c8318fe1b0c17684011f2e0c8a052c0dd1b0602940108027070e02ea06ecd8301c632147b78c6f015204ac0738c69027e001c63d80a7019202e411c823318ee31c406e80a5025e0e5c1c58445190631fc23983db1e59038e7b78c6f015231a409f800718f6029c263839901ca042c6398d8301c60a340848c76821703940038c7b1ede31bc26380a918d2089c1158c7118ee0544333828d08420ff40718c8319023ddc23a8c7e81cb001c63d8f6f18de131c0548c690192008401380e51eee02ec63f83a1073a320c3938c7c81cb001c63d83991ede31bc26380a918d204fc0428061014e18cc31a8ef70d86038c0728c730382011c5cc801100060cac081872481cb02a46348f6f18de31d40038c7b073204fc053808500c218cc77b84c7037a351463640e3800e31ec1cc80a918d204fc05380851ede31bc2638734814b02a46348085027e032405380611e05001e085821b015231a40178b0f000e051c09f8c8318d60eac07180e509b1001e0548c69000e0a3463b80a7021613040528109050e0b72084c22b046231cc6388d831b5902966ab8387000e0a1c0548c690042009c01680a50c1e317c64283e518de0a347ae8c76814b02940558387021613040548c69014e0324017833107ee0874084429998ee2fa4638422f9d72186403d410b805e042c19941ab8aba157c36b8c848217001c14380a918d200bc01680b9035e31bc1468c7718ea145c19a4007815231a405380c9005e001c1c383ab074a0e7c6418c7d18fe051c0448f771e560fdc19a80070756320c0548c69070e051c1cf8c7f1eee029c1d28c7d011201843198ef70982136c0d18c6e800f355c0038c7f090606ac6398d83005e0ccc260833107b63aec05480a7083e183c085821d9d72286c10dc4db18dd001e6438b99000e06ac6394007805e0cc40038c83081e3204054810b1d72183c1a686190439001e7bb802f0666130419883db07ee02a463480a701922c3c0a3838d1e5602140038c6b18de038c10d421d9b0601f20dac1b500f1071e5e381b580060672085c0a918d203241fb840f0c1e042a0d5c0a918d2032401781c7045208ac1138c6f18ee31c4198833307ee130468786470ae105061d583a51906113c63e40dd8ca619940a8828d033902a60548141190a08cc11c80dd01be0b220a0c0a9035631cc113822918e231bc0a08663036a13046c441b58282198c05481ab18e608a4637822718e2054464580a9017200bc199414181ba31ac05481ab18e6089c638822918de05440a080b9014e03240178f1f0ca2076409784f709f611141b38c7c835706d46378c871732017c06e8c6b015208d463b822f18e2360c06481ab053208720dacd83036a320c1cd83388383360c2638df703810ce60a0806301ba31ac04280a71e3a3c6c3198ef7067231ec26380470e6a0044143832b07ee046219cc0a90172038406f802f161e1362111c62b1832130401e8ebc836b00bc0da838f073231fc63d841b1d5506d66c18d570282018c06e8c6b010a029c78e80a9017200bc0da8c7b098e3e3c39a8345050e18f464041b588360cc20a0c0a90172037463580e101be029c0178021004e028c0a18141190631dc2118c870ef608d46428b9918e631bc0da8c7b0eca3e241a2833f18fe320463c841306d2116c23941b5961e106c2688338815f3f6c33140a9804e008405d80a9190e2e6406186768153088c63b80a918ea0a6c6a540a9870e06d4637806301ba31ac04280a7003202bc3198f1d0caa3bdc78d80a9190a0d641d2839d18f631fc2638f8d0e2e39ba1acc0dd18d602140538387036a31bc03180af0caa02a46428f1d1e36032400c8c7d0f0a320c1d583a118f631fc2638f5b1cdd02a606483af075202a4641429d8042009c7bb80bb074631fa14cc0df01ba0e6c1cc8395190631ec63e8ebf19bd088e06e82cb01be0b0a0dac29d0369086e26e84e10b3906d607080df005a06d40d741c7804e008405d41b5961e04642df84d30b39029e10881c7190a00b405381b509ae06ba0dac0a7036a31cc10b8298838f1bbc05340ad8a3a3fc2054c78518f9029e1088021004e02ec6378223190a0ea463e83ad18f60bb41d78c830042086c638821518e6088463b80ad0152029c064802f0032009c71482bd18d6113c3c286530cb21b341ac84f70a1231b40a685fd0076071a7dcc1491a960a6c63b46f38de619aa210c2230802131c2104225871e089478e4fb189aa412a798c22d1e613e1e00e807e9eef03146ab4ebd9d5a31e2703c33b1f71071e0e38b989b07030c6ab4299853231da193c32718f1355e6438b989a6310542214c5f87320e6c1ca8c7b1906372c63e46ef84321bba0dac1b518e91bbe0db8c728cef31cc2a2c1c918e90696642855f071e031c260821101720fdc62f8c6900c205140878c6f045e13746388be50dde151427d85e718fa) (ReplayFast.packedGroup 6 0x321c5cc80a71fea31e2055c0a518fe002c63d806d190e2e6433b8f6f18de360c0558c7717d231c405784c11b123c1430980e3082a32040e38f9e81c7321c5cc8f6f18de029463f800b18f601b40558c7717d231c405784c11b123c1430980a718f20034634813f028e31ac641808d082e103c05d8d11021902be0558c77001a029463f800b18f6321c5cc8677015e31a40a38c83081e320475681aa815f029463f807d001631ec7b78c6f0cee360c6438b99082a32041a681c1020d02ae006800b18f605140a481b4801b029463f807d001631ec03686771ede31bc10a8c871732360c00380af18e2003463c803d0692029c60c8613011200247828c7d033a0e941438be9015631da006c0af18e2023c0528c7f00fa002c63d806d0cee3dbc6378215190e2e646c1805f05e6003478e808918fa0e945f480bb18ee08cc07181a51d69038e0058c7b011231f41d28eac801b02bc638808f014a31fc0058c7b00da19dc006833317d202ec1988c7704660692006c665190e2e6402f86771b0601f47b78c6f042a002c63d83a518fa02243168651017202bc63880e318ee0b7414382bd033a31ac0068141025d038e0058c7b0756320c1d685e7190902be0528c7f00fa002c63d86771ede31bc10a8c871732360c02f808702a236b45f28f1d098219d430b80a718f20bcc81b8d3b18fa321427d81d8814f00f41a48f9c814b038c0058c7b073e01b46438b990cee3dbc6378d8301ce029c5f48c71015e13047578c79007a029436586170cca01d407f8ef0814b002c63d839f015e130419982e7014a31f4642806d01ce029c5f48c7109f601f41aa40af814a31f4642800b18f60e7c03680e7014e2fa463884fb1ede31bc0a88677042a02bc6c440e7814a31f4044800b18f60e7c03e806d0cee3dbc63782151b06039c6d681090531039e33b8f6f18de08546c180a518fa02246438b9900fa002c63d839f0446130407384831901042603e86771ede31bc10a8d83000e1cd414380ab851a3e92053cc77029211f464140a5801631ec81b84c1190a029463b800b18f63ad403e86771b063dbc637821507ee043c6248c68814b002c63d82fb073e01f40368c87173219dc7b78c6f1b062fa46388eab206e13041b48d890e1a31e4782803d0c262f1c1a58c81082a372c6348147190501f60058c7b00fa02946428395021502960058c7b00da01f4642839518fa0e1c33b8f6f18de08546c18c871732029c055810918ee2fa40ac8eb480fb01f464186771ede31bc10a8d83190e2e6405380ab021231dc0058c7b00da029421140ab8156320c1c6831c8157317c642800b1f6231ea054c4d51769029e0058c7b000e045420d8c8300fb0e341cd822718fd002e003807d0156002a03ec00701520a1c7d280a7190e2e6433b8f6f18de085403e8c7f0472360c2b9814717aa320a07fc287000e03fc7d240a9814e01f463f8c87173219dc6c18f6f18de085411c80e3190a15cc19f8c7901520a5c52884f8852f001c1fb8101052d02a67b78c6f00fa31fc11c8c87173219dc10a81a31e0a184c33586c3014e360c2b983451902001c03a800506560fdc08a8c69028e3e8a053c007001702a4053800a8473131c113400b80160e4411c8c7c801701f463f86771ede31bc10a8d830016089a11cc07d18fe321c5cc8239067e3e0211cc07d18fe19dc7b78c6f042a321c5cc8d830eca089a054c07d18fe02a4113c0e3190902a66438b990cee3dbc6378c6900fa31fc10a8d830eca0e6400583450802320423a8c8280fb0c6433b8f6f18de08546438b991b063e240548343071632142b984c1044e31c40478233017601a463482390eba017c3638f1d183218bc3098665000601f4081819c8473051414f8c76844f3dbc6378c87173219dc10a838b1b060d0c2b984c11f12321418c80a9000e05441138c7704720a7414f8c691f8e0234635814319063d3c2ad81c109ee19c40ec429f961e051c64186d70ad615a42f2429d9ede31bc0a880870716321c5cc83430cee08546c1805f000e1b1c78e862f0c2619941fb807d033a040c14b42279ede31bc0a880870716321c5cc83430cee08546c1805f000e089c78e862f0cca0fdc0ce828d052f045463442278716321c5cc83430cee3dbc6378215000e05146348227033a19ac7828613178e001408a83f71fb9089e0a28c69050e309210dc21b18e908761098f9484373ee40a38c6883ab0d0c7ce41bd869232d41758f9d0a5e184c3568354836b382c63441b187160cec7b440a998f631bc0548c6d036232147c48d56815308540328f77070e001c7c98c8507520ebc63e8c8301120bb47cb80a90c661b1c78e8ef70c263c6c1918f67050e06d47b840a9800e051c6348c8701522e645fb86c10d863bdc30e81bd036906c611d80b9054206c45cc41c7884e001c3078f2f18e9070610a8d83000e185c332807d038e183c0dec287022506ae63c803d069a06ac65a810ba06e31f2084cc69028a3d82073c345069631ec7578c7881cb126425f40e38a8a31cc63a84831902360c2b683a301ca042463886130cda039c637823701c504266438b990746001c5878427021201f403c860f006a00f401d811318f231b414f8297097a3e42084c34b068a31e463d84d51d59039e0038f051b123bc42608287022631a41468c770472155427b8a8481cb)) (q (ReplayFast.packedGroup 6 0x4a65fc80c302510ece29983b30ac1191e01780210ae61eac56a463d8bbe122231ac635195e031c6524635817e030470b462f94de117452c462b9736296a312c0830112324a214ce7d0abe389a1efc8d308510f761ef83dd006515a62b4839c8c37172c39c871304ee07b427f443f8b4e10fa30cc07909f200e4003460f83c23d1a1f2c11b07c9180621588a48bf3023c3ad45d79dda3ffc72d436586ca15da2dfccef000d160671487de8aef11b422c40479cb236fc7298e47008e37a22b9c2af1dbd15c629681c68ad70b847a48f328ad3153c7f8455580b63eb20c4c085089e0e4c376417f82fe0624019454b85c21a94353868d0e7640422a4c2b317e115167178ed2877316b41dc453d8a321522038c4ab00e114ee1c88dd88a2f0e2c70345098a562ffa281c5231b3913ee05e8d2a89f300dc372401f8056007a270c083192113761368e7688df09ac23744d98b52353226bc0bf19c9007e00b801e89471464465449186ce1602238c269094510b675a84bb0701108609f8d6083ab01840a28632808f011c2108cb0808f05340238f050c2601040ea8c391b42072c70c4421829a011c33586c3098e06c471f842106e2393a210c14d008e19ac36184c71eb6012c61c41f18b26175a0a0c14103e20d141a0833d188d05060a0842106960d1c62844219cd20d346214141828239aa20ecda51c89101e11f85390ac50ed611d83b10acd048e08181228653168462d430d81d240c212ec52d05c5040612e89b3020211e443f83290b7a16ec2dc830d12b90ca6080847904ba26cc2f985dd12de21fc2308421136213b427882b3135a26a44bf895d061a145c1028bd31b0a14dc1d683411ccd0c364bf89ad0202265c18690491f750c3608a80df01c2265c2d7898d132e0c34194811904ba140c4d94329878e03e40808461084226c4213863d080e3a2437389ad0eaa2f12186c1191352265c12e89b3020226341e380f90b3e11842de887f0b3a10b424584070dc625fc37e881e84ef0ca42e5425d820211843a582cb131a09744b7826717a5097622e9025134105d629b869a820304042f989b30b4a25bc21089b10f5e1ec413b897f08e226a443f843b1e663a342fc87390e7e1cdc3a1823b048608fc12386fd0c161a5435585610a761074316865d076a05d4148873d1bee124475241758b06097475284ad061a05d21dac5f313663ccc3a186ab083a26b44ae81ad11da25fc2f989b3087617843d88735076a02847a0441d92de0b4c17043b58bbe17846f385751bd109de23889a9084226c44bf83b5076604042f989b312de3ccc39f87430e021aac20e82770a7a157c16f89ad0f620b2c1698bd3059e179c65f8735035a07246ee4277884226c42f989b31e661cfc380841d135a182c1da83b312de1ebc3d885630d360b8c11f82cb05a62f4c0d682670586382468283f704ee1bb220ec5a50a6e025419d841c88e3108408085f3136617844d8847109ce062c4d685371bf608ec79f4471884204042f989b312de26c447682431bf614dc2384139895604e2238c4e713590bde29b85ad0731040617b898c81fb040407e8f0085ef21fc17b8471132d0bde21089b112de0bdc4d9859f130e135c29381391351135e2cf85e485ef3a743a186ab051e23b42958cc705ed134e1658d0882d310cc0b4442189e626cc21085f519f626342e3844308e311740af89a0884313cc4d98421131a10ac4cb846b05ed108627989b31dba1ce437e84ef09d626a44bf89ad091a12b4185898c883b12342654141828239f220bc41715d614fc57644178a6214dc57443e58106017c05e8e988773124c29f84cc875b12345e28c9d0f310e86298847119d50e7628a850f046615621cccc670ac1045e29b811686cf0d9c217841c86cf0d9c2198439149d0d9e453842b11510a8602c831683df0a840f78c8882c7079c0b143598266366219ccca7102108d60e78235035d0ac61588fd4866729ec37d43278a6e37ea072c51b01c90c8e246874f0ea21bf437f8ef8863b0e2c1dc431980860c3c6868096861305bc37e868d166612ba173c69b188102961ca80a48593016461583168543024c0f78d4903e6357214fc0591f210a7602a8f90853314c47c5429787262e7211ccfdf0669089e2fa9038844714541b8820c8437146428f8254838f147470641c18a3e078410641bd8a4a06245f541b581ea40ca0d5ccd71db22f7a0d2c54b1f6d048e2e781230c9a1d020d1c18715a905666b78d1b023630da0a8c95702a2334c0908bce82a3047c08e8bb8828307c41a48c52822f1234654410f8a5e1582086c52d17b9042e18283511531042612c8cb70e723a72083c51f03c2145207fc3631f9d039e295830881c716642c882a4815f0e340a486c68157032c1468600800b0e34060844f025e196432a86cd0c4a0d4c0028096814b0bac5f9407d840a15641d48514801b022c04f88ea80170d740564007801631ec00680070756086c6414007801631ec33b8f6f18de00340038c69028a31dc09f8c6b011a01b40a38c83084632140528c7f0abe2fa463882151b0602bc30d86891f2a31d40e18c6c800f02ac0528c7f00fa002c63d806d0cee3dbc6378215190e2e640038117050e02bc3098f051de206740d18c71000613040478cdf192a02ec63e8c79046606f464240af8156029463f800b18f6) (ReplayFast.packedGroup 6 0x28ca462c43b086a22da3ffc45d13d90f6e1ed87fe915314fc77748a5831e2b5243fc2671c1d207e0c881830065207666a84611a4d036e06d88f0901b048c2b943d38b4212641e947ff8b86249a1e0c3c101751ff676780d888671ff4544843311711ff621c842b11891fee12987868fef402420647f584a6078466647f385b602ea14dc25f0536045406b8280853b0df414e83808fdf10e421a88728fbb329c2f547d3859610323e3c46f0c891efe5ef8bad158d1ee61e182cd01ce380402d8f568f5f07446d3477b92ea11744bc476b8e6e3a7c39c871305321dac3ce476d977e090c48d476582ca19da32bc77b0cae1d943d781330b563ccc39c87130eda28544b18dc3120a1ee41658429058a0d440e881e11ffa284a3dccf330e6e3a7c34d88110f3a14b45088bbf14251db639b8e9f02661db423090190b361f7a3d7c7af0f630b3c2b5477b84c240543b2877b0f5f283422e8a088ef73ccc31787371d3e2f7c29682cf0e861aac2d587930f3a1dec5358a6d177e1dd448c477b8e861aac563823b08ba1dec3d5c1870599195e3b28a0f14a60b3c53b845d14d2057c52f842b02c2195c29884611b6a29d23b2c9cd13a61d943d588f30f5e370c4a947ab8b4a1eac3d789531b6209dc0b284d28f5f04cc13087de8f5714b429b8531139e2efc4e847a788ba1bb23d2c80d0201195629886548f17271c21c88868ef7296450489150eeb090c5634765938e11744e5454f8a9a153c05d46a98d523fc21dac3b51c011d7666b875b82ca17e23aac74302ca1d1e35585f9982a0b32000c0010bf10f7e00083de82ff00040bf458180021602128c00104a1069600081a4801b0004006473d80023cc239ac00120251c9e0008bb68e4b000473c4171800205c238bc00111d51be600086f884c70004131470d8002413a1f6c00107d91bde0008e288ddf000472b46e780022fa2372c0010ef5093e000824e8daf00047fb44238002108a05dc001017500ce00080328d9b167c35d46c789da22b2153cd05054d1b061918aa68d77261c7af81388d533ad427146818476333233fc67f0dee3a4425781d10916144233bc52b0142083232ac60b1b9a158a299c001204e406c1b18519057a108c28944c583c233fc0834429975e1cca1eec59b0e6503fe07f82bd204d03fe28e836301fe144c24f86d6864b1c847714323800239ea17fc00113e10bc614786a91dc504360e8810c85cf147c2f2426580021d7c80c81df07b9097629383848247000407a826480db0cfc6f8406b89261a02034c4330245019e2978ee2802b3c143098bc6800301a42d18a5d00ce0054000806b0fee01a415a87ff084e1f1c15787b91d361cdc74f87930ff901a603580150002019c03682b700d21f4c221845d0b861fcc2358ce880db176c00a406b80020bc400082e70fde13ac3fe806d00d60974296853118c6127c3fd42e780ce0fdc2e3844284bb171c033842700021f1c035806905ce058416587b904ce3822033c01500021f1c19186bb03921ff43fb81c305e2019c1d8825d0fde16a417f82430ca90976000825d05e313b43ff406780020c8c192806708521fbc12ec06d00d20bc4262846104b910a60358069103a0bc4230874b05961f746af87be864b139c3fb406780ce00542d485cb0e861aac0e48001187e070c33b87870f15019e00a85a90b961ce437e81c906460004036806b00ce1dd43fa843318021c74360853308520ba419287470d863034702861d014d1b062e587430d5619dc2e587390e2600043fa878b0e3a042c06946bb8646000427587f68c13072416643238c120c8c00a800118821fd415a82b30392070c3d287b904b236340b78655859a1e2a304c32309e23102191c6090caa005400085a70b961d0c35581c90cee0c8c3c54677851e1f1a304c609000213bc3fa465580021ff2304c6770c12195400a82af0f8e33cc39b8e9f00022f7c3dc46098c1200043fe87a51b861e2c1e18e008cab005467987750e6e3a7c15787c700021ee43e984390caa040c3f782f108c21db233bc4ab0b8e13042ae84f48cab01b403580690caa3562336c5a70cd919d612982cc8cdb14bc13b46679d3e1e4a269c23b05990c8e0e182cd81420a36295820e83e314a442540a3814601da05acbcd1ae100861309024802b00541918c410f8e1dd400087d3087200843dc8e9b059a1d0c3d286ab0b4602d43d3828f14ba1ff205ac5a3060a14ac012ceb31c010086035806909a60a8a00ac021064602d4034806b03e231040368025002a1dd43e9831708720a3471f4021864602d43ba806900d607c4036806700420544146c4791a51008605a8021002a03dc0c78fd4816b000405a87f50cce0c8c62080010f721f1c03480670eea05442d5806b004200543e980f7087219b42e68d711bd21d0c1468bb08cdb01ac033823b031e073a333c323000211e43e9844308ba1aec3f942cd8b56173439c868d00d6019c12c8273059a2fe205ac4ab00021ee405a806b00d2009400a83171bc235ac14682dd1c650c8e191806900d607c45d48d64864713cc2788cbb0f8e019c2d880010ffa1fd43338bdf0ea6182c2b1823b09da0c8c3fb466780da01ac29685370a621fdc63287fa8cb3123418f84ad20061e6232ac4c71af50976036806b04ba318a329c0591dfd19460f09023058a16641338f0b154d))))) (q (q (q (ReplayFast.packedGroup 6 0x49c2e382b71d36173474d873f0e0218940b48206824f3a6c39c868d1dae3e9c1f48161024d0f3e74d873f0c161ce434685ab079e124c49a8d7507d23b5a145c24900123a6c3a186ab031617e2004c5c7049206f40348e9b0e721a342d584f50cae36cc12584df19ae002476b424b837a171c3aa84f4837b12c40cdc5c708860adc5b98a5c8333171c22182b709de2dcc0de8fa11c023d5c073406984923a6c3a186ab0e7e182c2e384430516044434281990336040c0b481c3039a07240dc84f5049601a432f8aa5051e24aa32fc493177a1362034ca5500d22962125c27103d614a477e81d10232353c6b48d5917b2053410a87830186196c32f8f050d0e067c21f824a8d0b12c414546718a7e1362219c1870ce90a2e12485c7056e0a2c44b8e9b0e7e182c2d586850ce2139c219849300ce14bc48a8d4d124919c603886708d0b171c15b828b112e3a6c39f87010b561a14273818b032e10ce219898a912f171c22188bd02d22a32342c5c7056e3a6c39c87130dfa1dd4338428b89de171c15b828b0ce3171c22188b702d22a1a2a0c9eb13ce019c47b44cf851e23ea14ac5cf0e721c4c751848f1826370c0b2830507a223d2145ce9b0e721c4c2d5828a83332a345448067087e19b40cc892485173a8c2478c13060a0a54038419b917222f4033843f0cda217c0ccc1d104761a12093c8dd1cc22202034c1031d361d04326873f0c161c042d584930336019c21f852f021e13340cc81d30ce201a4093861700723e72124ce250b921ce437e8249137226dc67b89bf09ce26dc4dd8e250b921cfc38089c100d613bc4e242498b8e38942e4873908861bf41248111056e13ac2738657051605a450c8cf714510a2e44b8cf7113909262e38e250b921ce4221873f0c161c0437e828b141628645158cf7092628a44d68271031e13bc517810f0a5e09242658dbf068607345fd428b9c4a172439b86e10e7e1c042a08897113e22541e3849300ba0c7c267828b0aa5150671285c90e6e1ce42a085c708861d0432686e10e7e1c0436c810302d2070c4d784f5095626c41e385531366284409280e92065049609283f4936709c471285c90e7e182c380831f142a09248198cb91a9d26c650f8a2300d628224d7c4ef0b921cdc74f87390e261bf44d783c71362284467b8a3c9363017412b8e0e935f287450f8a09091e14fc6a645418b8e110c15b8169112e227c43883c70a8126b644c88ed12cd1a160c38f7a8493124c0cd843f0a5e19b4087814f0c36031c124868502ed05a608c8168935314dc72c48239046172234ac48f0d2915062498d388643124c2a083210995066e2498543033526860cb89d28d2b1a546754981860a0f424b7c5371dc525262e4873f0c16263249ac8e100ce2602103c60b0e02266403382068b9b1cdc74f85cd135d24160389033031e2b721e7c76312fa22b453087390d1a1cdc66b83cf1dad23be0b288e58412083c7498cc0918f1d740804625910201ac43b420791ca01ac4774197892610fc297866d03a2133411d8207032e3302132cc9904c916de042862481fb018407e40ab80c602aa149c5b7052505c671781708de3050c37844dd80521372002c14300091c96717872480d716cc0354755822213ac27388c704b2173c39c890511861d5450e8cb71139241612c85cf0e721d54465ca21196e2282463c5cf0e721c4c37e81010eea137a461c5cf10471ce438986fd0eeb123c675876b98021a56182829582ca0f42075c9f91b8623fa004c4c100121d0c35587371d3e1ce433d80eb052a0f3c24a88d8879f011434a8259198625ba14ad035108103ae1478abc8013219449a80450e6e1a5412c8cc30e721c4c0758103079e0a54004900f1a8a05540bc43d18cee0f4454c46018202173c39c868d0dfa3154411827502ca27e4502858300e212b41828c270599137e4ad89ab02c225aa154c2a9087210d444a42a9912e10ec50442a593be01a445d411182220a6e0c386091d6d044627384eb02220a6c152860100e227ec15c8a40854b0a6c0af8657054a01c47bf42a5886a10ec45e429b89be044612f85c1055e06b415282a90536097c2e082af035a0aa42d1811105ff0f643fc82fe89bf137c32b88c30b4a17243ba876b00e227e23b5c73f0c1614c43b589bf1dc623ea205c5e70815230e2d2842f0876230c463876b1e65137e32b84df0eea01c4475477580e23b743a186ab119625243ba8a3e89bf10d421d858709be225c44482430b4a24124cbc99711e9232e41881610596232c50e49979d4e26e24c6c5311dc5042608489aa92ff29043aa89aa92df03ac1e7449591ae3bd444e43cf8d2a040c6048295029a08840cf86630bf612541e786ae82c314c40b045cd82023bd44b64433917209643b185ab0866323441185cd008a1ce439b869519862a24075810318120a540a68221033e198c2fd8495079e1cb24aecae315be255e29f81608c0318045468439119104264fd8a9f11b2042455e4953911e0b3c44e45578746155a454c13100651ffe45489a6837b02740de4285816e1162140c7ff13b509fe2d3895284c70984707412381ea06340c0812281eb09fc14280f504c5048e09182630501254e2d485ab13cd249e2d285ea920b0b3c5638d630f391d5674d8755191923b62d5825918b123ae4ed845d02be27b2465c45d0042) (q (ReplayFast.packedGroup 6 0x27cc29789ee81d713bc004802100d6173c39c86fd033206d467b88ea80d7171c15b80210b9e1ce4389806900d6062c29484e711ca08ec2f88a010cee124c29f8e9680d7002401088c311d501a612984ef0f710086092802100d216ac2e487371d3e0024035811102d205b40af845d0f262b42035c153024a008403485ab0b921cdc74f87390d1a04040358cdb01fa139c0b48fa701d5054e0a98161024905b60af8b9e82d32aa43c98aa282c3061c2d585c90e8e1d0a0a9c125004216ac2e487430d561ce434688c6824b01a40108a4b0fc61f8445085ab0b921cdc74f873f0c1600241fb8125022229145108bc310222f146e88dfb05aa0b5c063838d0f4d049608088ed144101a625880690b5600842e487390d1a04040358cdb01fa1684087c521205901ae4348fa7125901a612987ab0b5600842e487390d1a171c0808cd702ca13ac0344021857216ac2e487371d3e1ce438980090042044402e8263143d0176130815f08ba383c51a402180ba0084004806b09ce16ac2e487371d3e1cfc30587390d1a043c0af8124821f241c51187cb12ca287c2f888311c260b5c122825904e6175c087838d0d05049622e89691f4e226a084c4e7143d01ae2e382b70b5601742e487371d3e1cfc38080210012062c29484e711ca08ec03585f1148e04247548d768213117451c406b9446065c50f405d89de0086035812500ba0084084811102d904262d585c90e721a3426f8fa702c22362035c5ab00d6044402e85c90e721cdc3a187131d3e1aac08485f50a460f0c3df410984c628f202ec05d00e101ae02e81250b56172439c868d00e20ae40a9405d80ba01ac084811102d205b60b0895c82d310cc084c06b00ba3a6c39b8e9f0e721a3409281690b8e0adc275810882d325fc26f8fa709290176092806b004305a40888a3d0b56172439b8e9f0e7e1c0429f83b917920b2c1448021191e01720b4c5ab0b921ce43468153913a3e9c4b54069856e01a2092c1250222054c0b6816902a601c20b6c0711439054e092811102a601ac0b4c9571535054e0c385ab143a123c2e487390dfa1c4c094c98119d504962d585c90e721d0c34686ab024a332c50e890719b62592092c5ab0b921d0c35587390d1a0494035875d131104962d585c90e721c4c37e87751439042603481651d820b3c3ff406b8b56208a034c2530a4a2392004c00900d2044403589c3112227a44ff8e9d0e7e182c084828b11fe25bc2778a04821306f4034406b80d2044413f80090b921cdc74f81290212054c0348129022209fc00485c90e6e1b8474f816d02f2049446d84ef00d504961e3818f04fe17243a0864d0e6e1b8439c86d90b8e040c2a9844302d213bc0e4819b063e049407489048337247c53f9033048632e46b44179822225845228553063e284a0b6ca21154613bc0b6415380d204a4088827f0012172439b8e9f02a604265608a2d09de04220a9c00900d2044413f85c90e6e3a7c094818f02f2171c22184ef02a6237c450879311b5054e1e381eb0b921cdc37082710206154c0b481c9039a06e408c8bd91a9e35a46ac80c3007608540a987830cb619747828615033e0c7c03c4179951640cc07482a482db1e4c554412980d20444004824b02da04a413f85c902f21cdc37081030aa601c456e831f14e905e60388aba82db01c454e4129915e236c46b830b012904263c98ac481d7236c035c79311bd01a6004810100d201ac07589df112227a407685a9078e3ce4774860d0a4e095c18281331cbe3662075c009020201ac03485c7056e16ac12c85c90e721d0c34688cb0d5613bc0758fa711be0a3c43440eb8b8e110c45d8169151501ae03485a10012171c15b84e700d627fc1a78205088626a450240698012040403480eb020216ac2e487390d1a01c407eca9d1f4e235a034c009020201a403589df112203b4300406b8012173c3a186ab0e72040412c88cb0eb62f42034c009020213ac13f85c90e721b6403489df13a222444f489f901da0f1c18583f480d3171c15b84eb0a4a094c004810104b223bc5e8400984920024034811104fe172439f860b00d603f4277819b04fe172439f860b0a8204245008ba311f90426249867081fb01ac145806880d706f4034c0090b8e092415b85cf0e7e182c03484e709de09fc08481790a82066c035895f112603f46be406b8b9e1cfc380806b129223f207ec3c70b9e1d0432687370dc21cfc38087390db2257c44987c31402240407684930642136418f816702da04a41fa85430aa60c1c07e419b939e23cc03389d282f3139c13f84ef0956173c39f8701031614a40bc89eb032e279a0bcc5cf0e7e1c0413f819b0b8e110c6df81eb11ca072c0db8c391bd200ec0a681790cb63c140d087bb0926150c26c419b9342273a084c9c713ae277473f89e080d309242e787430d561ce437e800900d206640cd865719ee133c08441b580e227320ccc95513b6370c47a40698b9e1ce438986fd0b8e110c15b80090332195c0348cf712b6223c4f280ed196e16a45dd8d1d0b06059416483d080d3275c4aa89db0b520a52004c06900120444103818f0b46171c3fc8261036a40cc07480f30e6a149c25f85c5060a16741e2860c85170a2c0c786088517063c75b4207801206f608881bd024f171c27a40098b8e110c124800909ce06f4034828b079e) (ReplayFast.packedGroup 6 0x1d4c29586548a8f099c29f879d1c1e0b2c38a864b0dfe3b6a274c0f314c212344018a6709e616f4159817b14c901f60798ee514c212342748a671b86245c03e8cbd0ff513a6279807d941603cc5308a650a6e0c9448b84e9047601f42b1842d0e3e0b2c53d432586120c92274c0f314c214dc3c381650356325c4e482cb085903ce27680f28327009c4bb40f389ce064c079852d14ce195c0d685c10d360b2c141419389ce297c079852d0a8e298c2748a670b4a002434d85cb05961ce43898f8b030b074481f40f381e613ac53240f389da299c013897701e6245c2738dc314bd03ce0c2851f09ce15742768a67030a195c2e081ad01e506162768a67030a064c2738a5e83273484531418589da299c531802712ee139c52f816f122e3ccc39f852b09d619545324017802e01fa019c193030a00ca124c24900e915be10a87ba8ab330d461d844f17cd055e0ab802703290f6e1ed8bc48a430d8c8148db50b2e148203ec1e10a3e093403e85991b2912c61e185f50a4612c42bd455382de3f12240c5ab02ca3a8222fc55108be12022a8c3890e5d0c7619d831c8a9f04847e14473a02a11ca106c1dd0419150e42d88711b8622722a0cf8706690c1e2de83068a5f38643a48dbe8a070e8c2ac44a38b26128a22ac71b09c50bf68248cdf066a0bf422a44df9e8a2f12252c3c107010f3e39080930cf607ea153c267054e0b0a1d0c313062a0fb2085c3a102162f2a191c3cf1dc50bfe00385bf03e6340a0bfc2670a4a408c0f0817f05fd0ad6133900520460b6c15a817f894a04c4191817f013a07020c7c16f031d128e2cb859b0f8d0fd61fa8dd686670ccc6eb43f587ea1c0a216c26720090fd636e83f4884b3ad4216838287b73c8c6eb43d18a3a406c1b183d080af015c0ca43cf8a5a19fa1b0c26704bd0ade2c7902c834714c41e7402b802e00ac0d14269805a09a40d4864480bb137c29783c3004e171c004852f056e12ac1ed85f50a3a13ac816858f0b162dcc2518d951d26079c02e801d07960d840ca856f0a0618c40e7405d88861474816858f073216342fa8ba700ba027c787842480bb1474816858f0bea162c2518d9503ce304402e4535813e20a226fc0a109be00221edc5871b860f6a297c0090b8e14bc24f851d1992153c056863906ba14ce0f280ba8a5f12ac27a45218a3a143c0008fce8a2304c416343d187a2143a285c36100651416098824a89bf183c0df81c089b314741ae83a306f9133e09b8cdc898b131438b449582ca1252262c1e70e4912c6296819684db076c05d41078a5a2efa07fc363020e13142cb80fe82c709b40b14495a00a34d43c3447192ca370c4834433891a37121edc7ef106d0f6629b84d882c7129c0b143d7805e0f6a0c4c143031102ae02280aa81ff14cc07f8db4876b120c5b942b58a3e0784553854f00f90ac660d8dd4855f086429a4169891a05a2141c2671b520b0a12fc1a902c5088e0e8843e830315fc4c7412383c2088a088caa5151a0c7c52c40f3893e1aa2013c0f309da03cc01385a3050604441eb84710ff203cc12f85a307b22032088c0f30506097c2d18027055e0f6408888190245009e07982830b82097c1da81ad0c8a009c32340f383020ad43b38181056a0a0c12f85bd0ae60ac4079843283470c5c4a8418d8e1a0e020c0c4b105062b540c68181055e3b7c45281a304c21fe408885a30c8e048c24a813906b20a9224ac51d1ebe0c8c1e58361073a0e8c09d8cdc88df0c5425f4433836619120c7c31f02f90446088818f08650f1e2df8cec822312c408842ff834a1442093c3c71e850446141825f076a168c09385c1035a044424f846f05fe1f1a0bdcc97194605ea219cad5050510762d2880487a30ebc1ce43cf8ac20ec40cb43c78b2e24e21dac2af05050e667f387de86bf3f842f7825485ab129c19182d5011e092a1a7c0b905b905f624684cb200612ba0bbcbbd1781000e0bb800302f90b5610283230a16141405882d4845b08b412a43218a622ab2183c5f30bb90b5e05c82548553129415442d5894a092c0ad855885530d847e742a5959e117455042078b62081a14dc587126210dc43642959a8a067c10a8e3084a30944601428b823635b2144ceb506fd09fe53e855084c737a408f8d5284a3378c1a18de680fb01f4288424b8a22144c048832280db01b46058c050676301a036c06d06920d0c6f7406d80da37e2124c039006e001a103c5310731068620e81a11d0230da0dec14d1b4239720dac5af1a6d06866c9833b1861066e6aa85ca833304cc2bb80ba832f1bf43898ceb1e22034a0c3c5a50a62186a073c5a917c1016e1668ccd1c02039c0ab808f00b60bd438b417982ca36c20b6c48f0ed61c72045c525011e022c79e820a82d30f2469c405d80ba00ca0b0c0c500ed03ae128857a801300240758161111210d44434161801210ec3c580eb8f6203aa0a9c5cb0e8604963558cca81d70aa4004405d82621602010ce010df2039a004c02100ba03ac00440fd876a0b32075c15f1e7101ae3ad8db080bb0084004806b022204940758edd0e721cfc39b87130c163a7c0a9815f00ba410422e89f301fa3b8a0a9c99713c1017602e89b8824b12c403540eb853601ae010800900d603ac09285cf0e7e182c0af8153132e11744c688f882a70d7c4f04125937211740af89bc81fb))) (q (q (ReplayFast.packedGroup 6 0x120c00740cd86e2062464d40bd817a326c06881e91b0e03ec6f58143006e33e406680bd193637a400283f117da18dc31f864f0dd204bc1b68de7068e118c21e40fb817a326c1b98b5101f507a605e813f826e326a068c3711bc102f61a880d1017a04fa0c4c369001d04fe007812d88fa37aa078cde9006e33e4002807f00a23d546f040d19bd200dc67c800516a201fc0288de107e2229c1a38de706d63aca05ecc03017a37a46f2803719f2300c01c800501a2379c1a6838d009d03466f4803719f2300c01c800506da0da464d813f1bc1003e6f380c1006e33e401f8005001e3ea4601400f8c62379c01b8cf9007e00146f087050c463c6c31d800f068e37a40c483f301e1003e6f38de10e0a188c31d8f1b000a00dc67c803f012604b46f4800f07d6062407781e91bc6034414441e98e0a188c35a8f1b0c3e020c03282e90a2e06c418885f70b6605ac12d8f20831300dc67c80cb019a354c6c3876f1a0a100c6f1400f8e0a188c31d80c1007e0c6400780f0825b1c14311863b01820fc45f6800f06310346060803719f200fc2078deb00ee1d343214077806e33e400283f7082a3b246a9404f9f5e01da026ca271ea6154201bc0370276326a021c4e71ee500de0268c03006e010c6f08005026a361c0688d53152a0fdc426804f03d2379c601834d04a210546f4404f817a017c002847d09060da46f58de91bca013c0c4844f1bc608443be871a81a303446018037017a3f22068c64f0259013602186311bc1010e02180bd1e4e300a021c0431bd23c9c0028c030ef20802021c0d11aa6010c0268c028087010c002813f869607a2068c21b07ee0ff41fd8de31bd604d41d580431b0e04fc06880970c3e193c7f1812e8437010c5f180051d72108409a8d8683d313ec05e894c809b035c02684e8809f0d141fc84fa800b009c0028de7043607a460182631bd2048467c80d716a204d423e8deb090e361c0278c9b006e02f44788de1078e0dbc6f2421b800a08062418de683d300146f38483000a379c3188de11e4e33e45d58dab1bd204746a9807f003204543b383f1090e013c64d8b510396376c4c381f305362452027c0051bce2d447be4005800a04ec67c81e9180600e402783b104a21ef46f141e980960012027c00500960014027813b19f1013e601804f1bc2046c0908d531bd210546828d871d6a3ed46f283ab1bd6113c22f404f800a2d4409d8cf9023604846a98de9082a037c08c84a309a20412002c56b009e3784100804f1bc214a42b581e91aa6326c3188c03023633e402c8bef026a11e46c38deb01a200146f282f50ddd08061318631180507a61518d5303d237a4131811d18063c9c67c41e996a2009c1158631090a300c2f2811b043633e409a88f11f9a00b410081e88ad7013c6f08631180615ac1d882510ae515ae2b58c9b1a0a361c08a80c9009e37847d58eb51bd600146f2456b9936013c6f0857719f20ec43188c03024237a420a82510ad515de0278de1004e3d2a294c04f1bc218c40278de1180614a42b9cc9b0ad700dc7ce86150c421dfa294c3b10c6209442aa81ce809f326c060804f06760d246f18c03038a01fc0e58dab003a376c0f9866908f6189c6f68689043234fa027cc9b009e300c05386150c421c12027cc9b00fe007402785291b55151e08a8d528a5303040e58ddb0cd218a436a8da31bda11ec6f1838b076d13a601380f681bf037c6a3440387ee145a085c48f014233641d8810a87a30f442c68f5e87db139c20243d78b6a0b3c29b8d66874b14dc34d82ab85961312132c1330ca107c6013898883bf176c713418b8a620b34666816503a20a6440d8d730e29056e1218d8a808f20742f440338236100a017c3ed0555008618085290b4200cc018802f003a3acc01040338a521684759818b00660284294838110163c3413283a50752168416684e71f0607c437b81310fbe12141eb8491039206dc0234033814214a41c0880b1e1a0994019815b03be19da132c5290b423ca42f2847f04c9105e0ef81e7027110162028ba50596292420682cf140510165d284050bea01a429084e8880b2e94524852102be105c20287dc89d3405c09c8ae0889702bc36743c785d60a5c7f7809685ff0bfc1e3443f819a113c37843bd942a0ef416582cf13a6103431743bd877a15ac54143bd8be613c43668a7683af1a640c9c6a705c103ce1de846b06de122203ec259059e3c92009c1931416004c52f80f314c201f429b854680fb01f40d589c90ae629940eb8a67002613c452f41d784ce03cc5308f330d361cfc165860b1dc6245c160842d03a210fc531407d81e63b940098a5f02ca01f422585eb1ace1d3c3898547047603cc53082431cb6245c531852903ad112e03e80f30026297c53082cb059e2724274857314ca090c48b842d0896298a2b9c01309de297a2a3c4ef14c913a60098a5f09de29942788dfb14cd112e21f84f114cd01f60798ee50026297c0e8807d1ace0b2c167903f139101f60e88165047607b448b85290411004e03e8a630026245c0b7844b1ea22722225c26709d1004e505807d14c603cc530853f1dca12343f887ed0a8e2724167825903562f7c6cb816b02e61d3c346872d1dae112c1f480cf05de004a2a3c0f31dca2984133854714ce3c242e5454781e63b94530848d09e616f41598a650a8e) (ReplayFast.packedGroup 6 0x40947bc40f189da29e2077c48d0a6e1d3c3a887530dfa1bfc3058dd70f320cec2b040eb8b6a14dc167857c81bf172c39c873f0cf6182c068ce91021a3b8a033c5db183d01460138002809b14dc2198ecb0ac1000e001804d1102019c43b887301a221ec43a830b0cb20142068c06710ea21cc4c985f310ee013444084e510fa14dc18f80df05fa03442ed8e8501a6081206fc877009a220443c830309be0f32068c87310ee013417e80d101a712641e840d190fa0c7c02688810a6e081472540678006167c43a845d088217cc07988788007000c441404d800613cc44140038006171c03388830006220c026887080cf220c43880670d363ccc2968737177e2a9c74f887d0b1629744088880809b215c73285a5000201dc0268804819b1fcc00440b7804e260a045c5ad1acd00062fa80010116148c1b18127034a144a045c08b0a4600045ff80b708a63efc2c782c68003148c0458363000203342f2835b0b1e36640f1808f0782148c3e680ea819b114c2f285a3016d022e29185e50b1a1cca000c523174217d419485090116094c066820903b600041e0857a819b033429185f50bca0ca4284808b174203440ed820309490346129858f0116148c16084231e6903361ad8091049e09b466640c5826614c414c80d303a20d441ee82c6817b14c4295810a8147052416c409d804e257a04dc98f0afe01de2908077011b0084445800880f7415c2064077931e26ac03b8999085616a425a87390dfa1c4c03d8101010b05b4038407b8a42060203bc9ab077a263c21a85cf0e721bf467b87a5030101d61e1819680cf0b2c167842d10dd0146276887c80070024143810110e2169479987390e7e1cdc37e87130e02182c74f800300a221ec600848f00ce21f429f83b9179235dc2658cd50a0e0e5c17684491da9019e080800310ae3ccc39c86fd10e21cfc305805110f63004247818709d62202028c0510b42040442b8067021e2202001cf330e6e3a7c39c87130dfa0024080826700ea000c600887b09ce383c43e4075891e124c43d805189ce21f2001c1eb0012099c799873f0e021ce43898287020221c402882cb05a20b040e88da7110213ac43e853f07723e2c3dd81550005014679987371d3e1694080879d0d36220429f84eb10f9013e1658184809b0b2c1b18428808b169c0cd84cc808700c400e8194806f0274105400f958630f2002c0171806003c6f0800506960d241008de8800b01346f58043006e33e400b8c0300720114002804f045e01da027c005006e003c67c8de11bd20fc400b80851bca01346f582eb180600e418786b10d6e1ab430e829709f604fc6c3404d8086003c6f080171806011401b8cf9000a103c05e8de88087010c6f3804f009a04b2027c0431bce003c6f0801718060d2c07d404d806e33e400b8c030072001403d8013010a37941c9800f1bc20bac30986ad08c60d4a021c0851bca003c6f0801718060014026400f802e300c02282f3001e0fdc25d83311bce0e1c0218de9069a013a021c04505e6003c1fb83311b9e04145a8821b0086037c08c84a309a1010e02283ab1bd60fdc25d8de7070e354c0218147002e300c0628ded00be02146f280891ba6331410f862d0d92118c1ab4043808a0eac6f58d53028e005c60180c51bda017c0428de50112010c30986170c9e08946ef82bd0f0a361a021c0171806031401b8cf90072001403a400f808601440078c9a80a300dc0428de5008a03746f6839519f22d441bd85e5026e11fc6c3843f1bd5010e5a88e70802f026c2418045002e3abc0288042802f00dc67c8de91bc20fc40228085000a01fc00b8bab114e007407a8fd710ea13b427388bf116e2a646e1829a808b378c0468045090603c2022c08d1bc6300c0c4803719f200e402280851bca378c002882a811b01146f180851bca00dc67c80051bce02345fb86c30c3a026c601803902c1026e007812e811b003c64d813704a2198403f404f806e33e40028039018a013a022c3f7008a02146f2803719f200140468c030072026c10d8d051b0e11e42418deb1bce09440a1844f018a240a04dcde907ee011408c8307092102361fb8ce3008b378c6a980a3008a0ff46f4804b01a2326a039c3af0ab501166f180851bca354c03986430d9214ec05181c51b5601142268d86808b01940428de5011200dc67c80cb05da01142fd803719f2011477d8621000a04dc0778c9b02ce026a039c0851bca378c6a982ed0722028c01b8cf901960194044800500e610847158deb1b0e377c0e28dab008a02341aa86cb0bfa053c15e8dd2811b02342118085057a3312051cd531bc602146f2803719f200146018039019a06c40518bf68363300c6f1825103130d1407dc4831bd103366a98de3080237ac1fe84791bd1028e35f86c31d72187405186da817b0fc41a588a6810b03ec64d836d1bce07a40428eb51bc5021600280cd1bc206246018a270c3a1b5430986b90c2e031402f81e9017a06c41518d531a0a361c04282110286098a108c38b019a37840488f1d042202ec1d48ded0a720c72151c0bd03d2086c00280cd1bc206246018a270c261904039826388f237aa10dc03719f20324065854683d303346f0800503d2184c5138189180507a61fb80cd1bc202f435c86410a2e378c20780771bd5062607d812f8096326a07dc0bd01a3)) (q (ReplayFast.packedGroup 6 0x9c4be83c3012a21243bd407589d605fc0138f330e721cfc380807502de05ac034891e82d705fc0b5816f0e26123c0d58155123906ae143853f07721a6c27f82210a0e198c78f81d280eb3ccc39c810112fa14fc291807482ff009c0bf897508ba00044bc417f804e370c799873903563b1407687eb02fe24520d5c6fd02e6300476280ed14ad0696102850307460da42b4419b9be610120c7c5b3031d065e0b78c1c820f13c456640b39346250c6e18acc80cf019c61440899de609f47cc40878fa6359a041c2cb054d01de05980770f81020628e835d09b2143a03bc0770112020c04381e1014233340e48ca080ef066c33d8083010e065c08381970cf602040598083010e0694395900b004e19240008076834b11743cb85210111066e05981a50cf6020404180872016066c27788128337020c040867b010e402c22e84ef036220ca0cbc67b0102020c04388070f361174805882500022102083c7910e56065a044c0890166066c0d5884f0002041a0d5c0b30102021c7998739010619ec805879f0356041a044c08903d220fa044c08903de21040d8883308ba204a0f7c4ef0002209422e880683d3203c22e882d0363023405941a58f2211740468796820f20b422e880e8103069404087890166370c3ec87cf08ba02343ea40898166022404387e91e6502060d880810fca02cc044808703d21ce439b87131d3e407c3f1842d05961a6c408810683d33ccc05941b1834a1edc0598c450f9e03b43b84081816613bc3ec805d004e1e8c27787d90bea02cc04081b10a32370c3c482e7056e162c129853d0fe640120d8c4ef0fb202cc3f1819b8d7a40020cbc0270f5102ce0cd8197016619e437a819b0112021c0008855203e148442840b3833606c43d087e70106021c805885509de211439580b28363066c0d58196820f041c3b141ab8142020409985b709c20d6c13641a981da01f20d2c0270f45066e2cf85f3130e212c2f9859f0106021c29190170d761f643cd88412016128414741979072117440b40b3804e1eca058c02712c902462918f34811f023c04880b101663cda0cac0910a15062e17f88b5023a07ba0c4c2b119b5061e60d8dd680ab0c5c02a828c830b018c6ad4181804e26520bdc027021d05ce600810082cf009c4c5416186123e6a0aac2530961053e0778810819f033c0a5c59f0be6261a067c05109e621ac2f980cf10c211042a484ed10b62164433814f0296217a0a7c6670df5033e02884f310d6217c1858659019d052e1858dd7019f13b4433405180a222bc453845d0a4222aa028c05109e2014406785ad0d8d033e02887730eee009c00180f1091e22540aa817302d6052c1de80cf110e0acc2de814f05961d9c153414f804e000c078889502960ef4298814f1ace08ec0c540cf8a623bd412c85b10e9e1a34389872d1dae13f417780cf07d217fa0aac05102aa13cc1de415580a2225401380030a6206ac44382b30b7a03c4133817b0d8d053e07880270006014442e889509e60ef42988324829713cc028c05102960ef427788b101e23ccc6e1873f10ba149412984eb0e0e14fc456414b9162052c078848f1006370c78a816509a621720a5c8b109563ccc39b8e9f112a3bd400a41438d42132a09fcd250aa50236290808c825b147c1064123894e0d82087c09b1369002e2a6800a821b053414a40e38a3e048a045c49f05a900be35d901701e1005607d80f1002213c408783150626099c2778021077a00543158017005a052c48981a903c6139c13f82051e661cfc30585630ac21a6c1658545018e099c46082710d360434171821700260e3401783b701ee073436986170cca067409b8619181d005e46088a91b310056010826706b2244c0f19052802303c427780f101f6043c096849709e20ef413f82050972022c00881bb037230f47218dc10186012403c86150d660c4417482eb1c9640dc728401181e2125c0088015039a005c6e0856f1b42012c659401597fa3134607856f0092198c359831105d20bac62b903718b9004606180111bea36bc02480790c2a1acc18882e905d637fc81b8e028023085400a8dc9007a00445e34015807600542b7408b81e2125c24580e3039207347118db7185a01242b187210e461ca4389873b0dfe1aac7998801142e2a04202808b09fa1e6416982d11d9a3c62071ce1b036e038c165869b0117285c0458404825f285c1218922825b03c429384ef097e139c0df81c30366071413f8205000a30f470d8e43007a2f1c10a80118c26185478286b3033a0044188410f89e2043c093ca5b08ba1484538410f9e0e126413385a1021e004c2e183d311a6207c12f80e5062a1c9a087c4ef06020ef4273810d8b52172c3a186ab0e6e3a7c39f860b021a043c1478a10821f2f1429b8811064e37442328ee3042e09141db87c90f8a112a086c915123a117440887d31231042e27783bc81f703c4079c4ef09e2139c1de89d5139e3ccc39f860b0a6e00844798ee3136d03c652980f108ba000453440f1941e03cc4e682cf077a009c4bd80f114e620441eb874f0eae090c34686ab0eba246a078c0f30cae03c2079c0f30be6167c529826708ba29a42068f5f130e415a079c0f314f103d6220854881e70ef42d285cb0e861aac39b8e9f04ce03cc165869b10221e74507852d14e629d43b682de81e7) (ReplayFast.packedGroup 6 0xcf4580836906ee2c145778391008202fc0f98745029211f458540fb802600ac2cf85e306960d145bd8b6306ee083c58e80f383e60a6a061caf5168a0d145a4403b810e1684009803b15ea2d241a58b4305e60a84042403b8092136c26a803b018503c60158afb06962d8201dc0130092130401585a100762bec5b48b4f069635145b08f0506ee0bcc1508613162e153c593403b8092004c26085a10bc600ec212832d07aa0324150806306962bdc0de8aee81932c940de800680c72d4c0de8b1a8077021c009836d1eca00ec0318b5306962bda031c5e30b16143c26085a300c6053472e86631e0a184c0628b01160a0bac0d580c907aa014c57840c58b3e0d2c6e38b83087610dc1908aaa818700ac02484d509b613045848b6716f22e5c5ac80c3042e35140de86630cca3bdc59086c906da3d945c78b7f05d60e541a981b103aa11145ca8b3b08363d8a024c5a10b3e13d201dc03b1602012457a40878386021c5b68afd0aaa004c5b783450769021e57e801306960ed201ec33f002500ae015859f039212444cd403b807a00ec5a1408587aa2c8a015c08709d6163c1af80850056093416e40858392021c5b581eb0bbe178c69781fd03fe2c640e581b715fa2d042608005044205340cf86630c421c42015c5890b1e00ac11582291e7500ae04385a3035a004c01583e301760cbc0e481cb010900ae2d085e30056162c2c4873d08a9021e2cf85a1010e13d204ac53f012902de56e853115bd025629b8ae2810f072c0e485e315fa15e45b8801306920d0c5b68b6f206e3d941c0408595fa01d65b8834316dd01460ee87311e8d00be1678338802700bc4258012805f1784009859f005d005629b83248027004c00a802700a203c479987390dfa1c4c03a81010b4a25d4337808480e30d9c03840758026005402880f11b6204e40b280f11e661cfc305873900ea3ccc3a186ab0bf2284a03ac52b034605541de40518026005402884ab012a0022028c0270042238408084ef077a258c121866d016d005600a80510026195c1338f330e861aac01380f100ea00fc4ba8dc31b62125448a407584ce3ccc3a186ab01e2009c22e85210ef628346e18db1092a2462028c01501e2004c02e8013002a03c403a8050802b004c0138087018a042c799873f0c16005424c877b038e14b47718962802b0a1c2558014818b021c14384ab002a009c18088e0816f139c4be40878026021c3d880f2810f004c01384ab01f6258c01f88ed00a1004e05b8a17030a0ef400980f1010e18ac1329031150203a406287150e323b443558ed705c21f4c4ea4087802603c409381388027285c0c283bd004204bc315815f0a42004c54085af1a2a14c404389d4831f1c543a882f8830b0004315418182de36ea0b5c19108dd053e49289851b862a1a084c06d127d01566c080548147028c0268ab88147009c4ca8a2b021210146d881651e661d0c35585f9014504260a580a3830224dc0268ab91b8610142f9804d157224dc6e186cd080901362788405151211740468ab0807f00fc0268a1c807f00fc18280a2807f02c40508109144a3ccc39c86fd007e287c3e884b319d60594510812d001602ea051c0a3144604245128f330e7e182c39c86fd016200fc50f8e0101fa0ec40b2856118020612084c03f09da287a058c03f143e13b40268a1d120e28946e180b0809b042401fc0a3144614dc01f804d144903be063838d02d500fe0ce82870146288c3e58f330d361cfc165860b04ce00fc48390050582088c510403f97b605241938dd1042e09141c6803f05b1013602684f1143901360268a08808b14dc24682871e6601145ed83271a821a6c39f856f0e02182c33287991ba20e2c06381b0809b028c5118537091a1f2c01380ef029e25945e28149009a28947998045064e370c39f82210c1607bc6e8404d8146288c29b819d004e25942f98d010882286432c804d031e0c141d88e01120d06760ca8a250be606743668a1c833b06542788a24832b02c4004805d143a126428e80a31446065450f89b90b6a172c39b8e9f0fa23b040b280e508de0c4c1558810832b13b451284e700ba28720c2c52d177e2882051c06909de028c2798a248147009c2388a1c80f7148403d4097906228fa036c1ad1a0a382201fc69f02d500460b281850cfa1c8c068801103a207d40fc823d048a025c0b281850ea216942e587390d1a09cc13c858304b600fc03640978322060c0b281850e4615842968769032a024c2d285cb0e721a3413c80e918c101b62d285cb0e7e1c04143855f012e188c30f8665033a133427387db124e02bc171401182ca061433e87231b860a1c5ee8fb30a5a158c2b0823d048a0ec400885a50b961ce4346827304f2096c05181f9007e025c3118665033a12f403640a382ca061433e872301a22f742968563047a028a036c01508f607140d9806c80230a1c17d82f5038607140d08010814713dc0b281850ea20a1c2d285cb0e721a34139825b03b219cc34e892701460b8a0c2ced10e763384139407780ee0612104c077055d075603b81d4815701dc05540af80ee02ba101c0770dd9080603b8f0083df01dc55b41e980ee37da0e9c0771a5906c603b878e835701dc2fd417f80ee18b20b5c0770c650256143801480eb05fc03a809502de01a448a845d0a42246204ac07509d6)))) (q (q (q (ReplayFast.packedGroup 6 0x251409c815705521bdc1638131049614b4044cee31475021e04285e11076028405e8ad903c2183c154823b0dee158c811852d0a09021601586bb202e2b3a03cc2cf0d1d01ce185801280cb27b427789f280c700ac4c3405f8ece2aba02cc02712d5012647d89bf04860124013895b00b20b2c16281d10586095c2d285cb1dce1ce4074867b03ee04f202cc9bf083a23ea02ac02712b501260998280806702f409c402b8b42167c01984f50092177c01580908067130401981c5039a06ec019802b00962d045af8005037a2c62024c049039a00ca024c033009200ac5af85a10b3e071427a8b410376130400281bd00962c62024c3c3006601245b78f8708f50126019801316e20cec3188b6c80830d1c009403b8682004a019c0490066004c0208345069a00ec1e18b86809300cc009804100760f0c01585df0bc615ec06e8e74808300ec1e18033002600ec01585df0bc615ec5838341068e2c0c06e8b00806700cc58480791606004c0208b010676120c583404180662c2402085a10c2201247a78af2809300cc0158afb0076177c2f1804900aa0ddc1b8857b160e018c716806515ea2c141c4802b15f6010401d855d0b16178c02c8af90a2a0874039868903aa2bfa02cc041075e08cc36b4055806600ac57d803b0aba2bbc02a8b0d0432135c7168af480ab2bbc2d0802b15f600ec2ae85e30ada0e0417a8d8100aa2bd426b821504262bdc02c8af8809313ac01d4033808200ac2d0804900be01e45b38b7f1eca0bcc7d58b210542360459d8b2d00662d2203cc041007600ac2ef85e3081e11d4054857a80bf0124009834900be0f0c01d405f808200ec01585df0bc615ec7d88b90809301245c48479008101260098041068611e401d83c31721010601d83c3008100ce0f980328083010457e8041010e01e45798049161210545818b0700be2c0403ac33b0025017e020807915e62c1c585838d00c600ec2ae85a10c223cbc1dd8f7515fe1b3c57b814900ed01060438079009200ec01585df0bc615ec2ae85a100be3b0c052804100260d0c1a480850c22037403a8b8b16c63cbc1c68b7501120eea020cb91082a2e1c0098b93072e2dc40158b651d86168419f8b7d0c223dd4797811316ae2ddc14381b10cca15bc020408596fe105404240a59672035400980dd06922cd2044c6cf042e02ba043c049007600ac2ef85e30af6167c05480870026167c0524079809200ec01585df0bc615ec2cf801300f202a404480a588863b1a044c0790092167c043c443161102165bd8b7d06862c0203cc5e3005600ec27580f901aa40dc2ef857b01ba0df2032c215017e2bda031c02b1d86031c57d4049884e18f2020c1c3168d00ee0098063009200ec2d0859f00ca2c1c57b8041160201e457a84f5029a130472e81bd0cd62bbc3618f6506e22c0c582838b06820bb41958411161101e60328e2c80830194716803b00ca2c1c19d8b030b42167c27a84d5161a0e3c26083471612018c063804915ee2bd402081e915e6051c23c8b0a80cb018c024803b005616842cf8ec300ca2d5c03c8b7d1cea0cfc5c88b8709ea13045b881c300822d1c59c8e6d037a3c1458f86131e26046c09d8b2a80f300ec0328079170e0d145c8808503862dc2042c5a10b3e00ec27a84c100f22e1c0248b5700c62d1c73681bd0cd62c7c3618371171a0bb41c8844307ee0caa03cc5a1007601245ab80630bc60bcc7b28d811e1e2c7c5a384c103790196031804906920d0c0328b5316aa3d942aa80dd162a2cf45ad821919cd01961a1834900ca070c5b6855516dd01960318215069a0d24024803b005616842cf81cf09ea01e40328b4316920bcc7b280dd0eb201041508b13169a2d2c5978b23071e051c1f24079898208541a1834d069200ac761859f1cda198c3328f051dee18843098f1300f2210c5bf84d5088601045c1840f166a0e3c0e98b8080f316842cf85a30c220b24334807916522c745c4811b06e2110c59b8b8508263cbc1c48b8b03622dd203cc5a30b420b242f18f65084a001c590841502362c42031c049007600ac2d0859f16ca2bec5a78ec300c6184c782801306920d0c5b08b630aaa037427a8b3f1ce6348a031c02b0b42018c74384f900f22cfc58b8039164e2d7c050808880c700ac0538b610b42178c1a6834316ce2d8c1798f65054210945938249082a046c5984049809202fc01d84db0372018a032cee1168d018e03a801280b314340ae403b8076021c01585a10b3e004c24184f50982016457d8b0915ea018c580833d16060e7c26a84db161a2bdc73681bd0cc62bbc364836d160a02943738af880c72bd4584802b15f6004c2cf85e306ee083c0798aee80b316842cf8087090613d4260801300ca018c5a4834b1686384402c808480c716842cf8087090600ac27a84c100ca136c26a803b0186018c7088f6500b20f540648b2680c7004c01d84830b42167c04384f50982019426a84db01860d2c2c585e301e22d4c0318e6d06da3c1428786130189030e1cf802b16ce2e5c5ac810d037a198c59086c906da3d945c78b7f014a1b9c5ae4065802600ac06180fb00c900ee241803a817f06e457e40418b3e34c201dc03b00921304043802b0026030c0208b0900cb2d9c5c4833f16fe0ddc5908b73037a06e45ac40418026021c01580fb15f62bfc581821700ca) (ReplayFast.packedGroup 6 0x2c278802b001a28cc00585f30d7500460d08012801b009c0068085008a2672006c00d0022005c2ae84ef00ca01ac54840178016003400b805f09ca022202fc01700be00340d4800b09ca2a4200bc00d0022005c0458a97152603ac4ec408b801a002c2f9806b202e0222035c1a900bd003600b805f02de0034035808b0dbe004a045c017152e0054549407980f2336a044c01113d9021e12c82cf0bb1005e0228017127a021600585f300db00ac35d406b89da002a02fc01700be13dc09c805f002e218c00888cd111a13bc34988d080bf233c005851d10950116278800a8023002c2788011127a005e0a5800a802300340058107001613c4121800d03d60044009800b0be603d4557800b056613b45648537063e386c5da8e148023002c4668271056613b43b3805f159208b40098a91063e14dc0768d1f1c9630ac19a400d89e6002e0158a5d0022008402280110016003479987390e261bf40138101002e1a544ce40458022002c0068f330e721c4c37e85a5008a2b5c0b68acc808b002c2d28011001a002479987430d561cec022806d00d62b2a036c00b1e6600442d287371d3e1cfc305804f9e2a3a2c3ce823b07620b2c02d4045946628dc2988267031d0046005800d00220114027806d1282021478a406d8016370c5198ea71595013e036800d0022002c02780871e29013e00580091e661d0c35587390cf628dc4a08e1f009e3a42043c00b0b4a00340048f330e721a3402280110e6e3a7c3898085048628dc139879d04ce160c16587af0581021600585a500123ccc39b8e9f0e7e182c39c871312161e544a0823f048e1e747458e1304ce0b2c169838d0406383c16183f7021101b60058011001a3ccc39b8e9f0e7e182c39c87130b4a01b42738013010a242c3ca89410c0e24fc11f82470f3a384c1d980e705a6080a042c24303da28dc7418a3480db002c1938f1509ce2b42022c01100160034013896902023a9c473401782e62672008c011004e268a008c00b001a09c40598ad700123ccc39b8e9f0e7e1c0439c8713050e139c0098ad3036a35e4741853f077235dc1c98ef10d3605243798468801b002c0138011001a02cc0068835056a00340088acd00ba002a006c00b001a0174005800d002e370c022890b0fae0ad2022c00b001a005c6e18f330e7e182c3a18125010a23e43ca8045127e099c043869b0ac20b8c2b182cb05a20b4c063838d0586080c1fb806c810f00ac24f85c104ce16740d6852d09c6022416580870e95022613385c1035a0ab4161841900d9021e2d285e712e502160058f330e861aac04285f8802f002c79987371d3e009c4b480870112256441e87930a5a005a044c087004e1eb415a40878056009c4b4800b1e661d0c355873f0c161694473824312de20147718ac7133e0b2c2968959093e06b413385c10b3a138c156841905050036008882700163ccc3a18087056a0032043c00b1e661d0c355808b146502160b2851d010a002c00880271e661cfc3a186ab010e02246d8808b851e24f2044c60b133a0c8c4734087804e0044043851d011e0ad2043c00b00ba27b4760899c810b002c0088027146636c44b44011804e002c0108085147225a4485808702ca004476089bc810f002c28d849902d63c1c27380e5062628d4009803f086a0aac5eb40858056002c28d849902d63c1c0108085010e20bc4f989431e661cfc3a186c50d56022427380e506262b4c0098a97060a0e8421a8123098a0f7c1658ab50e961a6c16f8e8f0736119c12082088113002c0438f330e721a3401389a302ca09e454b80ed11a1021e044818302ca002c04280870b4a037c015800b0a3612640b58f07004223e479987390d1a09cc133858307be139c499893f07b2004a044c00b0a3612640b58f070042139c07283131e661d0c3558089074a24fa044c2ab1c3d021e010802711ce3ccc39f860b1dc6139c29b899e810b1ec40054017977e267a006c9ed024a28ca005c02b0016297456d400b80162b3c0068c4f0042005c189883b0dee28ec56c8531128a3b8c390871f0e263a7c70783ec802f00340058acf189e008404285990936127400b4085810a002c5678527097e05940068ad90a6200844a283bf1476097412183cf1dc502160058acf0a4e12fc0b2800d15b214c401089451476090c77187210e3e19ec74f81fb03ea3bd404981d113ea0e0c2808f58801b002c567849900422514293883b001a12fc0408165147600944fa815b0111009613387f30a660b02006c00b159e0c5441d8313098a0b2c0058acf07da002c5678021128a14dc2d6857d1475002e00586fd0116009418284ad0966122c0b2800d01c62512012c02b010a178404380251289021e043800a811700cc56c4087804e0c244d2400d82de0222005c7210aba20ec04285e1010e002c0068093013e02841b88945027202941548fcf0dee144404540a5860a07447c28089804e2692006c00b001a02142f0883b19b22b6466e8533010a1784005800d19b22b640e080a51289003618283b106d23a2c2b0811715b214b40568404801703f44a28139014e105c044852d0a6e0f2c202800b001a0ec474a8a3a801b021441d84c9001a1fcc16589f5004e28ec69989a4814f02142f080a5811214b429b819a810f02142f08087090e14d2043c0850bc21c84255883b010e)) (q (ReplayFast.packedGroup 6 0x24e22283e080171164005408d88b6002a03dc35b0015017e1b1800a80bb11b4005405b88d6002a02cc1330015015602a8069021d015602a807b01fe000401080bd00110156005845d00c9013613785108003015402c805f011a013402e800b02720004004805b04860f5c047c4e70101023602a805900ba002c013810100be0c3403e405580aa0174005813304ce103416382db03320d6c373405d88ba0172004c00901c50206004840480f700243da40658012264202fc009149901760048aaa80b7002457640598012281a02ac00910a5014600489e2809f0024498404d8012253a024c0091559011e0048139202e038a022c4570015003604a80b680130024010800c8013014400488b7001a016402880090b4a1e040068f3301021cfc39b88d70c163a7c034804f11b1002602f804508ba002c21c80ed001a009c02883e300d203fc09980091aa20b2c2a580971481011600680691e66014454f8809007e003439f87430c1604944ed8081008a2a741658f151d1608ec1d8805a808b3ccc39b8e9f00a21694006879d0d3605d454e852d177e2a6a006c045011a0032022c03f001a13bc02280091e661ce439f87370e26182c74f80550b2e125c0bb82e3009a01245528aa9008e002a02ac00d09ce3ccc39b8e9f0e7e182c3808739001216940bb82e30092002c0268aa51552099c24980ad0222132a026c69b05a60b441718f330e7e182c38087390e26002414385a51dc609dc2b0878d125624b4077849307723f2c27f40498e2611240248ee31256333c4964049954a21fc5544045801a3c1c2778045009a059402480e50742146c24c816b0246030c18984e700263b7439b86e10e7e182c2d285210016015402e892b0556201202ec537079a3b8c4924055954a0f34546404d8092004c76e87430d561cdc370873f0c161ce4346867b001a146c24c816b1e0e017c2d282730b06095c026808f0186139c02e8aa5079a1fdc005404d8026003428d849902d63c1c2d280d1011e030c273805d07b224aa024c00d00be169402a8165191a019406f88f4808b003427780450026003428d849902d63c1c2d2842f00923ccc39f860b00f6059427380e50742048c0618925009a25bc546407b9e661ce4346800d0a3612640b58f0700be09cc12b805d011e030a02ec00d124a037c5464049801a278402a805d11e9011602f828709020152006c00d1e66014450e87430d5624a4059828f153d003602f8051001a012412c804507de039a006c05f00f603b479987430d56009c2a187f7001901ee79987390d1a017c13a825708ba01ec005408f83ce248202fc0270166026c02f8021011e238c0588243064e139c0b3408f801a017c01380b30136023c230901d020212642b880b3074e023e013809b1b6a040404784350025023e76e87371d3e169427b879d05961034004405f816601440f8805f004e026c08085310d360b2c004845d01a501c67b5800a80bb059406f405180a236c40b28f330e861aac39c868d0dfa01c402e8305095a160c13a80e9011e40c4063800a811f0b34038405d80e201a4078805100ba36c40b28f17011e004c799873f0c1619dc166807103b614ac11d81ff070a0ec405283bf0126155c2b380cd155210d418588b281e7140438640f19e661ce4389848f00e201446d881650dfa04a2047c05102f201c429580f1011e0ad402e40f18cea01c2063c45d04760b9401f4051804e3ccc39c86fd00a205cc0b28713020201c42478128813f3c5c040c7f50569014603885c700a201a40bd40519e661cfc30587390dfa15740388063014214ac047805102ca0b34096823b0ace0ec466e80ba80a3028429584af0966122c1828051010202ea038c13900e2017425585c3004b147478b8267004a0efc1ae80c680e3007c038805d0a42009c0058f330e6e3a7c03884ab08ba053c6fe852d079601c41338f330e6e3a7c22e80f31dd60b2c16081e50a3a12ac0a787390dd603c4095845106a2131404f818c81e712ac231814e81e3099c16182cb1e661cdc74f84ab1dd6118c22e814e81cf169477340e3854a057c55f8a430b5e038c16582cf081a27f2071c133108e038c230875f2032166c161823101ce0d9405d40e78ec20d443af81d10266009c572828510422b9a071ca43194e17b206ece411c76113c6cd40d98282004a06ac0cf10c903260b7813e802f226400b85f30026009c4b380c9145200fc36f816f00c62422064c4f1002f28c400b80c91451005e51885a5002600fc6d9845d002e28b2069c40d0015032601f808d88ba0234005402b80561ff2063c02b053903160158238818700ac1ef40bf80563d7a059c02b14b902be015829e815b00ac40a40a980560362053c02b205902960158574812700ac758408b80563aca044c02b0bc90216015859c80d7006c00e84a880cb32344f04055801201ac00580550042019422e8f330e7e182c04289e111ea06544b784e713b90216035800b08ba16940a9819480d70154273806500aa126407283630a4e0e741b281c7034a133c069406589de015602e8054809300ac0048049044e27ea02fc5210019016600482650019015600988c5008a015400988c5008a016400988c505710116004805f008a276c15c803e80bf223c15c889c808b3b7439c868d1f4e148414040178a42002a006c45d0017) (ReplayFast.packedGroup 6 0x8b45fa8337001e05bc54d401f809e011c030802702222a7c4978c3302de0cd40218bf4803b01840238051007e013c0008427023600640888aa5153e24bc546816f06121a94371817d08160b8200cc03f009e011c00c853715360584495401980c2002401f806905e224ac0418338802700241438d0b000e1d24678400d99e207cc685400b801201a45d940098002026408c80470016013c7a6800d035e08dc004400d804e023c027801300163d340318cab039e2a3c004c027011e000424180090166013c0098061008e002c08280811e9a018c6558c9f003a006403680bf12a6003401b8c3c803b0d3c3728234803338d40618c2e80170004241800908f2004c0308019026e004475a80330015006600084830026018414480108027000403080470a82023c0098631090601fc0048019003a198400f80590576024c045804f010a02fc03540138c62000403080470a82012c241847917563c9c004801300ea35b46568e49028a0304382838d0376187c03b8004802701bc0308d6b1a2e36e401680290146004c0dd80ab000900a66b58e41080200b200fce3300ea38d2000c0a9003e0d3c05c804f008e02cc013808f00c2046400081af005200c471f82c90c62018c12a8e628063007c04783bf0012122401d809b075600b671c8631186500a600f834f00520294020800908fa0e8c1cf8e491c96179c71a4029803e02e40238001035e00140308119011e00d42ca834f070e38dc6b880b5044205141618029026e347465883e51872072c0e2852e805304d4161402386ee002200fc061003e023c05480350b2a11cc244401f8166023c0238337003e013c02380b3011201b405f8375001a390c72580a51cb1007e05f82048037006c00f8067007a031a00fc0a50162308a00dcc211c3a02f471040018062000402280af009e3d34014801b003e02ec03f83bf01b1007e000806900ca1654047802d03c6008c00f80b3013e1222000c08f009e3d34018802d0052006c01380350166011c0e1805d039a07240dc80f7015e03641d883bf00021bdc0b18379073202ec29581e300da0dac0b880490596062c4a3894b06722432057c08f1fae032a04fc08d00ca16442ca804f011e027c1df8029076202ec08a81a700da02fc26e81e3058e071409a8151009101ee057807b11e1032e2b28488815f0b2413d80ae8003212c000406780ce0002063c1df000102de067800081530c1c00040a79a0e000204fcd01000102662208000811f17cc000408d8ba60002045c5d1000101a62de800080cb16ec00040458b72000201cc5db000100d62ee8000803f0d3c23940098012394c00f8e45017a029461b86311c79007e0008047003e30dc3b38540803f000402380091ca602c471e87670209002600084f10002007c2768035002207140044035a06e412c01a837e8013000400f80091c02012c0e580cd01a9007e00f8d1b0c6230dc01c80010c6230dc00485d5008a0264657404586f6022201ac13700c9007e00080270102174400f84f109da40dc1bf837d0a3a00ac029401f804e020479380108013009c01a804502b2007c03080691d6a0024040c8f1059200042e8807b896e02a2034c045006a056400f8479026a0196063800a80c31d9c000404580021d9c01a8c371a0a2a5408a81191a3603840908e53000216f41358085006a11e402280c71d6a002425b861080bf035c67e4035806a0a1c5d5804b0376072c6de8caf000a1d2470b403580021d9c08c8bab1e4e012c03f86311ade36f468d801d006a38f4030811d0196394c23c8e55028e017c72284ed0669017e17483970376072c0028e170c6a053410a820080bb0acc0004055820a102468b80b71a3501462d685af0145013e2788000809b2ee40618d188093254c44788d9040e235a023c4ed000100de061828b1a3100ce06e80b70ab100960688d1680430164022401f9ade394c08f8f27186d002671e8c37007a3912000c001003e117400440018bc2000428e804680130004027802700ca029c0248021010200fc019800902de056c02885c10002002401281388067023c010c001009e029c024853705e200fa00fc059003e008401980370b360b0c1638231017500de02f808c80670224019847f008900ce01080010b360b1c6cc81e30175008602e807a800301340988033057a0084000809f0a3e007c5f78f0b006d00860268033057a00845f78ccc8043009c03480d300660b6c0108009009a0af400f852b014219dc079818d02ca0e141a8830519a100ce02a9005009a016422e800100d20084004803300910156026805904ce0afc02a83c9007e014422386811afd0156010826100aa013415f826704ae0164004808b0ea2036c0008ab30a5a117401f8bdf00a1036e247867702ca09cc345845d0d5e16c4028408b84c2015402682bf04ae3b443b28272809b007c01080090a560284013808b027a30ac1c28381060a194c47883510dee013481181d10002312c7fe407b80f6036a01bc0370d81031e0638e4c81b7016400540d381a6117402440d380c602842958059027a11fc045804501b63802068cbb9007a3462066ccaf1c2e07cc6de40c79caa113c6cf40138636004a061c343002502f61a28012816f0d2400940b18696004a056c4370025029619e801281370d3400940978862004a04ac31f0025))) (q (q (ReplayFast.packedGroup 5 0x246898001185602ba00ac0ed07ea161400e40058166003c00280ad002a0014056804f000e005c00cc89d12a60ce200bc0030b5a01cc2468dd7022e1bec01d8142802b013c003800f002a224a002c00b001a02cc0278007000a2a7c4f0848d032e0b344974005807e013c0038005005e276a002c003007e0c9400b82cf000a23d200bc33300820bda007c047009e001c047800f0026256c00b89a701d6018c4744013811e01b2007c04f12d6023c00780b312e20024023896d022e180c1ed400f809e25ac039803e8003003c0048d130026000200ac8d9114622f4167807d01d200540508047027a0b8446e805902d21a8a00ac8d9114601e44354003800e000c29f85370166013c04e8893140a27ec4f080ed00e6032405389008007009c00180150a6e02cc4b84003802a14fc01381010a6e000c059898f08ba0062001c015004e000c1678537016626640818097012a0a4c0c9401980b601c200bc04f016626aa00ac5ad04b2005c2468009001e006416781d708ee03e46c782e108c21a9439683c507fe107c00a401980360a1c29f85370a5a02cc52589110016006200ec3e907ce061c13a401b9a86005e29b8017009e14b42d685370036007426182590e160f146c78461088e008200ec2cf0325006e167825905221a5c34c868d0d4e0b7c11d801b11b23e9c54f401b8bea024200cc78717de2aca00bc04f0166290200ac017059e096429b801505be1a943468275016623240768a8c802b005c29b8d430a7e08ec043816501662b143c3893a8003006c000401380f60002008c1cd0001003e0468000801b0724000400b83860002004c0390001001e02e800181660024002800100c201a4134808f08ba099c05f80591b310006027804700c2009c01f80011312263c0b389850a6e014424680950f3205f438486ff02ca1bf43918dd71dc60c1407e88e280030004002c08f00c5000601f804f008e000445c88bd116e005442f4001807e013c0238061003200044958929125e24943c6848d012a1e641d6870f0dfe119c23184650d561c8c76684070c0a05fa000c04700c2002c0078001000a0154026802300490016004808f009e011c034802700a602fc01540018016003c006804f008e018400381b705ae08b40028337000233c468f8d1902de131c54d400d801201840348269009e011c01380571956015401240078016011c000800d000d0006004800100c201a413380c5004e020424180108017009c02581cb038a06ec002800b00be004a00cc04f008e018400e801f038a150400c8111153e0604497401f8032007a007c01f007e013c02380610486307c0df81b705ae) (ReplayFast.packedGroup 3 0x11c51e4001809e001c007808f01660004002800313f6278407680730192018c4804003800202cc047804f001e000c01f8a4100e6062403189108007000c36840058002002c00680b3009e001c00788bd112623640398cf5059a21aa000c04f000e003c0018001000a22144478325016d0016000804f000e003c00c8d43016d0006002808f000e003c000800900e60052004c003007e0c9403186d111e90006001808f0012013c003800f000200fc4df8fa70d221a2c3058e9f0ac2180c5e24001800a002c006804f000e130400089db059a03ac494400180160034008804f000e003c07681a90002090c16688fa8003)) (q (ReplayFast.packedGroup 1 0xb3c54d800f154a05dc69980a712550016003800f0006000400988d5035227da001c08f000600fc000800f008e001c4e080730312018c48740038002) (ReplayFast.packedGroup 0 0x4e013c02380050002000c00389dd0da202cc001800113ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27345 : (runProg 6 (evenMask 217) (s27345,get4 s27345 0) p27345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u78 Z788 78) 80) 112)
  have u76 := (R u112 (R u80 (R u78 Z797 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z799 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z800 78) 80) 112)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s27345 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4507 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,Z5500,Z1106,Z1106⟩,⟨Z2207,Z6807,Z2207,Z2207⟩,⟨Z3325,Z7619,Z3325,Z3325⟩⟩,⟨⟨Z194,(R Z4796 u76 76),Z194,Z194⟩,⟨(R Z1337 u94 94),(R Z5703 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2497 112),Z6897,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3534,Z7826,Z3534,Z3534⟩⟩,⟨⟨Z500,Z5219,Z500,Z500⟩,⟨(R u65 Z1704 65),Z5998,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7103,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3780⟩,⟨⟨(R u84 Z892 84),(R Z5360 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6618,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2945 57),Z7283,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),(R (R Z5613 u96 96) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2239,Z6831,Z2239,Z2239⟩,⟨Z3373,Z7708,Z3373,Z3373⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4834 u76 76) u96 96),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1384,(R Z5777 u106 106),Z1384,Z1384⟩,⟨(R u121 Z2547 121),(R Z6972 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨Z561,(R Z5255 u100 100),Z561,Z561⟩,⟨Z1782,Z6086,Z1782,Z1782⟩,⟨(R u126 Z2809 126),Z7145,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3827⟩,⟨⟨(R Z941 u20 20),Z5393,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2012 71),Z6723,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7358 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,(R Z5640 u96 96),Z1196,Z1196⟩,⟨(R u112 Z2274 112),Z6852,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3422,(R Z7745 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z338 7),(R Z4868 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5807,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2613,Z7021,Z2613,Z2613⟩,Z3649⟩,⟨⟨(R u7 Z719 7),Z5288,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R Z6362 u28 28),Z1823,Z1823⟩,⟨Z2837,Z7182,Z2837,Z2837⟩,Z3863⟩,⟨⟨(R u84 Z1010 84),(R Z5438 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z2059 102),Z6743,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z3059 121),(R Z7530 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4351⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4775 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5675 u100 100),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,⟨Z3498,Z7778,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z428 65),(R Z5196 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5855,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2659,Z7056,Z2659,Z2659⟩,Z3716⟩,⟨⟨(R u65 Z856 65),Z5325,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),Z6502,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7234,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3951⟩,⟨⟨(R u93 Z1058 93),(R Z5470 u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2131 u106 106),Z6766,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3201 126),(R Z7589 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4453 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4568 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1124 u94 94),(R (R (R Z5588 u96 96) u100 100) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2213,Z6812,Z2213,Z2213⟩,⟨Z3333,Z7639,Z3333,Z3333⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4803 u76 76) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1352,(R Z5756 u106 106),Z1352,Z1352⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6905,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3550,Z7837,Z3550,Z3550⟩⟩,⟨⟨Z515,(R Z5238 u96 96),Z515,Z515⟩,⟨Z1715,Z6014,Z1715,Z1715⟩,⟨Z2755,Z7117,Z2755,Z2755⟩,Z3786⟩,⟨⟨(R u84 Z902 84),(R Z5376 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1981 7),Z6638,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z7324,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4630,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),(R Z5619 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2244,Z6835,Z2244,Z2244⟩,⟨Z3380,Z7715,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4840 u76 76) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1391,(R Z5783 u106 106),Z1391,Z1391⟩,⟨Z2556,Z6987,Z2556,Z2556⟩,Z3617⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5271 u106 106),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1790,Z6142,Z1790,Z1790⟩,⟨(R u126 Z2816 126),Z7154,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3832⟩,⟨⟨(R u84 Z945 84),Z5404,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2019 71),Z6727,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z7387,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4695,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1203 u20 20),(R Z5645 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2297 46),Z6859,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3428,(R Z7751 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z387,(R Z4873 u76 76),Z387,Z387⟩,⟨(R (R u93 Z1499 93) u125 125),Z5823,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2633,Z7033,Z2633,Z2633⟩,Z3663⟩,⟨⟨(R u7 Z725 7),Z5299,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,Z6386,Z1831,Z1831⟩,⟨Z2854,Z7203,Z2854,Z2854⟩,Z3875⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5445 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u57 Z2089 57),Z6748,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7545,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4423 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4780 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5681 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2423 u48 48),Z6884,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3505,Z7798,Z3505,Z3505⟩⟩,⟨⟨Z440,Z5202,Z440,Z440⟩,⟨(R u1 Z1663 1),Z5864,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2697 116),Z7064,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3732⟩,⟨⟨Z871,(R Z5344 u96 96),Z871,Z871⟩,⟨(R u102 Z1951 102),Z6530,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 Z2905 116),Z7244,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z3982 u76 76)⟩,⟨⟨Z1072,Z5477,Z1072,Z1072⟩,⟨(R u46 Z2143 46),Z6771,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7593 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R Z4474 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4578 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,(R (R Z5593 u96 96) u100 100),Z1129,Z1129⟩,⟨Z2221,Z6818,Z2221,Z2221⟩,⟨Z3341,Z7684,Z3341,Z3341⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4809 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5762 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2516 57),Z6920,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3568⟩,⟨⟨Z535,(R Z5244 u96 96),Z535,Z535⟩,⟨(R Z1735 u38 38),Z6034,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2767 u125 125),Z7123,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3801⟩,⟨⟨(R u84 Z906 84),(R Z5380 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1990 7),Z6674,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7335,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4638,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),(R Z5623 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2251,(R Z6840 u28 28),Z2251,Z2251⟩,⟨Z3386,Z7729,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4847 u76 76) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1424,Z5791,Z1424,Z1424⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6997 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3632⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5275 u106 106),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R Z1813 u100 100),Z6190,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2827 63),Z7159,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3839⟩,⟨⟨(R u84 Z998 84),Z5412,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2030,Z6734,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7505,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4299⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4715,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1215 84),(R (R Z5664 u100 100) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2321 u61 61),Z6864,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,(R Z7758 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),(R Z4880 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1562 63),Z5828,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2642 116),Z7042,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3690⟩,⟨⟨(R u1 Z823 1),Z5310,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z6410 u28 28),Z1871,Z1871⟩,⟨(R Z2872 u127 127),Z7216,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3883⟩,⟨⟨Z1023,(R Z5450 u100 100),Z1023,Z1023⟩,⟨(R u57 Z2100 57),Z6756,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u116 Z3105 116),Z7561,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4432 u96 96) u106 106)⟩⟩,⟨⟨⟨Z156,(R (R Z4786 u76 76) u96 96),Z156,Z156⟩,⟨Z1288,(R Z5685 u100 100),Z1288,Z1288⟩,⟨Z2438,Z6889,Z2438,Z2438⟩,⟨Z3521,Z7809,Z3521,Z3521⟩⟩,⟨⟨(R Z462 u14 14),Z5206,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1680,Z5958,Z1680,Z1680⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7085 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3752⟩,⟨⟨Z883,(R Z5349 u96 96),Z883,Z883⟩,⟨(R u102 Z1957 102),(R Z6550 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u116 Z2916 116),(R Z7253 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨Z1082,Z5484,Z1082,Z1082⟩,⟨Z2151,Z6775,Z2151,Z2151⟩,⟨(R u126 Z3301 126),Z7607,(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4479 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4584 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),(R (R Z5608 u96 96) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2230,Z6824,Z2230,Z2230⟩,⟨Z3355,(R Z7693 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4829 u76 76) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1372,(R Z5766 u106 106),Z1372,Z1372⟩,⟨(R u121 Z2538 121),Z6959,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3575⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5250 u100 100),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1765,(R Z6062 u28 28),Z1765,Z1765⟩,⟨(R u126 Z2800 126),(R Z7130 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3809⟩,⟨⟨Z932,Z5387,Z932,Z932⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z7349,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4230⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4643,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1175 71),(R Z5629 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,(R Z6844 u28 28),Z2258,Z2258⟩,⟨Z3413,(R Z7741 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4863 u76 76) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1484 93),Z5802,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u116 Z2590 116),Z7016,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3642⟩,⟨⟨(R u78 Z683 78),Z5281,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1817,Z6214,Z1817,Z1817⟩,⟨Z2832,Z7169,Z2832,Z2832⟩,Z3859⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5433 u96 96) u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z2053 u38 38),(R Z6738 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3046 121),(R Z7523 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4769 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),(R (R Z5669 u100 100) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6869,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3449,(R Z7765 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z421 65),(R Z4891 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1574 u29 29),Z5833,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2647 116),Z7047,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3708⟩,⟨⟨(R u65 Z845 65),Z5319,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z6434,Z1897,Z1897⟩,⟨(R Z2876 u127 127),Z7223,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z1049 u29 29),(R Z5465 u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2123 121),Z6760,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3116,Z7574,Z3116,Z3116⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4791 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5696 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6893,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3527,Z7819,Z3527,Z3527⟩⟩,⟨⟨Z493,Z5214,Z493,Z493⟩,⟨(R u65 Z1695 65),Z5982,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2732,(R Z7097 u28 28),Z2732,Z2732⟩,Z3763⟩,⟨⟨(R Z887 u20 20),(R Z5355 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1966 102),Z6586,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u116 Z2923 116),Z7273,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5495,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2194,Z6799,Z2194,Z2194⟩,⟨Z3318,Z7613,Z3318,Z3318⟩,(R Z4495 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4554 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1108,Z5501,Z1108,Z1108⟩,⟨Z2208,(R Z6808 u28 28),Z2208,Z2208⟩,⟨Z3326,Z7622,Z3326,Z3326⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4797 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1339 u94 94),(R Z5705 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6898,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3545,Z7827,Z3545,Z3545⟩⟩,⟨⟨Z503,Z5220,Z503,Z503⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),Z7107,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3782⟩,⟨⟨(R u84 Z894 84),(R Z5361 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6626,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2946 57),Z7289,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1148 7),(R (R Z5614 u96 96) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2240,Z6832,Z2240,Z2240⟩,⟨Z3375,Z7711,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4835 u76 76) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1388,(R Z5779 u106 106),Z1388,Z1388⟩,⟨(R u121 Z2548 121),Z6978,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3614⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5256 u100 100),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1787,Z6114,Z1787,Z1787⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7147,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3828⟩,⟨⟨(R Z942 u20 20),Z5394,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2013 71),Z6724,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7372,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4686,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,(R Z5641 u96 96),Z1197,Z1197⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6856,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3424,(R Z7747 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z340 7),(R Z4870 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5809,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2626,Z7022,Z2626,Z2626⟩,Z3651⟩,⟨⟨(R u7 Z720 7),Z5289,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z6370,Z1825,Z1825⟩,⟨Z2838,Z7184,Z2838,Z2838⟩,Z3864⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5439 u96 96),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z6744,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R u121 Z3060 121),Z7539,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4359⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4776 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5676 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2413 63),Z6877,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3500,Z7779,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z430 65),(R Z5198 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5857,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2665,Z7057,Z2665,Z2665⟩,Z3718⟩,⟨⟨Z859,(R (R Z5340 u96 96) u100 100),Z859,Z859⟩,⟨(R u102 Z1905 102),Z6506,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7237,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3955⟩,⟨⟨(R u93 Z1060 93),(R Z5471 u106 106),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u46 Z2137 46),Z6767,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u126 Z3204 126),(R Z7590 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4455 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4570 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1126 u94 94),(R (R Z5589 u96 96) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2214,Z6813,Z2214,Z2214⟩,⟨Z3335,(R Z7645 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4804 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1355,(R Z5757 u106 106),Z1355,Z1355⟩,⟨Z2507,Z6906,Z2507,Z2507⟩,⟨Z3563,Z7843,Z3563,Z3563⟩⟩,⟨⟨Z517,(R Z5239 u96 96),Z517,Z517⟩,⟨Z1726,Z6018,Z1726,Z1726⟩,⟨Z2758,(R Z7118 u28 28),Z2758,Z2758⟩,Z3787⟩,⟨⟨(R u84 Z903 84),(R Z5377 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1984 7),Z6642,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z7326,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4631,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),(R Z5620 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,Z6836,Z2245,Z2245⟩,⟨Z3382,Z7719,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4841 u76 76) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1392,(R Z5784 u106 106),Z1392,Z1392⟩,⟨Z2560,Z6988,Z2560,Z2560⟩,Z3619⟩,⟨⟨Z599,(R Z5272 u106 106),Z599,Z599⟩,⟨Z1791,Z6150,Z1791,Z1791⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7155,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3833⟩,⟨⟨(R u84 Z950 84),Z5405,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2021 71),Z6730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z7491 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4699,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1205 u20 20),(R Z5647 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2300 46),Z6860,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3430,(R Z7753 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z389 1),(R Z4874 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z5824,Z1553,Z1553⟩,⟨(R Z2634 u52 52),Z7037,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3665⟩,⟨⟨Z811,Z5300,Z811,Z811⟩,⟨Z1833,Z6390,Z1833,Z1833⟩,⟨Z2855,Z7204,Z2855,Z2855⟩,Z3880⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5446 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u57 Z2093 57),Z6752,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7547,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4429 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4781 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5682 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2428 112),Z6885,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3506,Z7799,Z3506,Z3506⟩⟩,⟨⟨Z443,Z5203,Z443,Z443⟩,⟨(R u1 Z1666 1),Z5866,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7067,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3735⟩,⟨⟨Z873,(R Z5346 u96 96),Z873,Z873⟩,⟨(R u102 Z1953 102),(R Z6534 u28 28),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u116 Z2909 116),(R Z7249 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R Z3986 u76 76)⟩,⟨⟨Z1076,Z5478,Z1076,Z1076⟩,⟨Z2145,Z6772,Z2145,Z2145⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7594 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R Z4476 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4579 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),(R (R Z5594 u96 96) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2222,Z6821,Z2222,Z2222⟩,⟨Z3351,(R Z7689 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z247,(R Z4810 u76 76),Z247,Z247⟩,⟨(R Z1364 u28 28),(R Z5763 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5245 u96 96),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u102 Z1744 102),Z6046,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2769 u125 125),Z7124,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3803⟩,⟨⟨Z909,Z5382,Z909,Z909⟩,⟨(R u7 Z1992 7),Z6678,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z7339,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1171 71),(R Z5626 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2252,(R Z6841 u28 28),Z2252,Z2252⟩,⟨Z3388,(R Z7733 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4859 u76 76) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1429 84),Z5792,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7000 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3633⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z5277,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R Z1814 u100 100),(R Z6194 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2828,Z7163,Z2828,Z2828⟩,Z3841⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5413,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2036,Z6735,Z2036,Z2036⟩,⟨(R u57 Z3032 57),Z7508,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1221 84),(R (R Z5666 u100 100) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,Z6865,Z2336,Z2336⟩,⟨Z3445,(R Z7759 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z401 1),(R Z4881 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u63 Z1563 63),Z5829,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u116 Z2643 116),(R Z7043 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3691⟩,⟨⟨(R u1 Z825 1),(R Z5315 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1893 u38 38),Z6418,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2873 u127 127),(R Z7217 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z3884⟩,⟨⟨(R Z1044 u29 29),(R Z5451 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2102 57),Z6757,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u116 Z3106 116),(R Z7568 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4434 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R Z4787 u76 76) u100 100),Z159,Z159⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5693 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6890,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3522,Z7812,Z3522,Z3522⟩⟩,⟨⟨(R u78 Z472 78),(R Z5210 u100 100),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7088,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3754⟩,⟨⟨Z884,(R Z5350 u96 96),Z884,Z884⟩,⟨(R u102 Z1960 102),(R Z6554 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u116 Z2917 116),Z7265,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4001 u76 76) u100 100)⟩,⟨⟨Z1088,Z5485,Z1088,Z1088⟩,⟨(R u46 Z2154 46),Z6778,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7608,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩,(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),(R (R Z5609 u96 96) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,Z6825,Z2233,Z2233⟩,⟨Z3357,(R Z7696 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z4830 u76 76) u96 96),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1373,(R Z5774 u106 106),Z1373,Z1373⟩,⟨(R u121 Z2541 121),(R Z6961 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3579⟩,⟨⟨Z548,(R Z5252 u100 100),Z548,Z548⟩,⟨Z1768,Z6070,Z1768,Z1768⟩,⟨(R u126 Z2803 126),(R Z7132 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3823⟩,⟨⟨Z935,Z5388,Z935,Z935⟩,⟨(R u7 Z1997 7),Z6714,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7354 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,(R Z5630 u96 96),Z1182,Z1182⟩,⟨Z2262,(R Z6845 u28 28),Z2262,Z2262⟩,⟨Z3415,(R Z7742 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z4864 u76 76) u106 106),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u93 Z1485 93),Z5803,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u116 Z2598 116),Z7017,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3644⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z5282,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1819,Z6218,Z1819,Z1819⟩,⟨(R u63 Z2833 63),Z7175,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3860⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5434 u96 96),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6740,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z3047 121),(R Z7524 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4771 u76 76) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1244 57),(R (R Z5670 u100 100) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6870,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3488,Z7769,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z422 65),(R Z4894 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1590 93),Z5835,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2649 116),Z7048,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3712⟩,⟨⟨(R u65 Z847 65),Z5321,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1899 102),Z6446,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2877 u127 127),Z7226,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3915⟩,⟨⟨(R u93 Z1051 93),(R Z5467 u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2125 121),Z6761,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z3117 116),(R Z7578 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4449 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4793 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1317,(R Z5698 u100 100),Z1317,Z1317⟩,⟨(R u112 Z2488 112),Z6894,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3528,Z7820,Z3528,Z3528⟩⟩,⟨⟨Z496,Z5216,Z496,Z496⟩,⟨(R u65 Z1698 65),Z5986,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z7100,Z2735,Z2735⟩,Z3775⟩,⟨⟨(R Z888 u20 20),(R Z5357 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1969 102),Z6602,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2928,Z7274,Z2928,Z2928⟩,(R Z4014 u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5496,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2196,Z6802,Z2196,Z2196⟩,⟨Z3319,Z7614,Z3319,Z3319⟩,(R Z4498 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4558 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1112,Z5503,Z1112,Z1112⟩,⟨Z2210,Z6810,Z2210,Z2210⟩,⟨Z3327,Z7623,Z3327,Z3327⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4800 u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1340 u94 94),(R Z5753 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 (R u80 Z2499 80) 112),Z6900,(R u112 (R u80 Z2499 80) 112),(R u112 (R u80 Z2499 80) 112)⟩,⟨Z3546,Z7829,Z3546,Z3546⟩⟩,⟨⟨Z505,(R (R Z5235 u96 96) u100 100),Z505,Z505⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨Z2746,Z7111,Z2746,Z2746⟩,Z3783⟩,⟨⟨Z897,(R Z5373 u106 106),Z897,Z897⟩,⟨(R (R u102 Z1976 102) u110 110),Z6630,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z2947 57),Z7321,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4627,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1149 7),(R (R Z5615 u96 96) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2241,Z6833,Z2241,Z2241⟩,⟨Z3376,Z7713,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4836 u76 76) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1389,(R Z5780 u106 106),Z1389,Z1389⟩,⟨(R u121 Z2550 121),(R Z6982 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3615⟩,⟨⟨(R Z570 u28 28),(R Z5268 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1788,Z6118,Z1788,Z1788⟩,⟨(R u126 Z2813 126),Z7152,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3829⟩,⟨⟨Z943,Z5395,Z943,Z943⟩,⟨(R u71 Z2016 71),Z6725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7376,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4687,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1198,(R Z5643 u96 96),Z1198,Z1198⟩,⟨Z2295,Z6857,Z2295,Z2295⟩,⟨Z3425,(R Z7749 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z341 7),(R Z4871 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5811,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2629,Z7026,Z2629,Z2629⟩,Z3656⟩,⟨⟨(R u7 Z722 7),Z5290,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,Z6374,Z1827,Z1827⟩,⟨Z2848,Z7187,Z2848,Z2848⟩,Z3866⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5440 u96 96),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨(R Z3069 u127 127),Z7541,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4421 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5677 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2418 63),Z6878,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3501,Z7787,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z431 65),Z5199,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5858,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),Z7060,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3719⟩,⟨⟨Z864,(R (R Z5342 u96 96) u106 106),Z864,Z864⟩,⟨Z1911,Z6514,Z1911,Z1911⟩,⟨(R (R Z2902 u54 54) u64 64),Z7241,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3959⟩,⟨⟨(R u93 Z1064 93),Z5475,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2140,Z6768,Z2140,Z2140⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7591 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,(R Z4459 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4571 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1127 u94 94),(R (R Z5590 u96 96) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2216,Z6814,Z2216,Z2216⟩,⟨Z3337,Z7668,Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4805 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,(R Z5758 u106 106),Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z6910,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7845,Z3564,Z3564⟩⟩,⟨⟨Z518,(R Z5241 u96 96),Z518,Z518⟩,⟨Z1728,Z6026,Z1728,Z1728⟩,⟨Z2761,Z7121,Z2761,Z2761⟩,Z3789⟩,⟨⟨(R u84 Z904 84),(R Z5378 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1986 7),Z6654,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z7328,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4213 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),(R Z5621 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2246,Z6838,Z2246,Z2246⟩,⟨Z3384,Z7723,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4844 u76 76) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1393,(R Z5786 u106 106),Z1393,Z1393⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6994 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3620⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5273 u106 106),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1805,Z6154,Z1805,Z1805⟩,⟨Z2825,Z7157,Z2825,Z2825⟩,Z3835⟩,⟨⟨(R u84 Z952 84),Z5408,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2022 71),Z6731,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7494,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4703,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1209 84),(R Z5648 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2304 46),Z6862,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3437,(R Z7754 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z392 1),(R Z4877 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1559,Z5825,Z1559,Z1559⟩,⟨(R Z2635 u52 52),Z7039,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3670⟩,⟨⟨(R u1 Z814 1),Z5304,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z6398,Z1836,Z1836⟩,⟨Z2863,Z7208,Z2863,Z2863⟩,Z3881⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5448 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u57 Z2095 57),Z6753,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7548,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4430 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5683 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u112 Z2429 112),Z6887,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3517,Z7800,Z3517,Z3517⟩⟩,⟨⟨Z456,Z5204,Z456,Z456⟩,⟨(R u1 Z1672 1),Z5869,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7083,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3742⟩,⟨⟨Z881,(R Z5347 u96 96),Z881,Z881⟩,⟨(R u102 Z1954 102),(R Z6538 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u116 Z2910 116),(R Z7250 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z3990 u76 76)⟩,⟨⟨Z1077,Z5482,Z1077,Z1077⟩,⟨(R u46 Z2147 46),Z6773,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7596 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4477 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4582 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1135 7),(R (R Z5595 u96 96) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2224,Z6822,Z2224,Z2224⟩,⟨Z3352,(R Z7690 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4826 u76 76) u96 96) u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1365 u28 28),(R Z5764 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2524 57),Z6953,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3572⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5248 u100 100) u106 106),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u102 Z1757 102),Z6050,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2770 u125 125),Z7127,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3805⟩,⟨⟨Z915,Z5385,Z915,Z915⟩,⟨(R u7 Z1993 7),Z6690,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7345,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4221⟩⟩,⟨⟨⟨Z35,Z4640,Z35,Z35⟩,⟨(R u71 Z1172 71),(R Z5627 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,(R Z6842 u28 28),Z2256,Z2256⟩,⟨Z3390,(R Z7734 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4860 u76 76) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1435 84),Z5793,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2587 116),Z7009,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3635⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z5279,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1815 u100 100),Z6202,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2829,Z7164,Z2829,Z2829⟩,Z3854⟩,⟨⟨(R u84 Z1001 84),Z5415,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2049,Z6736,Z2049,Z2049⟩,⟨(R u57 Z3033 57),Z7518,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4723,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R Z5667 u100 100) u106 106),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6866,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3446,(R Z7760 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z402 1),(R Z4889 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u63 Z1571 63),Z5830,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u116 Z2645 116),Z7045,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3696⟩,⟨⟨(R u1 Z827 1),(R Z5317 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u38 38),Z6422,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2874,Z7220,Z2874,Z2874⟩,Z3885⟩,⟨⟨Z1046,(R Z5452 u100 100),Z1046,Z1046⟩,⟨Z2105,Z6758,Z2105,Z2105⟩,⟨(R u116 Z3114 116),Z7571,(R u116 Z3114 116),(R u116 Z3114 116)⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4789 u76 76) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5694 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2485 112),(R Z6891 u28 28),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3524,Z7814,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z483 78),(R Z5212 u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u65 Z1692 65),Z5974,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7090,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3756⟩,⟨⟨(R Z885 u20 20),(R (R Z5353 u100 100) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1962 102),Z6574,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u116 Z2921 116),Z7267,(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5486,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2160 u58 58),(R Z6796 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u112 Z3304 112) 126),Z7611,(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R (R Z5611 u96 96) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2237,Z6828,Z2237,Z2237⟩,⟨Z3359,Z7705,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4832 u76 76) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1375,(R Z5775 u106 106),Z1375,Z1375⟩,⟨(R u121 Z2542 121),Z6964,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨Z550,(R Z5253 u100 100),Z550,Z550⟩,⟨Z1771,Z6074,Z1771,Z1771⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7133 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3824⟩,⟨⟨(R Z938 u20 20),Z5391,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2007 71),Z6715,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7355 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1186,(R Z5638 u96 96),Z1186,Z1186⟩,⟨(R Z2264 u48 48),(R Z6847 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3417,(R Z7743 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4865 u76 76) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1487 93),Z5804,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u116 Z2602 116),Z7018,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3645⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5286,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1820,Z6350,Z1820,Z1820⟩,⟨(R u63 Z2834 63),Z7176,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3861⟩,⟨⟨(R u84 Z1007 84),(R Z5435 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2055 u48 48),Z6741,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3048 121),(R Z7526 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4338⟩⟩,⟨⟨⟨Z88,(R (R Z4772 u76 76) u100 100),Z88,Z88⟩,⟨(R u57 Z1250 57),(R Z5672 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6873,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3489,Z7772,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z424 65),(R Z4895 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5853,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2655,Z7052,Z2655,Z2655⟩,Z3713⟩,⟨⟨(R u65 Z849 65),Z5323,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1900 102),Z6478,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2878,Z7227,Z2878,Z2878⟩,(R Z3927 u100 100)⟩,⟨⟨Z1053,(R Z5468 u106 106),Z1053,Z1053⟩,⟨(R u121 Z2126 121),Z6763,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3120,Z7585,Z3120,Z3120⟩,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4794 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1328,(R Z5699 u100 100),Z1328,Z1328⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6895,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3530,Z7823,Z3530,Z3530⟩⟩,⟨⟨Z497,Z5217,Z497,Z497⟩,⟨(R u65 Z1700 65),(R Z5990 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7101,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3776⟩,⟨⟨(R Z890 u20 20),(R Z5358 u100 100),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6610,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2939 57),Z7275,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4020 u76 76)⟩,⟨⟨Z1103,Z5497,Z1103,Z1103⟩,⟨Z2198,Z6805,Z2198,Z2198⟩,⟨Z3321,Z7615,Z3321,Z3321⟩,(R Z4502 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4567 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1123 u94 94),Z5504,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,Z6811,Z2212,Z2212⟩,⟨Z3328,Z7627,Z3328,Z3328⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4801 u76 76) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,(R Z5755 u106 106),Z1341,Z1341⟩,⟨(R u112 (R u80 Z2500 80) 112),Z6903,(R u112 (R u80 Z2500 80) 112),(R u112 (R u80 Z2500 80) 112)⟩,⟨Z3547,Z7834,Z3547,Z3547⟩⟩,⟨⟨Z514,(R (R Z5237 u96 96) u106 106),Z514,Z514⟩,⟨Z1714,Z6010,Z1714,Z1714⟩,⟨Z2749,Z7114,Z2749,Z2749⟩,Z3784⟩,⟨⟨(R u84 Z901 84),(R Z5374 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1977,Z6634,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7322 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4628,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1158 71),(R Z5617 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z6834,Z2242,Z2242⟩,⟨Z3378,Z7714,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4839 u76 76) u100 100) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1390,(R Z5781 u106 106),Z1390,Z1390⟩,⟨(R u121 Z2551 121),Z6985,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3616⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5269 u106 106),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1789,Z6126,Z1789,Z1789⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7153,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3830⟩,⟨⟨(R u84 Z944 84),Z5403,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2018 71),Z6726,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7384,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4273 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1202,(R Z5644 u96 96),Z1202,Z1202⟩,⟨(R u46 Z2296 46),Z6858,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3427,(R Z7750 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z344 7),(R Z4872 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5812,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2632,Z7031,Z2632,Z2632⟩,Z3661⟩,⟨⟨(R u7 Z723 7),Z5298,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,Z6382,Z1829,Z1829⟩,⟨Z2852,Z7202,Z2852,Z2852⟩,Z3868⟩,⟨⟨(R u84 Z1013 84),(R (R Z5444 u100 100) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2086 57),Z6747,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z7542,Z3071,Z3071⟩,(R (R Z4422 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4779 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5678 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u63 Z2420 63),Z6880,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3503,Z7793,Z3503,Z3503⟩⟩,⟨⟨Z436,Z5200,Z436,Z436⟩,⟨Z1659,Z5860,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7062,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3722⟩,⟨⟨Z869,(R Z5343 u96 96),Z869,Z869⟩,⟨Z1923,Z6518,Z1923,Z1923⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7243,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3967⟩,⟨⟨(R u93 Z1067 93),Z5476,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u46 Z2141 46),(R Z6769 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u63 Z3231 63),(R Z7592 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R Z4463 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4575 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1128 u94 94),(R (R Z5592 u96 96) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2220,Z6817,Z2220,Z2220⟩,⟨Z3339,Z7669,Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4807 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1361,(R Z5759 u106 106),Z1361,Z1361⟩,⟨(R u57 Z2512 57),Z6913,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩,⟨⟨Z519,(R Z5242 u96 96),Z519,Z519⟩,⟨(R Z1734 u38 38),Z6030,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2766 u125 125),Z7122,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3792⟩,⟨⟨(R u84 Z905 84),(R Z5379 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1987 7),Z6658,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z7332,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),(R Z5622 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R Z6839 u28 28),Z2250,Z2250⟩,⟨Z3385,Z7727,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4845 u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1422 84),Z5790,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6996 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3627⟩,⟨⟨(R Z625 u29 29),(R Z5274 u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1808,Z6178,Z1808,Z1808⟩,⟨Z2826,Z7158,Z2826,Z2826⟩,Z3837⟩,⟨⟨Z969,Z5409,Z969,Z969⟩,⟨(R u71 Z2023 71),Z6732,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7500,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4297⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4711,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1212,(R (R Z5663 u100 100) u106 106),Z1212,Z1212⟩,⟨Z2310,Z6863,Z2310,Z2310⟩,⟨Z3441,(R Z7755 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z396 1),(R Z4879 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u63 Z1560 63),Z5826,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2637 u52 52),Z7041,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3689⟩,⟨⟨(R u1 Z817 1),Z5308,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u52 52),Z6406,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2864,Z7211,Z2864,Z2864⟩,Z3882⟩,⟨⟨(R u84 Z1017 84),(R Z5449 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2097 57),(R Z6754 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7557,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4431 u96 96) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4784 u76 76),Z141,Z141⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5684 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u112 Z2432 112),Z6888,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3519,Z7808,Z3519,Z3519⟩⟩,⟨⟨(R Z461 u14 14),Z5205,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u1 Z1677 1),Z5954,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7084,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3743⟩,⟨⟨Z882,(R Z5348 u96 96),Z882,Z882⟩,⟨(R u102 Z1956 102),(R Z6542 u28 28),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u116 Z2911 116),(R Z7252 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨Z1079,Z5483,Z1079,Z1079⟩,⟨(R u46 Z2149 46),Z6774,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7605,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4583 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1137 7),(R (R Z5596 u96 96) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2226,Z6823,Z2226,Z2226⟩,⟨Z3353,(R Z7692 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z4828 u76 76) u96 96) u106 106),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1370,(R Z5765 u106 106),Z1370,Z1370⟩,⟨(R u121 Z2535 121),Z6955,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3574⟩,⟨⟨(R Z543 u76 76),(R Z5249 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6058,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2771 u125 125),(R Z7129 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3806⟩,⟨⟨Z917,Z5386,Z917,Z917⟩,⟨(R u7 Z1995 7),Z6698,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7347,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1174 71),(R Z5628 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2257,(R Z6843 u28 28),Z2257,Z2257⟩,⟨Z3412,(R Z7737 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4862 u76 76) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5794,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u116 Z2589 116),Z7012,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3641⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z5280,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R Z1816 u100 100),Z6206,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u63 Z2830 63),Z7167,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3858⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5431 u96 96) u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6737,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3034 57),Z7521,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4768 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R (R Z5668 u100 100) u106 106),Z1235,Z1235⟩,⟨(R (R Z2344 u110 110) u125 125),Z6868,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3447,(R Z7763 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z415 65),(R Z4890 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1572 63),Z5832,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u116 Z2646 116),Z7046,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3706⟩,⟨⟨(R u65 Z843 65),Z5318,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u38 38),Z6430,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2875 u127 127),Z7222,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z3886⟩,⟨⟨(R Z1047 u29 29),(R Z5464 u106 106),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 Z2121 121),Z6759,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z3115 116),Z7572,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4790 u76 76),Z163,Z163⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5695 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u112 Z2486 112),Z6892,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3525,Z7818,Z3525,Z3525⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5213,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u65 Z1694 65),Z5978,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2719,Z7091,Z2719,Z2719⟩,Z3757⟩,⟨⟨(R Z886 u20 20),(R Z5354 u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1963 102),Z6582,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u116 Z2922 116),Z7268,(R u116 Z2922 116),(R u116 Z2922 116)⟩,(R (R Z4003 u76 76) u100 100)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5494,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2189,Z6798,Z2189,Z2189⟩,⟨Z3317,Z7612,Z3317,Z3317⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4603,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1145 7),(R (R Z5612 u96 96) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,(R Z6829 u28 28),Z2238,Z2238⟩,⟨Z3372,Z7707,Z3372,Z3372⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4833 u76 76) u96 96),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1377,(R Z5776 u106 106),Z1377,Z1377⟩,⟨(R u121 Z2544 121),Z6965,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3611⟩,⟨⟨Z555,(R Z5254 u100 100),Z555,Z555⟩,⟨Z1773,Z6082,Z1773,Z1773⟩,⟨(R u126 Z2807 126),(R Z7136 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3826⟩,⟨⟨(R Z940 u20 20),Z5392,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2010 71),(R Z6721 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7357 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4239⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4679,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1191,(R Z5639 u96 96),Z1191,Z1191⟩,⟨(R Z2267 u48 48),Z6849,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3420,(R Z7744 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4866 u76 76) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1490 93),Z5805,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2611,Z7019,Z2611,Z2611⟩,Z3647⟩,⟨⟨(R u7 Z716 7),Z5287,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z6358,Z1822,Z1822⟩,⟨(R u63 Z2836 63),Z7177,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3862⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5437 u96 96),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z6742,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨(R u121 Z3058 121),(R Z7527 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4774 u76 76) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5674 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u46 (R (R Z2370 u14 14) u38 38) 46) u48 48),Z6874,(R (R u46 (R (R Z2370 u14 14) u38 38) 46) u48 48),(R (R u46 (R (R Z2370 u14 14) u38 38) 46) u48 48)⟩,⟨Z3491,Z7777,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z427 65),(R Z4898 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5854,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z7055,Z2658,Z2658⟩,Z3715⟩,⟨⟨(R u65 Z854 65),Z5324,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),(R Z6494 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2888,Z7233,Z2888,Z2888⟩,Z3939⟩,⟨⟨(R u93 Z1054 93),(R Z5469 u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2128 121),Z6765,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R Z7588 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4795 u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1336 u94 94),(R Z5702 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 (R u80 Z2490 80) 112),Z6896,(R u112 (R u80 Z2490 80) 112),(R u112 (R u80 Z2490 80) 112)⟩,⟨Z3531,Z7824,Z3531,Z3531⟩⟩,⟨⟨Z499,Z5218,Z499,Z499⟩,⟨(R u65 Z1701 65),Z5994,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7102,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3778⟩,⟨⟨(R u84 Z891 84),(R Z5359 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6614,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2941 57),Z7279,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4026 u76 76)⟩,⟨⟨Z1105,Z5499,Z1105,Z1105⟩,⟨Z2202,Z6806,Z2202,Z2202⟩,⟨Z3323,Z7617,Z3323,Z3323⟩,(R Z4506 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27345 ok27345)
