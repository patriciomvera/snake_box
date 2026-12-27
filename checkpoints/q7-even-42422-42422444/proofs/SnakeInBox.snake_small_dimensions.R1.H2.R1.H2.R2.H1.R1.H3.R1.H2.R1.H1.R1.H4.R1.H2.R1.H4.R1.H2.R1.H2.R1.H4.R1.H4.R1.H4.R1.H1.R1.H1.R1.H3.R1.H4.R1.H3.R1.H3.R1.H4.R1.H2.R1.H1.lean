import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s35870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035913683047514123) (lf 57349) (lf 57349)) (node (lf 99517413499043) (lf 1035913684658733084) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 1080973869248757832) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507191877809) (lf 855777396815904776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11610988677) (lf 1026943867054456839) (lf 11610988677) (lf 11610988677)) (node (lf 103915460059277) (lf 94566456573996) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353737) (lf 1117015860944126048) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018049) (lf 828747003763834900) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632912558071889926) (lf 819738702179123224) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1499191) (lf 9150666023434607001652) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1130500273559961622) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 6272640670563140157472) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 8264952078723155656732) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695665) (lf 8043744292016778559552) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 1130512369932877872) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 891813893100847152) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 94566456066059) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8486322023603420708908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512009) (lf 8855446079352376918102) (lf 13490512009) (lf 13490512009)) (node (lf 2023651) (lf 7674728314962298044424) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 1080990361923141643) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8043645206227906461748) (lf 3154468903) (lf 3154468903)) (node (lf 1728661) (lf 1117019159479009382) (lf 1728661) (lf 1728661)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 900803495471939608) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 8486403093894271664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 1130511268944838682) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 1071957877122252832) (lf 3260721) (lf 3260721))) (node (node (lf 1564823) (lf 9150404801462079504412) (lf 1564823) (lf 1564823)) (node (lf 13624713411) (lf 8855446067257749012544) (lf 13624713411) (lf 13624713411)) (node (lf 6913040457) (lf 138004682752110) (lf 6913040457) (lf 6913040457)) (node (lf 3424613) (lf 1071965575314260038) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 1008906378532012043) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 8412616112101741101100) (lf 12416589989) (lf 12416589989)) (node (lf 13624713357) (lf 1117010363788755030) (lf 13624713357) (lf 13624713357)) (node (lf 8523800663) (lf 7231790286609372577804) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 702645111867277336) (lf 12013707411) (lf 12013707411)) (node (lf 131954281685164) (lf 8265105214304626065460) (lf 131954281685164) (lf 131954281685164)) (node (lf 16577650839) (lf 1130500272620437512) (lf 16577650839) (lf 16577650839)) (node (lf 3326221) (lf 8781415873493153955862) (lf 3326221) (lf 3326221))) (node (node (lf 10805780617) (lf 8855419023669752184856) (lf 10805780617) (lf 10805780617)) (node (lf 16711688377) (lf 8855419040162426601526) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 1130525562998865952) (lf 15101321377) (lf 15101321377)) (node (lf 3440955) (lf 7305703376888051138596) (lf 3440955) (lf 3440955))) (node (node (lf 15100813469) (lf 8486403079600620503068) (lf 15100813469) (lf 15100813469)) (node (lf 1614019) (lf 1080969472141819968) (lf 1614019) (lf 1614019)) (node (lf 16175177957) (lf 5903588682303826657288) (lf 16175177957) (lf 16175177957)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 1080973869248479243) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11544125602) (lf 8412724198492798189612) (lf 11544125602) (lf 11544125602)) (node (lf 6375989323) (lf 1080983764853407834) (lf 6375989323) (lf 6375989323)) (node (lf 17249018041) (lf 7305631306099873546252) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537312403) (lf 7084360455804573614104) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 1008905279691817012) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2039961) (lf 1130500272888872972) (lf 2039961) (lf 2039961)) (node (lf 3408153) (lf 828750302701420570) (lf 3408153) (lf 3408153))) (node (node (lf 18143888236557) (lf 1035911485635477528) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 9150620988537844842550) (lf 12953575607) (lf 12953575607)) (node (lf 15504007331) (lf 1130514568285077542) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 1071961176059789350) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 8855419025868775440412) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 981894678385999944) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438291535) (lf 6125039683181291503624) (lf 69826438291535) (lf 69826438291535)) (lf 3539327)))) (node (node (node (node (lf 548869) (lf 1116978477548142603) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 1116978477951549468) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 1080973870188331080) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011731837104) (lf 882806691161735176) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 139271) (lf 1080987063388209163) (lf 139271) (lf 139271)) (node (lf 130304007577741) (lf 7379517383576880857140) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 1117015861346893920) (lf 5839151171) (lf 5839151171)) (node (lf 1157561459784024256) (lf 855771900062990356) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10268893331) (lf 8043645190834743672856) (lf 10268893331) (lf 10268893331)) (node (lf 1396180759362289686) (lf 7896071254737473241142) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1126020317460381850) (lf 1130512368188047382) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309863) (lf 8781397864592202580000) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 8855247889082935050268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595545776) (lf 963875880487796800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941383) (lf 1130534360165761072) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 107764891713604) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 963869282075574283) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 819749698637578284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399305) (lf 1026938369899003990) (lf 14027399305) (lf 14027399305)) (node (lf 2056403) (lf 7674755336560062316552) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 136347495776267) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 864790091615698996) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641470535) (lf 1117019159881777254) (lf 52232641470535) (lf 52232641470535)) (node (lf 3547567) (lf 999903580813770772) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 8043744270026546003992) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614297269) (lf 900819989488533558) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321435) (lf 1130525562596212762) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 1071961175657136160) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 8043645193033766928412) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1026926275271098432) (lf 14161600707) (lf 14161600707)) (node (lf 8121098341) (lf 1130534361507938372) (lf 8121098341) (lf 8121098341)) (node (lf 3359083) (lf 891820491110137924) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074183301) (lf 963875879145439243) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 900814491930394668) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906513037) (lf 8855446081551400173658) (lf 15906513037) (lf 15906513037)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 6641602569237720039448) (lf 12013756563) (lf 12013756563)) (node (lf 450611) (lf 8855401024664405458996) (lf 450611) (lf 450611)) (node (lf 2040023) (lf 1130512367248523272) (lf 2040023) (lf 2040023)) (node (lf 3260687) (lf 882806692101259286) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 8486511163792654336024) (lf 1269787) (lf 1269787)) (node (lf 3422904347) (lf 8486511180285328752694) (lf 3422904347) (lf 3422904347)) (node (lf 141302345375905) (lf 1130500274499485732) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 1071961175925571620) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938201) (lf 8043744272225569259548) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369576645) (lf 8412679177889687191624) (lf 15369576645) (lf 15369576645)) (node (lf 15906676909) (lf 5682263782215928414216) (lf 15906676909) (lf 15906676909)) (lf 3449251))) (node (node (node (lf 13490135177) (lf 1035945568885194763) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 1008900882987483180) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1080983765792981082) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 828755799320117260) (lf 2056429) (lf 2056429))) (node (node (lf 10537345173) (lf 8412526029114077249560) (lf 10537345173) (lf 10537345173)) (node (lf 101716973740181) (lf 8486529193584326639668) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711753881) (lf 1130525561656688652) (lf 16711753881) (lf 16711753881)) (node (lf 3244315) (lf 828753601236353050) (lf 3244315) (lf 3244315))) (node (node (lf 1946378253) (lf 9150666008041444212760) (lf 1946378253) (lf 1946378253)) (node (lf 21475369008) (lf 9150666024534118629430) (lf 21475369008) (lf 21475369008)) (node (lf 6778560549) (lf 1130500274902138922) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 104465954062378) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 8486511165991677591580) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 8855446071655795523656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16108085478) (lf 855771899257683976) (lf 16108085478) (lf 16108085478)) (lf 900803493189845003)))) (node (node (node (node (lf 548883) (lf 864785690750451723) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 8264952087519248678956) (lf 15369281669) (lf 15369281669)) (node (lf 4899512329) (lf 8486484176279750525014) (lf 4899512329) (lf 4899512329)) (node (lf 1153054011597390000) (lf 1071957875511640072) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 647179) (lf 1035953265466703883) (lf 647179) (lf 647179)) (node (lf 8707709976289488486564) (lf 8412535051706494795828) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728707) (lf 1035953267077333092) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 6272631656766815633428) (lf 3219847) (lf 3219847))) (node (node (lf 12282159251) (lf 864774698452910104) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 8486367065097252634678) (lf 105015777091751) (lf 105015777091751)) (node (lf 191321466421276) (lf 1130534358420930582) (lf 191321466421276) (lf 191321466421276)) (node (lf 3260715) (lf 855780696961450016) (lf 3260715) (lf 3260715))) (node (node (lf 846764701413179532) (lf 7379517370382741323804) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602263833815416992) (lf 8265123235300205346880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108016365720846534) (lf 138002669437008) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3277151) (lf 122058542874718) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 1026919677798285323) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 8412580083304722071596) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328519692063694858) (lf 1035945569153761366) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 136347898544139) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 8265042163909842763828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 1117024657439916144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227913) (lf 7231844335302459260950) (lf 3227913) (lf 3227913))) (node (node (lf 10268893321) (lf 963853890255241240) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 8486466144289054965814) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 1130496975696117792) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 8781541979780278698016) (lf 3359031) (lf 3359031))) (node (node (lf 35736342700049) (lf 864776897476165660) (lf 35736342700049) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 1035933474525855808) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1621357445350457416) (lf 1130534361642156102) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3539307) (lf 999907981678854214) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73735) (lf 1035933474257109003) (lf 73735) (lf 73735)) (node (lf 101166882275464) (lf 8486466138791496826924) (lf 101166882275464) (lf 101166882275464)) (node (lf 129756332376204) (lf 1026940568922259546) (lf 129756332376204) (lf 129756332376204)) (node (lf 16577781975) (lf 6493929530858903093260) (lf 16577781975) (lf 16577781975))) (node (node (lf 29138736029715) (lf 8043555118842196099096) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 8412697181293080428596) (lf 12148170899) (lf 12148170899)) (node (lf 15101255833) (lf 1130534357481406472) (lf 15101255833) (lf 15101255833)) (node (lf 3195157) (lf 1071957876451164182) (lf 3195157) (lf 3195157))) (node (node (lf 10404368996933625331722) (lf 1008889887871205400) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 172626681348122) (lf 1008906380545622070) (lf 172626681348122) (lf 172626681348122)) (node (lf 7181475939) (lf 1130525563267301412) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 104465954029606) (lf 3473729) (lf 3473729))) (node (node (lf 1335331) (lf 963856089278496796) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 9150548940839411433544) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574827) (lf 828744803935240200) (lf 69826572574827) (lf 69826572574827)) (lf 3219847))) (node (node (node (lf 352267) (lf 117656200593419) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 8855464099248444571744) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941693) (lf 7305703363693911605260) (lf 1941693) (lf 1941693))) (node (node (lf 99516339626117) (lf 9150395792063801491480) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447573) (lf 1026919679543509044) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087627) (lf 138001461182484) (lf 6376087627) (lf 6376087627)) (node (lf 3178785) (lf 8781415875692177211418) (lf 3178785) (lf 3178785))) (node (node (lf 1946329101) (lf 7895981168451274506268) (lf 1946329101) (lf 1946329101)) (node (lf 106115691421873) (lf 8043681241621995257920) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909249589412) (lf 1130512369530224682) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244363) (lf 999900283755282474) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 1008892086894460956) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1026930673317609544) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958118) (lf 7674566185375712411656) (lf 1958118) (lf 1958118)) (lf 83571339624459)))) (node (node (node (node (lf 1335429) (lf 1008900880973791243) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 7896026213243641315372) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 981902374967394390) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 999903580008464392) (lf 811059) (lf 811059))) (node (node (lf 9961593105863934033926) (lf 1117018059967332359) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 8707709976289488437388) (lf 9150404814656219037748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 9150666049822886068324) (lf 14430134419) (lf 14430134419)) (node (lf 3285391) (lf 855780696156143636) (lf 3285391) (lf 3285391))) (node (node (lf 963870386017198226) (lf 8043681219631762702360) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651925158) (lf 7896107283534492270646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001999) (lf 1130496975293464602) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522861) (lf 882806692772347936) (lf 3522861) (lf 3522861))) (node (node (lf 1826977) (lf 8412535038512355262492) (lf 1826977) (lf 1826977)) (node (lf 5033746499) (lf 981890280339488832) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 138001998397510) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 999906881764573252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 98964502642699) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 864785694911365164) (lf 11208532105) (lf 11208532105)) (node (lf 14027415749) (lf 1080981565830152278) (lf 14027415749) (lf 14027415749)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 8043483061248158040088) (lf 5570224147) (lf 5570224147)) (node (lf 12953460909) (lf 8855337974269622157364) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 1130491476527284232) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 828752501456273430) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 8265123213309972791320) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184565) (lf 963870384271835190) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510223393) (lf 1130511269347491872) (lf 6510223393) (lf 6510223393)) (node (lf 3506487) (lf 828755800930730020) (lf 3506487) (lf 3506487))) (node (node (lf 10625756950164750401552) (lf 7896107269240841109532) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1459221259681832964) (lf 1080969471202246720) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1630363545429098538) (lf 1130534362313244752) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359091) (lf 7674737355146901635140) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 1008916274136809479) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 8265123224305089069100) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 1035947768177016922) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 855768600991186956) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 774702705905336344) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1482805) (lf 9150566944242804670516) (lf 1482805) (lf 1482805)) (node (lf 2040033) (lf 1130491476795719692) (lf 2040033) (lf 2040033)) (node (lf 3211543) (lf 1071961174986047510) (lf 3211543) (lf 3211543))) (node (node (lf 14698111123) (lf 9150611964845915668504) (lf 14698111123) (lf 14698111123)) (node (lf 12685058221) (lf 9150611981338590085174) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 138001058676774) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 936849888703545382) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 8265123215508996046876) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 8486484168583169130568) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574767) (lf 8191029983444245594120) (lf 69826572574767) (lf 69826572574767)) (lf 3408255))) (node (node (node (lf 9887580933094851559428) (lf 1035947767908483083) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1351106279510409228) (lf 9150620983040286703660) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298454544) (lf 8855473106447699329120) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 210015244697694) (lf 8781541968785162420236) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 6641530511650192507012) (lf 8043600154838469885976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846777897163571348) (lf 1035926878798266420) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232909905995) (lf 1130491477466808342) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326241) (lf 936849887898239002) (lf 3326241) (lf 3326241))) (node (node (lf 103914654638235) (lf 7084360458003596869660) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691323553) (lf 900825485704495168) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449927751) (lf 1130534359763107882) (lf 7449927751) (lf 7449927751)) (node (lf 3211601) (lf 936853187506864170) (lf 3211601) (lf 3211601))) (node (node (lf 10773348927599370608644) (lf 9150611967044938924060) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1035945575462789314) (lf 1035937872572366920) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129856716849) (lf 6493992579054663139336) (lf 62129856716849) (lf 62129856716849)) (lf 963856087935844363))))) (node (node (node (node (node (lf 90117) (lf 85769020735499) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 1116978477548781596) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 1117002666804592712) (lf 4899528773) (lf 4899528773)) (node (lf 132507057660081) (lf 8781415865796572561416) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11611119757) (lf 1026943867054456843) (lf 11611119757) (lf 11611119757)) (node (lf 103915728511141) (lf 9150666019036560490540) (lf 103915728511141) (lf 103915728511141)) (node (lf 131956429430984) (lf 123153758896224) (lf 131956429430984) (lf 131956429430984)) (node (lf 17248952545) (lf 855768601528057876) (lf 17248952545) (lf 17248952545))) (node (node (lf 10256777027746147745798) (lf 9150404799263056248856) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 30239992635415) (lf 1080962875072053300) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 138001058545686) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211559) (lf 6494001599448057430048) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 8412526031313100505116) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197695649) (lf 8265105220901695832128) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526599) (lf 1130514568956166192) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408215) (lf 909831590145245232) (lf 3408215) (lf 3408215)))) (node (node (node (lf 106663500726404) (lf 819754091852234763) (lf 106663500726404) (lf 106663500726404)) (node (lf 10847144907794593103878) (lf 819749697295401004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399365) (lf 9150593984532266614870) (lf 14027399365) (lf 14027399365)) (node (lf 2023635) (lf 8191237149027105013768) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 1117019159478976523) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 8265006135112823734324) (lf 7449468971) (lf 7449468971)) (node (lf 1613973) (lf 126452293779558) (lf 1613973) (lf 1613973)) (node (lf 3416479) (lf 999900282278887444) (lf 3416479) (lf 3416479))) (node (node (lf 18143619751945) (lf 8855337958876459368472) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719541) (lf 900819988146356278) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364418639) (lf 1130512368456482842) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 882809991307231264) (lf 3309873) (lf 3309873))) (node (node (lf 1826967) (lf 819740902544556060) (lf 1826967) (lf 1826967)) (node (lf 14161584323) (lf 9150593972437638709312) (lf 14161584323) (lf 14161584323)) (node (lf 8121098343) (lf 1130512371275055172) (lf 8121098343) (lf 8121098343)) (node (lf 3457381) (lf 936859785516154954) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 1026920777309929483) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 8486403088396713525292) (lf 11879620745) (lf 11879620745)) (node (lf 15906463885) (lf 8412724223781565628506) (lf 15906463885) (lf 15906463885)) (node (lf 8523800631) (lf 7305577262904345001996) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 8855139800492854706200) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 8412679166894570913844) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 138001058430984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 828759098526138390) (lf 3162383) (lf 3162383))) (node (node (lf 12416458905) (lf 9150566928849641881624) (lf 12416458905) (lf 12416458905)) (node (lf 136902151184537) (lf 9150566945342316298294) (lf 136902151184537) (lf 136902151184537)) (node (lf 17248821457) (lf 1130534359092019232) (lf 17248821457) (lf 17248821457)) (node (lf 3473723) (lf 104465954013220) (lf 3473723) (lf 3473723))) (node (node (lf 12953329817) (lf 8855337961075482624028) (lf 12953329817) (lf 12953329817)) (node (lf 15369543875) (lf 1116998269160849472) (lf 15369543875) (lf 15369543875)) (node (lf 1974509) (lf 6051162634893771505672) (lf 1974509) (lf 1974509)) (lf 3375481))) (node (node (node (lf 9740205143287027277830) (lf 109959619084299) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1409195) (lf 8486511174787770613804) (lf 1409195) (lf 1409195)) (node (lf 7449731147) (lf 1117012562409242714) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477880) (lf 855774098549407756) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12147925139) (lf 7379508360984463310872) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 8855446060660679245876) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950537) (lf 138001058463756) (lf 16711950537) (lf 16711950537)) (node (lf 3490073) (lf 855771900465643546) (lf 3490073) (lf 3490073))) (node (node (lf 2214830107) (lf 1080947480969691160) (lf 2214830107) (lf 2214830107)) (node (lf 12886466742) (lf 1035927978309894198) (lf 12886466742) (lf 12886466742)) (node (lf 1035953273856082082) (lf 1130517866820010022) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 828759099868315690) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 9150566931048665137180) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 8412724213885960978504) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 6272613635771236352008) (lf 69826438291503) (lf 69826438291503)) (lf 774702701744422923)))) (node (node (node (node (lf 286727) (lf 85770362912779) (lf 286727) (lf 286727)) (node (lf 15369347237) (lf 6715425585324827770924) (lf 15369347237) (lf 15369347237)) (node (lf 4899528713) (lf 1117002667207360584) (lf 4899528713) (lf 4899528713)) (node (lf 1085498367919390896) (lf 891813890416492552) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385041) (lf 1117015860944044039) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 7896026217641687826484) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151123) (lf 1035953265735155812) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 7231844334202947633172) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834835) (lf 8265006119719660945432) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 8043645207327418089526) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794715) (lf 1130514567211335702) (lf 794715) (lf 794715)) (node (lf 3326247) (lf 828755800662294560) (lf 3326247) (lf 3326247))) (node (node (lf 846764701413228692) (lf 9150395794262824747036) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595545760) (lf 8855401031261475225664) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941351) (lf 16845881528) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178845) (lf 108864403341382) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483101701) (lf 981883680853491723) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 7379562415175108132908) (lf 12282290339) (lf 12282290339)) (node (lf 936859236700815496) (lf 8855464093750886432854) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056371) (lf 8191291192222633558024) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 8456585227) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 9150449850652492824628) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470487) (lf 1117024657037197418) (lf 52232641470487) (lf 52232641470487)) (node (lf 3383707) (lf 8781650059574266019860) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462613) (lf 8265105198911463276568) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 8043744286519220420662) (lf 12953526455) (lf 12953526455)) (node (lf 15101321431) (lf 1130534358689366042) (lf 15101321431) (lf 15101321431)) (node (lf 3473717) (lf 7305793446681575456800) (lf 3473717) (lf 3473717))) (node (node (lf 35736342732825) (lf 8265006121918684200988) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235342531) (lf 8855464081656258527296) (lf 15235342531) (lf 15235342531)) (node (lf 7584129097) (lf 1130514570432561222) (lf 7584129097) (lf 7584129097)) (node (lf 3391851) (lf 936856487383924804) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 981890277923356683) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275492) (lf 8043744281021662281772) (lf 101166882275492) (lf 101166882275492)) (node (lf 15906414733) (lf 9150593986731289870426) (lf 15906414733) (lf 15906414733)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 7084324427007554584600) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 9150548929844295155764) (lf 417811) (lf 417811)) (node (lf 1761433) (lf 1130514566271811592) (lf 1761433) (lf 1761433)) (node (lf 3293455) (lf 891813891356016662) (lf 3293455) (lf 3293455))) (node (node (lf 1946378259) (lf 1008889886529028120) (lf 1946378259) (lf 1946378259)) (node (lf 21072592938) (lf 1008906379203444790) (lf 21072592938) (lf 21072592938)) (node (lf 1153045214564843680) (lf 138001058660388) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375425) (lf 828755801064947750) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454621) (lf 8265105201110486532124) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495621) (lf 8486466154184659615816) (lf 13490495621) (lf 13490495621)) (node (lf 1941677) (lf 5903624711100845686792) (lf 1941677) (lf 1941677)) (lf 3506553))) (node (node (node (lf 109961364447364) (lf 117654858416139) (lf 109961364447364) (lf 109961364447364)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1117012562812010586) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 855777397084340236) (lf 2056381) (lf 2056381))) (node (node (lf 99516071190661) (lf 8486313005409049673752) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996995749) (lf 1026919678201331764) (lf 103915996995749) (lf 103915996995749)) (node (lf 1117015867253129368) (lf 1130534357749841932) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3277083) (lf 855777398023864346) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1080947481909264408) (lf 18143888187405) (lf 18143888187405)) (node (lf 21475368992) (lf 1080963974583681078) (lf 21475368992) (lf 21475368992)) (node (lf 1603336999258325028) (lf 138001058709546) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 882806693443436586) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 1008892085552283676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 9150593976835685220424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16108085478) (lf 7231844327605877866504) (lf 16108085478) (lf 16108085478)) (lf 1008889885857349643)))) (node (node (node (node (lf 548899) (lf 900814488306286599) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 8486313016404165951532) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416009) (lf 981902373625217110) (lf 5436416009) (lf 5436416009)) (node (lf 974947) (lf 882809989696618504) (lf 974947) (lf 974947))) (node (node (lf 385031) (lf 125351439925259) (lf 385031) (lf 385031)) (node (lf 8707655931444491223180) (lf 8486322028001467220020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728659) (lf 1080989262411546724) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 6493992585651732906004) (lf 3227907) (lf 3227907))) (node (node (lf 14429642899) (lf 8855301930079440338968) (lf 14429642899) (lf 14429642899)) (node (lf 105015777091735) (lf 864791191127326774) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 1130491477735243802) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7674638256163890004000) (lf 3375405) (lf 3375405))) (node (node (lf 1319067) (lf 7896026204447548293148) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 8412697187890150195264) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 138003608961118) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 130854635896942) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 1035926877187244043) (lf 4630618117) (lf 4630618117)) (node (lf 126456052375714) (lf 8486367059599694495788) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385788735498) (lf 8855473100950141190230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126035161941164210) (lf 5903624713299868942348) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1812111379) (lf 6641530511643681980440) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 8412616116499787612212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419007622332438) (lf 1130480481410842632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260681) (lf 7674566193072293806102) (lf 3260681) (lf 3260681))) (node (node (lf 12416393367) (lf 8855401009271242670104) (lf 12416393367) (lf 12416393367)) (node (lf 16711622839) (lf 963870382929657910) (lf 16711622839) (lf 16711622839)) (node (lf 6510338129) (lf 1130500274231050272) (lf 6510338129) (lf 6510338129)) (node (lf 3408183) (lf 8781587015776552484896) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293657) (lf 8855301932278463594524) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 8855473088855513284672) (lf 1613893) (lf 1613893)) (node (lf 61030076801067) (lf 1130525565817438282) (lf 61030076801067) (lf 61030076801067)) (node (lf 3285391) (lf 1071965575716913222) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 105560230330379) (lf 188423) (lf 188423)) (node (lf 101166882259080) (lf 963864885371519020) (lf 101166882259080) (lf 101166882259080)) (node (lf 129755929673868) (lf 8855464095949909688410) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577781943) (lf 828744804203675660) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 8264916047727113371672) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 8486484157588052852788) (lf 12282388643) (lf 12282388643)) (node (lf 16711868617) (lf 1130484879725854732) (lf 16711868617) (lf 16711868617)) (node (lf 3227925) (lf 882809990636142614) (lf 3227925) (lf 3227925))) (node (node (lf 10537361555) (lf 8486529178191163850776) (lf 10537361555) (lf 10537361555)) (node (lf 12953559221) (lf 8486529194683838267446) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 1130534359360454692) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 882806693175001126) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 8855401011470265925660) (lf 2617548835) (lf 2617548835)) (node (lf 1876165) (lf 963880279876485192) (lf 1876165) (lf 1876165)) (node (lf 69826572574823) (lf 7231799291609604079624) (lf 69826572574823) (lf 69826572574823)) (lf 3416479))) (node (node (node (lf 614411) (lf 1008926169741606923) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 1026915281496997932) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396644407632502259728) (lf 9150612004428334268512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754267504828) (lf 891813890684928012) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10537312389) (lf 810731504266543128) (lf 10537312389) (lf 10537312389)) (node (lf 101716973625493) (lf 1035926877456089140) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087579) (lf 1130525562193559572) (lf 6376087579) (lf 6376087579)) (node (lf 3211553) (lf 855780696558796826) (lf 3211553) (lf 3211553))) (node (node (lf 10477894764999764770828) (lf 8043555121041219354652) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691389105) (lf 8265042170506912530496) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062975421309026468) (lf 1130514568553513002) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260747) (lf 1071957877793341482) (lf 3260747) (lf 3260747))) (node (node (lf 55528894275589) (lf 8486529180390187106332) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 8855464086054305038408) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974385) (lf 8191075019440519381000) (lf 1974385) (lf 1974385)) (lf 774704900767711243)))) (node (node (node (node (lf 1597573) (lf 1035922479140667403) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 8043600165833586163756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 8412724221582542372950) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 1071961174046523400) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 1117018059967332363) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 819754096684089396) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1080989263351119972) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 104465953882132) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 8265042148516679974936) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 8043681236124437119030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 1130500273828397082) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 891813892027105312) (lf 3178801) (lf 3178801))) (node (node (lf 1269911) (lf 8486322014807327686684) (lf 1269911) (lf 1269911)) (node (lf 5570650179) (lf 8412724209487914467392) (lf 5570650179) (lf 5570650179)) (node (lf 9076870067985174806694) (lf 138002266832970) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539297) (lf 1071964475802632260) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 864791188308672523) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 7896107278036934131756) (lf 12416589991) (lf 12416589991)) (node (lf 15906513099) (lf 1117010363385987158) (lf 15906513099) (lf 15906513099)) (node (lf 8121147479) (lf 6493920523659648335884) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 8264843990133075312664) (lf 5570256915) (lf 5570256915)) (node (lf 16174686381) (lf 9150485879449511854132) (lf 16174686381) (lf 16174686381)) (node (lf 14967038103) (lf 1130493675550572552) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 828753600967917590) (lf 3195149) (lf 3195149))) (node (node (lf 10268876937) (lf 8412697165899917639704) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 8265123229802647207990) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457250336) (lf 1130512368859136032) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522871) (lf 855777398694952996) (lf 3522871) (lf 3522871))) (node (node (lf 10625756967207516176400) (lf 8043681221830785957916) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13490495683) (lf 1116998268758081600) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545428901930) (lf 1130534363252768862) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391859) (lf 7674755369545411149892) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13745036271621) (lf 1008916274136809483) (lf 13745036271621) (lf 13745036271621)) (node (lf 7181017131) (lf 8412697176895033917484) (lf 7181017131) (lf 7181017131)) (node (lf 6376005711) (lf 8855473103149164445786) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 7305604284502109274124) (lf 25233924214) (lf 25233924214))) (node (node (lf 86321931657363) (lf 9150359763266782461976) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387137825643986964) (lf 981883683269722164) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843353) (lf 1130493675819008012) (lf 1843353) (lf 1843353)) (node (lf 3227927) (lf 8191246163922941165590) (lf 3227927) (lf 3227927))) (node (node (lf 119857237680274) (lf 1026904286380720152) (lf 119857237680274) (lf 119857237680274)) (node (lf 12685058205) (lf 1026920779055136822) (lf 12685058205) (lf 12685058205)) (node (lf 15369789635) (lf 138001461329958) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 999900283486847014) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 8412697168098940895260) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 981894677043822664) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 5903651732698609958920) (lf 69826438324327) (lf 69826438324327)) (lf 3441023))) (node (node (node (lf 9887652990688889487364) (lf 119853881704459) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1035922480751755308) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 9150621011627589025888) (lf 15101206729) (lf 15101206729)) (node (lf 1720444884563640414) (lf 828744804740546580) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 8264961083723387158552) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 1080962874132480052) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232909905947) (lf 1130493676490096662) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178789) (lf 909831588668850202) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 7379508363183486566428) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 8855337980866691924032) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 138001058758704) (lf 7449927719) (lf 7449927719)) (node (lf 3244369) (lf 999903582290165802) (lf 3244369) (lf 3244369))) (node (node (lf 11611185315) (lf 1026906485403975708) (lf 11611185315) (lf 11611185315)) (node (lf 126458200129735) (lf 8855473093253559795784) (lf 126458200129735) (lf 126458200129735)) (node (lf 7583965233) (lf 828753600028393480) (lf 7583965233) (lf 7583965233)) (lf 981870486713761803))))) (node (node (node (node (node (lf 155653) (lf 1080949679992307723) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 85770363551772) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 109959619362888) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419117745) (lf 855780695350837256) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 94568470126724) (lf 1035951066443415563) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318390243469) (lf 1080958477025542188) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 9150666047623862812768) (lf 1728595) (lf 1728595)) (node (lf 17248952513) (lf 7305604288900155785236) (lf 17248952513) (lf 17248952513))) (node (node (lf 10256777044238889312262) (lf 7379562404179991855128) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 65424633159703) (lf 1116991672091082804) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331868826) (lf 138001461198870) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227943) (lf 828753601639006240) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638221) (lf 8486313007608072929308) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197630113) (lf 8412679173491640680512) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526567) (lf 1130517867491098672) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 999903582692818992) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 864790088797028363) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 8855256905078282829868) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 1008923972731666518) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023603) (lf 7674737322161552801800) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 126452293746699) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 8412580087702768582708) (lf 7449468967) (lf 7449468967)) (node (lf 14094467220) (lf 9150666050922397696102) (lf 14094467220) (lf 14094467220)) (node (lf 3449251) (lf 891817189756682260) (lf 3449251) (lf 3449251))) (node (node (lf 1261025489527685140) (lf 9150485864056349065240) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416639157) (lf 8855337975369133785142) (lf 12416639157) (lf 12416639157)) (node (lf 12913153249393756520526) (lf 1130514567479771162) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3375413) (lf 909831589071503392) (lf 3375413) (lf 3375413))) (node (node (lf 1827007) (lf 7379562406379015110684) (lf 1827007) (lf 1827007)) (node (lf 15235326147) (lf 1008911878103760960) (lf 15235326147) (lf 15235326147)) (node (lf 7584145481) (lf 1130514570298343492) (lf 7584145481) (lf 7584145481)) (node (lf 3539301) (lf 999913478834339920) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074117765) (lf 1116992771199516683) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 900814490588217388) (lf 12416491657) (lf 12416491657)) (node (lf 15906513093) (lf 8486511200076538052698) (lf 15906513093) (lf 15906513093)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 9150287705672744402968) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8486466143189543338036) (lf 3691421747) (lf 3691421747)) (node (lf 1843415) (lf 138001461084168) (lf 1843415) (lf 1843415)) (node (lf 3211535) (lf 855780696290361366) (lf 3211535) (lf 3211535))) (node (node (lf 12416393353) (lf 981868290106933272) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 981884782781349942) (lf 16711622809) (lf 16711622809)) (node (lf 15101206689) (lf 1130494776941264932) (lf 15101206689) (lf 15101206689)) (node (lf 3506491) (lf 999900283352629284) (lf 3506491) (lf 3506491))) (node (node (lf 15101075617) (lf 9150485866255372320796) (lf 15101075617) (lf 15101075617)) (node (lf 15369543875) (lf 8043744296414825070664) (lf 15369543875) (lf 15369543875)) (node (lf 16175177901) (lf 6272523563778688778248) (lf 16175177901) (lf 16175177901)) (lf 3408249))) (node (node (node (lf 10268778629) (lf 1008923970718318603) (lf 10268778629) (lf 10268778629)) (node (lf 11544125602) (lf 8855446056262632734764) (lf 11544125602) (lf 11544125602)) (node (lf 6375989319) (lf 119855224012890) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 7305649320498383061004) (lf 2056411) (lf 2056411))) (node (node (lf 86321931657349) (lf 7896017195049270280216) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447603) (lf 9150593965840568942644) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101141145) (lf 138001461116940) (lf 15101141145) (lf 15101141145)) (node (lf 3162395) (lf 7305631313796454940698) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 1116976278525526040) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1080963973644107830) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130525563401519142) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 855780697632538666) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 981870489130188828) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 8486511190180933402696) (lf 56630687948871) (lf 56630687948871)) (node (lf 110620845065368920025317422) (lf 6493974564656153624584) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 864774695634010123)))) (node (node (node (node (lf 548871) (lf 810742494416699403) (lf 548871) (lf 548871)) (node (lf 12148056197) (lf 7379508371979579588652) (lf 12148056197) (lf 12148056197)) (node (lf 5436416069) (lf 8265123247394833252438) (lf 5436416069) (lf 5436416069)) (node (lf 9445818464107209818288) (lf 936849886690279432) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 647185) (lf 1117015860944044043) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 8043600170231632674868) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761491) (lf 8855473108646722584676) (lf 1761491) (lf 1761491)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075))) (node (node (lf 12282175639) (lf 8412580072309605793816) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957927) (lf 8265006136212335362102) (lf 101717107957927) (lf 101717107957927)) (node (lf 745501) (lf 1130517865746268182) (lf 745501) (lf 745501)) (node (lf 3162411) (lf 855777398426517536) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413228684) (lf 810733703289798684) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595480224) (lf 9150548936441364922432) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 138001998348358) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293533) (lf 111063426596938) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4630585349) (lf 1008905279020367879) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 7896071249239915102252) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 9150611998930776129622) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 8781650052977196253192) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 1117024657037197323) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 7896107282434980642868) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 131949851967594) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 6493974572352735019030) (lf 3178761) (lf 3178761))) (node (node (lf 10805780631) (lf 8412679151501408124952) (lf 10805780631) (lf 10805780631)) (node (lf 106115288719513) (lf 8265105215404137693238) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967070935) (lf 1130493677161185312) (lf 14967070935) (lf 14967070935)) (node (lf 3506485) (lf 7674737335355692335136) (lf 3506485) (lf 3506485))) (node (node (lf 53328528777241) (lf 8412580074508629049372) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 9150611986836148224064) (lf 14161633475) (lf 14161633475)) (node (lf 8121000009) (lf 1130517868967493702) (lf 8121000009) (lf 8121000009)) (node (lf 3441003) (lf 999906882167226436) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221798021) (lf 1008911876090232843) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 8265105209906579554348) (lf 96768164659336) (lf 96768164659336)) (node (lf 129756332376260) (lf 1008926171754922074) (lf 129756332376260) (lf 129756332376260)) (node (lf 16712130775) (lf 6051207673089068548108) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 7379472332187444281368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 963869284760207412) (lf 12282405043) (lf 12282405043)) (node (lf 15101255881) (lf 1130517864806744072) (lf 15101255881) (lf 15101255881)) (node (lf 3326223) (lf 936849887629803542) (lf 3326223) (lf 3326223))) (node (node (lf 6107144219) (lf 8855446045267516456984) (lf 6107144219) (lf 6107144219)) (node (lf 21072592922) (lf 8855446061760190873654) (lf 21072592922) (lf 21072592922)) (node (lf 1859683) (lf 138001461313572) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 828759099599880230) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454617) (lf 8412679153700431380508) (lf 123708011454617) (lf 123708011454617)) (node (lf 15369576645) (lf 963880278534307912) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 828743704423596040) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 106507) (lf 1080981565829988363) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 8486529217773582450784) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105581) (lf 7305676342096147333132) (lf 2105581) (lf 2105581))) (node (node (lf 10268876933) (lf 810731502924365848) (lf 10268876933) (lf 10268876933)) (node (lf 103915996995733) (lf 8855464075059188760628) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1130488178797658132) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 7674611231267590848538) (lf 3293467) (lf 3293467))) (node (node (lf 2214830101) (lf 1116976278928293912) (lf 2214830101) (lf 2214830101)) (node (lf 175926222913568) (lf 1116992771602710582) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757741859012) (lf 138001461362730) (lf 129757741859012) (lf 129757741859012)) (node (lf 3162443) (lf 891813892698193962) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 8855446047466539712540) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1008916276150272072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1966319) (lf 7305631303900850290696) (lf 1966319) (lf 1966319)) (lf 83569997447179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864884028997643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 9150395803058917769260) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101424440460528091144) (lf 8855419057754612645974) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 974899) (lf 891817188951375880) (lf 974899) (lf 974899))) (node (node (lf 647175) (lf 1080989262411497479) (lf 647175) (lf 647175)) (node (lf 8707709976289488486540) (lf 819754095341912116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 1117018059967381604) (lf 14698602707) (lf 14698602707)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619))) (node (node (lf 118209782145171) (lf 9150449835259330035736) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 9150449851752004452406) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 1130493676758532122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440941) (lf 8781442900588476366880) (lf 3440941) (lf 3440941))) (node (node (lf 1319063) (lf 8043600157037493141532) (lf 1319063) (lf 1319063)) (node (lf 4765294659) (lf 981890278997311552) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 138004682702958) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375457) (lf 891820490707484740) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 1080962874132037643) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 864785693569187884) (lf 11879637157) (lf 11879637157)) (node (lf 14698504387) (lf 9150621006130030886998) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 7379400274593406222360) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333678096) (lf 8486403092794760036404) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248573974) (lf 1130485978969063432) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293449) (lf 6272631657866327261206) (lf 3293449) (lf 3293449))) (node (node (lf 88520954912905) (lf 9150548914451132366872) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526453) (lf 8855401025763917086774) (lf 12953526453) (lf 12953526453)) (node (lf 6510338081) (lf 138001058627616) (lf 6510338081) (lf 6510338081)) (node (lf 3424567) (lf 8781650066171335786528) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293649) (lf 9150449837458353291292) (lf 53330676293649) (lf 53330676293649)) (node (lf 1459205866317692932) (lf 9150620994035402981440) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 999910180702109770) (lf 3342703) (lf 3342703)))) (node (node (node (lf 319495) (lf 1116998268757737483) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 9150548925446248644652) (lf 1400875) (lf 1400875)) (node (lf 129756332327052) (lf 9150612001129799385178) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577650871) (lf 6272586616372495335436) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029701) (lf 8412490000317058220056) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282388627) (lf 981883681927544884) (lf 12282388627) (lf 12282388627)) (node (lf 16711868569) (lf 1130485979237498892) (lf 16711868569) (lf 16711868569)) (node (lf 3277077) (lf 936853186164686870) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 1026904285038542872) (lf 14698127515) (lf 14698127515)) (node (lf 12953559213) (lf 1026920777712959542) (lf 12953559213) (lf 12953559213)) (node (lf 7181459523) (lf 1130496976098770982) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 9150548916650155622428) (lf 2885984291) (lf 2885984291)) (node (lf 1613957) (lf 8265123239698251857992) (lf 1613957) (lf 1613957)) (node (lf 62129856897103) (lf 7305586267904576503816) (lf 62129856897103) (lf 62129856897103)) (lf 3359103))) (node (node (node (lf 1155085) (lf 1026940568519524359) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458380) (lf 1035922479409578028) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716465226540187664) (lf 1026943868799320160) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884563640414) (lf 909831587729326092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12147990677) (lf 7379517368183718068248) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 8855473082258443518004) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586635) (lf 1130534358286712852) (lf 6107586635) (lf 6107586635)) (node (lf 3244321) (lf 104465953931290) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397525) (lf 8855211860285916020764) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 8412616123096857378880) (lf 106115691389089) (lf 106115691389089)) (node (lf 129757741613220) (lf 1130517867088445482) (lf 129757741613220) (lf 129757741613220)) (node (lf 3342667) (lf 891817191233077290) (lf 3342667) (lf 3342667))) (node (node (lf 10773348927599370608674) (lf 1026906484061798428) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117661167575234) (lf 9150611991234194735176) (lf 117661167575234) (lf 117661167575234)) (node (lf 7584211025) (lf 8781370829800298774536) (lf 7584211025) (lf 7584211025)) (lf 810733698323546123)))) (node (node (node (node (lf 1335443) (lf 1116987273641295879) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 8486511197877514797142) (lf 14027399367) (lf 14027399367)) (node (lf 1666396739890462770) (lf 7305793433487435923464) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 125352782102539) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 7379562419573154644020) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1117018060370149476) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 882806691967041556) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 8412616101106624823320) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 8265042165009354391606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 138001058578458) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211569) (lf 936849888300892192) (lf 3211569) (lf 3211569))) (node (node (lf 1564827) (lf 819740901202378780) (lf 1564827) (lf 1564827)) (node (lf 6644392003) (lf 8486511185782886891584) (lf 6644392003) (lf 6644392003)) (node (lf 7584145509) (lf 138002669486160) (lf 7584145509) (lf 7584145509)) (node (lf 3375461) (lf 936857586492899398) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 963870381587218443) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 8043681230626878980140) (lf 11879637129) (lf 11879637129)) (node (lf 14027415693) (lf 9150666042126304673878) (lf 14027415693) (lf 14027415693)) (node (lf 8121147447) (lf 828743704692031500) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 8412417942723020161048) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 900818889976905780) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577650887) (lf 1130494775062216712) (lf 16577650887) (lf 16577650887)) (node (lf 3244301) (lf 6494019608349008805910) (lf 3244301) (lf 3244301))) (node (node (lf 12416393365) (lf 8486484142194890063896) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 8412697182392592056374) (lf 16711622837) (lf 16711622837)) (node (lf 15101321425) (lf 1130514567882424352) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 7305676355290286866468) (lf 3359035) (lf 3359035))) (node (node (lf 10805813401) (lf 8265042150715703230492) (lf 10805813401) (lf 10805813401)) (node (lf 13490495683) (lf 105561572851776) (lf 13490495683) (lf 13490495683)) (node (lf 1630361895557480490) (lf 5460866824533992112136) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424627) (lf 8191291225207982391364) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9739988966106397196292) (lf 1035937872303685639) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7181033515) (lf 981879283881033772) (lf 7181033515) (lf 7181033515)) (node (lf 7449747535) (lf 9150621008329054142554) (lf 7449747535) (lf 7449747535)) (node (lf 17249018103) (lf 828750301761896460) (lf 17249018103) (lf 17249018103))) (node (node (lf 10268876947) (lf 774702707247513624) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856932) (lf 8412724202890844700724) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040009) (lf 1130494775330652172) (lf 2040009) (lf 2040009)) (node (lf 3277079) (lf 8781650060673777647638) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 8855473066865280729112) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1035927976967716918) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 1130511269750145062) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 1071957877524906022) (lf 3342661) (lf 3342661))) (node (node (lf 12013838499) (lf 8486484144393913319452) (lf 12013838499) (lf 12013838499)) (node (lf 47833655337027) (lf 8855419050058031251528) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438324303) (lf 7231817306008113594376) (lf 69826438324303) (lf 69826438324303)) (lf 3473791))) (node (node (node (lf 95118293049477) (lf 1117012562409111563) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 1080958476085968940) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948553) (lf 1035951068054077536) (lf 16174948553) (lf 16174948553)) (node (lf 17249018097) (lf 855766402504769556) (lf 17249018097) (lf 17249018097))) (node (node (lf 30238247673875) (lf 8412535036313332006936) (lf 30238247673875) (lf 30238247673875)) (node (lf 846776247694688404) (lf 1116991671688314932) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232909840411) (lf 1130494776001740822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 7674728324857902694426) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186389) (lf 7896017197248293535772) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557105825) (lf 9150485886046581620800) (lf 106115557105825) (lf 106115557105825)) (node (lf 6912794663) (lf 138001461411888) (lf 6912794663) (lf 6912794663)) (node (lf 3260753) (lf 8781532978078582079530) (lf 3260753) (lf 3260753))) (node (node (lf 12148056227) (lf 8855473069064303984668) (lf 12148056227) (lf 12148056227)) (node (lf 126458200121538) (lf 9150620998433449492552) (lf 126458200121538) (lf 126458200121538)) (node (lf 141303419363537) (lf 855775197792616456) (lf 141303419363537) (lf 141303419363537)) (lf 1008892084880637963))))) (node (node (node (node (node (lf 286725) (lf 1116978477548142599) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 9150666010240467468316) (lf 12148121765) (lf 12148121765)) (node (lf 5436416071) (lf 9150666034429723279432) (lf 5436416071) (lf 5436416071)) (node (lf 1153054011731837136) (lf 104465953783816) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 139275) (lf 123152416636939) (lf 139275) (lf 139275)) (node (lf 103915728511117) (lf 1116987274044571692) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 1080987064327864416) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 828750302298767380) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777044238822162438) (lf 7896071238244798824472) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1396180759362289702) (lf 7379562420672666271798) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1126021967331803290) (lf 1130511268676403222) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260711) (lf 7231871362397781671968) (lf 3260711) (lf 3260711))) (node (node (lf 103914386137229) (lf 810733701947621404) (lf 103914386137229) (lf 103914386137229)) (node (lf 7121298999747529801888) (lf 8486466149786613104704) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 127008828350631) (lf 1130525564072607792) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 8191291214212866113584) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 900818886352863243) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 9150404810258172526636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495625) (lf 8486529212276024311894) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 8191246156226359771144) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 131948912394251) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 8486367063997741006900) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1080990362862747750) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 909831588266197012) (lf 3514795) (lf 3514795))) (node (node (lf 1261025489527668744) (lf 900803496814116888) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107974297) (lf 9150485880549023481910) (lf 101717107974297) (lf 101717107974297)) (node (lf 12913288357382577635406) (lf 1130517866014703642) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3391797) (lf 999903581619077152) (lf 3391797) (lf 3391797))) (node (node (lf 999903581619568790) (lf 7896071240443822080028) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 8121016393) (lf 1130525565414785092) (lf 8121016393) (lf 8121016393)) (node (lf 3309929) (lf 1071978769453793374) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221601413) (lf 100064014286859) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 9150485875051465343020) (lf 12416589961) (lf 12416589961)) (node (lf 14027366541) (lf 1008926170412744794) (lf 14027366541) (lf 14027366541)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 702645113209454616) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 963869283418030132) (lf 434227) (lf 434227)) (node (lf 1761481) (lf 1130511267736879112) (lf 1761481) (lf 1761481)) (node (lf 3244303) (lf 104465953898518) (lf 3244303) (lf 3244303))) (node (node (lf 6789122479188201341064) (lf 8412724187497681911832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9150449853405433594008) (lf 8412724203990356328502) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17248821409) (lf 1130496975964553252) (lf 17248821409) (lf 17248821409)) (node (lf 3522875) (lf 1071957877390688292) (lf 3522875) (lf 3522875))) (node (node (lf 106113677893785) (lf 900805695837372444) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646789) (lf 8265105225299742343240) (lf 1646789) (lf 1646789)) (node (lf 1941733) (lf 6493884492663606050824) (lf 1941733) (lf 1941733)) (lf 3424633))) (node (node (node (lf 13490004101) (lf 1035945568885194759) (lf 13490004101) (lf 13490004101)) (node (lf 1400994) (lf 9150593961442522431532) (lf 1400994) (lf 1400994)) (node (lf 7449731143) (lf 9150666044325327929434) (lf 7449731143) (lf 7449731143)) (node (lf 2105595) (lf 828753600296828940) (lf 2105595) (lf 2105595))) (node (node (lf 99516339658901) (lf 8264952076524132401176) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 1008905281033994292) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711950489) (lf 1130512367516958732) (lf 16711950489) (lf 16711950489)) (node (lf 3195163) (lf 855774099488931866) (lf 3195163) (lf 3195163))) (node (node (lf 1946378261) (lf 83571340296216) (lf 1946378261) (lf 1946378261)) (node (lf 175926222913568) (lf 1116992771199942710) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806309) (lf 1130534359494672422) (lf 6778806309) (lf 6778806309)) (node (lf 3293511) (lf 7305703380186586021930) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 8412724189696705167388) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1008916274808094792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16108085478) (lf 828750301493461000) (lf 16108085478) (lf 16108085478)) (lf 900803493189844999)))) (node (node (node (node (lf 286739) (lf 819749693805658123) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 7896017206044386557996) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 8412697199984778100822) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731607728) (lf 999900281473581064) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 385035) (lf 123153758814219) (lf 385035) (lf 385035)) (node (lf 6936768500368374268044) (lf 8264961099116549947444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794259) (lf 9150621013826612281444) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 7674566191972782178324) (lf 3195139) (lf 3195139))) (node (node (lf 118209782161559) (lf 8486367048604578218008) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8412580088802280210486) (lf 101717107957911) (lf 101717107957911)) (node (lf 794653) (lf 1130525562327777302) (lf 794653) (lf 794653)) (node (lf 3195179) (lf 8781415878990712094752) (lf 3195179) (lf 3195179))) (node (node (lf 846763051944411276) (lf 7084369465202851627036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933327044768) (lf 963875881829974080) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805189808295) (lf 138002266783818) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211615) (lf 114361961480272) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1409392645) (lf 1008905279020367883) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 8043645201829859950636) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 1026938371241181270) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 5534689831825006821388) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 131949851967499) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 8043681235024925491252) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248672326) (lf 136347898544234) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211529) (lf 828750302432985110) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 8486466127796380549144) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184567) (lf 8412679167994082541622) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269373654) (lf 1130494776672829472) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522869) (lf 8191246169420499304480) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 8486367050803601473564) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1026926276613275712) (lf 15235375299) (lf 15235375299)) (node (lf 8121098313) (lf 1130525565549002822) (lf 8121098313) (lf 8121098313)) (node (lf 3457387) (lf 936857586895552582) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7231862348606289805445) (lf 1026926274868150283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166211170440) (lf 8412679162496524402732) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362766885004) (lf 8486529214475047567450) (lf 114362766885004) (lf 114362766885004)) (node (lf 16712130743) (lf 6272568601973985820684) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 7895981166252251250712) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8265123228703135580212) (lf 12148170915) (lf 12148170915)) (node (lf 16711950551) (lf 1130525561388253192) (lf 16711950551) (lf 16711950551)) (node (lf 3178773) (lf 999900282413105174) (lf 3178773) (lf 3178773))) (node (node (lf 6107127827) (lf 9150593950447406153752) (lf 6107127827) (lf 6107127827)) (node (lf 21072527386) (lf 9150593966940080570422) (lf 21072527386) (lf 21072527386)) (node (lf 6913040483) (lf 1130514568150859812) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 8781442903887011250214) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880453062808) (lf 8486466129995403804700) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13490495621) (lf 8855401035659521736776) (lf 13490495621) (lf 13490495621)) (node (lf 62129856929895) (lf 7674512142180183867400) (lf 62129856929895) (lf 62129856929895)) (lf 3187075))) (node (node (node (lf 221195) (lf 1117010363385823243) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 8855464070661142249516) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 1026943867457142880) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105533) (lf 855780695619272716) (lf 2105533) (lf 2105533))) (node (node (lf 12147957909) (lf 8855247886883911794712) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 9150611980239078457396) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087635) (lf 1130493676355878932) (lf 6376087635) (lf 6376087635)) (node (lf 3440925) (lf 8191120065332397817882) (lf 3440925) (lf 3440925))) (node (node (lf 2214830093) (lf 7379472334386467536924) (lf 2214830093) (lf 2214830093)) (node (lf 106115691421881) (lf 7896107289032050409536) (lf 106115691421881) (lf 106115691421881)) (node (lf 129757741858980) (lf 1130511270018580522) (lf 129757741858980) (lf 129757741858980)) (node (lf 3195211) (lf 936849888971980842) (lf 3195211) (lf 3195211))) (node (node (lf 55528894275619) (lf 9150593952646429409308) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 8486529204579442917448) (lf 127007083520195) (lf 127007083520195)) (node (lf 16108085478) (lf 7453205256490795139080) (lf 16108085478) (lf 16108085478)) (lf 1080947480969019403)))) (node (node (node (node (lf 1204357) (lf 981879282806915079) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 7379517379178834346028) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 9150566962934502342742) (lf 114912455614661) (lf 114912455614661)) (node (lf 811091) (lf 936853185225162760) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 1080989262411497483) (lf 647215) (lf 647215)) (node (lf 8707709974640019669132) (lf 8855256909476329340980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 125352782151780) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 6494019607249497178132) (lf 3260675) (lf 3260675))) (node (node (lf 14429905047) (lf 864774699795087384) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 864791192469504054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 1130494776270176282) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 104465953980448) (lf 3457325) (lf 3457325))) (node (node (lf 1564833) (lf 8264961085922410414108) (lf 1564833) (lf 1564833)) (node (lf 5033730115) (lf 9150566950839874437184) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 138001864179780) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 936856486981271620) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 1116991671687872523) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 9150449846254446313516) (lf 12416508069) (lf 12416508069)) (node (lf 14631395522) (lf 1035945570495938646) (lf 14631395522) (lf 14631395522)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 7895909108658213191704) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333661712) (lf 900818888634728500) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430134423) (lf 1130488177992351752) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 6493992586751244533782) (lf 3326217) (lf 3326217))) (node (node (lf 10805780629) (lf 963853891597418520) (lf 10805780629) (lf 10805780629)) (node (lf 106115288703129) (lf 9150548930943806783542) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332689952801) (lf 138001461280800) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473719) (lf 828753601907441700) (lf 3473719) (lf 3473719))) (node (node (lf 10625612834976674545680) (lf 864776898818342940) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 11953940559313576148996) (lf 1035933475868033088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630363545429098570) (lf 1130525566220091472) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3482023) (lf 999913479236993104) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 105561572507659) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 963864886713696300) (lf 3154485291) (lf 3154485291)) (node (lf 5436465227) (lf 1026940570264436826) (lf 5436465227) (lf 5436465227)) (node (lf 1117028512710705334) (lf 828747003226963980) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 83417800140907063963435012) (lf 8486276976612030644248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 819754100241744018) (lf 8855419039062914973748) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843401) (lf 1130488178260787212) (lf 1843401) (lf 1843401)) (node (lf 3162391) (lf 999903580947988502) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 8855464059666025971736) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 8855464076158700388406) (lf 12953559197) (lf 12953559197)) (node (lf 7181459491) (lf 1130500274633703462) (lf 7181459491) (lf 7181459491)) (node (lf 3178821) (lf 909828290939273254) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 963856090620674076) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 8412697192288196706376) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574799) (lf 7674521149379438624776) (lf 69826572574799) (lf 69826572574799)) (lf 3383707))) (node (node (node (lf 80999653353768227677749252) (lf 1026940568519524363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 8855473077860397006892) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396716473473078771728) (lf 1035951066711900256) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 210015244697710) (lf 999903580276899852) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12147925125) (lf 7896026202248525037592) (lf 12147925125) (lf 12147925125)) (node (lf 846777897163571364) (lf 9150620987438333214772) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107521051) (lf 1130488178931875862) (lf 6107521051) (lf 6107521051)) (node (lf 3277089) (lf 909828290133966874) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397517) (lf 9150359765465805717532) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744825) (lf 8486403099391829803072) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 909831589742592042) (lf 3178833) (lf 3178833))) (node (node (lf 10773348923200854310916) (lf 8855464061865049227292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126457260597442) (lf 1026930674659786824) (lf 126457260597442) (lf 126457260597442)) (node (lf 7584210993) (lf 6272631650169745866760) (lf 7584210993) (lf 7584210993)) (lf 864776894657298443)))) (node (node (node (node (lf 1597587) (lf 1116987273641295883) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 8412535047308448284716) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 1008923971389489238) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056439) (lf 7453367386077380771848) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 126450951569419) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 7896071253637961613364) (lf 7449485359) (lf 7449485359)) (node (lf 1728709) (lf 1080990361923174502) (lf 1728709) (lf 1728709)) (node (lf 3326211) (lf 891813891221798932) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 8486403077401597247512) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 8412616117599299239990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 138001461231642) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 999900283084193824) (lf 3244337) (lf 3244337))) (node (node (lf 1826971) (lf 8855256896282189807644) (lf 1826971) (lf 1826971)) (node (lf 13356277955) (lf 1008911876761583680) (lf 13356277955) (lf 13356277955)) (node (lf 8121016421) (lf 138003609010270) (lf 8121016421) (lf 8121016421)) (node (lf 3391845) (lf 999907981276201030) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 981884780365135883) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 8265042159511796252716) (lf 12416508041) (lf 12416508041)) (node (lf 15906463941) (lf 1080981566769725526) (lf 15906463941) (lf 15906463941)) (node (lf 8523800679) (lf 855765302456254476) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 8486204919017992585240) (lf 10403094675) (lf 10403094675)) (node (lf 16174817457) (lf 8043744285419708792884) (lf 16174817457) (lf 16174817457)) (node (lf 14430036119) (lf 1130496974085505032) (lf 14430036119) (lf 14430036119)) (node (lf 3260685) (lf 828755799991205910) (lf 3260685) (lf 3260685))) (node (node (lf 101715631349897) (lf 981868288764755992) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 8486484158687564480566) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 1130517866417356832) (lf 17248821471) (lf 17248821471)) (node (lf 3391803) (lf 855780697229885476) (lf 3391803) (lf 3391803))) (node (node (lf 12953329821) (lf 8412616103305648078876) (lf 12953329821) (lf 12953329821)) (node (lf 125907571876035) (lf 9150666030031676768320) (lf 125907571876035) (lf 125907571876035)) (node (lf 13355938164155175485482) (lf 5682227753418909384712) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539315))) (node (node (node (lf 79791760533807327459983364) (lf 1080973869248479239) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 9150566939844758159404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1035947769519194202) (lf 5302214727) (lf 5302214727)) (node (lf 16712130745) (lf 855771899526119436) (lf 16712130745) (lf 16712130745))) (node (node (lf 99516339626131) (lf 6715425574329711493144) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856916) (lf 8486511179185817124916) (lf 169328347856916) (lf 169328347856916)) (node (lf 1646745) (lf 1130496974353940492) (lf 1646745) (lf 1646745)) (node (lf 3293463) (lf 6272613645666841002010) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 9150620972045170425880) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044384964764) (lf 8855473083357955145782) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504007363) (lf 1130512369261789222) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 891817190964641830) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 981870487788011548) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 9150566955237920948296) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324271) (lf 7674539163777948139528) (lf 69826438324271) (lf 69826438324271)) (lf 3506559))) (node (node (node (lf 10537246853) (lf 119855223881739) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 1080987063388291168) (lf 16175079633) (lf 16175079633)) (node (lf 17249018081) (lf 7674521155976508391444) (lf 17249018081) (lf 17249018081))) (node (node (lf 47832447000599) (lf 8486322012608304431128) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 98964503085108) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12765570287405265141786) (lf 1130496975025029142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227941) (lf 855774099891585056) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186381) (lf 8043591149838238384156) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 900825487046672448) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365607) (lf 1130511270421233712) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 8781541985277836836906) (lf 3342673) (lf 3342673))) (node (node (lf 15369281699) (lf 9150620974244193681436) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 1035937873914544200) (lf 1646665) (lf 1646665)) (node (lf 141303419363505) (lf 6494019600652427411464) (lf 141303419363505) (lf 141303419363505)) (lf 1026906483658555403))))))
set_option maxRecDepth 524288 in
private def p35870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ea828c0530056028c0908a5d80ba17e604c90510d59003640b907d001a41ec0ea82a300e2065c0ce81a1034a19ac33482910cca189c30f826b14ba17e4188836304660d9415885910e36400c346870d04be16d46858053203117e62fc8a5d811202a40568a5d1a7e10f469e45f9854601c42fc871b0d1a1b0c840cd031b26014c23480988bf30a8c15985f91a0636440298a5d087a363a83dc197033a06840d28d691a3233fc6bb8d31053e01bc029846901520264361868d0e3635ac14f831106c60d942fb82b4a0cb1ecc3754a5d854601c433284630b6a297412f870f0d221b1404c80a91a2613f46a0400d833a008400c866b0cd241f414888170cce1994115822d06c60d9404281a50342065c0ae8437072208fc304800d20ca340467d8cf71a16343c13585b509fa2972832c053203216d48328a8114fa174c53a50658b6a118c332906504d634546a884fd0bee3182832cd331a3633046c3812101464192006c00d19fd406615180711b06353c69e8db304d602a42349056801b34c46b48d191aee35cc054829f00de02dc23484fd0019205e3358669102e40646b3907b20ff0a4483ec1e104cd41ee6b3905f1b2941c62bb83eca0bf0dcc6c4c31106c5359e6b3907b1b1241f440b907104fa35e4150807100aa06946dd904d01321b1c34a870520b20c0482f507da0f636240cb8d43014633440d0907d20bf417c1b1507d8c56187c123831ca0f740646a98d6703a6205c134819d1a5601bc83d90790152065c6a1507ba09a06946dd5079853a015404c90570d8e0d9434a83630e0a0c041105019a0e2205c134827f050a35e46c48071053606940d081971b7634446a1904d00a602a404c86c70d2a1c1480c8d6720ae416483bc36506020d8a80cd071102e09fc6bc8071050a362414d81a51b7641340d08d1100a6065c6a180a901321b0c346871b04d20ac41b2901906c541d63e78700a0e333ac40b906f032e350c04e806d0cd619a48388d79052e06940d0819d1b763444695816120ee048483a507780a641342378099054208d46b3507584863342839c7d10dcd41c6675881720de065c6a1809d00da09a4332827b04ce354c0108031033a34ac0b080770d721a3437281a5034210dc6dd8d111b6a02dc27e8150a0df19ac334906d852a41ae14c906983b6099a833c7cf0ebd1a663e886c4801b054437386eb0d221a643628773013200342174817902e3652832c05300e211bc12b8098a0c71bc40dc446f816e014c237481784c635e40cb8d43102e36241b9836306020c4c1888d111ace014c0eb82a10482091c1108d5319a21c0401580a3024236e634686ad00b9205e1318d79102e09ac6a9826d19d601146a1824519a236e40ae80849b730144054829b00e206940d0819d1b763444695904d024236a605b809908df1b0c36286c70d1a1a4434a86f10dce1b6c0dc81510a2a040a1f0c0a900aa06dc37886f50dee1a3434a86990d861c0435887210132088c031805d056a15dc1f0846f005a36c46dc8fe51b51418636e8cf58f661c1a4b9c10100ba25c636b87cf0d59205e4b88665102e098c6bc86290c3e06940d0819d032e36ec6888d2b016e25cc6da90031b62130c2568a4a92e325c433286290c3e06940d0819d1b76344469584fd1b6a400c67a8db0a0bf0dcc6ca4cf5898612b452b4a4d8396152a4b8c66b0cce1994314861f034a06840ce81971b7634ac6a1851f0a2e13f467a8db52006130c4b88a4d031a10f42a5505d8fb21eae3e987aaa0b71c2404c869d0d9541660eb8220a0af0ac482ac09920a71c6c828c7cf0d8525ce6958d4319ea4134037866b0cca13f452e825d12e605440c686e70dd61a4434c86c50ee610bc04c8397015636a42238db899eb05740af816119ea33ac827c04301094136332846508c236c48018db4a097199c30f90498666198a823c5130a9541161e9856ca087189c30f822f0b2540061079000a0330c446ca473b8be21822354c6a90e75079680c873c83c7078c0f28632a083087418342db819e07b416d503fa05e408281ec637207240be81787d4a077043c18e50398c6e19e280ad0150e7940de16390358cb60b7c819c7c520631f4c393502f8d561f0c32d502d859a0be2815c0cf05bd40a633e8662a04f18dc32d50259fde008a811c6ab0e9540863218678a03f06cc1b5501d8d561d2c1b547318e961ca63eb87308d4b1ca41b586a50e9d406e3ea90198fae1c9280bc2c505bd1ef607f83088dc71ef430e46a78d4e1b8a80ac7d70f85404e352873506111e063eb8780a0234034319500f8f921ca2806c01d003e158a805c0ff096140262e383d30899401e3218306a00b0bbc06080f8a0070e9c21b5001866a3ffe1a982f69ffb02f407c4ffb800e000414e82231ff30acc7fbc7010f9e1c6a7fac3f70ca20fd209ac13500d53fce3b28ff18f661b727f7c1dd03be18ca7f6c42900d53fa67f484749fd70504213806a9fd31d7c3e787768a9315243394fe7999613f46674fe5882e0e7c1fb4fe3883e0fda212c42500d53f8620f83f49fbf107c2414fdd86ba19ca7edc6291fb30d5c339479f8fa61e7a7ebc6291fab172c3394fd38c62188c0cd819d06353f4633b8fcf8f863f363eb87d49f9718ec32d4fc98c7a196a7e3c4910926008a7e2c65b1f87185416e4fc185920d2a7dfc1e10465) (ReplayFast.packedGroup 6 0x42dc2cb50d3a196065c13186a321a30a7410e80550c4e187c0d285f10bda17cc0ce859721120f6c8689055217e11846bb50d1853a01542f885ed0aee17cc7fc9018a1970a9c04a4d4f858e353a864c25f01321a6438750c78cca400c85e8d09004e4316090805ca17f19946b990031ae142c685e90af804e01e2855c7c10e09421e3e086b0a0f7199466590031991369602a90c48d2b35848018d5e8d23014c04c908f020d1a3605b90ca812b003440b86650c4e187c34881a10d2a02546b08cfd217e400c2cd8d5f219e3554038846700a60a7c33486670c1217dc2bc90b120a902560d0800d218e432434a81a1102e1a4400686690cce189c30f9079012a091430485930d1a342c66585f70af6257409081971a791a361228055053e421c2bd868d0bee329c45085dd20a9353e16e81e50699351e3eb873c8d1b15ec8679087053e17dc65388a12162177465f8cff20f642aa04ac6950d22003440b866b0cd2199c313861f0c12164c04a8d4f219e17dc2bd82911a8e42c485740958c4e19a42b7824d20f219ac6d2868d219e0a442fb809504d609c46b88cdf0b0232342b484411add433e33290c384ce008421b468d83a6015414f90c3219e088c2fb87010d1a1c6c0cb82b3015234f26d2c6652006433c2fb857b012a323483785690076369420d806aa19f09a413582631ae543361d08454a10f029404f9087087a32ca865c19d1a2d432634a8691001a205c33486670c4e187c30485932196432285ec665200642f2864c6651ac2400c2fb8d5f0af2327a351c0a9014a32e234ac8170d2a16d43518691001a432a848cbb12122174c5de5079867e0cc41b14695a19a43243518055102e118c0398691053e41e413190cf032e34c404c86c70d2a1c1483d8cbf048a351c2bd81d3044541ee02a80990d8e1a5438286c30d1a1ab4090805d000e41ea867c263015242ae0cb8d30a0f343243518055102e118c0398691053e19ac334826920f20a441228cbf0bee029482a5079a0de09a4351881708c601cc348800d0cd2199c313861f04ce065c0e8819d20f202a468986090b2617dc2bd90aaa19b1a8c40b846300e60684348800d219a33fc1318267032e09a40e88cf9015241e2866c5b52195420638790810565432e33486670c4e187c30485930bee15ec64f50c9801a0684863c1971b0504d601e81348d4700343518d58a18b00a402e46a3902e003434881a1218a35542da90c71a5e0dd41b18333064a19a433386270c3e18242c985f7193e32ac57d90910b3e0b1c1b58c930e9a15bc35181ed0e4e0b72863c817001a1a440d090c51aaa16d467e805308c601cc14f86690cce02a404c86c30d1a1c6c30485f720aa0ad413583651a8a0d8c1228331197a04844b150c599fa014c2318073053e098c13481971a5e336e0548cdaa18735842c08daaa1831f4435d5055a0aa0aca85fc0ad013e358c21e8cdca17b36b421e8ce68fab199468b8d250b02400c69146ab8d561f5433c50bb808a021285cc07100aa075c80c825f0e061f4438750b78076107c03550b583960e42859c055203142c612d8c9ea157020c85550af94ea29ec2e88094a15b00ec04250ab8cca316c0a689fca153118c2338daa8d431da404c86a10d991a7638087090d1a1a7435687672115429e3638098a117422c03050a58f821d8a851c7090f261d9a84fc1d104cd40660eb82228d2306843484d7b8b6a13f421846919a02427c0439019102e35ec0068d57054a189c30f81a5033a065c6c38d1b1a6602dc05580a31b0a33046c182450b2615ec3484d838cd6199c315861f063a0e441b1469180aa35240e982230e061c24348869d0d1e1d9c6c18393002a00e42238d7e9b07199421b8fe31b063604850c399095a0fb284fc8171af600346ab82a500aa067468d806f01321b1c34a87050af6088c0e881d704ce35a284ec58107d1406640b8d7b001a355c152805520de33841318d692032075c15280550d8e1a54382907b8af6088a80cc06d032e026404e8d329af7199423184671b06400c6c04a858b6a0e6427e8432812b29dc5428a7c801b205c83d800d032e0252542c5db150902563358667012a0e441b18315034a35ec151807119c609b404f8d931a0611a40298cdb81321b0c346871b0bee0aca04ac2a300e241bc1318237062208fc1b18365034a068404a90190e1a336466a8cdb20a232ca80ccd331a9233048288d008e1b01c4136809f0e190256332809508c611a42339019200636ba83dc00d20de098c83d8816a13702dc0ce8d18a133348c8018d24a12f01740028100a12b1aec840c7d10e3900360068237001a41f440b866b0cce06940d0819d032e0e441b183010472340c6bd90892101424e3e086daa1232f045dc85db1765423e36d87c10d8d42066618053053e029469a8d1d2102048405b86c91fe20402846c69d0e45422e00483e88e1b0a7c33282b120ae1c6c005805300ae1a3467f8d090e1a400c12f85b51a15422603780711a31421e05680a5199942161e1856ca10706048274cef8f9e1b5a006c66b0cd241f41488817034a06840ce819720f601c4151800d1a9233ec68a8d2d1aa202a42348cef1b5204846a5823f197533be0ae815f010a010c677400d902e41f483d82a300e2065c0d081a5001a34cc6808d8708d241448418cc09b53014c6d45083847e)) (q (ReplayFast.packedGroup 6 0x67453a4db99b721b0a66ad0fb19a9440e332846108ca342c8018d08811f064c0ce80510cca43a469b80a30242017435686af0f9e1f4436186d70d764404047829d054235f46b6826321f6099c1348ce5003a01dc0ae815aa20306740c98d370242028c0cf8d9f00a219948808cf10162040c2568d992006366c0398461013144060ce81931a6e028c0cf8d9f00a2199487380bf19ca056c036815d0132118422d84652162366a6b4d0930dd11a6600a80990d321a3a6a4cd4920d235a2189c3131acd09ee0ed827a8eb71f043ad50ff83b60a5287ec6cd07d61da63a48768a1f709f413150f9a0460db2671c15d02c240cc671427b84f6099287bc051013643da696c0a3013634cc696903319b143de03b805f210e1af287ac0b7020143ae3358665002e0124022815b21a7064c0c850c7888e36da85bc7d90e7f1f4c39f505180a2028c0db810121261bd2388c7b30e2140ce14290baa0471f1c3a7501d8c0217b26b3c37306c51cf680e873c8f8f1f243e34cdb9a3e29d60cd8d0491b31e1c3cc87de8da3047416f46cf858e0b7a06bc66501ae1b3c36888d9033635f46828053032634dc054819f1b3e29d46b6826720fa00846ad8437053a366c039846120aa17cc656c5ed0bee368253ac0a900e20a6c53a8da10bda17c42f9857720aa42e42328d5b152b16346cc4a7588d229d253ec4371b3529d614d807119b529b611b8d8a946b099c6b648d99a3e1b4636780d7012a067468d86d11a2e015414e88d906c617c418081970aee17b468982270be602a47fc48d98d9e035c0ce8d1b0da202541b28d17053a01543328197034a344c86e8d290152400c692807308c2415a368c2b70cd619a483e90d3046e0a42367c0d70d9e067406b86cf0da20d8c1b98d1c8da3035c36886cf0c3e199c46c82b906e60afc1318a7d1a3228d4117866314ea168c53f4a359a2e0a8485c85770ba617a46b348d981ae1b3c0cb8d130c56189c30f8669034233dc51a831d20f209041238333196e15bc090895511b2259415d85a912c528d60d28d29034233dc0cb8d13046a08f485b907d1a2a32dc40b8d19211211a415190508da31b3c31586270c3e19a454082bb057232b41b181a10da228d418e46cf8d9e347a51ac235045e15bc651859d192d1b46313866904820ccc2b790eb195d1b3e3138d8b048219a42b7819b0c56187c11d83210d9e1b445118b5505762d942d585a9164613745b346d1854e0b24480834c8d9f189c12086690ade1b4411d861f146a2ea415d8bb90b3a1b3c5d8490186d2408c39e46d185720d0415f8a7d14da16a453f46cf8bda164a290c1ed0da10b2e81982dc81af1b3c0ce80d71a39095e320851b0cf1035e367826904c6035c165873d0fae1c943329079032e06840ce81a51a2633dc68c90891a52095c8638cb70242259c480893f064a1484476905121dd1b3e06b82cb0e7a1f5c3a586cf1afa362c1208d4d06d22a52367c0d71a3e066c682826904c635b412b82cb0e7a1f5c392826b04da33948738cf101621b3c877c2c705b9035e165873d0fae1c9413482c921de06741318d6d04ae035c6ad90f39b1608dc11d8d4d04d635f206bc19d04d2098c6b68071033634146c580d704d609bc6be8247198a067c0c98d9f1a6e4144230846508b643c685e8d9aa1c7366c2318da081af362c1348d4d05ba09141208cc51afa035c672826d1ada36960ed826481af0294874819b1a0a439c67880b1023e369487180d6a1df0b2418082cb0e7a1f5c39282691a3e098c1b18d190342065c67b8d131a3a41e419a8373218e346c65b826b02420b7447650ed84c635aa589c2631a312a5631386690ade43b45898b5503e22a52876c32b064a2aa40f88ba8a1d716a464b46d185ba1cbc3aa87cd1f910b2e1a6834f05960b2416382570d9f1b44367819d196e3474863c247048a346c1358d148d9f09a468f8cc5033634148638ce5215a439c0bb8cf11a6e04740cd8d0521ce33c402981010dae1b743e787b30d9e1c1c06b9059006a356c11c8d4ca18f09bc1368d4d048635f2368d0c71a3e1b440c98d368da3066c68280a3024243a4028826900ba1ab435787cf0fa21c0436890591ab6035c672826f04da353411a8d7c81af19948738cf101ae05740ad80170109439e33290e6a1d31994013802919ca33c4873c0bf02f6056a863c05100e206740d081a5032e33dc6948d130146048408086d70dba1f3c3d986ad0d920264232846108b6431c6924a9586560cd454a50e585920d32871c6d10fa21aba870cd190b6a34927f3cfe7196d434630885ec856f0adc153866b0cce43848688362a1c30adc869862b0c3e437e0d0831ca1bb189c30f90db8b2e17c286cc29b053a3552869c2a7012a19ac33390b721a3065c1c850b786c608bc2f842b784c60a9c3338669216e02540cb81a1033a06942f885ed211217cc308846b21a208fc117858d0d460d8c1b282b70e3e1f0435890d919fe32d467c8d0f053601448699054a1b31a8c02990d51a62350469d829b08ca415286ac05321ae0a6c82a90d31b5e435466750d780a632fc6b890d58242102c03150d388ca118466490c71b55434633286270c3e33f46aa8d2f1aca165c029829b0152400c82a84611ac11a5623284610d2942de83c90d32196065c10e82630c4e187c868809f015a02a42f88cd91a7e) (q (ReplayFast.packedGroup 6 0x1a2c6c38ce919e60a741588269209d1a2e33285150a3641e44a2446f801e0c040d281210146023c0288d671a3a364c03780b708de352c01581d312e61ab435887cf0f821a2c36b86f5002a040c0dd8393094e12b429b8d8d1b2210741fa446f811e347403781210146014413d8ce31ad606dc23782a10dee02643d9845b08c2119435f90b11b1d25ce02889728bf3041409080a3011e01442fc8d5b152a347c6be80b721ea414436b815d02c21f3c6ab8ce50d5a017c819802b1a9917e608285f91ab53516843871e8bf306a404781210146014433586671a3e362c51a806f016e17e40ae818d1a8a06dc1c686f50dee43ec3e087b31ada1a4c35886db0d920a840818099094e358402f801507fe0f7c1c983f51b31358601582411a9917e60478d1f00de28d405180511aae35846ce8d79004a009c015802d19ca35346cb8085206609a42208d7d1b360a7422b9056820b0484051808f00a20d94048830106c6041468f806f1a8a355c51a8d611b3a35e4013802b005a33946a68d97206611046be8d9b053a115c2fc80629af3023c68f80b700de048405180510cca017c35687cf0d161b5c00a81030726129c21b8d9b072e0e646cb8d991aeb10641fa4d619aae023c68f80b700de06a407d81a70242028c02886651aa6017c35687cf0d161b5c00a81030726129c21b852f1b3614c46b04d53804e00b46a98ce49ac3023c68f806f0146014402f86ad0d621f3c3e0868b0dea00540dc83971af2365a51ac1d103ae28d26abc1a901f6023c0d386651ac236746ba8d97080a366425c8d569ac310246b084b91b3135d60478d1f016e01bc0d480fb034e048405180511aea040c36b87cf0d7235e422390af19c935e60b0844719c935d633284a71aaf14f42974d45811e0c041b18d1f016e06a407d81a70242028c028866502ba355c0dc86f50f821ac436d8d450206129c2978d611ac714f46ce4d6187fe10242078d991b2e357e1cf83f49aaf19ac0d4808f031a0c041b18d1f016e03ec0d3812100a21994298852f094e040c36b87cf0d5a351425c8d99080a10246cb84471b39354e2238d969a8b04840518cd980a2018a53ac1b90d2b129c298852e820b0d94048830106c6356a048c1210146023c0288105001e345c03790f50dae1b743e787b30d5a1b2404880990d2a35144b9c02b00b91a56051805100ba00940138cdd206602146ab827f21b109660138cd881231a54048400f8242028c0478a9504b2346c0078d1504f625cc68c400f8242028c047805103a6003c84b82a50f2634ac3848d5284b32a5412c81210146014487a86d70f9e1ab453a8ce1004e017254ac12101460a740074a7580a2048487a86dd0f661c1c36b87cf0d5a028c53a800f00ba0a94003802b152a354e1128cdf8aee17c266cc16100ed2a566bc827b1aa529d609080a312e70a840074105820a19ac0d4808f031a0966028812104b243d436b87cf0d5a1b743d987070242028c028800f00ba0a7415082a5000e00ac6a4822521f615dc2f88d7884b30484051808f001e0a741508d1b21f63462082c66b0352023c0c6815d0242028c02886651a2e01bc05b90f50dae1b6c3e787c10d5a1ba40a881051ac2400c21e84411abe358c6ae8409005a017a082c4fd012335940d28d5a811f06740478d5b14ea064c0cf819d033641f48888105012211a4232904d152a17c2082c6650c3e199c314807100da01cc6988cdf1ae642fc801843d095a130c2a58d750a6e2192048d07d033a35b453a8193033a02440908d36812306748748259012229d40288665020a056c057897284b3064c02c80a30d46026c12c8d32820b064c02c8105221a067408286bb14bb014452e46bb853635f2082c14901ae014408282590d76097404c46bb80a236e212cc14901ae064c05180a71a7e336421e90eb1a7904160ae814901ae014404d810504b22972082c09b2222024453a819d00a201dc87b86bd0d760ffc3e087d10db61b140828099094e12b41518d991b4216341fd5111833e06746cf4091833e06740488d9ea203117c2318daf1b7643562c685f08123023c0ce80911ab54316028802d0822017a34ac6650d29024653a81930cca41f4862809108c211a422d8465209a42fc2f885ed0b1a36ac69d8dad086e42f409084390c02007c0138da31b02056c208826d02ba43da862ca750326067402891110ebe1f3c35690d5005634dc05190c4a1d716d480e8d42a1ab067486a82371a9943560ce8d4d033a29d483e8d6b22221d943d986dd0ec61f04363875f0f9e1ab435c83010292035c0c9819f03360164333866903b208cc11a90eb1b1e01cc2da91130bda16342f9861108d634dc8808d7d0146096486a51178cce19a454a8608a1d7067c0cd86650c4e187c3149003098616442f686670cd2184430f866321d6064c33586650c4e10dc21e843908fa11fc00f82950ada056c10d819101ce13aa888ca7500a20674180911120e319946cd9003086e36640108393095a41c41195111a0fa052406b819d222244562da8d6ca227354c11b8d94a22329d40ce8da10be201442bb90a11529443e20283e8a11701442f8858d0aee3424205908aa21b028c3518d32a21741641109109a13e34c2007c051212e1e4c3848221001e001c4b9509780a21ad436f9096a20f11a4826510582ba06e2047c08f14eb) (ReplayFast.packedGroup 6 0x9642f6805b03420dfc14e82a11ada0c0c6be437f80b606846ad43038576098a12cc05b034209646d082a51ab5096602d81a11b42016c0d080911b3e0e7402d81a100a211a412c830306fe01bc04c86c70f821d8c2368d5b08de068451a446f88d2014403780990d921ecc3c886c30f9e1c6c0d083ed0b0215dc2348d9b1b3235b46be84fd04ce098c010826907fa0acc25385d30a4d0dfe02d81a1011e347a181c05b0342023c1bf8d1e84b311a41ce808f00a2199412c80d71a2e0c0c8448d1921c202642da9003086e1b1c3ea8d2307260e843e08d210ec6443a181c08f00a2099c87d802103a2335c036802701320fb436185770b021f3c69186ad0605096602d8195034234dc234839d00a201bc04c837f0d861f3c35c805b034201bc6b6826321f609a412c8ce488db0144332842d086e00841c983a104ce35bc6aa846f217d0dfe234839d00a201bc04c86c70f821c143b186c50fa21dbc37386c30f9e1ae402d8195034219941bf9003086e0e4c23683a108d610f42ea868b0bf2339c0b090b08d1701bc6ae8cdd005a058403c45f980a2160480c45d580a234bc69d8d3908df1604887446d8cca016c0d0819508d2014403780990d8a1f44373876f06fe10dc1c990030d8e1f043b1846d1a5e34fc69d8409213911b602d81950cca0684234805100de026436287d10dce1dbc1bf90030d861f3c3bb8d9d1b3214dc204847286ff01bc2348d371b3613f42da837e873b016c0ca81a10443028c69b405b8122003c047805119ee33f4687806f00b6440c1108cff073a3444152857b07da029404d8cd51a010e76007808f19ee0244687822119fe33f4131910300b601bc02885f10bda15dc1ce83ed053a0aec68043eda0b6088a110c00f0122343c8818cfd00b6023c67b806f00a20a841108d110be217b42bb82230e121e4c3658099073b02940538d010c023432110c00f19fa0a840488d0f2206023c67b806f00a2088468584fd0b6a34140cb8cf90146026436287d10dce1dbc1bfc4330022058c0a8422180a2199480184371a120e4c1d085811a0e00b420283e90ebe1f3c3ab83b48123003c0d181a51a09016e0e881d704ce33fa007c08f00b6347c0078d37012228d407d82b1020a08840288d8b06fe0e746d083ed1afa029418243ed8bda17c433286270c3e165c8018d9b09fa2e5415d8263145e096c6b6439d811e347c0378a3500a219941528469073a35f42bd82230e121e4c365876701320fb404d8d9b19ca13f487d911517290e761528051014a026436186c70f9e1f0438d8705056a088c2f985cf0aee42421bfc08f1a3e01bc51a8051037e0dfc6be80a5053a0c146d0846920ae09a41318d6d0e1a09ac67290bb1a990c1614e85f10bda15dc2f982231fee0ad202dc00f056204141108091011e065c689805b060a0a7415082a51a6634c46a18263057a17b2182c0511a6a0dcc69980a5060a350c2f885ed0aee17cc15a871f0f821c14111901922110d9e1338d30860b173404a4221801e023c15882211a3e065c68942b18332069469b422181f6003c0828365012218ac30f805b06420ac451a806f00a219941108d9d014e116c04c86c30d8a1b1c3e787d10f821ab43b78705044615dc2f88da10b0236648018d9b09fa10bc1c9800906070fdc1ff8060844334dc1108305060628d405b8051073a088c38487930ece0fb46cd846106cd0fb63329003086e36641c984ad08ca0fb21cec5770be215ec6d0436780de0144365869b013202946a98367002a1d341cd839d07c31f4c3dd861c844328d405b806f00a2199415882210e121e4c36586df020e12b46cc90031b36118427e8099168a029c28d8d9d0a8a2cea158c29d05420a946be8d6d0562368202dc091001e065c1b1830100b60a7415082a51a6634c46a182b184c60aec2f6405b80a202dc1588d3d09fa1184037805922161c243c986cb0d361b7c376809921ea041c0a886a3014e016c25384ad02ba34fc69d8d2d083a074c1fa839300290ac63329003086e34ec01084ad04ce041c69886dd054233d482c41059b3e065c6a04091801e34bc0cb8d5a801f04142fc800f056202441808d671ab10ac62fc81a5020a003c6b2868d0242028c0d480fb00a2199c3348d83012a17b4308813d00ba43140138d5d088e337209ec6ad0d621f3c3e086d70dea040c34581ba801f069409080a300a211bc589800f0dea1bdc3e087b30d621b6c38286c90e4201740908051000a040c25381210146014403183ff027a35246c382a1203212b42bb83fb1b0104f60138007000600940518051053a0ac415a8099044605742f985d50bda0f82007c46f034a04840518051037606dc0ae800f0dae1b743e787b30d5a1c6c364870700ba00940018007004e00b41588d870a6e04f2158c29d05620ad404c822304d217cc2ea80850bda33aa09ecce11afe111c6c2400f814604840db815d03762c4c333800f06020d8c33581a908de0e440d2808f00a204f403780b702c22a54081871f0e461a2c3e087931b0e33a435886cb053a01740318099005a11b48638da6827b3454694868b020602bc0588ced00920bcc09e80f89627199c007830106c619ac0d4846f07220484051808f00a225cc35686b10f9e1f0436b86f50e3e06ec0db8a951a360a74158826904d62c4a54ac15d034a02dc0af81610206)))) (q (q (ReplayFast.packedGroup 6 0xc0e02d800d001e17b486a85f30c0236bc69d83031b59052e3328d991b3e400c27e8d9a820b42fc27e8d7680b7023c007907d2112014402d868b020a34ac68c86bb05460262082c10502950ac62da8d9a820b0e7402d83db001e41f4332861f0c5206a40cb8199020a35b46d083671a0a130c2568d9b0b6a13f4609414b82960e74345805b011e003c83e908900a20ac423780990d960f6c332861f0c52130c0d386d7102d11be1ce800d011e003c83e90890d8a1f443738151016e11bc68242b182960e74345805b011e003c83e908900a2053c15880990d1a1b2e0d28d6d05463682346c00f20fa023c0288665034e205c1518d3119fe35dc25684fd0d4235cc36e84370f660e4c1d0876507ce10146b742b18cca1b0c36387cf0f821bc436d868d0a260694158806380c6048453a86a08d1b1b1c3e086db0d861f3c378839d001a003c0478051034e417c69a868d036f04840db907721e91a361ce86651a1e13f468584370d1a0e84683439d8d16016c047800f20fa422402880fb0342018c6b68da10546026436287d10ede0d9c5428d9a86cf023c007907d21121a2c028805b1b4235b415180990cca10dc34683a11b2d052e02d83db011e003c83e908900a2199430f8629029a052c1b381a9032a065c0cc81051a0a130c6b68da1095a0a8c60985b507390d9e1b381a500b60d9c40b81a107b6003c83e86650c3e18a426186cb0daf0a8c67f8d77095a304c2ef8c188d970d9c0d0800d001e417c345808f20fa422402880990d8e1f0436d8d351a061a842568d9286cf0574345805b001a023c007907d211201446b68da11a6e0a8c0af8161013233c467286c52066413c3e88d4d04d21a3c38783668d77016c04786650d2a10dc34683a11a411ac602380848d43014409081028d370e8421b4695801e41f404780d721c234aa219c5b508651a3636187cf0d5a0144016840500c11a2e02d846708f3205c6d0405b801a17b4300805b08ca11646db81a51b39016e006800f011e016c68f905f1a39016e00685ed0c0217cc2f8857700a2102c02d810508f234dc6ce81951a0a12b47f483ea8bf31f3c3bb847488f30034007905f032e34d2082c2b10209016e205800d0bda18042f985f10aee0144332805b0a2606940318d9d024202dc2fc83e90ebe1d943e787b30eee1b7423c8695020517e600480131af1016e006800f00b6367c82f8d9280b7102c00685ed0c0217cc2f8857700a21a2c0d085f9016e016a345c6651b3a14dc23c877b0f821d8c1f48393073229f22fcc1a9001a003c04781a708df417c681413da10e1dea02dc051024204f2006c00f011e014402d8d1b1afa065c0d081a5001a34cc6808d870be2435409080b70aee36042058465027b12b40818ff307d5016e237800f0be216342bb805b011e41f48448051056204f46988d371a76350414d81a10816119467c8099095a43f209ec05b056211bc00785f10b1a15dc047907d211201440ca81971a0a04f46cc8d9f081612b423286a107d511be02d808f001e41f48448051001a04f423745d5a00636ca237c2b11a6e347c6d08d6d1b3e06541bf8d05013202dc36287d10ede35ec1cec37f01321b1c3e087630cca366c838900306023664256869086cf003c83e8d6d011e422402886650056075400a825f072616d453e405b80b6003c2f6800d195a003c02d85ed001a0d9c83e90f31ad90d9e007907d00b617b4006813d0cd606a4047866906ce347c03a8161031a0a544ba43679b420d9c22e846308ce43c21b3c08f001e41f4844805120a9016e333866900b6182215ad0a91b62117c6da40639b3e068c682405b80b6023c007907d2112014433386690be2163430882b506ce0a6c135826d073a11bc0d28ce900c610f43568db30f9e4404293c6c301310e76007839d0346354411b8d9288df0ad41b3826d0cce19a400786110be2163403182b506ce09b414d86670cd2003c30885f1011e41f484480510d5a1f3c3618099222e117c672846d887a366a1cec12119f608dc681406380a2018c862840b1b46111c6734367801e016c83e8d77034a35b215ac6670cd2003c30885f10b1a016c2f9808f20fa4224028866b06ce0a5421e82b51aee35c46b981a508be04f482a42b58cce19a400786110cd641f41b38295087a016c2f9829b073a069415a439d801e17c42c6808f20fa42240288daf1b66117c82a4367801e016c2f9907d056e04f415ac00f0be216340288d9f1b32068c2058d050566048439180630f261ad202dc1a9001e41f4047866b0cce19a402d845b08d2118423282b5209a42fc2f8858d0c2236ac21e8439217a11f40c682951b460584136841112dd016e2f986670cd21824047800f20fa4224028805b027a29b4048413d8d7635b2048d0551ada09ac6a6405b801e17c42c6808f20fa4224028805b1b120d9409e829b0122026209ec00f1b120d940d0907d00a2016467f909b024204f486b405b801e06840d4907d0cd6199c1c883630602016c14d8d6a80b7023c007907d2112014404c86c30d8e1f3c3e086ad0ec61b6c845812121ea3472007c05b0342003c6ad43038a6e104c23c42b58cca1184232909884b307440eb83668123414c15a400f860609642f8857700b606540d08091001e014466d8d37146a367c03780a307da0dfe332846108ca366c8018d988607) (ReplayFast.packedGroup 6 0x32ca363c00d196d1b0e22486728bf3171c33945d58d1219ca27bc7b70e2d11be3418610884b0d54148438f86b2172c14843878d0e0d547ea437f8b961132097c7110dd5035e1c7866f070d0266007819d001e02641b186650c4e187c09780d718ca0afc2f68c610b260dfc40b40d7825e035c0078099084904be00780991ace3474007809906c61994313861f08de0afc2f6812e88df003c212c1a51ace11ba04cc00f0c56187c04c90de86ff174c62c42b58e921dd2097c593102e0ad42e886cc8133003c0cb8073034a04bc1bf824701310dce23e844c81330c0404c80d7025e003c1b981a5032e0a9c006866519723f9c65f8b9506920da43a687d30e4e41e4192893f0da22b5204cc12f001e06940cb807301320dfe13d90fb04c609a4123800d196e32e47f38cbb196602dc0188161013a01dc0a886b906271f3c3724099801e065c123800d197a32fc15085b501323342097c00f062600341238cb4801f362c00785f91b36088c11f8245032604ba181c59d056504be0cd812f00e6356c69b8d7d1a9a0a7405481d3033e367c1bf83ed0aee15ec2f8847884470034662413f801a330a097c05300aa33f204cc07300aa003480e8ccd0baa115c04c86c70f821c1466f822903a2075c1338cbe801f003c0068cc5047e362a048c10b0199003e68f85f91b3602440cc82230332356c0378d9f08c213f46c5800d198a189c334813f048a04bc1588d970ae60c0c0078267083e0c5600c806a860735346be866b0cca19a46b6829104d615a452d42b180821092097cd7d001a33141228d4d03a60a7402a86670cd2367405683ed0aee0ac2048c5f91b36024427b812e8447367c27e812f88f235f4313861f0cce19a430485930bee0ad2048cd8b1afa34dc0548d5b053a01540068cc501220c0c21482451a9a074c09785f30be215dc11187010f9e1c6c159826904d60c52097c46b1ac6120a048cd37001a33140378d9f08c21b0c048800f04ce107c00c81a7025e01aa048c00d198a35f40548055053a026436387c10e0a35b436b824501211b5e14e80550be6179c2bb90188d8734dc0378d7d0152015414e8d9f08c2026436187cf0f1613f46ce853702c6144236acc9b0b3e329a366c5cf18bd1b2e02a82228d9319ac334906b04c51b1609a84a48d771b2404c44d189a21334035469589720fea346c39f097e0fd2345c4cb07e917e60068cc5048e362a2eac00d197202ac666446f89fa364a236c7b30da910ce3328c5f0a363042218c0990bf21b0a1ced0670d590d9e1988318862b098c6b643038cce19a486842b58cca31a463085db18b50ac630885e884431d843e8876e836f02648478102829f103c239414b88fe1842047c26b056d018e18a859680b7199421b400f8c4e187c83e90da801b023c00680a50136029c0078d1b19ae349c21e901d0d29003e02d8197001e003405280a700c6053c0db8da1013642f46cd85b519ca36746cc814b0cca10745ed84470822365a0dbc00f00b6065c0db414f8bda43546c086011b59018e02d8199032e065400680a70136003c83e8063029635b4314861f07b6130c3328d9f1a0a36846ce8ce5095a10f41588c128297016c0cc8197001a029c04d8d9f1b3a339427e846c80c7016c0cb800d014e02942f68d9d0c0235f202dc00d014a028c0078d3300b6417c69a405b84420036007808f0cca016c0068d232006435434a400d80b60034047800f20fa422402880630296065c0cc814f06ce026436287d10ede366486a83028297018c02d808f001e41f484480510cca052c0d281a3029e10c415a85d520060e7437387d10d8a438c04c439d82a202dc68242b58862052c0d2805b0cca0e7415a900321c50ad66d88d3b056a11740b090bc873b0e74218800f00b6052c0d2814f0346018c047907d2112014433280990d861b143e787d10d5a1dbc6d08d992006341469b8d9b1aae0484219800900bd0e761ce814a8863003c0a590d50ba9052e007907d0862052c02d814f102e0a8c006905f1ad510c60a5800f001a016c1b38063011e41f48448051013210c482f81a1102e023c007907d2112014404c86c50fa21dbc031866508de1a2c801868d002202dc2198d0a8d1b1a2c2378d350cca400c047800f20fa422402880990d8e1f0436d86c50fa21dbc36187cf0d5a018c68186a10242129c34684331b1d1a36028839300120fd41ff805e8d17016c6c6446f801e41f46b544318d8a1f443b79089060719946b68da11b32400c6cd85b50861052e007800d00b60d9c047907d21120144181846f0efe06843a4814f020b1b3404c406380b6018c0cb81990295018e02d800f0cca04140d2814f00c6175480190d521c517560d2805b1b31053e0db82a31b3243546d04063811e003c83e908900a20264082850d0d8e1f0436d86c30f9e1bc40d285130cca053c0318d36873b069400781b7a0fa35b2082c05b001a023c007907d211201440828367073a069c23788170546026436186c70f9e1f0437886db029a175468781b71a8117560a6800f20fa016c082808f073a069c2378817054600341b390890cca13f434590031a7a1754685468b80b6023c007907d211234ec68485d5824236a2237c00d001e023c0d3905f00b643546c6439d80b606840a543678cca0d9c8838daf220217521b3c5ed21aa18046d7845b1b59)) (q (ReplayFast.packedGroup 6 0x35fe7438e8102c238f26bec76f0e5535ee16280d305bd35e680790ee9aef09bc1358e6e9aeb1f1481890ee9ae7398c1368f3e9ae319243de4d6f84b60d442dc8d578eea1d0a6aacd551aad359e31e8d669aab355474481651cbd35b639f87329ad3404c3ed4d579aae3b8a6b2cd650611359e184865b1acb1aa43e64d63892a14226b0c63d05920b7c6aec7a10611356e37187da90f30d5443c4d579d0605ac72c4d5582be058471f4d538c26185c25741e783ce07a43194d51816e06da6a6c81b086d352e03984610a4d352604f80a91b81350e31f8676887f10fc339434986920f826a0c74d0e9e40c43e38fc49a7f00fc0354d3d8b86182269dc5ad0b522fea5f9c5a30b4e167c5f94d398aa215aa69bcccf1f91316662c83e69a6713f42174d2d8b1a08ca452d0650d7e01e2018c031114934763d186bc99ef171c2b64ce7816202dc71841b780a606da66bc04d0045330e0a0806a997f157c3298632914b09c403d88a3a12a0aca450c2cd06b60be244fc6130ce92246807874e910b020c0c8487985720e42434c0e705f1214610382f6906703bc19b82f89037125428248018ba219da38cc7191002339c451850f09b2221238cc71910f234b466b471999ce228c69986650e3219cc33f888519ce228c452806f00e20d3c3a387e104ae132443447199a6e2284452806d00e219b441988910b9233dc40d87b10eea227c38c87dd0ba209d44528ce711460ab442883410cc618d433b48338b96206c661866d1a6e22846998ce7114601b403887b10e3209dc13a8d1d197e07c41538851110a20cc0e58339072134de699866519ce228c69ac67d0fa534ce037807300da01c4338835d06b6206c41982c706a21d0c27b877504ee07b40f888910ade227c698c54d0b7934b667384d9114534ae1d383f69a5319f43394d278b821842691c72f05b913fe28f84fe99cf339c3e28d218e7e33ca68fc48f094934760368071199533de452807300e2170467b88a09a370cdc17f4d17891e34561e984a49a2319542614d0f8caa0c6a686c685057e1822685c353041e0bfa684c6830ce5341e16283089a0b0d4c3394d03859a0bea680c35305f133fe1e9857299fb1d0480786ce99f7144c2824cf7913e33d62e885ba99e701bc038834e99e3072c1c54ceb8aba008a674c6710cde181a673d0271149339634282bf07211de6393877899c71f1432d4ce18d0a19ca66dccdb05bd337e07984a499bb15742ad802299b7185432d4cd78a16221266ac48f0a0533460e0854a999f408c1b54ccd81ea0bf2665c2ad04e9332627b8742998f1c6413b4cc5858e0d42661c5c7113e2244660c07300e232da65fc67100e601b4038850f1002170c2e585c71142206c44f88910aa216f43d8871904ee09d40f681f1055a20cc42880f5197b0cd417f4cbb85720e2265cc7c70cb532de2a885bc996b19c42264cb3873e35d2656d0cd086d0e761f4839d00c1319667786b898c300b4052841100c131661ce805e982712542814b958b96114a3d9c26b03aa1eca589c08303192a5600f80c101860ff4542c5830b1218ca53ec48f0a1129d62b186328a930eac1d486328513420c0c08289050e15241be81ce870b0d6c17b437d870a0df43394a6d883a0fea52dc515037128d616682f692eb1084035437b86f619ca4b7c027081e1f5e3cc805e8bff170c2ff86728c0b1cc41b446038c0a180c33947d58136009c02e47d38b8619ca3e8c39507cd1bce0dc807921821bca3e7c2c706951f2616e87c1a0621d341b4469782063fc434b428d851a0a2c339437786ee19ca3dfc52720c51eee00e821a8f7306e43d186f48f6f040c6b4815088db0364236869688df3fbc10d429388f611ba147c2930ce20a3a3dac47d0c211ece14d908104bd1ebe022828b030a02123d4d08719b11e9e354861c8f471b4c06c43a58ea60daa1d1c3a5074618ca080c05d12e204023d0c7290e491e6635790c100f10c7e0908100862f0c5c312831e8f2f428c1f443ed80aa0fb2182c05506091e4e01e8fec8d3b015c34e414f814e053a3c8c46121411e3615090b88f1700347f3406180a2018202ec05100b9017e028805e80f701b403d425f80e2097a0a8c06f02a10fa602b83e880ef01b403b43e780ae0f9a1f5c05707d5089602a822484530154114422780aa089a083c053020d040e0298102885f01cc217407980da01e2371c7c90dc51e163e487848e6b1f2439a476d8f921e82349c7c10d251bfe3e086fe8da71f0436945278f9e149a3aac7cf0ed91d4e3aa87528e8f1d543a3472f8eaa1cba38cc7550e311e263cc87968f0f1e643c4477f8f321e1a3bac7b70f5d1dae3db876a8edf1edc3d147238fae1c8a3b3c7d70f511d263a487b48ec71d243bf475d8e921d723afc7930f4d1d663d987908def1ecc37b468f8fa21a3a393c7d10eb11bf63e886fc8c3b1efc30e47238f721872288c78b0a211a7e3c68510802b1a7c00a46978d2e0052349c69300291a3e3478014820302dc02981008e43012480245058cca1412283c6650a0d142633285088a0719942814099885a026238bc00d20f51c461d383f48e1f01047f5470d801a3342384c00d199d1c160068ccc8e03003466546ed801a3322375c00d198d1b9e0068cc08dcb003465f46df801a32f236ec00d19751b6e0068cb88daf003465a46cd801a) (q (ReplayFast.packedGroup 6 0x46b6329822f064146ae1d980cf094946a657291a78a1e262a8d2c959099630b26e4c0a91b91468e0d7836aa343123c8cfc04d233b0124252505d8bb645e482e8d429b071a146c15189854e46228cdd17920ba46624efc50b13bd46662ed863f0ce9338e16283e119c53f0e8078fc2a32f12b47244ceb8a3619d21ebc5750ade0f5c6755195857e0e228c9c5cd22fd4646740913ea31f07c4165c2cb1f91463633e9048a31711fc2a5518983520db28c3c47f0c0d46160d781ab11cd460e23e8606a093193c824518183e228628bfc2a70bc945f60f8860b858a0b721d6c3ad0c1545ee0f69018a2f3154c2ed85b6a2df0b148b74d7d9afa0b828bbc2bb052145d61538290a2e70aec8b45171875e158a8b7c1ed05b945b615d8610a2d70e943f0516984160a428b3c6370c7e323a165c2c5059545960d781ab128d458e15c824b049a0cfc035511b86aa446a8b0c14d137d16662cc865aa2bf0384011515d8b5216b455c515b8eda34e28acc5a90b5a270a8abc2bb0bc9442688489aca2ab06bc46051538a36303a8a8c5a90b56300a8a7c3d519bd45363a08cb98c6e32e28a5c32b062d452605f80f8a28f302465385a1193533160a48cc4a28b42dc33c51438cfe19ca8a0d0f90cb544fe3218676a27b033c0a4818ea2230ebc21b460d88fe1a0c30641e583ca1f3a0f4c5530c7e44420edc1e903b615ba89dd01b0ced44e61e48da2a26f07b42b951358d4a405a899c60f086d44c631f85d30ce944be3258590a25b403c1714bfb8ba2176c5fd512b8ba2176c63c460d857618322ccc5990f8944a628f8c1ca24f126408a8d10a247448c640512591220db2891c51718c510c60568430a2431a0c2a5511f998a07948775111a22216fe2a985db0b7d44763d685bca2370ae414c50d9a1b2300288cc04d08a90f2e1e58454a09b41347e4511799ea174488ac7750fba19da889c1af1a6d444637187aca21f169c636510d8e7e3f02885c20b0ae944260d6890ca20f06cc4595103883a1652880c1af177d43f687290a1a16e19da847cfc9153540fe321903e9aef02748474009814e00226b9cd771ae5427602a90a09a77167c69d44ff890e13fa3dac5c30f6925be050896e8f23015c3c8486986b621a26a4c02f213934960528d4890670d4c4194d0b866a342a68cc06f00e6349403890cf1a3143ee332815b003e10dc0ce800e9b5b039c6d650f780da01c440187f3198e1ffa87ac045043543ce12385e48027160400950f180de01c466250eb897232ca874c1f104ed331e66081f1198e1ec2413d0e9104e170c41a85c70b5620c2874c5c3106a137441b85c70b5220c234ec62f0b2d004e009869ca1c7191431d8641195143862d585a50b5e323a142c2850581436e86c8bff0b9e301286cc5d30ba22fe286bc9250b46247a868c59d0b5616a45fe4bf397ea2fcc5f750cd891e1412863c633074642fe2b08022876f00e42068569076d42f61ae90538d06414a85dc1d904651de61da877908e51ede2c087b6a173141421b502fa05e19d2847c02f211d42ce0b681b8a16302a40db50af895a040a854c2ad06d941c62089070a14709042b74185830a19ca2a1c5430ce542760b5909ca14301c40eb868ea13b027403c509b848242662ac90978b8615ba84ac6550641424636986e8a11f05ac3794e61805e0274730508b87a615b4844c62d09494206275907b891a1292809d0131c3a103471246c38a861b0a83cc29d20f1404e2039012a0f30a846ff50778d5a0172838c4131f71418e2e08da286f70e041bd505f84b63f0282dc5d31a8541660eb83eca0af0a8485950538b8a19ca047c08f0dc9414604c8700a09b1f148189016a03315642b75013880638822ccd03105c516562cc86210b29401676481211e313fde2028f969fe7180c1284f818826382a772cf6d04da3e02730c16b1a39396e72d8ee502ca398272dc16b02be396a7f6c61b0c2a12ba7f5c48d1a29376e31b86749b97172c04184549b93074c7314221844210ba6e0c2f106ae03a41a34dbf9b7e372c6de81611b9136fe6df8dc102ca376a6dfc16b02be36fa68ecd1d00f13fa67438e0a873b1a9436740138026001c1ce4eaf8b8215b2743c409081e3e52197c64f065e362273dc5c90ce51f2616287c89a8b35141594dd1823a37426ebcdd70242048c73d4dd79d0e047c7574dcf9bae04746e748a5914a05427f3c1211e3d3f167078ecf023e3a8a79fc4831f493a268108e8186d239fe3a987e0910b0d744424e6983da0a9c126477f8242048c73f47398efe1ce23b2c5590b2d0026359876508120f9c004805e9cc70a741f6469d8d3a1b2a72fc73106d536e60e987b7854a1b2a3c6c03b00d51d2621783b50eb61dc2385c0b7020d183e24b860b875e18ca2f2c60b0cda183a2dac0b702be04743db42af80e616d40eb83ed0d961e3438582af0e9217926dbccad08a136d63b387249b6710b42db4db1891a36be32a86329b5b0c9c4504dab892a140c69584c2902f16dc82e86748bd317a440b4da7868236226d1c5590ad9368616880e305f90f461ae85cb01060a521dfc3bf07a2008a6cecf9b1c2210147d04d9b9bf63d4c2028f549b33192c6c44d239a461e926cbc20705fd363e1388e689b1b192c3314d898d02198a0e6c1cd0721361e2e086729b0b07c48774d83857e18426c0c20f0add) (ReplayFast.packedGroup 6 0x34c3675339807a01aa428c35910a14cde2b691b3077d4cd61ac8fd4a6670d64339533186ba3f52997c2c7265b034c81a532b8be2181a6c0c5591b0147e616a82d30ab2498c1df91f9259d4ca628b9020808f011c0258188a64f0f4c2e0868308fe181c83185f0a64b4c542e091b307a642142b6862d22be1292991c11506394c8618d823706414c7e2858beaa63b042c18e531b858e4baa98cc653045e479a842c55b21094c5e1ab81cb19c94c562e0931387b2485a988d0730d5d4a7e31b929ea61f162c319530d86ae072c0c8530b8ca6165a965c197033a0632101c55d040615ba0edc1db04cd47368e692cb18954ab60cb8188a1c7438c9565309859a32fa6ebd13b21dd374612d834e84e7096c1394db59bae379c6e88dcc8d9b36d42dc42b78dce0adc366530784aa05241a74f6584d60da27b1c3c50922129279dc26b0f9d3ce633781909b1f3d8c6c78f389ae735cc7b28e6b04e23cea982c66f0c114c0e33292cf1b5d023e373800f011e1b72980c25b0b79488e3119222a5ff16549538710a55f055c9574daf892a36ba908d2a724214bf612d834a856f098c15b826d0dc94bee0c6819125e202fc0ce804b001e4be61d08022a5ef02c408152f5857a0a62979d2d71429023e131808ea5e300840ce92ef80b6003a976c31d03420c62975c6a505b94ba639f83e109f60d3294fd0e3253d4b9e0a9818b032a033296ad2d5150d341e3218d06a5cb12b46a852e3886a11323d0c60b0f42341a970c1550a09359631b8d65204d4b7e12d92b2a5bb194c9678632a5b70e7c96952d9863a031c31952d784b62bf296ac25b195d3e062038f8081bf037c01152d3859e0b4401152cf85a64b3a968c4c1096e18ca967c2d500454b362f885e49fa318dc7e842af854a0aba817c637205d4b2e28d8c16a16f19e485b834ea593054c06d81bd03114b1e32a849905aa18ca84ac1a50a5e068c84a503b8caa40ea962c08308a14b0e087831681cf039c17f52c1a1420d3a494c9291272147c49552bf928a4af628a8936a57705542844d11822e344295cc7350fb54ad632792b4a56f03040618632a50718dc94152b585aa0c62959c1e521dd4ac680d8674a55f127428252ad8c7230da955c48308a94aa621d8672a54f19442c952a596de2c1c07f8904a54718dc31d8c3ea543167c2d48af4a53f18fc61a529d94f207c457b529b873e0fe294ccb010b562aea94bc5510b6d4a561288d3f04954a4e2d08ca4a4e71904939500b8a3e402a948c33519c9411e0d49046a51f499417b500b890e402a946ca8303e22c02943c643250d4a2e0f8864322fa4914162872f09de1872944c64124de19d2943c5d1250b0ab474052838c82190c59b528186720e2a92ac5a124a949fe73f8676a4fb45ac89f46ab8a261aaa6bec1f11afa34e293dc5ad153949e624891e6a4ef194431990bf8abe42fa1b9c5c3078e0dca910c561244149d62489266a4e73f3428f8678a3270da423e9192a4e3190407f902124df23642584d838b8611f46c151958d0a465265cc25719721f6a691cd231a7149b63b6900f05c60b74067861924d7492c25252699f8e499e1e084a4a4cb07f41068022a4c7194c117855f07de165a930c33f19c9497e23e925d8b86115292dc497197d49663aa86b899c718f467152578c861924612524f8652493a8c8c5d123211d6635d87590a49489e03f8190a25744ac9138c86a4ab494462d52538292062a928c3411b31227e44f85b8a49f03d417c524d855a0db2925c3b30ad5492628b851b1829491e2858c68a48b408480d860aa48707c417049298a2e146c49451eb8a2e47aa88ad115248315442dc523f8a16314a91ed02b07c1224680f889105bd1b8681886e0a4770eb421b5239848610aa91bc54907f93f467e8865aa46b06cc4685233818e0462434c33b10d148c61a08ce4a45f011c0c7522d868a198a915c5d1227d48a631f8bcaa44f173c63e52258ba2190c33a5223892a479a910c22d0b2d487e2ac8570a43b17042ba436d83660db290dc5c122f54866020824ca42f08442ba52158aa6176c2dc5213858a18f4183521187ea1652907c50b128548362ae81ff0ae5482e07084a4a413154c2e785b8a3a7474c25252078bda1642902d20515b6145456652058a36145c55f5203871609041c65201832e062a8ffc5af156947f657d85af156d47ee21b8452a3f308442b851f78c7618f459651f5886a008a8f9c637206947c62e88ddaa3df08dc33151ed8ca608bc2ac8592a057121430d902aa3d7146c5c051e98b8234a2290c2c50a413a067408676a3cf0fd42cb51e58b8e44e2815d02b0949478e2e391e187a6368a8efd0ad085547768ee85a90b5e2fc28eecc930b5a30028edc2ad03e21f224efd1db0a1e277a8edcc470a1a27aa8ecc5cd0c11475e2878a02a2a7145c8a9498d8a1e263289ac0d3035644d28eac51b2335474e07484eaa3a3194c2b08632a39f31542858c72a39b147c28b8c22a3974724625850d13dd4726285850f13c5471e03f83d508a94716568850b15b925fe4bf89810a1a2b3a4bfc50b0a1e25fa8e1c2c5206947065a3850b167946fe28589e4a37b132c5e451bb819e16624d4c9a90a1626aa8dcc53506d546ae28f8c1a85c3403c3b682e1235615aa8dbcba3236b143c4da51b38aba07fc2b751b1a10611528d7c6510c65))))) (q (q (q (ReplayFast.packedGroup 6 0x39243508461094e4e7c72241018ebe1ad408081210b1b38bc0d08e3e820338fc2c68cef25ca06840ce85b11c5e339c72181010206392c8cb8d2c8b6306840ce81a51c5e339c8578e488b1b1ab435a85b125ca02946308cd912e639042058e351c8642ec2c68cb31c9612fc0808e2ea5cb503471a85b1283e36f40158301014a01743568cef1c7e0c7e0cb81a1033a38cc18f8e2ea0ef32cc83283f48ebf507471941019c7e065c719810102421ad6a0f8dbc8b631ad471d4101a83e06947248469033a38c40378dbd014604042d8431f863e38c235ac23b1c7916c697290771c8504066de808b05460a7c71c8e3f1c7607840cb81a1033a06947198e2f1c62339c7248121046a38d4015805d02021ab435a830119de1d7c11986a1215e08ec2bb84a71c86051c2c38cb31c8215c46fb8411123a16c420e85f51c8d41de0378d5114ba129c0168cb31c81014602882a50af60fb4293800720ed465ea10858d232d5086253802107fa465e8cb8e42a83f08fc71e541d832e38fa114c22920c21c2a157c463055d3f861d38fe099af0e8c66b5197834a465aa0dce3b2833091c71e541784d60acaa0ac131056141660389058a827051471e541188723902a07c2451c79503611b8e3ca7db33f49b353e5891a4f9272bc5c505764fb26bfce571afd3ade85d82529ca32344469c50b11a53936726826f04d63942726ce4d04da3ada802d0051c1141961d484a494b73fc483286f70206296c0a8540b80220f9aa04c6d106d54ac695882e2a80f06ac93e54058d9e2ac2914c6412451500e0d9839ca35f12348d7540183e24b7a9ffc75306d14ff61178250a02b3f2480a8fc0a7f745ac81051838b86460a749c26f04da3a4a9fcc2bb0c1141c6312862f0b213b960b192ea9d0b3c5c0908ec69ce7047c74d4e5b881641c239dc5c10e7537e61e985749b8f3b947394dc59cb63a126e1cdc51bf2370c1358dc69bf309b41378df8a3df1564325859723de40626ffc23f0b2d1a76312869c9bef38d42b48e409a0b1a14682479182c206e2110c39908be13f4110879099770d5465d4dc59b8a37dc1388dfe87af171c1eb53f78cde19c48b6526b8042007c16b4617890a185c93551f5891e13ac25280ed27ba03748fa4315845e0aec125824d06621e34147831504cd4fd610380e6a7e71714694508987a642243db53f189364f724f2c9e50a1e31324d4c9a90a1e14345c853ef838e03a44424b95878210d45ca53ed86b2081c148527fa4fe0daa9bcd37906d54fae8608d48a7d311642394c59814e31629f3c73f21c94afe47881f112b124a649492bf12a14f9626184c707ed0d46163825b06a14f8e19a9194a21b44343a651759f820da412a9174a7c312e438853dfa56e008a9eec50927b7067c28150458b8e411210ac5c9042a40629ecc20b0adf17242b74bb1849609340348346946728cc12d8bb0a7af112c0c2408f8cd619a4148808e9427284c12d8af29e9f0a8c150829b1e9d4f562d489f2a7a7199433953cb8a2e376a937c64124de19e23dcc0b10f713b8697783a1001d395e9e58ee11cad4f462e38574818702fc0618504a79f0c9451a53cd88fe11329e5c16b1cad4f267c5857d1ea14f1e21a83b0a78b1944910938f0045004e2338012a787026c03053c192023f029dfc32b045e092a746c7350f0a0c2430d84b29d0b390c74681611d09395e72e815f1cad3b860b28ee0a77b007407c53bb816e040a9dcd2b701f14ede1ab818ca76b43ec36353b3882e357a9d8c02700bd4ebe21685029cab01c40378e54a75b008400f82d707451b063ae86c0a75727a445f81b3135d4ea64e085ab13f94e9e47388e50a3623ca9d2c9c7137a145c4dd53a3832a062a7fec03d1ff94e8608c801700d54e7e1d383fca73b146c483c907036606bc45b4907920e06b44d348c7918e2e9448b81ad136d231e46389f103562542463c1b3035e231a9cdc05300aa0c2a9ccc78d049110962e28424a72f424c349848925ed04ae0959395817a04629c9c0ef05fd49860e3835724c140ee9c792cf20754e46026821aa71f157c1f98596a0e703d44504d5b9ab619e23c7c6651a511496292815120e61e3a927c2cd249d4e360e1938b86c2035a9c2c35327091cee15f868521321cea9c4d25106820cbc7df824aa70f0c8c8165385864628d29c1cd4706994e063328d048f43190c3d04d6989fa3ba23b4c6431ad2408200ac76900294dfe58d850b16394df601480b302be028c0a8931100bd4dee0598150a6f34da43a65377878e40aa9bac63b206d4dce0678d1ea6e3123c9b1536f8c8235a412b536d82924d9a9b5c1ed04993f9e7678fe71c1d160623381d30b014da639f9367858e0d329b2c6cf019e4d8e1e384a4a6c30524872535f887610aa9aec3cd1d5d4d6e39f834aa6b31a143e95357823a0daa9aac62f0c420c729a9c2c70e454d4681882c720561c8a9a7c2c9060d4d3612a8290a697171434282bd0c114d26329930b0c5e0c829a3c5c9211215ca9a2c5c122714d0e0f38266801311640045341823a4bda99fc0831729039e1ad80e6a5230d4c9484da98b82485a526c687149933fe2e4910a8f6f171c67f42038b92080a3cbc06f1b5116062c087970f6d3166207802d00bd0016090800908123fc43508011000a31626a8c06f1aa1449689286cea67b0aec1038252a677) (ReplayFast.packedGroup 6 0x129ca0c4ad5835e4fea4c3c68519a22b842878ad506ae261a56accd115c2142c56a94518b864f4aa27c2c91ae139fe32083691cfe19e2668ccd109b22bf22f5c22f0bd533466688aeb95d62beaa26c0cf24a5512e388837ea3fb15643db4e378792442a579c5a524a22bca575d1fd1c6e16a48f28aea99a313646688afca88f072c8c54cd1a88e1a0c23f918b19a2136c26281c5130e23b45638aa9199f06ac6678fcaa89312447f19266a3171a0c8c5544788fe1a0c2e1860709b22bf428985cd205e2bfaa22c3d320c545a62e48355057245a271dc3550d0a38eaa21d443194a176c65554438ba2174c6505441995232c42e78cae9d0b3a14703543f9e423b440908e10a87b171c21a83c308a54b8629692e0a8771584133543984ce0a3a864c355232a065c6724eb580e24322726ceb51c9a393aa1bd26b0a9150d610e82a7049550ce07f86e0a86308748034a359e0a3aec0908dfa86530ca451a524f86b6493a398c731060d50be16483e0a85b116423a542b9432412452a46c180660ed43608078a85318dc2cc5427a04e40f43e68535074950863b487d90fc240c439f875328421b3aa12c5130a6a206ca11c14926f150861b585b50699507e6ba9026a83b35e43d6541b885a3352a0cc257158d505e2d585a918154df6024824e800b11640024eaf82464df21dfc62f05aa0b4c1df8eaea8273f8c2b1900d003203e2a08c67d27f14a06340835325014f6e1e493d09d7b4f6c0ad4eb580ea393475a82711d79503e2a483f4a81b17449204d3388c234ca904c25b24114e1e2dc8d5706954cde1aa85c527a51b8606981250dc2405a949d367156143868e68c8887db0fb487092930b5a169c6465293a1c24a4c64c45298a524b82949c56521c24a4a452c033013a0584452530f82764ce253ec19f14fa14ba073c33b01cd4b962e18d08a58b12342489318a42f4cdc8d98cdd077e485a80dc60b203644fa956c6850b8a0af430852698ae215d4317867105f9346e1ea84a4864f0d4c68d40eb859a0c9c07582faa2ff06ac0699124a1a30d740c543f187e243161178594a13f157c1f98590a0b318dc82c8c4ca0eb0aec2e2814aa0b318dc31d84c518313f961ac8207279d36de3388db69fc7007c00d80f89f0f281c0698b009edb19b433883889dbb3b34750811f1c19398e2fa85f71f0d392e28a8c3e988b304428d8c449c9331249248c689c8f0f1c2754e459232142c48d4e4386ae0642720c3c708a90c6e3118631063538fe12d83e31ed938b676e8e2d023e3aaa678c68706ae33c271ec19b09d6193c18d4e3b857a0e2271cc06d053609b482a4e3795e6168c57d42a18542416271ac1490a1238ce216905c9c630b1499646198cca4cca16dc6190a9a0f4c3db82db094915ce2e485729c5f033c81b4ccd86b633326fbc21125f215b212fc0a920a904be7e090e504be04bc0a84dbd8592359607f8d649aa343940a48cfb207934ee81387cd1fa21d4c2e6917f06d1339e21a83ef0761084e10980f705f93386934802299a719b45f9c08508a525d62e592c492e7473433a49718c5e188418c47d18b92082c80c475f86ae3382080c0a902011bf61ab838c8d9700f44ba46b5833a4ab22d8c601058116361a993868a4f12dc26081e287db2fcc69d90d1180d0c7e14d941682030a7c85340978b0e163c31940618b0a4c3a028c6b70ec6053a012c097063e36f403083ff004a391c028811b00d601042068e4080a316342d8831f1b7a040471b8051053a506a028ce31004a391c22d831f1b7a01841ff852700a2390c6a884a707ea38f400d814500d50c7e03080250826391a030c0251c8e018422d809680c301846de941300c236f40288e4308420094723941d1c6638fc0d28e490a6e149c35a806b003601041fa8e4107da0c7a35ac06f1c6216c60ce8e3e80c3507471980251c8e149c35a8e491c7e06840ce80611c5e38c46738cd90d66058c52d452781561d7a1f6c0511c860e9c71f819d034a353218fc0251c8e040471b80551c8a0e5c239877b0eee1d6c29383b705420a7418f8e3480a301442c643eb88021f42028c051095a025e35a8e4880a30094723941d1c6602ac22c81011c6e015471f819d1c6201bc0288097214e429420383ea812f040471b829d1c760094723941d1c6611640558005012d0146080857d1c6d00960128e3b00a2025ea0c8dbc804b01446de8429012e040471b829d00a236f4158806b1a7e37dc00c801b004a38d40e983ed0d961c0c37e81f704d209ac1308e3887db15dc2be8fe31c85025e08080511b7a503c15381450495014602880a30ebd0236300848280a30144721840b1c7e01842d8897119b101460288e3f00c3065c0d08e33024238ba028c41d00c2391403981011c6e1ad4724808d00a2392c04b90c512e601747208e35000e3f942bb83ed1cc60a8418fce3b04f638e204bc1011c6e015435686b319de352c37b82a1053a38fc71d8197063e180471984830a624f040dd4061883a0e9c0808e3719a634ac3888ff50aee10e4720802d08220184356907520ae38e480184952685023635a8e4908c2391404684112821023604686b51c92119472180970d5a11847228061005a504235ac1a51c7d025e83a8097020238dc35a857720ae1b2c84f8e38a32f107438846b599de38fc0cb81a1033a06947198e2f19ce)) (q (ReplayFast.packedGroup 6 0x2712949c35d0fa227e44f780c313aa19bc33882bb0c1228242e686410a36280c2a88817239210b42478a7d94fa140a8fac35d13fe472c1ae8355136a27bc0d988c509be27141ae80c307fe16844fc83d3040647d26d5c3c707d91cc6398836a8197032c6d5508f8576423a8dfc50f15bd46d628788e6a11f19bc338820b211e442a061c8bb098a030c1ae84c9239526ee39e90e49177030c45d91bf1376143c81b850d20b126ee4dd84c506ba46d48df88bb0d9e1cbc3e684c501860d74813850b13c926ee061835d2526143c263850b13754a4e26280c306ba131c4de850d17a946fe26280c306ba0d644bf40cb82b6032c00f91be91771314061835906ba22ec4bf51bf8caa4fd40cd819f1a220674a3a83f691770d541ae84c51176030c4d448bb898e22ea75ac0a91d6946d62d685a713ce1f444f448bb8996030c1ae88bb236a4a4c9c791bea5270d748da88bb0186142c45c51b58a1e22ee26280c306ba46d449c850d117546d6262835d019e034c24684a5236a0f4c4f351b586ba131406985ad1379469e10582bb243a423e1018d27088e50e275cc9430a1a23126d5c62f0c5a336e08a80cc95ab2dc42d68b92932f07ec1048022812f078c04b822f05ad16d64fc85ab140d0a0e1b5874d0e9e40c43e38cda818713141aa835d09920d640618655050616d44cb9427132e16d41aa835906ba13240618655050651c4287898e932f16d41aa835906ba1324061865505062b544cb948495ab16d41aa835906ba1324061865515aa0a0a4cbcdab28e2265a6d5c2c71b561b3c1ce872502c64e0a6d5c16d02ce4de22dac35506b20d7426480c30caa0a0c32885b518fa131c2d38bec8b6b0d541ac835d09da132406186350caa0a0c4c685b50a1e26da2dac4a70a1e268c1639037211e34dc2da8d6685070a0c6d58ae513de2e8c5a79135290136ae8d391b509da129c2879425131650844d04583819a42fa061c495018614b428240c3833e030a2b5c9c70b5a27ea1ebcbed0b5a31d2061c4c70185013e040804e850728242878c888187030c1ae835925320524a33929281870d740cd8dab0fa212541eb866b1d6e140c26183a702920d5426484a706b219bc338929303da0a0c10492dd00464b3c2a6858301863ae4304833121020ecc9fc90270f8a1e7c2b5941f28e54fe6a29856b0f3a3f346a3834d0c2a19dc16388ed0ba22c02949c19b1b560f5c18a849507ae19ac0cd8dab1d6e140c26183a702b219c4011808107aa4aaa7c3cf8712d13ae6335946e9bef3ae42b48ec887af131c1eb4ad5a8e22a3a1ebc35d033636ac1aa849502b2140c26183a7029213241ac867107ae37dc94993f918e62b54a128baca7f3423c8a68c74a52751fca41929327f22d42949d0270f8a1cfc2d69292a90b51c45865483974627bc9bc81ab2903132c4a7547f89da129c287908f134226d450494252841423e287908f27f318f432d93690f89423e8a689a29bef19c424a85030336130c1d381591b560f5c1ac88ed1bee0d7424a8503085a05241aa84c906b251cc8ae85cd252e1eb43d887c70e8e4fe48478b04a7f3409c8728a98a2bb19bc33893f89bef0d641aa835d099245721ebc3d70ab2080c6fb5299931a2b9a8aed4731e67457494c4f13a8fe3c4c2fb8f32a8ff17ec2fa8f149dcb3b946a7547d95be143c4c2547b83560e72a3cc1af24fd45368a69366a8ef2b744c181af154951d63358097064151ce5778add13062a9457881af158d51c6321903d0cb6144c3e2881b0e7e4d82a10c2c928424082a37c097063951b69c78c9aa8d73a6c78b811d1d8d24464888b9f13d606ac4a54913929a244c0d788c2a20332148808a06a8d322d44d281b31379519e0f68d4ea8cb057c1b5546384164872a30c4bb0336206a56ac9f9193a31cc5d68ad516b1517e0a48cfaa8a727e48d2945301a62bbaa29cbad18e62564a018aeea2b345644fb54198c4a18ac3189342a7eb03240ad53f1890e147c25753cd8c7a18dc59c53c3a50619245b653b1a39a31aa06ec0dd01da008a9c7c1b3158d35361d78d4c99d71904675538d886a4fc2871c62d21c538de2e58e36a66f1a1499b43eb88b20faa30cc5cb0c31427e328909e8d9704ec365421386b2084a15bd06f056d3ff619d93f4825304a47fe537b8b864f3297dc09b2761109615e8424a5eb009c9e152d98ca24e3a92ac15f26f5488e196938ca04b196481250238b8a408a8e8c429261d39560368e54a2e70b5496c51558b564952018c09f0061438e24d9222a0cb19ac97d500b8c82402a6d7c6651b5d409631b90e2a0470d5497a4fe98b9245ca75bc2d323a133461cf906495ff2f145f0851b17a92bf675b82508f230124812441f813a1e4209cc41f02712b860e180d6827304e499c48a38cda113203bc09f114601da554cfe91f39261e07980e1217d244648881ad036626c2488d155122123b64c38aa928322bf457f88ed158f0dac811902691db33445708987155206cc47684cb158e5064a29545d8b8a3f72a0cc9871552334457084e111da06cc57f84c928312bee2528af3a29e457a575c3d319fd2ade39a8306930f261c575898715f613745798ab695d72bac57e545b891a130aa2bc0ff28ad50665548cd115c245aca0c545986ae1a149e9545785924dbaa2ac35d27e5514e6688ae115fa3f2c3e18fcd15fe) (q (ReplayFast.packedGroup 6 0x43441ad8a49231e2af2a95c4db124e0b246b380ff2a2d45de818873f22fa43bc7e08a3f03da09542e2835d22ed1e5e1648fc9207e3f3c5638d670f8a1f34234873f0ea63f041a6836905361e5aa86d03f158e06a4a6054ff86ba2c4a890d3e716522c7c5839121163a4e3c65c88f509962c62890c36309b644841a38d8b217a1314a7f5121960e2ca407a84c50d62129481e8ac72a1a144c0d48cd508724482a60c51323154f9ea608c0b164e4f9c4e2850d17be143c5f584db098a2494a938bd0aa53096c88a552781fe0b24a938d70aa4b2c9c5be850f17d654740d5952189b624929f3d3e729822c9c5fa8c0b2a322aeca9494c1164e0b24a928c0aaa330d5c07a86b1066a340425282ff05a20b3c0268ce0a7cf53045be8b2705922fd46038c0b0c86548455d951917be5474a8f81a90e4a1d2c87782df06d2535406785f721a24f9c33b551995762c9c164850b17d654642628bd0aa33190c28f84872a314f9e0a493e70fb154a65ef951f0e4a43bc0f694c529a9547e7e68d472a3e40829b7c0ff26dd549e39987690e7e547e289951eaa4b142c5f584c509b62f44492952381fe147c3b45521a98245165be80f506b62c9c60586432016123c252951d035206440c58441029233548728513228954769fd89bb2a37144c0a490cc8a53123c294500b98162f7c805850b09b62faa805cb7d164e249439c8bd1098a2fac0d9851727f51ce68058739289d5306a0b94c12a3616a4a8e8be9204e40fc28587c50a262f7439f951fa6c24332a8ec4db124636f42628bceaa37546c6a8cbe319722f2424690270f8a142c39f8d5117ad546e26d891d1b7a13145e455199ab6159c922479781521e5aa8bc4c517a5545612d940ca7330ae49cc911aaa271a1c0e586fcaa230cd46cb4cbd83da32f20e6c68703990a8616486371f9e3f2469b87c50f861f3481f873f0e521d4c2348fc1060e0da405482a0a7ff0ab49ff550f8fb220028b0d16117ad5306a608b1ea82f2fdca0b8c08aa1b2ca45938b1b1632147c81e41e783ce0992370c1ab0dc1542e19f90c8aa130d4c97249a58a1e2692a83c50f156154161af87d2aa07143c48d54ff9512285ca7f81f11ae950ce0d69432aa0315342dc432781de0c9aa7fcb271f962c62a7ec48d24ed4cee47a933b15111816302944ea9f714345ee54f9835642a2a7bc50f17d553d64df850f17c553ce4c8850f163953c612d8cb6a9df0334a76cd1b004553ae4c8850d163553a6a698beaa47718cc91d849f0899434e869818ea9cf142c5b854e58782008aa71c60b202e07b40679188a9c342a4936874e9cbf06cc72f944ea9bf453c670515ba2b61d02a6ed2cf06394626442918929355356a6a8abaa9870d74a6154db80d6093aa6cd481049d4e8e0cd93a2914303d445054d7a4d6503a962c62d258953560f88a46a403067490054d38a1e2712a68c1ab299f034c1ce54cda4a22fbaa65c36904aa0a9c1e8536d8e7e4db40c554c986ae34d2a63d18d142d531615c949aa9770cd41a982b9040e52ea0e4c1c91109530e2e58083052d530659285a9164d52fe041818ea97b1734a08c5c5282152ee6cb8253026a0e42a5cc65109d5037e07880dea96f3f2c5e154b581062214a59c193031d52c61ca83b48b030e542c054af83da526aa56c0ef09d542d63438357216952aea5182fca94b03d4a524d058b863412a54c5db2229529e22c83e6a94b3334a51c631094952860d9853a9ec33d842be8fb29ecb3d947e0549f86ba0a42a4ec2a729370d7404185cb0531450e1ae85c922855266341922ea92f03d41ad9493894a18c417c522f8b8a4cca419c04b245d0c9e419832705a2524c9325495857e0fb2a49c8330c62499aa48cbeb0b563212a47c7851aa5523616482c7151d422e2e3908aa91710b48cd5489879233daa43c5cd203552160c8867108a9510612d8c6ea40b27644e5851f13e147761bf90aca2a3477464a915119552b3e9029441159d520e09893a08d17132c035441ba906106c1cf868aa907106ca40c04100d551fe4d2814d16e151ee50489e30a3e27529e6c63b279951d62e28292a8e73f1c252449d893a126c01145838c5a160aa38c9691f0e2efca3d8b00a8df40e464d5311a4aa4c4402e4e739ce6381a6cbc3591b2d519e8958c7ea8a712740664d4588860612630c0a51a8a3182a20cae70a3e2b028d5d1ab18e950e628b851517a53f3e7e48fcf227d4f7e01e93dea84b0564296881a81b7036c0c44e939d2600929fccca919624fd62ce8c9ca5c70eec971405d8052028c091805ca70701c414d90a6a62f510ca20529980e201b473651f588fe175a450c32511413ad619a93168d6318c4248849324ca33322ecc6250c5e164a2ebc4510d6211321d2d1f50cde19c41d282bb02950e961ae938313f247d44038355136a0d644c580c313aa09a450393f503de282432085d7074a0f1c94c45d78e4a40c47e68d470e9a19dc40087cf06d60da42ec85d71d690e9632086cf2056033c25284db091e23144f1851f0cf249bc3f0811d07494fd61ae83591316030c4ea8a0921de1c947e686411a9e19e40a484f30a2643344f1538387a619c488551f586ba030c4ea89ef23ea1f8412b8a08a3eb0d748fa8355074a26d2949c22b049d47d61ae89ef23ea1f44949835d13f20d544da81b3118a281c26f92998b56) (ReplayFast.packedGroup 6 0x72c195868706c20e2a6bac5af0cb2313ca0b938116e9313e26b80db81b6402c26380db18e2168c636828515ba402c60d863b18ea0b1c7e590350f86033c9b892731885036e06d88a11e152bee118930a86f3055ca2942858ca60b3419280e5845e4bb206dc0e526da036c1428c2a81cb08bc06d8aed01ca0cac64d82c722c247cc65c941f019e30ac0f6848d098e536425240e581b63c2c5d580e528da255a072c22f06620a1461580e5032e4b0a142ccb91935036e78588a10b46196406d83ed15d2324416391f30a16033c9b88c4e81b7036c19582850b5e1964117837907e2505c55982c723e6507c28580cf03da2f5ca6c90e309490fc62f683f086f3036c2d78f0b0cb235d4117832b06f230bc5618637206e507c28580cf03da303c127848f084e12921bcd26306f2471433283c7091e3adc57d4379858e18ec931822f0ca60d5c195865b206a1f14067903121de07b49df824f00ce4b3c18c831d06f2066c0c5428581b63c2c32c90f9038e0cb40728284a65b19948d0846ea2c30cb48b042858b5e0a1426f8ab281cb08bc329810f207603940328146850b08bc32c828503da093c0348d75a82e32e45e44285850a507c61742859aea3f2a06dc5a31e16036c5748ba7265a254c0d98285184e4db632c84c707d90a162d1863b1f9645043e282a7055a40c41428a6aa65b196487cc4df07d935063c884a486cf4dd428580cf26e22e4a0decd4106d1036e2d78f0b01b60cc40de83670c6e142c87c8aa5172646f681b80cf26e10d9e5788baf12b606cc9f3863b1f9645043e282a7055a40c45398285a95e43ba06dc5af01b606f4996936d21f250120dec659282e2dd49c7891c81b708bc32980db06ce08bc2ec85cd0b5e3c2c32c81bd1fa2505a0dec22f0bb2498c03492cf27fa093c0728209008a01342d881bd2909036e2d78f0b0cb2036ca0b91bd16e9036e117926300d24ff41278197033a0b0414280db132d50160d9836b0e9e1f1c7e593e7898e30ba87cd0f903664db29f1ccb90996309a9c0d0270f9a1d4c7e8937f8bee0da287ccfd1204e17dc87c536d92b632e47e8892d0b9a0fc2996cbaf265a2ebc65c8b84a677143c4fb532d87e240fe2e68fd09e173c2c4fb89f513f617447e84f0b9e16143c63885a318d93c2e9b6933b0cb216bc785900b17e2505c5ba86370ba251e2785d33b045e194c931850f17364cb456e82cd064a3f9418e8a6104c640fca2081cf128e06ac785532d858e131c60d84df0c764cb44a3536d8a1e31c299dd33b0a1e402a99dc32b045e194c931858d0a1e31d456e82c709be251c06991f2a07f01a4075903e8b1b0b342c68d6122ef02f418e503fa07e042c0115161845e45161b09121821a0c5a81fc22b03fa093a075c20d01d5402e5f185af18e13ad628d902e9ac349949c24497892e49da6aec50f17c9073619f81cc9aa307b4a6147b9823a1ee265ec1ed20352f5635884a4955f07b4a4e4a3da7ce185c593879f147a2714a7b89c50592302c3218bf50a1a2f7c26d9337098a24945238bd101fe2abc55d8d5d22f92abe4e2850d17be1994a844a3da7ce1e7c342861706ae28f45f5850b28a22f7a51ec79f27ce1a1430b8b2717ea3ad455d8c03057e28f4523917d04b6079251ec5c51fba020c837479f8c2e1e7c5f594d30c2e1e7c5f58c0b16fa2c9c5fa8a3d1576142c5ef951d0a6a3a2492282a703da526ca6a4a3d8c2e45123cfc61718161e7c4e2850d2a4a2f7a3cfc6170a52402a3cbc5c31a19185e30b93e70f2e28f43cf8aae92330afc0a5c5c302951e7e81387c50f861cfc65e903f21ca144ca8f814d22c21e7c19389191b7a2f14262850f17a932f681387c3207e32f4a8f93a4997b136c45a8dbd098a26e2557ca3d27ce1e5c30b89c7155e271c16484db098a249c5e98d710e6640c439f8d7b21ca2af40a4814d17c243342a0929097b70d4c9f14a3d8c2e53cc9f386170f2e2ca481387c52062264434294eb09b64cec2e193808f2f185c9f38797147a2f6c65e4bd5829205348668bd4997b409c81e87c50f861f3439f951f0ea643949d2814d16e2468c5ea4bdb8f2e409c3e287c30e7e547c872950d28fd2abe2878bec947b2dfc4e38fc91a6e1f1439f816321c91e5e5948991160e2b1c0d581af11ea136c58e46178f2e4f9c6b08357197a409c3e18fcd224235448bb93290c2e547c3cfd0270f8a1cfc557941f231e1f3c0f694051479185e81387c31f9a4ca416487290c6e0c1c10e8fd10f8a547c2e6879f0c6e2f6c2a885db285e185c5ec51778592409c3e187290c6e0c1c10e8fd10b9a1f143cf8be70aa2176ca178be50c2e45dc558461781ea185c0f685d919994486342945126fd32f65fb8b2917da301431e85510cb61f143cf942f197a2af48c78a490a164cdc5f04cbd86ae03d465e86169ac31e5c9f3952b2242136c1ab892703963ad455e9517059203fc6b88d610e66033c9b6552b965240f42628b190a3e14a458d540584aa1092890c1cb298240f23cbd1212a5654b43cb8b73204e40fc3e185172a3e2dc2929caff0a2e147c5e34797859205747e48ac70f2e359c3e281a9023a4e3c818873f280a0d341ad80f524a546f65f1938f197246f448e552da2424f9ca9584db2a1a24146de84c516dd54ae5fb8b7f2a562fb47e48d370f8a06a40d9873f124e439407481490316)))) (q (q (ReplayFast.packedGroup 6 0x246a141c513207909662d68946808f07041eb80fb00ca259c0d9822f021e1654953862d0bb2194c25f83210506033c06984a50ad6065c0ce80470b0508962f282b10499043e2e68fd101f608bc112810f045e12e434e42258aee08bc07d92d903820f5c032896703660894272852c844b129c18092ef022e065c0ce8cf91a5e344c12c870b20c20892296c48d0a5917fe24686650a5b2a1468844e581f6036c246822f25b2194c315862f05aa0b4c96784e50a5612943c893df049914ae026921889cb0b6415d85ff229e0d7a18ad2cf045e0b4c317862b0ca6468418a914f1a360d7c9ef85ff0499070626380fa821f14ac296909480cb08bc329810f066240ec9618065049e065c0248146821b49ec55240fb81f61f1c14284e512f903ee06d810d0f8e03ec2729036837b067428240fb8f8e06f407d81c109cb3f442e684e48383259c2b580d303560a0a07dc0db021a03ec3e384e50b9a07044eb94c1205d275e3e389d71f961f143d5903101b61f1c27285cd177a16b4602924121de096c0f6831514912ef67e587c50f5640c496284e50b9a08bc64b937521de033c0f684a5062a32cc539930b04b65402272c22f0ca6410c2ec940f0b2906f606d810d01f60cc427281bd02822e4e0d2918a931b06ac8a082a70295217e15d94748f8f036c08684d701f5043619582bf21924efc9fe810d1a7e163615f9222821b00fc195822f0ca6498c2c6885f043503ee32c87c709d61f1c07d810d12fa263465c8adb956216b456e498d955a16b4561497d957a16b457847c781f625f43e38285154632e454f497d81f625f44c682851581263607d87c709be25f481f828511ce333c4c0497d81f61f1c4c6903f050a143c4be498d99721f1e07d87c7050a2b9a3e3c0fb0f8e0a144c647c7a4c6194c14288d90a162b6c332848f26e2261c31940fb8f8e03ec81b89ab19722e142d68b6e93572e6c2d68b7281f71f1c5c980fb170a2e0c5c490270a1e1f144d387ab189e173481792970a26506c8f540fb972618dc3e380fb19722e6c4858b9f204e1f143e187ab177a4cbc4d54bbd989e1734939902f252e2e44289941a97271f1c32c80db177a2e3c5d28baf296e1f1428787ab207226da3e3c0fb0cb21f1c27549d7985e16b45e9496792b616b449347c781b61f1c430d0270f9a1d4c8c98fd08f8f03ec43088c705060dac3a787c71f9624dc06989d690c3036c4308967184a320c7e58c4f0f8a17343d58b93252d259e4b3893703660a0c067850b26e230624b3cfcb0f8a1f343d58753203e259c81ccc4f0aa217342db8b93885a0dca430cc75280a256a07dc653045e0cc48b0886109be40dc5c985ad16e62dbc07d92c516e2199475b903913492e4e198822f0ca645845c280fb258a2e4c3328eb71e1640e607494dea06f2dfc2d68baea06b123c9964f338a1e269a785cb9b1bb7143c4d64b038a1e26e2430c3310ca608bc0de813b0262019418e869d19a24b3a42fc2d306330d8418c44e5866208bc890410d866208bc329810c87e31c7c15941bd845e4ff412782a703da06f206dc0db26da139206dc4e5098a217c272865501b616b432c822f06564b642c683f1282e3ccc31b8861204e507c3e287c303da159ca6c935090c30cac11783612585217e06d85a90b5a217c5f48b7b01b616b432c941709ca16a4265938f1245217e26384e589ca43e458144e581b616a458185ad1bb61394117865301b616a42d6865910be0cac78594171e66163407d926f17b90436166810d0639139643080db0b524a8c2d684e51e164cbc49144af817e056a07dc4870ca603ec28f862f095d13965818861045e036c2d485ad09ca40d487194fa9e17135c5814861a06e036c2d48b031e16218281bcb0301b6217c2d485ad1bb7135c5e7485f9bb6217a430c4d722b1217e58180db0cb20a1442f84d71e65217e58180db0b5216b432c84d7282e218442f8b7b124604060808ac698b740c416390ef0ace0f82080cfcb0f9a1d4c3e18fcd0f8a40c431d903721de40e41b48c5b01aa03440f785230cee040424486929bb7136c5814c5ba1de159c9a94b0381b616a42cf8b0318f2143c06d859f0b522c0c4fe80db0b3e16a45818c3318b631e266fce2f0949316e06d8c5b11424a8262dc0db0b3e16a42858c5b0c7619648de83ec9607036c2d485ad16062fa432c8bcf1972505a581c0db0b52137c5818653045e498c66f8c21129a18ec6ed832b0b1a4cbc5714ddb8b5225346678ba099bf143c581c0db0b522c0c86289ed1972274a46cc631259e0f3c66f44af8c6e194c985859307b6173425788d91bb543162f68c4ea07f40fc627c22f0ca643142c9862d130e10642524b0381b616a41428c87187e2c0c9ba80cf26e2491a5ebc7c50f860f1c9a840db81b613145eb8c4ea1f3196426b83ec97af2f5c87c51f381c6008a871d0e327b940d63888d758bda16525ebcc4f0b5e036c5eb84d717912f5e31d8d750ca616bc81a80db0cb208bc19591f309ae505c4df891d265e2acc166858d24de03ec5eb526f8cca438c98451f389b6036a07dc51f090e0c7407d926ea2c30b5498e47c18f8243ba81ad035189f196462783eca29b05249b45035a06a43e61428aed045e30ac7e587c31f9a45346298c4f21c643e28a6cfcd1936147ca3750f9993651bca2f914ca06b036c6ba8f0b86ae) (ReplayFast.packedGroup 6 0x27345ad4d1382962d1a67cc5df1f921f343a98fcf08d234dc12fc25f06d1333e103833b1cae506417b4ae181521d62552c5ad023615dc02390270f8a1f0c818873f0e5229bc5708fd1139a2a941659213058a1b3c6dc8d670e0e3fc497b49cd961e2a444e68a1e95c30cfc5704a6f8b5e16b4023865922a22d5c82f8a6e954b0a845524ae1857e2b8265cd0bf0b2532b611c8245063908c61058df8809b1564842856d23ce08c402643c38ab60f0a600d0d712452f668478fe887870f0c67b41ff808a01240c841b18ab21d941cf91e6809b0f140d84047808e01340ff8bd9079a0ddc2408c010b46135c56f850f04222612600c04717b20f341bb804d03fe300410889889803135c2878ae297b307fc026804717b2120457a4bd9864a083c68184a306ed2bd657a85a323fd2bd655c85a715e90dde107837683ff01340238c0103fe12048128bdc83ff011c1e98c0103fe16bc2d18cad179640945ff90db205e147c5ec8e2f1a3d30060ff85af0b4601340238481098e2ffc1e9804720f64f4406781ed285107fe02381ff009a333c9518bdda7b6422c0f691ba83ff07fc1e9804683ff333c02681ff0b4e30045e78c090bb6409c81787c50a26147c3d58bdd19aa10b48bc41ff809a333c95181ff195a011c65c89fd19bf171c84593d101c22e9a667c04719be18e41e98cce99bf011c1e9804d195a329c31b8ccf891a337a65cc0d312c716640f693d083ff32b40268ccf03fe137c4b5896312ba24cc2ed8eb509ae2532108c5c72116038490b41ff995a333c0268cb9008e0f4c02692a3008e33e40f6821103fe166406794729a13136c8e94cf98ae218b42ad855d01ba1292667c4c7009a132c65cc95d0b4e248a656c04d0902011a62dc6871fb1313e215939f08992a1610793ce899b0cac15c90b4890317b48f643c9842207fc01143bf8a264eba1bbc57124d20dbe2ad855d02190a4e310832085070dbc1bb41b18ab20f64141404d808e17040d8804d0526120490b801f077e2a1426683fd079248e490e4a858b82485c3299099045e09045424bbd86b634225d3d0850ada18b431386211a81013602381b10d06469c02381b1264a01343d94a8582220c72026c65320c6156411783c3009a479a272c4e5001d013684c85c10d0611fc308903320c601342ac9303195a47d20d8c1b1150a011a5bbc44705292be61969144950b0f242e0847d262a442c542932501092a162e0845494034eac0d581af129106c650081b10cb2011c99285c109d642141e9908b27a215b41fb80490e42337489381150caa06949904a01808e170418d485d8b322b3a18dd08507a6422c2b6855d01b906c6a2280468203403495b40478362135c02340db8d0641d2023c0db008e0c6c0d8810110ba2a124e6d0270f9a1d4c3e2873f283e3cec1b4485d958e2732080c1b10636011c50088a109b62be426b859f0e3216b45ff885d16ee2f2c48f810115692be626281b0940306c418d804701b616b42cf86830296135c26284db054e2ddc4e090251402247a563d0270f863f3431b8683037a052c23f85cd054e19d48239140940306ac8a049cd974e169c5ba47b38be206f23cbc5ad221d16369cf91df08a90d9e2e68db283630c6c06d85f30b1a1e5c2d3836718ea2e6c5f18a0111422b744e68947098e306c7e587c50f9a1cfc3a9941f158e0da47e887cf0362176c3d94a018b1a0d9c3cb85a717c60c6c5cd89e7139a251c2638ccf183527362c683670f2e169c26f8be286cf1e5c31c85a70b1a0d9c5fb865b0f8a40c428789fb11422bc42858c5710c3123c9b24367a84e1e5c2d3858d06362dd42638b8510c20d9c4508aa486cf169c1b38b74935f143c4e648618636376a3cbc58d008e3244023831b174e31b49c793e312a516362c6859f0636011c06d8797173a218463e47978b1a167c0238797098e409432d87c5135e2be419290730a1e28024d7d03126ee316a3cbd4270b3e0c6c0238797154e0c94839850f135d1e5e31b941f204e159c5eb458d808e167c2d6831b16ee2f945ff858d271e247a2c6c0470b5a167c5f285ad0b3e011c65c84cb17950c6e06d868512320d842c6879701b6196419582bf01ae06640ca914b063643546888d8309d516362c680da95ab170c30847978f2e036a542cbf70b4e32424ebd1ab188526ae0ca831690b7504c9dc47c7892a4b822ffc1bf071515ae24793dc8a5b1994247863289cb414415b4315878e51ca141cfc725b909660a1812d0639089633893048383030c14b410d81ee47ca07dc19f0a11019676681211c19011e32980db045e03ec96c804706560afc12593fd007e4b3c18c404781f60704142804704b22b6c0328225021a4e3c4be42598382011c142897d0c6e409c3e18fcd04b2173433b4259837a036a112c8e30b5a23a20dec6830b86461a023c2d9008e08940e0903701f6194c11789ab04b24a9c2ec85950c5a0a0c25f8321207a145c0de8ad484b307044d580db01f6409c3e18fcd045e4b642e6902f2796144c56a8495062a17fa023c047044b131407d410f8d06052a023c0db01f601940e082d9045e17cc08792a70c5a158402390270f9a1d4c81e8fd106d60da423482a701520a7c12c901f035613942d689bd10b6216411244e5854e158431685f3110622044f38225a0aa261c13484a52722089212cd42704b2)) (q (ReplayFast.packedGroup 6 0x6d60a580e7078e06d412ec0f517a906d60738d8306e610b402384c7279a4d142bb85f30cb61f1481887ab04ba21a453987cd14722a040da8a6890d3011c073825d268a11f426393cd1b06137c32c865b0f863f343e2873f068e0d8c1e38d3b131a3e3c7c486790ad214cc1658aa284bb131c9e6865b0f8a40c49a2825d08fa131c9e68d8309be196432d87c31f9a0d1c13183631f1e3da433c85331696096c50e47cda9e2185a078c5c10ebd037e078820d03fa037a30bcd8511d90f2e03f83ca870b069426140f186b60e1417f80f125a5037e1ad80df25a60be212eca9b21de28a40f88b5a8297039c23e85c3078e0dcc22a90ad0856400c8278d1e81cf0974073865907da052c2d3c20f06370f4c9e8425d808e0c6c30b814b04ba0c6c07387b312cd0c6e0a580e710d20c6c2d385ad008e4c943e64869808e0d642e28e57040e0aec7df8299049a092c19d878c8f2f18ec31e8b308637169c2d6814b01ce09744f9879701ce1eca12ec5c307a6422c90e80e3174d052e44a80470cb228f44cd889501ce052c4348af510ba18f40238659147a171c18d8e311801052e073825d112a2ad42cf8ab3264a097444a80e7156a167c559897b0a1e052c558425d92c64c9444a825c92c7258c1188963112a039c06d8967a9ea167c6ae89c092c725f44b3863912c525f64b3859f112a039c3d994f492cf011c073889512fa259c590497d94862c848c78bee912b039c2d685a7112a2bd457493250b4e26142d68ae9029646fa44ac5a70b5e16b40738895191a25f44cdc3d319bd25f644a80e70b5e169c4fe804716be18f42d68c8d0b8e0c6c718895c912b039c44a897d0b4e16b4023932516a618f432d87c52062169c2d6804716a60aec8b7949a92fb225499285a70b5a039c02387cd8f9a2d4a45dc5c328b108c62e282308f2f143c3cb4895912a22ec0a5c6830b8211fc1e9814b08aa40cc90e48bb912a039c45d89678c7a258e1e9908b019e258a45dc5a7008e266c2878b48912b039c2d685a713e6143c3d987968c2f1964992861690d327042d189c290bb011c59085a316491f362d385ad01ce29ac6978c8a8c6f53f42754205840a3f1a073d1e301ce097602381398cb2185a073c1390fa204e412e80e70b5e16b40238c930c6e2eac5ab8895112e09a467c8c9a8c6f011c5ab86870c6e52ec57682c5098a30ac6b28c9a8c6f136c4ab4139a3c604e212ed1e304b90f161bb8d0b20020f14167810c84bb039c2d68637201506d67e487cd0ea61f0c394863d202a34dc9a7836904ba415c0da8ff88c6f039c2d785ad193616bc2d6804716ae3f243e18fcd2652547c62944259986035a09cc0e70b5a16bc0238b570c7a196c3e2873f14dd039e07380db02710f5e9178e57219e003a182c47f255904e607387d101ce04e410380e702720d642e282bb1cae333c14c907d05871e3412642919cb6404a0b3cf811c1a102c7ce413981ce059c15d80470b5a19641b182c3279a196c3e29031027207b40fd82091f8e0a448e983050b9a3f445ad860b12f90c162f293b30b2a08dc11c8f8b0816381a148c139041207ec7e381ed008e4f3415d85c5060a0a847e8903d0b9a45742f2829124ce4e34067885c85230fd406e859528e641f45bb4139808e4f3432d87cd0ea61f1439f85c5027217347e88baf16b60c141ae917482730aec2e2915d0c1217941488667283241f42ca824b049a503c1fa81390c46499a182c047175e0f5c4fd911316b50b0e2d680e702ce0aec2e28659008e22ec246865106c6132c1a382c31b1618f49a1865b052a1f0c3c6872904a208749a742a186c619640e7834705863c5c165947683af315c28a8c2e82cf059c07386592a1613aa0b3c0e72192059c11b933725b210dc07390c9269608dc15e83550d0a0d940fd824504ce1f4c372800f032e1b7c37381d70d460c120b3c4252046020483e916281cf478c0b385ad01ce011c15086372a1a29ca31bc63d0cb6344c3e242a1961e2b1c5ad40e78c6e059c2d68577008e039c161863d14e6196c3e2873f05422632161cb0f168e2d6c9c788fc81cf259c2d6865909960b0c5398fcf0b9a1ac407388691a12083496d90708587011c50f8b55168e2d6c597886904ae096c161935b0fb1259e02383630b5a19642bb89cd0c7a29cc32d87c31f9a259c12b8aa5068e362c2758651091a079c7b482a11462096c5d4496785422e6a31bc16715b6136c2d6863712ce26b4a8689fa92cf18f432d87c51a2618f4341814b037a0a9c2e691410356259a689c73f131b28c482f8ba88c6f16b43418047161e26645ad88fd0c6e263256dc167008e16b4530857714e60a8478549679f9e259a530c9990a1e2d1a0b3c1672522065c5ed416782ce2466342891882cf059c1ab86850b5a2984a2891c494c3059c530863d2386033c15f83570d0a170c7ed87d30c22129422386b51dc129860b38685057e052c2d685c3008e51648e041678d0a0afc0a585ad1a260afc0b389830a1e2b6a0b3c5ad02ce31bc28789f482cf18f432d87c523861a142d685c30c1217346d9850f02ce29826d9cfd113f5059e39f816706a1344e2d68685008e266415f850f1a2501d60a48075276d359e223906518b5181e30482350c0e4ecc2ca4d41893a05642844cf99f9e33e481e4c978b9a06f2539cc9714e634be12d9014939b) (q (ReplayFast.packedGroup 6 0x23044e895271409252e4f5894b1696320c60f850d2a4e311a54dd0d91809159e5dd84d90acd2a5e325833d0cc51d563328e7a808b42241e985c71ec647ec022947304060212288c5110eaa10ba548d38d259d2a0665f90bf25b90b0e2e282c28e934d0ca614463996e49041cb84630e910efe8bc83bf233129ee7238d1e85870aec11782c3053129ce9b394650d9d085e2a69136839342241e98203042e51ca074c0e9039129bea83897a87770eec17c4a6b83da4f6a530c6652931296e1b18d8a947322242878804945306ac4d94a1da1121edc4fec0f301c233724fdcdcb25f225d24fac6d11a0d27b634493348ae7143c60e455b8b92082c2b99347241a156c079915e93cf046406292e693cb42141fc49db82da42a21b7c7b706de42221ebc68306c60f5a4d9c9b3036627b24c1c98322ca44245cd43bb8c620eea4e9c35d296918ee31d93c2938319049f84005814600124d8c47f24b926be335803b007a434a4d6c0b9272d027e04f8e38933f02dc52d49998c923a32009c2a50025124e08c84930949260e4d688bd0366279a4c0d185220e2602461d39502320b44680438f866a365c07b82b9071d21d600d8081009647ea14bc267052d0e3e103838f20fa21d2165c631059521d6103806b0491218631c885f8f1a0a623e5c6310926124493282fa8f8b2504285894c8f8752943e68ccc8cb7199424a92768c7b0b343298325045e0c7408a925b24c9159e4d8850f173d155e4f2850b0a1a27c228cc20d00960bfa259c2fb096318c493383ba87d3043493282fe87770b3c0868d1b25a50b2e16782d105d2346c933802284330cd41a9863109261244947421184160ae4129414b81d24342073d2b910010056108804701ce052c2d4801504322a4426b84c7165e3f2c3e291c12062218210cc0e709ae039c0a58015078e09742d4804714c1005610c89830422052c2d480e70ace0f1c00a894711d2142c826937312750056073814b0b52168c10889830ace276c1e3863d0cb61f2c35387c30f023f341ff83bb0a16217c07f8015019e413409288ed0a6a47c4578401581fe142c31e84a51a3e12148e28c5110ee21d42588ce309660b2c82685190aae15541f4803501a2005242fcac31382303a1ddc63d0cb61f0c56e8c1b058a0eea2b3c0e7098e039c4cc8983029616a4108849b0c7a3f243e18fcd0ace279c4fa89fb0f2f174467545678a1e31bc4008c74893726bc60d43bb8e5235c21bbc55f07de0eec24d93c68423039c4c183770422217a10cc4df01cd052e07384df0296039c02382190ace2d945ab8551098e1e5c4618a9717ae196a2b3c0e7098e039c1e3863d0296260c32d87cb0d4e1f0c3c087290f8a40c44618219133e4134165902b019e338c68f8567247e31c24cfc14b0c7a23bc5718ac90a1603fc56b8d1f019e049429a84b10c3635c2461c0e71186266607a86b126c508664cd88c2840b03d4a5284a5043208124c4c8a71982225a461c8c313120dde07383cd06ed230e0a580e71332274c4d984d70296011c4cf88c313da06cc69b49d381ce135c4e949db898e039a4e9c14b008e276c31e89990296039c2638a1d0cb61f2c353850f174230840d580ff024a14341e380cf1a3e31224ccc0e709ae052c0238a29133e230c4cc89f713120cd407389ed0a16131c1e389e113a6347c24780ff01ee4e5407189fd1bed28a607384d70296011c514850f169928a650e814b01ce143c2638c871b7a308250ec14b0a1e25324fed265217e339a4edcb4d0a1e267a4ccc9fd0b464f524c4c85f1307135c073485f81ce260c42f83cd098e47942e3900908aa4e7c2158e372159260e4ed89990296039c02389890b4616a44c18a1d23ca51f250ec4c7008e47940da8bdc93130f1c4c48a1d15c629940f681f127b631c24fec9fd0b3e27da50eca1d13120b2c5714a1d93122d320e6c355057207324ccc99913b711ec073499981ce38dc42fc0e7008e217c2d48983878e131c4c18add168e279c8fb8e3109be251a4c1c50b0a1e276c4c189c11331217e0a580e7078e131c023879710bd27364f6850d1891270e28789d290bf052c023865b0f8a40c442f8989169a31fc57182c50aa248f24c4c50b0a1e27844cf89891383347c067904c90bf4cec63847978c7618f459a42a18c4618b4903414b81ce052c4e0814b0b8a039c89c80470576217c23e84c7078e360c9fb85e509be4f346e585cd039e0a8410394ab019e0d8c31c80590cb61f2c3538fd1118e049c7918eff0ad2256a2ccc50f12a10a86073847d02960aec1b985c5078e115404085e50b9a10b46e58047098e4f3426f93f71b06217c89c86590cb61f143d5879703da07ec1509473252e033c2cc88ec938311f415d92cc931b3bd47c68e071f223c5c74d898589fa4c423cbd07f176118e683f824c836b18e43cb414b81ce052c0da89678b824d741e693130c5a482c66e4963988a145c89441b5836a259c4b1497daa3e1c924b3c047036a039c4b383631fa217341ff847d098e0f1c1b985e5273e10ac1238243047a3d447c48f8b0b023d0a4b3c1b501ce1a144b34869866a21a24b1c97d008e258c2cf8a7b1a5e328a4bec04716b6167c5b1458d8b8611f426383c70b1a0dca4b3c5c308fa4caa4b1ca7316b5225615f8afc836b039c26b81b490d303d41ad949705f21f361e783bd25a5) (ReplayFast.packedGroup 6 0x46424b8afc96970d8c11148c18876128c92e44c18876277c26045498c7e52a2260c2f705fe128c31588c3209e497221dc9df118207f41068adb24ea0264460820f03fa08342608a8515b63f1c25185490c3e188436a83ed09921974339843b07f6159a36ac64b2971152625188c105de02640fe820d09822a1456d836304461524241856689832b6c00f836302321b542608483209e128c177870118a1275e00a8a9b0f3d23064ef82f7059e36841f4862f0f6e0bfc04c88c113ae2a161b181cf1d0a2dda4ebc2ff01ee120c25189ab8ace0e9c5a5496386c63a12460c4a306c64e5426484bf09060cdc3cf4869839e4e94a348f268dab49d456d463d9402243a1c4d38d00450d4e98b8fa6866b1b542d185a91921075e0eb88c08133026410cc4d7007d026619a8099007e0d4c17c86310f9a129204cc0f50131037e4d580d68133038c04c803f09ba037c0e1c0472395037e9c68d60813300fc6c1951901be18f401f84dd0cae038c1a981c303fa0cd41f483bd043202641778207041a0d4c1c486670c660ebc669463d81c60d4c0e181fd066a0fa401f8d99002a0ddc8e545198a163212212cc730757143c4fc4099aa32070c0fe820d066a0d4c04c8ada83af0eac212859d22a6075a212c96318be145461b43ab875616744eb43ab92c631f21c2c50d18cd02660e1803f098e137410c82ef048640cc04c8335070902661f7939f0756195c04c8632870b08d41218d750cae0e142b58c00870b0ebc09f8632864f473487093b10a2a31020e1c03f10d2070a18cc50b18b9070e19a8fff0c4a36240e1835305fe18ac31782cf18564f7a0e1c33503860afc12941c3866a4e145fd8fff059e0b4401f835307d20fbc2f6907081bf131c01fca85066a070c01f832701be006c035863c83874a4431e8353026a2e7c0e182fe807f00fc31e8353040e0ae4a888135072219b414c813b0f1900fe31e8c530472090c01f90ad06320d4c62b82f90c62189496992d918de10941c28fdf0a310e16098838498df34fc31e4c578c7a04ec99c863c98a718f41a9930f05fd3146307844e988b39cc763463d950a18f2576ca710b562a0a542c4c5063114666958519089d18f619a813f0c791c063348ee108a902660078701056e08d404c463d863213241a993590c7a2bb41a98a8507d918f657693850c7a0c62576cc4506321234193833506a61f1425e908101c62bb4628879105de1522628c33517f52bb61f98aec988b341419a83530f8a31441078c4498a30d4c19a87c506de311651e8483052130ae9c68c01802a472a5fdcfff17df093c5eec2cf04652bb657691af05a20b3c1f445198a324b6a5edd5130dce17b4865440993f2143462a433788120cdc202840f1f5d10267d58e1308123ea25cfcd3f173d2f5e502943e877703d41dd4bb18c3e532218cd5190631230e301825286330cd418c46eda5ca4dec23f87110dd90e3e64d895716ae36f461543379c2a100470b4319864e0d4c4ef835306323ffc17f82cf01ee2b6c1e08319049e0cdc18c8fff09b20d4c17f80f70c5e4e141c788c30ae2173c51e48c3866e0c647ff84d90c560b3c9c2832711861a1c1a985450a7a0e441c58603033a08cc90f90cd002a2f5a18cc31917b60afc106838f06a60cdc04282b725c9270e5d88dfa8633270c19b84d9041e0fb41a98337292603dc18c838f17ba35d43888b4a97bb1a1c1a98235038a0e4218cc31906a60cdca4984a109b21a1c2a2853d072208d410783ed06a60c9c461801515da17b497f93dd17af28f459aca9b166a3f9a54dc9690b56256218cc337041e136418c43c58e22113a18cc319045e0fb218cc31907d90cde19384eb078a366419b45cf95362d2a21dc3fb08750e3e193838e878b0c9c275865906ca173c1e24a9b8e220a42502ca0515352b6e9698ada97ab04e44924bb19eaa10247ac4b9f826a0bfa19bc32f1129070e19b868506a6090c0e1839096ef540c45a4319859a194c18c4affa4a62bfca1c8bec96a700a40138024940b436c50243898722065c1c44b4b810a113a382c23723cd1bb638286eb08021bb24a5c94b082610347044b35944a16ac554cc2d18aa147c64e4a25987a319c28f8cb093bf34fc03580f705fd10ee21d83b093870d4c3e245679552159c7fb8e0c8f8b128c1ddc3c10775173e26c85cf09b249442f38327065e1f1486d89c316062f1a4e1c33911863b444ef92810332270a4efc1a513873e9c1fd84ad1f411f165f48c0912462c94a2b8bce8b9f1f1492885e7064e0ce419788c324a20d4c1fd8d890c4a0bdc17c8d3f0946173a460c8c113bd1f163e289c318411f16193838f24a20ce4512928103320fec0c98263032a43343e29385059a193c9904a25864e0e3c9288339065e098c0ce83271186069486683fb0f8b28943e24af58c5e0ec2576c62f0abe158456dc10d05f1289651280ff1d7e3b2c1f18a76944b2d7c71f8a2494ef096c53b4ac99642167458f45cf9b3a2b242e785d1186e258407f8b6295933b242018eca958f16944a94aa5991206b45044a0597f630224f5c935184606b44ea49df9842321c28f8e48918349247258e488acf3a1c2008e08878b0f1426e8a0309ae277a1e2c567064e159c46083c522a1277e2878c80933b475c64048c1865e23024a5ce0d08223e5a460c4c909b2277c4a5850f133a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc93a87cb09620bec9328109025a064c06641098212051a0acc1590199012e1d083c7018e0bac2eb83a100960264168836306b20d6c93a81df20521364a4083f7039e2bf42d8903304f607f41c484bb150a22d40cd8d5489770d8c26c81cf0c4a193424f9275097653bc0cf8549087233543e645498cde19c499544bb8336355445f85a111790e260e7946b0336068c1c28d5510d2059c21c898c83bf0e8406382eb0bae0f5493a804b05a219ac1c484c50cae1f2c969863305f6077c2b1438981320b4406382eb0bae1e7c1d083d524ea012c1b1835b039e520496984eb09760e242d085ad12bd12ee335946b0a92066c25d8d4d25a1175e10790970c5e0bea2d8cbef05f515e666a89288a9351ac0cd81a31319149e66b82fa896712cc709840b1f5112ce20884031c290e8619b82eb89460baa176d33905dd0bae16882f5009619ac07b82eb09ae1364262865729b601ac17784a103c50bae16880c700960d641ad858d0132005416880c705ea0d6c0e780f701c64f4402583630cd6536c035825305de008417584c902320fe454282910c023a142bc82ed1222231c2ed863c85db3c8c2088de885d70d8c3cf84eb0a4e129c742895f0b424692025c04b078e0cdc1688359018e012c1ad80f7010a497a025c2d1018e0bb41d0804b290213141ac866f152e19ac33880990966083c17586070f3e131404c849f196601842d8816687430bb416880c7066e0d641ad80f7010a26c2176c2d105da0d6c3378a970daa13ac33583a103fa0bac66b849b802a50948e543a185da12cc025c2d105ea012c07194d9045a5392176c33705a219bc54b866b05da038c07b8636818f0e841e380c6877700545438015195e417c5b643a187420eec0fe820d28e50eee1dd83a181320b441ac80c70ce20bd41ad8851215a0dbe214845485f30eb401140c785f21364063809906c61522063c2f905a219c404c88c3018e36043cf40c7818e0be426d8d3f01320b4417c88c3018e0bd40fe820f041a0bac26d87cb07420d8c24d853d0a8a10ec1b7819b1319126e168835b06b2031c17a81fd041a0bac3e583a10ce2175a1d0d47307424be434d838502b253ba1c2c19b03464332063c0c7094612ca063c2d10ce2406417c88c30132031c1dd80f701de01ac1c243bba9460bea1c2c4c506c603bc9ca8cb506de10ea063c2f9098a0b4433890190132230c1b1871109b6031c99c83378f961292063c4c5066e10ec1b7819b0232068c063801f21710dbe2a28e8485ff16b42d5838485f30264168835906b619ac337836f03da0bd40fe820f041a0bac17c8a9704ca0d8c93a94731f8e158c1d9863309c218d40e7849b07760bfa24dc5e70dd90eee0e7849b0f3a3f341dd8911118e200433c86770a6a519a1ddc3bb1e19126e69c85a10b56327a17cc2d106b20dbc10781fd01320054175820d05ea07b41ad927528e63f1c93283b31802275c275810929de052453b87410e8e1db43f082f90936327412b8c7294ef005453b850f14ce2d3c82f8c8094ef280c6e8897693af0d8c2659461039e51ac4eb49df84b629c21b7c4b306de277c168809906c60d6c07780f7039e4e540358e8516ee128c1b1848314ed0dbe4ef836f09920fb24efc2d10cde2a5ca5689df05a129de1fd833693bf0bb433591af01ee038c85f454786c6151a4b1c96512b225b4a9488da918719fc54b45799f66102c70d43bb8b4216ac53b8c9e83f315ec2bc8f5e83eb18c457a400783ea001c0fc42d185a20eeca4b82d09183190c33b8ab70fb516c62ca85b104a10fa664c8c9d20b6323a17ccd3922a10bbe119824e85a30bbc077939305f207f4168927507d10cd619a93f88f9b0d8c0e7852f125239447938f7b04b624421e2c1ad03562e8a1c4c363039e0bfa177c3c509ae0bba17fc9831e2d0bbe1e282ef05f2038c26e82ff041a07f41c48c0085df0f143e682ff05de524a260c94f035e245217fc2f7078a135c26e82ff09820aec72b907d04950bfe17b862b078a0bfc21488c311810bfe17f84a312c642b492e89de93db32a463d851b1869277e1e2896308420bdc4ef82cf0c5e1894903823293bf02644d5c2c10495258e17f84a301ee021492e88c18132214616082528ddb28147c9443b88762a6a1e2c9df078915262f380150a8f4c5c7c9443b8b5e16b44ab43c5878a2144315843b0a92151c99a4549813213646cb84c5272a2144167810d06c6005474288c50a1a4e344a143c5878a1f14a4943c588761364262809906c6128c2a485452106151c38083c51b0e083c90f82c105ee2f7412443c58f3e0f1419b4549894610ec26c84c501320d8c2a486830dda088c6c346ed813210ec376879e8a93169c21d84c5272a128c07184d901321e7c2a49265129614f49c680151669152604c843b09b21e7c26284a301ee0bdc969938d002a4e544d5853d166910ee21d8d9710a20b3c08689df267a02641b182d1094615242648119150a23042b383a70ad614bc4b189291f6e3eb42078e1892c7152426488510132073c168811912c523064ef933d0905152642884c18c5602644f64497918a143c4a7443b898207f41068adb24ea1304106808509820bbc0fe820d15b6083c21d8099039e230499c8b4b0c062e7c24b8d3509d5125e00f8363002a132424b8e8511b625b44ac896512be096c2a44b9f803e) (ReplayFast.packedGroup 6 0x5204126404b80960b346d784951a0607f4107917127b903ae075804a85e7277c64a41a7834e281a178c77f1b9d0bae00c823285d30f3c68f42e7a09e47ea085ce931d2103ae32a82cd004608ac066c117063902460778d0303fa49d407582cd1f8e499408580910326051c11c80cd033a0c5a172c19d034a1412167c047000d032e06592c684bb4ce44284207821a08ac4d540fd8ce20f041d68bf28197131c06540078b4e03f404c800707ae005412e800701fa02641b1804b040e0b3c025833d067625b450481ab0e7a0eea103c04b01fa02641b18007040e0b3e2e18683177a088c23f82470c21081e167825d00960cf400a800701fa081c4d081ab098a4a0c64b927e840f0b3c12e804b067a005407e853105ca280c403880912ee081c4fc42e583560dac4dd874f029a1cd4a2784c52a3a305a167c04b06760cf400a80fd000e240c3218c9712c50b2e15391d884bb03f4003809907ae0264025833d002a2eb451b8b15059203f40038bbb0aa2096c64b938681fb012c19e8015000e0cec17380fd19120b3c12a8e5725a903f6173804b067a0054003833b01fa32045a7888b18e6253c44686430592081c5338e5704aa3f049e091150e821d0c3a3873f0bbe177439a87750fc21d346b88cb720420dac2788ae0840f0b24321905f04b61d043a187472782445439a87750fc20aac15485dd1ae232dc81084f10eb103f6173804b067a001c19d80fd040e0d6415d85c51cae0a6412a8083002a09740d9836b0e9a1cfc7e0850f134103f6173804b067a005419d82e9059606cc1b5874d0e961cfc3d58fcd04ae03f45b38b59144e2cdc2a8825b1ba216f40a4850b085a358c5a140fd83660dac3a58fcd04ae1d3c39a874d0e7e057432182c913764fec7e0934f265244fc18481490a2603f40a886e92156415c2ed9123103630ea165c04b067a0cec00a82e705d2259446d89591206154412d82c9270e483c2ed80f50d620b2c53d8385229e0b944af42e9802a143c50188c5134225dc0d9873d20bd0b9e04c804b067a0054003833b17760b9c51b82070576526c8db42e7962a2f0c5d1891505924dbc5c68bad0a162e5c24a855104b64e1c8db85db01ea0b2c1c28bb5229e0b961bc865a859f25b45b681b30e7a3f0212ec8c5120644348d1420d816e1492084c3c5021206cc4f74109922a0f144da40bb8b8611f472040078b4e012c19e820d002a4c5c0038cab194a2da4658855320ba18fc6a187d90e7e50bc872848509ea38d4633400780960cf41068335041a026400a804b067a4c5c1b185e70676042412e82071e9209a416c82cf000e167400a931712be2d84172864324fe09540d594c313fd001e00a931707d23254647916712b22d6400387d90aa6417493f86fb0e7e50bc0d590e5062613d405d8150859f0cf404c82ce84bb005412e42e596c23284321911484bb09744b48bbf16d2135c64284c71cbe30f212ec25d27ea32a212ec2cf04ba16745b08a7905920ab41b48e890e9a1d2c39f951f069a13cc62e425d87d2097453842cf976a16745d6425da7fe1f82106c10909ae0264025833d002a0d8c12e820d0d120d6430c8fd50a5e0c9c6cf425d898e0422106c04b04ba08340fe82f3062a042212ec1090f860264025833d002a0d8c084833b04ba08b411f822309ae131c34482cf14f6472a167c2f1021a128c250867307de157c9af83b084f7109c1b7425d821209742108d7484bb026413d41a78a1e3212084c04b067a0fb402581a7048a08fc12e810905fa0a862f685d88213012c19d81a72902012c0d3825d0676042426286710f1a114c22a8fe10542129212ec04b06764ce40d3c1a706b6012c12e86b105f607f410682e705234b9c670425d81ea069e14881a708720264025833d0676097417281090a7a335416741a785220264025833d067609741728109098a0ba425285450a7a069c1b184b2834f012c19d939501321c4466a8363095e069a174c49107ea0a82148c09900960cf419d825d05ca0424174820706b20a4425184c505fa18943178cb3240d0a461748109098a512c14842e985d2012c0848099067a0cec12e82e506c6131417542fb89620bf2175ccb322a22bb412d8d7520fa3de42098e0085d30264025833d067609741728109098a0a4483b8109098a0264025833d0676097417280f70b9d0b965ea8c07138a2df46058b2718061744a0342d19c9a047c6e142cf8b6a0bfc204427b8582093212ec04b067a0424262833b147a16bc2d6838e83bf25944b485d112d90426025833d02120fb2096c4c1118904260258109048a08fc0968ccd04ba1a7402092da825b0264025833d067604243cf878d025a19c433582e506b20bc427586d5091a46bc25280150a9a010415890c7239611441c29453085a052453b87430eea45449808aec825b012c19e833b0212091411f8da126720bf431882cf09d64b64011804109490426025809906c604241ad822306761b54358825d01ea453c25892e7218d0426025833b067a13ac24686d501320d8c11181090596420468d849b218d0426246836305d2038c07b822324ed031e4bb850d14bd012e02584e109b60b44338804b01de0cdc33780c7021202641ad84b105f6090c308843903fa0d6485683d524ea132c08d8363002a49940578d41028214bc1938ea91e4e398473b41098096)) (q (ReplayFast.packedGroup 6 0x157406340df8656019c06f862f0aba094415f80c7890207a406340df80ce037c11c831a81bf019c06f832b0422135c072cd83008e0cbc19580e505f1037e023822f00ce0cac31780df264a07a206fc32b00ce18bc2ae80df057e031a06fc62f0656126a033c01309ae18da009c6370026019c19580df24c608bc96785fe81bf18dc009832b01be0afc11e858304860ffc1c281a30bde0f1c21081d71eb63d147d38f9f0b023e6206fc0fd06560d8406f40fd8c6e004c1b0832b01fa0cac06b806704563f1c0cc81930a0a0cbc0e140138c6e0cac0098653045e4ff423782b9049e0f3c10d401382b2191431b823506c20cac15f83ff062e06541c280bd034617bc1a9852d0cda0f1c627841d03ae383c78f8f5b1f4e3e7c051801286a70cac9be80f8846b0cac11a8361065e0cac18b8385038505660ac8645045612c407980e100460afc197832b010a0d4a258c2b9065e0afc0e18047084a12c426043bda57e236a0acc6370656056411ac357037e062c7e9936282b3191411a832f0656070c1c283bd091e0b540ac464586c219121a9c0470bce14bc19383528c8b0cac07e832f01ae0bdc0e1463786c218da00bc01d002e086a31bc62f065633c419786370c8a08bc4b8944926311916195949501ad18de0e2862f865e13aa2abc52f0bce281457f8fa686f348141bc85568bd308d414a45dd86ba3f749e985dc86f3145c1bc45cf932e0a3a2d3c6550b9d15762e4820b22d241f49cc449985aa1262254c67f209107a6343835719e241242f440c789b6120434390490b8e0f4ca24920d07ee011498b85e704ca12840f480c70c6d07a64e28a0313fe27542d38976818f179c98b80c71596295461d8c3504b6154c1638d6f0c8a058c78740c78a1a4c5c2f3944907ee18bc06393dd085a191432d81e917fa29e4650825b08063df20f4c55d07c62aec60182c704b6466c25481e88cb73cc40b7904f1cf119162a291b0818f318c0638c5d0b4e2f7a2f4d3170bd217e231bcc0b188232a496a83e31efd18be6038a83187a329465585a787c618ba2aeca470b4a29e217ccc89184619046428ae514ce320416382f923ca31ea17cc5d10aa648246b787ad0eea052437187dd090a44c467d8972841f142c10740e581ca142c28782f9070a18dc2ae85a713a918de2d389fe8abb169c2878a09133a15ac28d948a85f3266c4f140e58ca647e4072420f81da2f7a06ec0dd0aba4112076c48f0b8e0f4c275920d1a3e0be410780ed0c6d03761e180dd211518ee2ac83c3263118de21a8bf284df09bc7b3462f84b63dfa312c513255e2b3a30ccac712390f2632786630cda368c80c86670ab208bc3b29173073e0f22307c1ab1395181e327846f0a4e086c9c8919c821b193c237821b21ea04322ffc65325d9177e3f082568bbb14bc3844025804a3a4c1388e968baf3f8c66840758e561c9427b8d4704f201d49b345cf85aa4c8a2afc55f070a169a2dac66d0ce20e422d8d29f0cf10bde0cc82f68b5b03cc41984a48963267425880908b4f0f1c292822b0b070d8418b455f8f8e13aa2a4c3d103f6099a296c35706c217fa174c0f305d1149e327863125d9149668f848f229e03840428022879f08bc3298067079e4bb4127863123391306580859d15ed096652481f1157907fe329862f217e09640ff44bb83e2298a259c7111abe114a258c55103e2123c9ee842d058e096c170911c877b347c27583cf077a109c9498022895f012410d44998932336a24ed43b20fa4c2a03ec07d0219126e0e2938a892b1994247938d1d6e0374a76446f85a608ac9764409827a33621f7d0310e7e0e221f4c07f22310f5e2518190878b11146b343bb81e6489a1d1c61f0ce50e860e5918b057e0e3e0d2951284030d5c19f820087131b3ca26936686f3146c4e4436f80921eec07c43598f720c2219ec22f0ac50cee0a693b4866f0afc9df42f989960be219ac4a70c750c960cc81930f150c76296923a812f001c04b404da272013218ad27529dd0c4e02989ac85ff001c23742fd86ca280217cc4e11a110bde0c990cc841b11a410642f5a4d60eb2167c35727a50a161ae87548427199424792dc841f347c06e84ea8403071c1c841fd8c5a27f4252410d81e6434a07ec1bf271503de34193d281df1a1c9e940eb87463fbc53a40e38c5e160a066c21306b20bdc1008ada8197032c59b864516c1032e32386491869011668b8044809717dc1394007800e0a1402540998f4e513a025c04b0132493c0034099800e0264025864f059a3f9419e80e301ee4bb411590490cce128c17c40998096001c327833d205a19bc3314095939a143c28589e0812325dc2878a66810b127421a92ba8097012c450800680970264048804b000e032c9e780f7019a08d40fe86550b860b341928fe5021a1f140428453022e17c430780951a1d03360038655059a0c9406640cb81ee038c00386551fca0b34192866b01fa03aa025c091000e19541668325205a340c025907b0cd607f406585268123001c1928091000e02647f2858d0f6613aa04cc20f000e0c9407b809903fa0bd4077938d15b503be167825d01dd081e6dd867281df169c1f64099841e001c1928fe5013203bc9c6820681df083c16780ef04bb135c8e540ef800e03bc1928fe501320972107c007064a340c1078dab066d0be617c8cd285f7) (q (ReplayFast.packedGroup 6 0x3b62af832d0d0a1a1c63d814b0a16317426f84cb01da0fb20a5c4f10abe36b457b81c70572052c296c149295e353a196c4f10abe0cb4296455f8dda31ec278850b18ba0cac2af47a7865621e2278c00709e11e7e33285f88eff143c2868c7b01de3172278c4f115ed1db6834938489e327fc278895f09b61b362878c7a89e327fc16c811b0a1e1b3463d43a1800e2bda102c3a115ee081401f43a186ae328412d85c701de317465487650e861d1c3ba87e10742329498b8cf509e2227a3b2c2c725f9134e269803e8eab0e5c699925900f11cf6571859d15b91cee2e2949e8e43176c47642d195462b8c1568a1082172a9c47581b315bd0096168802502151c1600c93bc8beb005498b44758bea11d2381c01516d11bee276852e8ddb001c36ac4db0d9b131406346c9a6ba13aa358c43d0f1519ee0f694348abb157400a8c0683cb0794367463b89960a122aec55d09c2248a2aec63b0ab90c1e32183072572408232dc2c5112118ee26c8be9058e302431d84c9164a4dbc14246458ab2192c382463b89b22fa4604832f16f6181e0d985ff8b02160e26482848b0345ac12b455d800e2ae2142c58303ff17fc5b7855d179207fc142873b03da1602142c5ff16de07fc342863a83ff07fc5e98bcb179e174c1428a3b179a154c163825b270d0a16322860703fe2f2c5e98bcf0ba615745e482852286179c23c42858bfe2dbc32286810aba2f243038285178a142c5e34645979e2f440ff85a31795181e4dc81ff17962f3c30385a317a1181e26c86068c7715748d38bc88c6f096c36686ce8bff17fc5e946078a1e2f1a2ffc1ff245215745e482c70bfe375c33b81ed0fb21f8439f87530a4a0d2c1b489b904aa0a9c1358a3b0b92527a2ffc1ff1796176c5e6455d8bfe07c42ae45ff83fe2f2c2ce8bcf147607fc5e58bd30bfe167c5e8918d0b8a504458c85cd203644fc0f687d90fc21cfc3a9852522ea0d744dc45ff83fe2f2c5b785ff0b3e2f422ffc1ff179617fc2ce8bce8bff17fc0f886368bff17fc16390ef0e4a1ca43034637947618be1a090c88c0f07fc5e9922906820afc8c685211632410494a45ff858e07fc5e992291796153c3388355147607c42ce90ef179e1c947e68d470e4612148c68d0d16321734872867b029213ec2898505178914869188141112907fe29085ed03fd160e0038aac8a43160c29082bb0a42043c5e3850f13720d740418d350d920f42290c52117a62f240ff85cd1476001c55681f10bfe406c58c45ff83fe011c5e8918d0bd9148631d87d1147651145e7852117a249445b78b190ab21edc1568007155a07b43e445219632001c8fe85211559175e850905e83ff07fc2c1c01517a107fe5e68007155a15dc5e98583179215442eb8bcf0ba207fc0f681f30bfe2c6416286432456039c88a87d920ae40c43d583e10e06405c94b839b016a42722ffc64b20920ccc11790430cfe013c127859302624d520ffcbd30c96001c556901b16324124199822f208619bc33f8f47009e164c8b08bc703fe2c0a2ebc5831792001c5569411147607c42c0458397a6192c5e68007155a15643e891ed0b2628ec58c821d058a401c0738733179e40c430581ed03e242645e445819476157696f8bcc81cf190c07383068aaf2a240f88a168a4f060c1af45258ea61cbc3a38a7289632d4c02f449b8a3639fa240c9d5141239fc4da445f80ae01cc22f90a688cb2f8c0d98b7485fb046c9d582fd035a2e721fcc9b3035a28a45d043cf930e12921d8c3c107620fcc8e943cd802a0c9a094c129080610446f64205879a08121b0c083287a123c0e4820315e508f60f8823c86a70d8c00742f98d0e17e2150d4d707e909260f882c71a4508f60038a98846b096c46d414f88ae053a108c401285907a66779067095a1194a0590ae83af241c49541678a82064c28241599e223b140908e0482533cac2058dea821b104c2038e1481fb3a3c6f8811f1d65037e2eb83f8809f013c275918d01be0a842ff40df81be03f499c878d09d6193c0e1866281fb037c275864f009e03f4094803d1fc6537207ec4eb0a4e0396a4084a481bf031c02784eb07f6193c237918d01be039425185250906059c2ab40e581ca0d749d19201062d03968c6860701c9037e063804f09d6193c06f8fe301fa093c4cb872122ed03f6327846f231a12bc072c2c10491037e02784eb0a4e193c23794491a36008c96790df2569013e027918d09d5013e07e84eb0c9e08ac2e586630cde037c027823d0472217a06fc0df01e6038424189fa81bf020c0e1404f845e013c25184a1090613ac32785cb08aa010c07280f8809f08bca2483f9018e073c11581d70a5e04344c1815902ce013c10480df28e5013e11781cf0456075c297810d03d23f1c24f804e83d30fe40b38983039e346c25280dfa59e111c06f8d7f0b424eaa0acc1cf02b1075e275864f091e0394a7641598a5e043457f8e0f1d46048c72240fd89d6193c33180fd0f1a056499c81c38cde52cc79c415981fa1e34275864f0cc619b4955822f09d6512407e864f0456010424f80e5004504360eb8f1e81fb13ac06380fd0c9e198c337810d10a103f632786630cda5124063822b10a240d487a939123f5039616a901081bf067471e40c780ce031c26b83cd19fe0392063c04700ce037c0638d3f0e75031e19580670c5e) (ReplayFast.packedGroup 6 0x56e0158e950d7a35220a7c02b1d2a4d049f586d8827b00ac74a8439087a02b47a98e670d7a1afc84986f7029e3ba409e819b1fc23aec2539340829f00ac74a803d0166107c28588a4827b067c7aa802b1d2a00f47ad809d25ee026a02ec02b00ba3a52056c02b1d2a10f46a48e66813b12b404dc19b1d75014662c813d029d00b621c8f58805718f405683b71bf600ac7338027013600f40288f590a8a14f47828f5b005a3d5c230839702c23ba404e828b0ee1027605f8f57013a10bc276815a8517421c3ea416182c21d52016c0ad005a10241454051881200b405683b71bf6014422d84571eb64f847ab428b898a1c42053c3a91d7900ae056809d076e37ec01e8d59209e172c0538f3700560a2c7ac85450a7a10f42a18f051eb63d5c1438281014611840398f4d1e960a6c52e428b815a0274827802d08d6135c26284a32895029e056809d209e172c1db8dfb1ab20a2c14685431eb63d6422d80510c7900b605683b71bf614c47aa802d1eb2270c22c80a708e604dc3bd428d8a7e0a32016c63d015a1514782853d1eb60edc6fd80a31eaa00f4202802d0bf7017c356858983d211763d98eba8813135c0564051815a14c401e805118b1027601e84a31ea610247ac809d1cce060478280ad0a62057405581b90dea421c62c8dfb0df21d8c365875d27d23d52204c09d1cce061c0568d590d850ee622086cd08e5027604e863c876b12fc4e1409d815a0ed4050809b013a3d646fd8f0508f604d21dac033015a0574298803d076e37ec4b78f590a8a0ed21dbc4d7261d0ed63798f04872b4bec04d87988207419c67783e70022040a108c0ab007a009c3eb4183815600f4204413b98ca4eea09bcdfb007a1ea2056c1371eb212842518f530276131c1da8dfb0d963d5426f80ad07d61d5c0c140ad872a1d8485287270ef60edc79b82431e9a02b42fd8210876b1d7401e8d59014e00b462c86af0d6e1c9c3b194b1076a0ee47aa8393072e3d5c9cf845d0ad23d7479b8a950b121e4209dc1371eb2128c7a9875d007a1f0c265813b1bf600b462c86af0e4e52c41da8f55072e1c447ab47c3826e3d642518f530eba00f499c8dfb005a316435686af19de1c9ca5883b51eaa00441cb8f570e22129c25f81031d751d76200840f1eaa1b2c6fd4757870a3aec25686a19eb60a260d28f50830700f429789291eb504de3ab803d1ab247442518dfb1ea600b409b86a103063d546cd94b10eba1adc97d805f1cce02941448f4c8307128c20e84830b861f4c0c181cf0332064c0cb803f1c764334a24908323f51a867a991d11bf61a8478247578eae04de09b87c28eaf1d5c3e1cf0523a2128c6fd8f530d43104405187c3005a00f402f86ad0d5e33bc39394b1076a3d541c9801107ea129c25f86a11d751f0e016803d07fe107402f8f550f861aba3abc03d0f960ffc1e38f53032a3aec214841d1bf63d5401694b10eae1f360f480588f974ce43378d591fe6120a01ec03d0eb73c14360c1971ea111d60ca8f0484fb1d7413e4431832a3aea02cc1991eb500f608d80591bf61ecc75d811d1d2a1b2c3e2803d23a23d547a98f59072a100400380ab0d823ba423a87b31d76046c08e8e9500b237ec01e87c51ea647447ac86cb1eaa0e54200800701561b04774845900a610c43d98ebb0236047474a80591bf61f147a991d11eb21b2c7aa8395080202ac22c82431e6e0edc3ad877b0a7211ca218c06f1e9a092c2fd8431053618547a546c1817e03e40ae817b0d811f16213804129b6090c94a447588ea399a360c6c11ccd1f0e39394b08f77066c774427d8d6e4bd202cc05903521ecc51a426184fa09823d9c1a11ea11dfe07f898e8ddb3abc77446cd88ae3d5a23ac1610d81117622e84748c7b128c7a9461584fe3692309d2b70f21175e12d85d106964e1c3a386130fc22002139c2731af21c5219cc3391b31063e0c78255198916c6163863f0bb6154c6a187d90e7e0f849b384851c69157e2e8949b07a207b412a940d222a3f0c3d645498aa2445430a93868a5b1524a4d44f18c8654a223cc4410a110fe61fc891285fb0bf431e43a18c4e4f621b0c08306ba1724101820b052d0cb60a181ce86330c6406786cf0e4a40c46a3874d29961f3a18cc08306ba22140c781a9284503b665483a101da2ed416c8361054e11e487792b30e5e40c412a874d065a31ec18c83d114f20ab40878ca488f30d8416c80ed176a11e42788a79253a0ab46479325194913c6557836088f30b6418c436185b203b45da83690f821d34818873f0d9e1f3c067825503da0c64a61929d2112323a196c0ed176a1f8412b8c35203e132c4af431981da2ed457b89ff29a214944af87e1099616c426d89ec840b020c102874d20621cfc367913d26cd08161b5836903520a9c2968b1282971a14a2e40ed829603b42e48355040a1dfc4ff4205995203b4992814b01da1724a2185e708f2316c63d8361063103b66478205194215440768b61059232a498b86430cee1f6439f87ab07c24a5c242842d09ea31749b08508840b052c15e8205021e31ea102c14b266e0c620a5c14b13fe1b340038af7029627fc53c80ed16c2328426d895f1af61c946a3905e82970e840a58a79040a1c946a38a790eca3282102c205191e03b48be8b60829731ec2858c5d117629e40768b61194232a498b86430bad)))) (q (q (ReplayFast.packedGroup 6 0x23ba02ec03d11de13740b288f0807b017402f84dd11c6063c01e405d916601748da403d87fe01749d385c300be23b44cd88e9007a34d43c786290a5e453c035870880bb05ac02e418f82d613244784183878619120b5c65900bd05962d785a30b52238c47591e511d1057e5d3857482b70b94190414fa09242ea09ec30f023104ee6f6811d1ba904de28689c48263001c55d4011802a0042086c8ed0bb62c12081c00706bd01e61b18079050903ee31f8e8081634f4469382b104a502b6a3d8480815708f45ac40a789965122050cbc3191206bc504409da72a48cc4f3409b9b12024e3109044811711240c64079821a3ebc2058e1680a3010c05f817b01f100f6479803d0b9a176c475805100bf005447840518cd619bc47985c30c96198c0de822511ce0a9c1bd88e109361324472403d802a23c401e88e700a223ca01ec03d09c6238a01ec5ab11de00f48c688de80bb136447840518cd619bc28788b326622324020c25b0a9100f647984cf11ca192408782a7037a173474082bf11c100ee1ae8083031e530a01bc2a70b9a3a02017c5530bb6006a016d44f1ada417a015c19b034648cc282401b84b60b249c34011a79203b2002c75b00223d4c01780371d7600ac346802f003600b47338f55000a270c098878c800b00147ab8399214a006c7ac805d294d00ae00d86a11eb214dc055802b1d2a00f437a81b902be1eea01bc01b0d423d6429b80ab00563a5401e803721261bd4859403780563a5405880111ea600bc350803d268242bc2538d5f1ea9004600d802d1cce1a847ac8537000a3d5c230803d00a237ec20683b3015611cc3be86f7002100be350801b1eb214dc05580051eae11840158e9507fe00bc7a98037072e1de2017c3ff003600b473386a11eb214dc0558427026e1dec1dc401b800a3d5c0158e95007a00ec7a98037003600bc1ff8429083a37ec7aa80a300be421c22f402f80563a5401d8f53006e1a840028f57007a010477480b302be13f401780d8808300ac74a803d1ab201042988d771cce022c05180a91bf63d342248543050e01e2045c09b008214c400d802b1d2a00ec7a98037000a3d5c350846100e600f405887b9036e057425384ad1eaa0fd400f80a68083120c0158e95007a35640cd8ebb016239847338041014602a46fd8f4d0c060aec03cc17f215901060158e950162006c0028f570d421184039803d036e129c2568078805f424492a401b80363ba40ce8f50803700bc6fd86a1008210a4253805d1eaa0fd400d806b02623aec04580051eae00ec7a9839700563a5401e815f133e1dcc699405d8d4212b422e402f811600ac74a803b1ea600dc350803d00ba0ffc02f86ad083a3d540f4802f1d75017601d8f53082200ec02084a700563d4c350805d00f341dc7aa405d807a00ac74a8037011617ea017c0051eae066c6b4802e8083117404980051eae00ec7a9839700563a5401b8073007a02c49a08697008237ec0a78e6700ba3d3414d8f4b0c2a092a02ec1d104863cdc0ea82611e9501067f886b300b900ee01d94150f7637ec0158e95000a3d5c4c286a0805b00ac74a816b005900ee223815b1ccd004688291dc801303ec2974005801200ec73386c11e0a00ac74a816b005a00147a98037007a04f40088dfa80131b04782803b1cce00ac74a816b005a465c00486d9218202b201dc43d1eb21b04782813b1eb614dc22d80a10156110c0028f53007a3564081815d03760d9403c80410d5a1ddc62c847308ee37ec1ff85f3007642b43c684d1018613542ea4079887a3d643608f0502763d6c29b845b013a3d5405580790e2211cc21081831bf504ee04e8f550d823c140158e9527c2067c1ff84211dd237ec75784ed2005040e3608f05015600f47ad80a10a6e06e204ec289087a3d640028f53080211643608f05015600ac74a803d1eb6028429b81b908e6057c3bd8ee9214a02741f540a1800a3d4c01e86f50de2421c0208c591bf602847aa84210e210286378804100f200f42c48f5a80f300147a983ff08021c447aa405989da10da020c4a7000a3d4c8338cef07d600247aa40119b360e52002c02b1d2a00f42208e67000a00447aa84391eb200b4050816b1e0a1c3c6fd89c309621ab40ca87cd1d7500be0158e95032a066c3768f04805b00ac74a802d1eb202840158e95005e00f468e402d816202cc3dd8eba80231064388400980563a5401e84a7097e4bdc75d4005894e00f400483ff0832109c2118f551bf63d6497d84590d5a419c1f38011000a3aec02c84748013129c0158e95007a002403c84bf1d764bdc36c8ff121821acc97d8dfb0e1e04ea004c02d001201046fd400982ca01640048f0480b300ac74a816b042100262538f5502ca028401e802b1d2a00bc02f84590d5a419c1f380110862001601e80091fe2001485780591e0901062208e6702ca3d5422c84a7008201ac0158e95007a1c3c0988f051d76352408186b882cb11ac253802b1d2a270c220870f0f8a399c78281311a923aec35e9093268101e61ff871102ca01e4020868a82cb0ffc38884a70882399c0b284bf1d7505960158e95007a4bdc36c8193218204ee6a48f0480f337ec1ff8711094e00ac74a8029007a3ba421c84411eb20ed473380a11d76059409d807882b700ac74a816b005e00f475d80b10f46056a0b0c67d1b19) (ReplayFast.packedGroup 6 0x17148b643b9a25631da1a3c007068d0ede19980070992137402743b5a4a241241b1428b81ce036c14585a111ad0a2e06d84cf119e192c46e8641021e06f415385cd1b4e3a0446540e79242039c49341b18ab206c2073c007007a0a2c48283b70aca1fa43f3804d058a0ed42ae85d124564644073901b0fb20ab40e981ed206223342b790170a9a00d41cd43b587720edc2b28007007a01341458905076a19f42e083bf0b9a176c304909b123d0efe32182c5203644fc74081ed0fb60a9c9e8873528620bea1dcc3b70aca001c01e804d051624141da83b90aba0584814891f0c42176c65e909687730b142e8919101ce19ec80d428b876a0edc928828b065e247c46688f5005e249a1dbc3b502720edc1dc92510c5e247c2ce855c8773249c1da83b9076a0efc45a850f09b2246a1dfc007007a249c09c8905077e15742e883b71d020a9c2af439b8ba248ac16286430fb21f8481887ab07c21d4c80b85b7073602d41b5816d08d90efe1df81ed124e2414003803d076e04e41da918d0576504447a85cd0c8644fc88a87d90fc2095481887530e76405c1b5816d11690efe1db8927000e00f41da83bf0aba4634a08948711e90efe4938007007a0ed42e88dd7077319042c143b78272001c01e940111990ed600a892487531b3c01e43978366160203ec35d00f904f6062813c836b158457d40cb836a032a146c01516010216010808484cb51c450340978b1e025a107d36f0c3649c2026c1390446083c19984e1072e412433691b3065e412c254828d15d60994264864f0aba0ea40268a3f1456181c46643a997ce24843038b78809b174412d8f73009a179a1cbc333051a0f241e99045211633fc2a680cf149230145028636841f083c023828d18160e5c4cd89c4872f15741cb86cf0e4a3f348f1905b01d90e5e0699520841f00545f594d3002a300c6058beb041e033c367872b0e4a142c3ba8fcd17be478c24783bf01d9083e00a8beb06c23fac10742d197d6302c4e28b7d035e1602146d327231a4c9400a94e8844704e4111855d13364c9ca7942238272266c11185f3164e478c42e422389b253ca09cc2d117ee0a345ba8139231a2c7c1b18643072e0ed433e85c3044611fc1d443b5827246341da8b1e875333a401b86108447170c33e83a31a5248b411189af00d50a3609c828d0c5e0b42146c28d05a32fd40238a3c851b29041468b1f17e22fdc01794cc851b463409cc139163e0a34168439989b6019a146c139163e0a341978b74872b513c1424139860204e45fa8395060204e45fa828d16ea00fc55982c517ee1324142936f07510a361468b1f147a0e641dacbe3076e0ed414243b797c60d945fb84cb123a11942ff43b59cbe0ea6270891c8733136451e4397937e143c1cac4d917c50b460238bf4851b0a3400382d0851b011c14642d197c62acc5fb855d058e143c4df83191482175c5f8428d89522fd2144c32b1975080e101806980d209e4571862f048509e600a8ae504f2090c3e8828915bd0a2e15c916904164e2213cc5f300d21cf49288ade80d3097c571806915be090c3e8828b15b9097e1018279048601a456f825f06ba34d431380830b8a1e3c33e864b0cc6132456784b31bfe177212fc24315ce2a8c26484e11582260432094bd24fd060e325867d0cc6060c84c4203802a2b92034c069008e2b94121918d15c61cf42d28e37156101a65738a8f1546090c12f913f0fb21cfc7e0825500d22b942d1859f15c62f6456e4069951e44fc3ec873f1f820954a46857704860b441a2828d04062f641058ae305de16940348ab085a344fc3ed87350fb21cfc87281490c8e090c01e8d7124fe2b040d4898101862c4a146cadd0b4213a4558425fa91a2a8c5478ae70c8e090c416882f0ba617842f1857b04d24d3c39887350e9e097a145c2790b562ac213cc01509ba2b920d8c64b036215c2121c27915c623b400a8ae504862a3c145925115460b448c88ae68487005457284dd002a2b9414684e104850a3600a8ae505160a34547837b86660f22146cae711da09e4571801515ca0a2c92882d123222a8a145cadf04f22b8c144c01515ca169426e8ab084f323b413c8adf002a2b94325867d142246349168a8f007a00b42648ac084f323b400a8ae514224634547802f15cd05c6a8a88ec82df0a240f882ad04f205bc0b882e282df40c43a6816f21510a260f8871509ee403c3a889db05c509862a2848284870ccc824823d8cce132402741ff9576302c0ff86cf0c8244ea108c211275227ca108c5a10b4a27da0f4c01501d9077e0f681f127b631520c7cad913c635ec5a140ab8156289a0b5c4df09ba00540b584df002a13740c78007007a131c49a84d7129e077c2e2896d0a360c6448a86850bba10a495641df89be005426e84d7129e483c26b84df09ba0054263818f000e259c4ac803d077a123c93687db126a253c12b896c8377142c45d8942831f063c00a84df09ba0f1c0dd8cdf12b106ee26f84dd098e135c0c783c70376005449a894f12ca15444b4896d03be19043cb88170fb210b43d5933f046a50320e8c50b129d06ee00a84df09ba131c49a84d7129e146c4b6418f802a137c26e816b89ae125a0b2c0070079017e28788b880bb123c2828d1f2342452201ec03d11de0174471805f11d6478c2d588e880bf0174471803d0b4a)) (q (ReplayFast.packedGroup 6 0x46c8c68d99205218bc326889504c603f41fd878d2742030c08380b101fe3b0c7658ebf1ca6015c08a83e5013d0456136805714860f7c04f40b182361e341fd8263050a02c45288c311b8e096c20384031ede0ac47b540b1850a046c1fd8263022a107c05885f11f4102c608d85a10afa293c0028239016104563c68dc70afa0014175806a820f1e341fd8263022a041c50c8b331b8e096c2be8d8f0472001208ac78d16ba288412d8d3f1b1d041e3c68263020e2c8c51183e31b8d041e3c68263020e285c2d08a1f1a7e02c2083cdc707c6500411140c391da030c5448a93141638fc54540c391da030c07f8ec31d963afc7298a1304da0f8c50640fd9b32463444a82bf0d0a10a430880eb8b6a065c7b640c3958a2b340178a0e817f143c3fa40b78d9e080a053c04d1575018e0618063297e003c05b80a706c502de05f80a7898e1314053814b094602da05fc4a3098a030c26384cb00c612342d6806b014e03d406784c9001e0d1c00a8f891c0e02fc2028f8b097a12e4a1b90b9267d02fe0738b7d17d62c9c32d8aba814f132403184cb001e029c1a38a5a814f06fca7f40638992018c07a80e101e6132c263800f091a02fc0538651217e01ac09f91af05ae07743a440a780c603cc26584c700d6041c05f80a700c605d4265819b098e03ac07e4107898a029c263848281d703ac05f894a81fb179c5eb80e681d7128c03140bf8996003c1a382b907a2132c007834700c605ec15c8175018606741c6866d20d502de2418dca814f0aec03185c502f6030c83640a5962a240c0d98b4e81030bc407e4063818652d2024d0ff053100661b18f16801f131c00c800f00c60904296401980c60064265800f15d6012432a848d010236c47f780eb22e24cfa031c0190996003c57584c9009219542468063014a36c4075800728261292052c4c5039e020412286db008e0422040cd3f027d018e00c803f00c6199c3d381970511018e265800f15d6012432a848d1b6203aca09907a8033003c104822f091a012400c8655001e3fbc0318115195a020405384a30caa012408a83210b96169c14184cb098a073c007848d0482030c7ea8fef09920c04344803904ce02bc2e5857704d20b942f984a7226611342fe80a51bea37846f78de3055e3792052c0a51e023c1c7818f4f18c1029605b82270e0e42ac7f8871f020e3ab405282b2816f0a741528f14814f012400c8db10caa018c117811506420674071408180920384148406380320124a7e4039802a042200cc00f091a467c00c8039003e018c09f823700324b6401c406384724f1201cc6270caa4bbc0d2806328b500660068665001e012432a8301094e0f6c1f9900325de06940ce84bf1a3232b436b8717027e1c24363831108c202dc27286df20a209fc0cb90790dce1a8c348400f8996131c2468019094a003c01c822f06565362007c5cb091a006425280c310c2030c040878d0882029c339813f20a20c4400740a7898a13240964081891a00e426281c1010219549a140818382189c332907d093a4a9c801808d08a100e600c848d1a362bac26480c3010100662e580390032030c021829680732bac0248655091a00e46d880a7017e078c19e40bf814e012401c8db10186128c575811703a6158c1618023017e1314241848d089a12e485c41d3822e012401c8db1014e15841fb4117822e19540248321034a516a053c039009219541d684a3000e4cfc7f14039822e030c03584a30602129c36e86eb0dae00e402980a700420e4c14b90e71a321b1c38580b70db21a3c0e981d50dbe41f437240a78cca123411480a70caa4f92114c6d7027e199432a8301094e15dc16684c32006003c188819d0dbe414436381d30dce0a7411442cd8cca029e21b81a5001d02061f685c5057601ac31c4049859a0b4c16a80a701020124265907b004603e41d3933e8103132c053808105aa0b4c166848d009241ec07c845729fd029e05384a30875029e169804881030b4c0538049818612342e580811a36012414b40a78c56030c0538fd4861f0b4c16a909f0045029e26292cf059a029c93a866d0c560c3c1be8655018612340c0934305290c3e265830f0cda030c0e7838324ea060408b8197283217a418b43838996073c3158655091a1d22187c2d505a6008c18783c10706132c99f81ce861f0c3c32a848d074e0664261445996fa2aec5f581b325d5115e0cf8d1088770b4c16a8ce0852312340618290825b0aec3444109821204b2218c0c31fa9109e21d80e6884306fc37e4335a5060cd4620413da46604f4319441f94ae176c529437f86aa4fca149c0ff01cd07ae0038ac481cb04d407241678cde19c43358fdd06aa073c0f5848f02cd07ae1aa866f0ce219ac7ee81cf03d61ebc2a28db683d719bc338866b1fba0d540e7819303d6150486641eb8cde19c43358fdd06aa073c2a281ea851f16742d0855c850f0a3c83e824c83d736dc33786710cd63f741aa829303d60a1c0e784d70f1a094a149c3550cde19c43358fdd050313640e741eb86aa0d1c1aa866f0ce219ac7ee81cf0cde19c43358fdd03264ccca2485450a8243346db843701020a041bf8195259e065c251849f062a08ac14981ea8833001c10144098b1a11f48ab43eb891e11e468f43e78b5203b21e4c907035a1dfa08fceb11bd6047c74543bf8cfa) (q (ReplayFast.packedGroup 6 0x33cc2e287430eea33042df87ff0e32406410a81ed223e1fd2043c00300e601c4043850f01d6200a043c08700e601c4075ccf50f621d1c037834e810f012426c88868093000c039807110120124456850f111a1314458886f0c82445c45440498006202408393270296226a001c09b0006215400388370092207c037807121e2045c88f873f019e07b43a691888093000c04d885500de01cc0368071000e20dc878911f0e8607b40f884f70eea226c66588ad212e34c445440038136136400180eb066601bc0398ef7033a3e32001c04901d603c41b1835300de01cc03680710006208442390e51df639d43a1817f09ee1dd466588af0cfa361c44e8cc11155000e075836300de01cc0368efb1cea05ec0bb8ea71e4a000c0cf8fb4800701bc038834f0e8e1f8428980031082142c12b883f182620f2001c06f00e20d3c3a0873502ba190c1648087000614d41ac40f180de215c426883b21ca1d1c3f0850b2042095c425851318262122075c00703ba08640e9851300de01c407880eb104503c602481d30a2608640ee80f106c6067c037806d00e242dc88f863f0c8639640f681f10e32110c80c884281e301bc03880f083bb074c289804900de001c10b8209101a07749bc421780922044412806f00e2045c88f81f1019e07b4844884e8413012410b918d0411085e10c80491a421f648c68257042d0866024821903a6067c447885710420894114874d0e7e43c441c8da506b60ca2114c88f00da01c48c688af055a332c1b687130fe2351c6d690f11071089641088571a3201bc036807106c6211c8728e590e86110c27b8ccb115e19f40c28ee303661fc403783451de908660e9819f00de01c40d28eea83a7074c0388219044a0ccc7b8422580e20d8c7bd41dd80de01c440c8811104206cc85b87e30c82135440a41d3809201bc03881dd03a62064408851b069e205439f874d09aa407c3f141d383a61c64024806f00da01c41a7874309ee1dd41128209110e330413b921b110508960e9871903ba146c0378071069e1cfc3a687430eea089210bc06f00e20d3c39f874d0e8613dc0368ccb06d60da40d9886d09aa085a112c07300e208942de85bb0a9a173489784c909ba1c42112c853203e21ac26a87ec83bb01bc038888f10ae0d3c39f874d2371074e2648577043207740368071273e08a40e9823910e2145443f850104ea089494c42758a2a21fc42b817705ca01c47868f7503660f8c3f884e910c508e603780710c7e4b02114c21903ba08a40bb823900e23c3421e8f790a6e223c2ed8886847306740ee422980da01c4113c19d1cd50896256819b1c9d08660248262842f1f8c3f282ad0fdd0776024826303b90826037806d00e2085a0eec06f00e23bbc0ee8208842f213440c8889069e3324665420980e201bc7788209111e221c2e885db1dd6222438c867d0769082603780711caa10f42998eec83bb01bc0388eef03ba19f42f641dd8b9a395468c806f00e210f477681d30a6e351476f41d380de01cc0388887069e355c2dd404980e60124036808306ba4b2c73a40498092020c72a819d0106074a024c0492185074e03680711cd507061ae81828093020c1ae85cb09922e542478183229e055c0118049054e434c06780f50382045c1018825093620a20e0c1171071060e0c68199219903f63a385de81e3203c075c643216d026e04d84d901d503be87d8d1881d703bc40f88a90136052c44d80eb00de01cc0368071043220dc1a8874309ee1dd407e8277042e16f2077c0eb01e2202404d835501de143443e414b915233043d8874719e503ae454809b0d0e19a43388007106e3f542fc881f01d6226a078c8a9000e20dc078889b19821ec43a390f081e30d8440f88a9013601cc0368071000e20dc075889b264e22b4078871304ea0a9c85a832b108a13144378649222e22c2078c09b01d6226c99388ad00e601c43b38cf5116103ae0368071198d026e075809b000e142c078411799fa43c2078c82b00de01c4878911f0e821d0c0f6900f0eea1b3c067908910f6330443b40eb81362234003887309922194037807300d243c43a2878709fe223a04dc0f1000e026c08b80eb21e21d0c3a387e10eea1d04807807300e21324247814b115633042de82db1139052e039807119ea095c43540eb8d0203aa08bc07300e201a4447888721e2355c67a411589921384063409b822a045c003807300e2026c034888f110e43c43a187750b7e330438c8883025b137426481828137199404d850f06fe43dc3fa409b8682026a08bca39022b1a04039835727a604544578889114e045c269833910da475438c4117904e43c43a185c70eea262208ac665299103c6332807300e222c40838809000e20dc45490f10e861dd467a8cc1115a03c444d41078a1e223207ec06d00e243a41e9889a81d7209c16780be81af171c87b40c38d0a1082058c2bf0d0a2b5204fc2bf0d0a03ac30880b10186046c15890632192027c15f842923a21e3400a80fd01ae390c0ce8d7f1316280c4bb940113f103f60e29080818702c4864809f057e094c12893fd045a03ac686858b0b0a34b406180d7033206540e2811b28b60bdc36484af079a3f12061c13f023606840cb8ce51b6a0d5c7f184a10c2502c615f80c301624652061c197057e3394058c5f10449027e15f86850be6) (ReplayFast.packedGroup 6 0xd7a0fcc1f91ec1053e7138edb02423cba049c5c1029e024c1208df8812719f40498662829f19f40a785c10c224744845414f8b8219f4308814f083a0f0c8f183f6829f09fc2e0867d23de053c1a28611087217048d9800715d64c547e3805d094909fe2e083d31b5215b457581fd17e5053e33e8251029e094a13bc109003109d68778202844b0894613831b044a309c10581ea844b089413a804701d909d6112918d09ba30cc2d58284844b30dc5988275170e001c56281eb044a307400a80ed0632273c89a84e7125d08d689f902108d20b143a9872f0d520da41b5860b0412401a112cb31002a03b40038ac503d608948109329186210cc9158c330a1e51544e7422584ea2e1c0f587d90fc240c43a994e32346273a0f5c1eb044a309c52881f104ea2e1c11a8c3304730ab43e04235986e089461381e9000e2b1452881f1231a2cc4618855104ea2e1c8be90310e9a1c947e6924525160dac29a8238844b07a413b892f14a213641128007158a09d45c39327231a307411a8b3084ef13840f4427584fe309c13b8275183909fe00381e904fe24bc26e828284ff09fc4e7835703d21a042748343038e0a141c885ab057e30ca141c2850b5608a4619427f83d213642b9427789b207a213ac1e90d02143c28589cf18220d5c3cf423990ce30dc810836b227e11a41b480a9053e074a11ac2c5046a0b7416f917d03da033c8448c26846b06cc35242298682027a112cc33183a1374142850f0b56273c4cd8c2684333d943054217840632041398a668007000c1cd421580061efa104c0031b9107760018a5c83a7000c3ac41d180060c4a0e4c0030d3106ee00190b0836f000c0db417f80061a3a082c003020905de00186ba82e7000c349416f800641520a3cdb5028e01220b4c00f09d505368f183d3264e518c06e899b0b1a13aa07ec0fd0f9d052e6c6866d203104f6517923514b104ce09981ad03562e42099c909035e24e208bc50f1391041e00a8c6b020e13745f04107802a31ac2708107002a31aa083c117020e2e6208bc007128a0d04928809f18be1694634410789b2132460c894506ca041c634918d168a397c62641078992041c82484d90cce0edc1bd85a518bd041e26c8c4d1732251460c8e5f168903c625b923281df09b41388f3c81d70e9c1d7859a81af04cc09e409b8a1a280a039c4db098a29340e583570d0e11ec01f828d077601ac0398191276e033c0a493ec80e710f42248cd51fb2289438440718c8643f2024c071122a01cc022894f03760122039c07302d6109a039c96912da2594003803d00920d8446d82c70bad012624b8045809201c448a8965000e00f402294c511b601cca00895880e701c448a8049008a0d5c34385f90c4e1eda022c8c500922594003803d00e6236c11a896d008a1cac39284f70eea351c90a835101da05a48fe90e912b101160228007075101ce2e58071122a0d5402288c50d0e135c7ea93d321f6250c0a68ced0d8e21d40354045918a01c448a868712ca001c01e80cf008a05ac4ac940111b60d542e58fd71faa4f4c68d894300d60cea024c071122a012448c89688097012c31b4049809217cc03940498136035c3928d470092001c01e82c712ca4bf446d40d783da001c877803c813707b4003803d225a01c448a809b017f0d541d082f88137236c3d68965264e25a490480be810f372c34d897480e3021c038809a810f035c4b48087128603ac4ac932703a103ae46d8007007a07c407540d781ae17cc04389430a1601cc4a740d7810e250c286899b1189026e75c8087810e25b201dc0cf0075021e003803d010e236c04d80d712d24c941de80eba5be259206bc8db000e00f416385d712c9026e04388db000e00f446285250fc2026c4b4816f20b6256405fd1e301d9026e4628087000e00f4163809b077a3b9204dc007007a231429287e106ca4c9c2e09315129e04248d9908504ae0e749bc951d004624d406781490932240a043c007007a0c6404382bb118a143c087894e810f001c01e896900e2231429287e120b603b43e8849700e7135c2134071800e0c6401e406f8c3e189c2f680150b264c5c386405d87a6171c2ba899b07860174173406d8ce2112c1eb4049819e0722001c0150006026c04380490a1e03c2001c00300e6021c075850f1031000e02484e101d6021c03880030a1e1faa001c0eb000e000c03680bf040501b604381ab01d60124037806d01a605cc377900f1af6143c444918d108101c6075808700da01c466584f70ea2143ca7c87ea810f000c083800301361fdc03987f3009201b403880870cfa201466587131a8e33ca043c00301360b6403980ef01ae0d7c3394073810e000c039887f0a1a202a039c117010e01cc075850d10e501ce00181170ffa01cc3c3814a80e7012433f808700061fec077806f00e613fc21887f882971d146794117810e000c287850b0ff5021e00180871016021c024850f09b2223a083c0070fe903c626c884c81d71364024408784d2012404d808701d603c442988a70a1e221c9938a6109c6224c47694d109c20a2a078ccf3010e03ac03980710e861dd466085bf0e32045c0788106822f085444b850f14c2220a083c003106a02fc4189327040503c602480f10a1e136444140f180de01c42e4901903da447a075c00300de01cc0388803100a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c94073917d2a4e0a2c5154131800e04c455e8b2917da004c0b1860b20621d34270901f01cd058e0988bed157a143c4e3816302720c6412c4163a3c60452098c0130262058c0dd89bd000e01a489a82ae8377004c26481310026058c0038069058a06ec0ae8859022a000c14281ff20620704305917b027107fe399874d0fb2401c6b88369204244fc15280a90a4608520e0c1310026058c0038069037606a4818873f22fa28fc1ae83888377058c098811500260dac3a6874f20621cd40038069058a182c683900703da08740dd84c9036204e20ddc01322fa28fc03184e105260a120b1c13102e2039c0d993fb0a360a64142413182e22c7407381b302622c74a7980630b020a12098c1310aba285c156800704462a242ab87c0826304c40038a88826304c450b80131646024ca00813882632c7400980030a1e2644285835d0f1e2c6a097c1b327f504560388be516422ffc0098299050a1384a2b80e6817f12ac0dd407180e204bc0098681000602fc08382cf022902fe05f8012825f01c4009812f0262041c05fc50b017d04c600984d917da143c4e3808302aa0702097c12f00e2001c55e830100264634121412f80e2004c5948b7f149204bc5f684e101ce397c2c1412f80e2001c55e8b7f002604bc09c809309ce157426780e7055a1814142412f802645f439284e10e52133c1ca80e6822b271c28780be80e301c40978013000e2a248c6828903fd01c609781150006004c14780930aba174c82d80710fb21f6c3f080070e7e1cd43a98a0d02620dac105917502c60d744bd428f859204bc08a863f002604e41478299050a001c2708a0d01ce504407f85cd06124ae46a142998992004a097c11500260a6416180930272138407385830a9e0b1431f944f2a461ccc35490310e7e50bc3f0860b1af61f3c2458d4303de0a8c2ed812e85870a642ae905b0fb61cd400984c9050a513c157c4e101cd0a6608a82990aba0abc009863f231a1384317941101ce2c1c2e6927f1a8653440d487d913220d741f742afa98e004a121c28f009907fe1478138822b0454121855d03fe0a662ce804c822b001c121855d0ba607fc31f8a89250a004c08a8a9c8513004c254899b14dd090e0ff8013000e463454482c7002646340038269012604e42ab8a8905ba1c947e684c909b20a1412b8b1c83ff090c0ff8139051e001c180863f002613840738229153a45f416287251f9a1ca42648285254a13641858b730af633aa121c1ff0272001c134801309c2039c144913f24fa1f643ed81b320621cd48be8243099e0e52144c01303fe04e42ce855d0cfa18fc00185cd0af6182415383690e9e1cd49a741ff8c7e004c049855d0ba64a1400980930aba07fc35487e120b507fe009813102e2039c2c182c51ae105c627080128263004c0038003153a1a046d384c907460a141ab944f14de139c07340038b960a2409c81310006001c54e8a0d157a07fc2ae82ad06d21d343d58170851319c4009866923d2157409880030cda001c54e8a0d11da096c15693c120922a22001c2990b96000c524813116fe0abc59481ff23b615720ffc6710cd234d40094003826219b4001828903fe2c1a144c1310006170c2ae8b790ba215442e58a2b058a190c8be872b0e4a1dd47e687230b6e489424284f5085a144c2818b70800719a40098671000634d42ae40038b960a244098a450aa217441578a17058a000a157c66d03fd0a260f8823883ff412400941378666013a001d22b203604dc3ec87e103e607bc81887532812000a09bd22b2572341a098c671026204dc2ae801324a207fc2e381390b3a2fe20ffc1310ce207fc14482998b8e04e2144c1310aca0a241488ac88513172c2f98291051e0a22148d25100250a261648bff0bae290a0ffc55d026f00fc0099251068208a429080e682630cbc00940bf89b22fb2053c78d26720642009c0150262302c16380a7138a04dc0098b7d0aba0c6452385d71805029ea7b801316fa534426d8048802700fc00989c50a1a143c5ef8beb098a302c14280bf0aca136c0739527014d02fe00989c50a1a2f7c605848f007e2aec09b855d017e291c09c81f124da1eb414440bf826e1574601803f15760a445f58013138a302c2e880bf147a003c0e680e701a607fa05fc291017e2faa148d4d3002704dc2ae803f15760b1c0098a471806175c6054289aa2a300a009c289007e018c1b093ef002628f2145c06305090a2601f8abb03961a1c09b8c030512302c14587a7148d0a2e16385d70ab90a26601803f1576072c09b855d06ae2c9c605864307de543a09bc28917be4c7c0038abb0516291c1448bdf05222df418c813685230a2c1828a468517001c55d828b027207c496f8c0285170a2c18080070aca029a145c28917be28f4993931e851304c41448a47052204e40f88c0b05160b6416390ef0e4a3f3414c8beb1176116412b863b00910a66294828a85234c94145c9c505164c9ca7b428b938a0b6414486650516143c5f586832a090a2e4e28a3d05b2143c5f584c507310a2615d8289050a0a44087828a8523001c55d85c506ba020c1028b7d057a41b2145d33705a10a26118800f1479086e1f4821a850702a40e4427f987a16746164241833a4eda096c50f0405024e003812d0b82024c2f88d0c8127024c0d28aeb0cfa0f0c97785f91336) (ReplayFast.packedGroup 6 0x2a1a025c5510d9e1cac27b81f1009506ee5778a71193231cc5d682ad036644920d8c4dd09ae00542e391cf002a137401b80070b96135c2e184c70a32142c533820309be07c40638217055a2e8a0d5c0070b96137426b80150b8e0f1c68f91cf006e142c6408a672802080a0c7c50b016d06360ca818882e31a1c62d835719e2072c1678241034a067401b92010a964c3c358413da33e0bfa036cc5b039601b2083c06309d501f60e5868706aa172c998808329fe4bc40ce9203052d017e2858036808b193c331403780be138408381df037600dc0228b0b12122e040038aa1058a017c26c81bb006e0114585936f172101160d5804480d3159c001404580be01144cd807d00be1324270810700d20834001915500bd01f65d88da680d3310c0dd8b3d1276515c6074037800e01f402f8069006e2b440498ad7027a136413c413d80d2077c0b88a8d007a14c409e4171806e01a402f8171000e024c5684171800e00dc0348ad115ae017c1bd8ad3041a070201bc007006d05960c69307052900de0348037151a017c8c6817115ad00de01b805f00d2001c0c78ad6827b041c0348abf159e083a097c5d111d900de09e811b025e041c32181bd006e043a097c05f00d20d94003825f099204ba09ec06900fa0592097c531020e01a4003803d159e04ba034c06900fb138402f4069827a01f403481dd042a06cc083805f058a190c099873126de07b410e84c9181e13740d8413d80fa01a48f1813c80fb077410a81b303d601f2111d0490666137411e406980fa07740348215036607ae0f8931a82e3063c02f406983ba08540d9807d04d2041c02f8069058a0dac9b7874b09923f340f5905b02e101a60dd805f00d22cfc26e81c0842b017c0dd821509b22cea10ac10700fa085402f81ab1886024c62482ad2322311a10ac1ab00fa07c410a82391891085603e81dd020e07c416c805f008a057413a82c70e4a3f343948d47231a025459d413d83762cf203ec13d008a018c0dd807c841b137402f4133858a4baa03ec04500fa04f41ae81dd02662cac32d80cf296904ce03e81dd03661604083407d827a06ac0ee8045181a01f459d82c51ae21ccc39a90310e9e538a03ec1330356011409e805f066613741db813f00fa01aa09ec1ab020e0d9452c813d03be160452541df8992017a099c1ab03ba06ec083805f0266286c52c82c526de132452541dd820e0774468893f280224fc0ee88d100be06ec49d88f901264a1c4a041dd863201120e0c5a5000506ee0d581bb00be412433384e1076e017a0ddc99b008906ae26c805e82670d84022403b8e7e40c487786cf03da00ea02fc01500bd025632190210026439433b820d0611017e022809518ce017c9928c5480bf0114099805f172d04ce0998b430592025463385c3008a1a147ed8c630aa2058c52f905f00361d042e69183007e490c56c4163857a14b2099c09518ce170c022813306ae1a14339816314be020c15e906e82c70114099809518ce0d5c63186850b8619cc12d940115b21db41918d6a82672e5c022805f8266297c18c805e8267017c0f892df18c5025604a8c5507a6011404a8c5503fa025467b8c54822f16ac0014095820e16ac003800315b2025452f81df18c65074a8a4095800e2b64022835d0106172c04a829529860a9c15c81ed0f822e5a04ac5ab000601342f980450bda41f42ca900312ea105c99f405f800e2b62022c09509b6017c00a809509b20112034cb3d01262d0202fc133022e017c0b18b970356533c0344163826601a404a853120b24cba034c007022e01a2099c117002a278a08bc4d9012b001c4bf8c01012a46340e08c01020e045c4ec899511720b149b781ba822f058c0e0805f0266041c08b8c01226a4fec264892883831384600411780be26a204ac09500be26a40e0805f0a1e07744f1811706c6265426489c906f214bc72f8f91068a22e208bc1c10a1e07744f18107042a27241bc852f0b0206cc08b88b909d2000c2388f3e842b070428781dd0992278a0eec1c1284e041a0e0c0070406017c4ec8b91002a312ca6884e1127106ee26489c8831f16ac26e8002822f0ccc4f1405f831e045c023805e831f0cbc02f4117a396001c36a805f80be005408b825d0005045e08b801500be063c2d58c54831f045c00a805f000e06ec024818f0e4a3f348f180ed20b6041a0ddc01500be06ec26d8c4a8377005402f91c882c7143c59d411780be045c00a8c66822f005448c805f239501a600a8ad880bf136427084c900d2017c0834069822e303202fc00700d2017c54694570079017e034852f00be058c06994571329058e26e851b0006001c9288341127a0f8c06f8f9e80bf017c28d864109ba000c287899501fe405c3928781096a0f8c0b14069800e01a44ec8b3b12720b146bd87250e52004a0b8cc0f012630520b1d25113b904e639290311f9a1d349bf8676826302a40b740e78b4a16bc07640a38afa07a2038c0a303b901362ce83e6802719043de40038026136414c8285000601340038071153a2af40b8839701cd01c60038071009a0a4455a4115800e031a026c1150602004c098804c800701c45f2800302c6478409c4163822a004c098c56509c2412433383b6822b004c08a925102622dcc4d28163133604e20b1c131000e2a745838b7316fe539c009951f09c2)) (q (ReplayFast.packedGroup 6 0x1f1c64e8c2d0c8204845d6800715de0b1c06d86790fb21f8439f8753069a0dac0d480cc81b7001c57782c70c82057427688990a26036c818873f05be0b741a5834d016600d40ea814902a21414374848502e60f842aa8c9481b7144c0908bad000e2bbc3a6836b0352546c9f680cf1a3e433466a844101b50486003812100fb01f40bdd3ef0149048645d8121193105ae00884ea82b72eb42668bad02b6316c179832b21d9056e3348bad06ae056c9728c9882b7001c090ca7115de325416385d7193904269f686cf02921c943558504820f136c4ac410185e62eb428689f9063202ea07ac90126cd036e0c8835d1c860d6c5388aef175a05246a793670e7e1d341b4826b04e2098c11340cda0621b3c067814901970fac0c440bb800e2bba052c011020d0216295824d093e0bfa025cddd09fa387a021c211000500ce0428b8b00862e14019918d16122e3c5c4804b01b606f451685cd09e1012e0428b8b00862e140198007153e012c01b8665171e4634584867d1706143ca8f89a70e4a51748be8a2c809700cc285804a810b010c5c280518022045a021c0330086012e26c8b828087266c7994033802a2e32015c003002313740084027a3022cba008c4d702d6009c2638011006e00542858b4f18461ce4644401189ae0f1c68f84df004e00ac008847d01760bdc82792ad03610046015801123ca0f1c68f84d702d6009c2638033002a033c048800723521094042804b133900ce00a84c709be135c01582f702d6009c01989eb154a010ca938b4e808706b4a2b89a08067199401384df09ae00ac2e5801906aa3f54019838120da199401384df09ae00ac00c83551faa00cc1c0816b098e06ac2f68f13010900ce1e38d1f00220ddc26f80330086014496980cc80a3014486681a51e2d00ce2e58032803300541a38109039e0062015c4d70cca00ac041817b03ba4cc2051c0a3196100ae0aa802a80bb3b5c79381211c3100ae02e84d702d60f1c68f80f5002247940678027098e137c01590cd034a066400a80a50ce237040c3827b1d09029686681990a26021405180cb2a4e029461140cb944e2d9c5ac804b1531029681094570fb20fbc56540a3960a3274543804b195d02166588703190a515c61e405d89ae05ac1e38d1f004e131c26f802b0176170ca2c8181002a0d1c1b180191d8e029413180ff1ed230ec12d8a5480230f1c68f84d702d6009c26384df0056123c33280070cae028c02e899b05d2038404281ab00a2433428481a5086a17c401181e3019610ac879801081970054076931704fe06d407f8ed8810b017401384df017602141ab815a810b179c00a83470a8d017626380270cae001c1e38d1f09be1994a2487050376017467f85cb020209ec4cb911b068e0bba02ec4c7078e137c0138657000e347c382848f0cca0174080941305ae18ca02ec4c7078e137c0138657037602ec0038d1f02d6032c067802b27b6171c02e81ed04f60664289801503b602120ddc0071a3e1994021885b19fe413a0dacb690b3a2d620d8c015068e09da0d5c48f078e347c26f843d0a12001c0284183861a1a720bdc08306aa056e0aa81828147123c9cf8a7c810b179c98b804725e64ac496a40479c063c3c0908ec0804f011c013407f9596034c4ea4033878e3c641ff8e411cba10a420e80331bce3c6c13e94b0804f137c01384d709ba472c003802709ae137426380c70212073c03f8653010a17c420493171e51021624782e480ff001c01384d7098e0f1c0d58665018e073c26e8109091e347c1c2944900fe33fc042815b1c8210740bd82e5014505ee117907d0bd64c5c08085cf04763c82051d3490bce4c5c79880a31e11056e0038665070a014402190cd1522216c0d291ac810b0f1c67f80070cca0e142478d1f08fa02ec15d80430bca2a4442d806102b501fe003802709ae131c1e380c709ba042468f807f209e02ea03fc4dd000e06c2013c1ab098e0f1c08a802708fa0f2c05d807f0cca347c247838525c603840bd88d900464334540822b034a17c462790f3062d01fe26e84c709ae04540138373064e00dc216843724c603b42858c8123363222013c4dd09ae01241e381ab000e131c1ff868900fe199468f848f05d24cc406780e1010a485c01181bb1d6e009c260407f89ae13743448049078e06ac26380370a5e0c9c0ef807f03d6236410384a528e6121431186290c5a08ac0c2820d0bce0c7420e81b4841b164c98b8eab1e6a142c08e8c2325123222103c4d709ba1a24263852f064e06ac01b81df03d601fc0708187004619cc1d1846f0e121e4c28c82470bda398c6dd41eb8356137493192750bce4c5c0c3820683bf137401b81ab078e114c8fd911124c652248e7804d0a31077605d8688836346a426e84d7078e347c067848f0122069c26e81dd03621d3485491b68363137481882e314d610920d5c00709ba19b42e385cb0b86135c00a81ab019e06c426f8049098e031c0dd83ff03be285410188ed051a2aac2a8850f036642a44c5874d0f564bcc90485b901da1734329822f130e164a0efc007018e009c02441dd83e253848db4027819e1b3c818874d004e32ac6408a7f249a2eea013c0cf0d9e1cb4353872b0eea13dc16384ed03ba2a0c6428bbf04b635f40d990e908c6009c09341dd819e1b3c3928fcd0602012ca158a670f2e) (q (ReplayFast.packedGroup 6 0x2b60038228813f001c04f408789220ec202fc0cb051a02b402f8203007211fc043405f80be02b633280cb051a09a4056803881cf0a34065c0910071031e1959261013e0122056c173217a01d2048c0110196000a03ec74d03fe0daa01cc07d012208f42e180e70072001c0818919021e03dc15380ac812302440288012812301f401c9327012101f603e80ef000e143401b8039018e170c07b81039232043c15d835e818f143401b81030092039c028825d0376549c3818007018e0992081c4db00710246048823c81df478c00940e7898a00e204dc1dd013639b41358e70813703bc137407d8022000c0f4807d0b42004a03ec07d03d200e4993809107a6080411e850d006e347c2fa8015019e154c0038637051901f601c85cb00fa00dc286809b047a17c4306409b8022039c001407d80720044001807d0136039c0dd409b8b961a0c23f932a80fb01f400a40918022026c00140398022000c01c8091034e026e8f180e6812300e4600801502ca511403ec56b1c6607a201cc01302ca00440018c01091e001c144809b00fa040c084809103e249b42d087ad03d2194c81a8039066e069ca8a801480730a1401c931a8213004c04d807d002205a2081c013013601f4600801100060844081409b800e0a240b28c01091e01443218187034e042400a81f10122058c14285b12a3a07a40b6809a80fb01f40e340a18a1e08f203ec50f00f9026e6008011000606ac8f180130482001c04d85350a16172c0d7827b0a6200e42d085ab03d209f415d80a1042201f4922942103da4d3407e4211866208bc32991610929083e7c18ef309fa3e12094c1290005083628581ea840b4c3c252402b8b4200aa0eecf3d1cca09b47a040998c9202620e6c27b20a505960da850f0321058e0b18165007e0d540ee9053039a012404f820506ea2e4a102d44925dd07760b193371801059634282bd0f6901d6118801500261714076807482af055c01b41038b4207a2076c08300c60d7418c81b10406096c24d858104ae0a9c0d487d90e7e059204ac50b076600dc24791d280eb058c0318551037a08ac12c8033058e146c320825701fa356c3ed8255090a35441704015802a02541ae8075042e001c10288ec812b01d410b82390a1e083c00388ed09b653440244015812a08e40088003002a0854065c5ab1336004a04ac1dd00ea085c00a8215055a143c10784db0092001c8bf88ec802b005404a8015047201d42e1850d006e040c07b401583ba03b49928013002a00dc285820f098a0834320851f0cf21f6400390310c2d00560ee848f264a004c03a821701da00448a78003000e23b40f8926d21de353c3a0874f0e4a0524065951f0a1203842d08211086a008c0f485610425004e00a801281470054051407f802a01fa039c01500e5051e00a8146809300540244291802a0cd2055c0150155069e00a81a6821b005408640ad802a02b2050c01501410a3e00a92f2851700549464289802a46a2048c01501210a1600a91b684ff0054a484265802a099213ec015220109ee00a83a484f300547c34277802a4b5a138c01525a9097e00a881c84bb005461e425b802a2b2a12cc0151745090e00a8bbe848300544f7423d802a281a11cc015140508ae00a8aaa844f005454c4217802a2eea10ac0151955084600a8b66841f0054640420d802a30ea103c0151629080600a8a8283d7005453341df802a28da0eec01514fd076e00a8a8683ab005464241c7802a2d3a0dec015178506ee00a8cb0836b005464441b1802a2c120d5c0151369064600a8a088303005452a4173802a2852076c015195d026e00a898a80fb00544d04075802a01f401b8075013501f6076807580fa01d2076c015133a01d4332838680eb00546578a7f000e23b40b9801303e201d404a90ef0e4a03b401b84c52a3e0e645b340ed802a01d404d4095802a267203ac015012a32ac34280751902170c0c04075802a0254655800711da29fc0b9801303e2072c8778075054e544c0e58b92812b00540b980130b3a03b400a800711da29fc0b9801303e202540e581c7190206445b38d4f065608bc08a850b029212342d38037229e142485f84350425025600a800711da29fc0b9801303e202540c88b67065643bc03a82a72715064600a8c81000e23b453f8173002607c4657850b006e061e4be90ee812b00541ab815d000e23b453f8173002607c41638caf0a621a1c1f790ef1a9e1ccc3ec872500ea351c15390b504020cac0248b67012a13cc8104173933605ca0c0c2cf00bd05ce0b9801509b626720b9c0151406001c47682c7195e012406982df0e4a14344ce8037098a547c0638b6682e31684001415b802a2a0c53f85d1150d04be00a8b05025e0a320a8c505006d04869578036820f123c01b410199e2069423d8a4c81974d9c1b581490352032a06dcd1f006d03361e786328177140c01b408ba19a00da033ccf1034a06740b8808b1499004e64e80cd01b6019c0ad8b59175a072c1ab80bb058e0fbc39984db0092004c2628c2c80cf02ec16c810113f2012406986cf0e4a036c5d680cd193a143401b84c52a3e019c5ac410189b6033206dc0bb01b600dc1b28c9d058e041c6168aa90c8219e43ec873f02020d2a083c0db098a473a066d1cf019a109206dc0cd13f2036c63980bb29a2041a06dc3ab019b) (ReplayFast.packedGroup 6 0x11c14782c705be1cac39287751f9a1c8c2db867508c213e4288405b825e056c0f8805a80cf0d5c0e2810100cd01f603e84d9057e17bc2fa85c709b2026c62d80388137189c8518d9480fb136403e402f92a623544aa895b005e23f203fc07f1d3a4a6c74f81a72902373203fc16d07f63a7a03bc5cd1a1901b68ad905e80b70054097827302b5013648c80cf09b2013426b803909b24c340e5835709b61e340c5819b028d013603b84d9019e1a1c19f806d0a960cac02680f100a21292026c06d09b2033c19f804909ae001c262807f094a188c314862d0c62041ca0780c904f2016c04d8245047e15c42cb804d0025032625286870a9618a498684491fb101fe036868709b2152c065803880b701fc28f805a8137053c04d8dd9023a37ca04dc0cf0376048c08f406d834601b2040c0811e5a069c6f84081838e06ac6f6406d819e0cfc26c80490a7a135c262806d094a188c3148631281e026c04080c9023e06bc0ee8dec8193048c08e8dd303ba375204dc4d7019e01b4252862d067e136400382450f1a4c3413c8571011f045c009406d819e0cfc26c84d700da1e34986803880db0cfc26c804900c201b436d811d0dad02360d581c7027501de0e580608037154400d832b044d018626c803880b706c4069819080633b3408e8f1c80433e9427e8ef880070f4c02884d900c21384001924f0445000e001808d00a1000e03083d5000600844c38447217e054c0c680e28043014403083d501921384001864b010a13642bb85910b2e0084003925100b640a408485f309ba13243008237004610e413380090946274c1a980bb088e035c0a9803111a6370c0d3809a80630d8c012820f011e00c403b80d59c32069c7d8407782ba189406a84fd1eee39d414d807680633b9c7758e59053600c2047ce7d1d523a9475382211d05016e26e8482804300840f181e103b2016c80e808e8193000c028864b091a3f1c9d9922080c3004403040af88720022046c4c92765018602880030c96369c030408589c20ac2030c05109b20184241407b9306045c1fc4061893e10e4030814d033e02ea030c3d5010a000c028864b09924ecc0b0800709c248840cd90fb09b20ac419684a3093e17cc2238577033a0f0469a8023015e03249a1835f04d2457415d8061022202346928ffb053a0acc38f871d2156430482b807b1cd502360ac8e6f1e22398474c408580a2000c26484d90df6138415884392766058419680070946127c22383d50aee1e2c0428d35011a17cc1af826906c60aec143820f046e349408880551ff60a7415980770e3639d46a58e76822337f40d38f5e811b060c75b8a8102220c52042cdbf034e3712028c3d3002601440088085000e0a3400983b3011a0a2c089c2c71a460052046c08d09b6111c22283c1011a000c15881130ac208b40fd824f22360d1c26293188227111c2228085000e004c14683b3058e005469181ed052e0d7401c408d8472021601c83d50846000c042822d022619441e0808c8227000c042822d045e001c0a084cb088e012415881090046044c07081530d6a06240df8347188905060018085045a08bc2118007011a04269d68ee1032e111c832408d804611fc22392c909d502162118003010a188c316848d24f102169928423000602141cf93b31fea018c265843908fe111c15884e5027a093404692110bb232e42b089870226054c18a4085a64a004c00380030766165400a85cd0c0217f486e945d088e128c04282b10282051426d8189049604240f68d390a161e943978274810b004c00a8551076602149b586351a721e747e687670b7219dc13842178292053203ec0110429000e0018011042d000e11e847d047a19f4264809304aa0c04114846b0766001c27082b104da099413d8003125a256c01e890d128e0b1428d8307248a3a2410e8e688007000c57882031586095c0aa80ff13321f6a001c647058a000c0198c1b185e06cc398857b24f9000e0aa8003175e397c63a400381fe0b141378b9b110244d4683807d13321cdc818874f0ed602dc1b58123000509ee1128c9118da2ba44a9826f8a360b1407f876884cb05c412ec22506022d2c12e8bb712c2397c63e425d84ba2e741018949226a03fc4f487a128ba12ea12ec51b04ba0bf429d87951f9a408212ec51b28ba095c3ec87df20621e2429d810b058a4dbc8be88d684ab0954132826f07a62d5c015825c84df08a427084c9000e137482483330cce0f4c0274265a31a099427082b104db0d0444a426584520974270826d0992024c1328b0f16b62cbc1cb88fc84cb099412e426d81262d1c132c47d02e1097612a822904ba2d245af8b630cfa1324112851b08d6138447f80ad162252843ca879b1f9a1d4c675836d088a0b2a12ec2550452138419782b109ba463463c895d176609840d986db07a60eda12ac5f3047b08a411cc011090508a60088228846323f40b888fe8453136410b41398272405a10bc3d3042b07a40b880128427041c05d4003882a000a108c3dd000507fe1ef800283bb100400141c7880e000a0ddc405000506be20780028357104c00141a78816000a0c3c40d000505b6201800282d31044001416588e2000a0aac3e3000500de2838036829b142401b410982aa00da081c435006d03de332803681df024c0a640e580220392065c1cb0789)))) (q (q (ReplayFast.packedGroup 6 0xd0402b405fa4ea003c67090bf03c6479a02bc01309ba36642709481088a003c94d8057008f014402340579c16000c028404d994e2ecc1cb8224809325244b0851b044900ee01d92bd12a100ee28f803a808f06ac7ce404182da05a4705403b8a2e24aa01cc00f01dd004e01c899b0025006607b945c802b353c04f81490fb6021a009c039002600ec00c4013802a010401d8013001e001c0d8825b051e039c3208c972229010601d8047000e010400781b104b6080c14782570a361f643ed873f0f0a3fb41a5404780be3ff4052403b80ae011c024803b05b2004400a806d00ea0132036c01300da5004106406d858e1544007810723a60ecc124825f030207ac04d8d230c82025c2c080fd1ab607bc0f980a90916122408b817f0e3a0c7a02bc04900760044009800f036a005418c806d03b50126024807300ae076a039c0490076003c02b8181012e0a9c08780910401015e00981f1011d012618c803b82ba0104023800f006606f402b804900761e0c4e080f7039a0136048804c8093015c02382c7037a003c01980110082004c0ef84db03e2012416e87250e52351c3c0944f1382081c07b8107229e01cc1d984a501c2085475b8023002a040c10b835080e7011c03981de80af011c16381bd001e00cc00880410026096428d805703be07c416e872b0e4a142c3b78781020e354c92591d280af011c00781bd00660b64020803b0f06270404e40418072010402b80950b960b64076804704b2142c04ec0f7266201d434440958072015c0208047012a0c640de4095812a00e402b8041008e003c01d83190fb200cc3208678812b015c023803900820f6c0078513002203a4024809d00760c648a787330066513c28f8155040e04840f490bf01290276023800f020e147c18c8032812b03dc32992dd0c660f0408181f4811f4b7c00a405780ae0044020801303e205b408940878c8219e4289851f0115015e023803900820574009800f03be06040ed808f03d6136c0248011012e190402b81ff0422025433c86770a26147c14f808b0292353c9bc93ed03de07cc0548086812f39fc07a85130a3e052404540958fb21f84818873f0ea643bc36787cf06d607bc01a80d105360a0a047c0570b02126c12b80fd072e02a43ec90310e7e43bc3679367006a02cc00880d903fe1b4c9c140418082001c02f81728083001c009808f0362039c00a8c970081023e0d880470456003c12d801300ae080c28585810936095c00880a905521f640ff8211020a1eac15a842f012d01b604a8248808f011c03680a10a160754048808e80db004401c8107001e474c1d98007014e027405083d30026005404882010e060a2c03640a782f600e2051c6fb1f49027604e822f001e2be408a40a1813a511400985c30146343400a85cd014201040da40a382c607ac2e180a18072142c07b875e813f041c936409d813a360c00780ef04290276023809d09be03741f6409d801e05aa04dc1eb0a36060204bd4f10029023e2868240810f03440e4407d8a16036a03bc4a5019a038483880970bb1019e2508175004202ea031c71109061132028c1a7038e383200dc1dd035e382a00cc00700bd003e04784c909961314007801b00c6058c00c401b80ce023c2e184c90996012404380130022014401f8173013e01dc00d801480a313242658087002208543288013001e12341a383631b1604f47a185691f12014403e81ab038e381c20d8f8a80cf023c26484cb009213140438011042a1944009800f091a019c031914f01360d1c1b18d8b027a3d0c0f894db03b607ac0ef821d036602ac16286430e61026e2e1875f01ee01ac05882bf0186067415b81a50d61023e2648087011e12340098011022e001c145828d24da1d04100800f0e06417c00a408f898a13240438013002209fc08b80630141011e26d804680fb003c264834700f9021e4cd806680fb0d8c7c7406f9c5213f4715400f899201bc00780f30071003e037800f07b241ea037c00f1fd601bc070803880df132c0078007133603e2030cf971c1a06ec7ce400f800e1324262801300c2033c01c8015001e01bc26580490caa123403e808f03e249b43a0876480fb004c00a8551040601f40f4850b01ee021a047c1eb2806077a043c01101e6033c4c3822f25ba023c04387ad0206403c0c7408f802203cc4c392dd010e0d9c075407d802a05cc13b81b1021a1522037c32b0072131c1ab8061261e04fc9ac8039098e018410a848d01e6038409f92770bda0c3a030c4c900720184264848d094a0ecc262806f0026080c039c1f1022501be264848d094a131c8a792750caa4b3c28580f7042a431c0ab849880c31324007817300ce018426281eb091a132c02484c7229e49d4967850b018e03dc0ef81b326f2052424c8a810429019e264803880c3018400984c7022d0186262848d03aa018424c84c70072142c8a78ce101ee3adc10a40618292003c1008013091a001c146828b24da1d041a88014804300847d1404d800e090c18c828c808f0184023804d149a0d5c0e584d90d0e019c039847b014e2f6c2fc808e80cf0134a23405ba67204fa026c047071e0182023c4c509b200e40e2807d05720afc153800709b20124026853102ba0d5c00a85ed04c6019c195823b048e0a4404e859500de0be400980a30aa200441fa839300b6) (q (ReplayFast.packedGroup 6 0x4408e807e80d73b2c0358f1a8107003c016801107f6008404981870105024e00881c681073b2c7ca8f1b094601ae08e8e9e808300446da84a3200a01040c38020808300446da84a3200a003c0168a6d0081019e0088067005a024c041806b02e22d6a041c011014a00b40418066814b0044033810301a605c461740938022019c048817112b5020e0e0914680d7129c0aa80ff00d5019e0088067005a02444b0406780ce00b40478b630106003c11240839cbe0032033c067001e00ca033c06701220292033c093005a03fc253806700220554035c3fb1d9500b6008802c80c30b149228e890cf60c1a016c0d1013e19bc047802d00d6020c0308dcb0946434a030c08f00c101ae08884830122034404f866d0222471c03580b101a2027c336800704a2094c116821a805b00b4068809f0cda044404780b3022f120c01040eb81d603a207cc16d1e3102ce0b2800f012202b407c81c703563c6c6f3878d096501860888482805b02440478011001a001c1018127005a04ac08b8061016504ae008808f025500b60478011024e00b4095c117168d00b60478011024e00b408b8946805b023c008800d024e001c101800f005a1bec09580ff00da3b3a095c117183500b632182c5019e003c06d802d025603fc08e8033026607b4398821d29b104ae7658003038e0082093c00f011e04445a6894d184203fc0608ec6824b00341dc85d328cd00fe01f8c7881873e54a408e0a807f00fc4ae407580ea030a036c5150a3e0032026c06d1c42069c7dc403f807e0132042c03f04b9004e0428012808b0114009411f8296004a08dc03f0791045601f835282270efc009411182c2004a03cc03f00f1043e01f8526821700fc085410d807e075a084cd8d002504161bd8012820740a40094101807e260a07ed455002503e601f83f881eb504400940efa092004a076c03f146503ae01f939c81d300fc46340e7807e241a06fcd350025037633f801281b3197c00940d78cba004a069c64d002503463258012819b19f400940cb807e263a064c03f1751031e01f89b6806700fc01940c3807e25e2060c03f06c502f601f8baa816700fc5cd40b1807e0b02056c03f039d02ae01f890c814f00fc48540a5807e245a051c03f1771028601f890e813f198c009409d807e28c204dc03f1195026601f8b0c812700fc58b407b807e2f02033c03f176d019601f8ba480c7198400940618c8604e2018cc2f0a2e306a010c01309ba004c27080130062003c26c802100c601847ce948100a1018e009803f09b200c4325816100c6198c1e9802d1f3a01443c6870f038601ec78e40638026136400780310043036c010803b014500c60098031001e128c03087110c96228c33140618026003c38884d900421a542bc8fa480633e740b684a31f2d0086018801100c63b7400780210e22128c03040218026136401f80211e3a018c0188edd0236073c0cc806680c700840ca8f1c804300440188e0d0246019475084a300d2068c25f87110336008404540318026137408d8063012600c499c8ea08127004c2648013007e046c0cd809300c63c746c884d909ba1e349d083b7031246341bd83f903820bf2049c01309ba4ce2031c1971f1d00b60078d5e803300340d9850b020e143c2f9811b1a2a0f4c2e38063007e171c1e9815f13360c6c82280c1017a073c4d18621195a04a2006c03f00262e94006867d012631d40b88c7d0c964124003922d19062d4410189510aa20b140078c2501fe1b844f8802d013229a42438018801b001c643800d022e31d2006c00d0406321c1e981fd01360d845348571190607b4139409b807e2e94156855b14d1003601f89f1174a024401f81cf007e004c03a800f118e026c2cc80d30a1e309463e8c87013a1cb481886a70e9a049c09290a9001a03fc5348b510fa204da04ec0d3016d026e01f88c700ea003c2bb809f013a026a04fc00f01bd02760aa850f1849026e04d81c112d5026e0098f1b038230fc643833328662daa04ac013007e0a02048c4e10025023e26c801280eb004c26c812c80af0ccc00940438c7e1904112403f80260d0403a800300ea0f4c0478013015a137401f925100ea128c02b84e109b2003c03f804301a604b2047c0b1002601d41e984e109ba4944047895702e22572047c1170c31005e00e801705dd01d6009805709ba00fc270832f068249446d386230c4201d404780910b6a15b4252836f0e0a0bb2048c0131b4e188c26e84e101224ce425240918026369c31184a5002602441b88da7065e01d430f834124a2015c26e803f09c21a0438282ef0bf20dba048c013011e01d46d386210c4649441a0832f00ae137401f84e10d020e2c33884a50ada1c141b782ee811f004c6d386230682494426e84d9001e0fec04782bf09061b14034408f8026369c311925106820cbc26e86c515f901d600983410d0221e40cb8cba80df003c095849280af004c1a0805680db05a40b68e2480b706ac0c381c71c39012e02d804b00da05a40378dde80db3eec27e8efc809706ac0c3804a80b7016c0d581871c45016e71581691f79015e00980570d02198c31184a509ba4c3c02d8d99001e01b202dc01306ae016c69a801309ba13642414073890601b61fd806880b7004c02b84dd09c218a402d84a480af004c1ab868100ae0e8c6d340578026) (ReplayFast.packedGroup 6 0x2643b480ff0122029a018c00f0df6041c163851305b203040188641012e19e43ec87e120621d4c2928275016e0dac01a80cf01521ee42528769012200440d190eb290223ec0468ed480630044006402b804e003c04889330056233c94389308057003c047892b0a16143c07b9331116d009e00780cd004e0044047809101ea044c15d85cd00560b1489f901b118200f40f6821d12560bec126850b23a2036a015c2bb001e2cb4287852d1325009e048808f0072003c01588f7165a009c0d9931a8057023c048803f0072003c018892d183600f40d9901f24fa4084015874c8063024400780310fb200f4818917d119d00c60478091007e154416286430022003c2bb8677204208d42e685130c3a121427780bb0e2216540188d3c807f00e40078b33185224c460f9135036600f44e88133265207c407b80fd14a500ae28986430e7e4d9c7e0814909e616cc0a884850691002e00880010042174c00585db16c9002e01c80210002176c0b88b54800300040038720800300ac00580010bb60322005c0010ba6176c005400180020b14020803f200d010616285e10bc618fc2bf80430e821cfc80787350e9a341c1b586d10081010e31f85e30bc2000402a857f00863f04022826b1d11011628982c521ca3d940a4874d07c24ba4242815080870b1416e81330f4249143e487250556351c39180b9095606dc0d981d309f64392020c2c50e821d1c39f900f0dc61f843a69017016a40841b580bf06d100fe399873520621cfc3a782188003176c2e985cd0002002c05e80f50139002e01c80a280030b142e985e30c7e00fc0298001001602249cd87a10e6a07dc3a786ff07e20da201fc5d3058a17842f1803f0af6401a01fc7350e9e0dac0988368807b0b143ec87db0fc240c439a875305be4d5c683400580de001201bc0d9000900c611d8004805b018c0024019800a050c00c8094804b00940c3816d1f5d00967d581c71f510066047800f0031006e0e381a71c55006600280110286018c068801b0b8606640128193011600b43c68019030a10f4192402d800a015c003845508a610b402c927505ea1e4c38b816d0dd50096002801b0332015c0cb85c300c6001c0688ee1275a127c9eb80df02f242e400184508037004413080d1032e17b40cc802500321c04016810700ed0066002814303261e3400d8018805b001402b80070e02113c17a8058804b00140a181990bda015c0cb801104c2018c0ca800723c603440d484a30e1e3b84659849f07aa4cc49eb920700f204f40f3805f0162038c090814900da00b42858e2d004a398c532402d818200f46b99379013500a66a782028043015c002401f843e0a7c460401d8a9e00740f781f30152007c0f882c50c86008402a939b11821ccc2e983e10566423429a84ef0d3d0086054801d058a05bc0bb905b0dee14d43ec87db037240c439a89f4803f0b1432184690a3a44fc3ec87db20620f8439a90171a0e04740e886f5037100762a782c50c86491481083070ed2356c9fd81ef03e207cc3ec821f015240c480b86d103a21c7c181401980b60132002c08f0022001200bc033021a039c3074005802e02440078005000e0074082804e802f003c0488011003a005c2b2801900090076002866700890066003804e802f005c01c801d002200640b281168033004400e8019002e00e4010801f00f6329c0d9815507f60f4c78d8041015a34fc50e401f8022006400b8039003e055401f401f8032007428d8011002e00e400f40218022007400c8017007225744b581550a36007e1fd83d31f3e1bec06d930f00e500760088017007200142f3812501de19b44f28fa1034e071c0b68e110042004c7cd4019802e00e41128019184200440e040198066007449b8039187e001418080110031007611280330072010c008801d0366007c61c85db24fd007e0b285d3004209842f78f20803b00441128039038224ca00bc011000a001c00e8017009e364c0368030802f00140038016803b001400386fb002f03dc0274005802202440028111007200b4003810301a6520c08c801705762bf2002c00f0122001200dc7111966012c01b4005805a046400f81a301e2066c014866d000a17b485c801b0b2a0fd465991030899006e0168119003e00a406281a125de03c406b8633000a037402385870022120c00d4005805a046400f801d0052035c0d092ef018a06549ca8047046617bc91b8004805300b408c801f003a06540d09395008e027c06882330bde0ff4002c0051f26381c74d8f8b1e2e119c1528029024601c2023c00f005a0044a414041890601a2016c011005a0104084866d23c10106048802d0092082c01c80610081006e02880210036011c06140619a7e0126016811f009201848d98575012208cca6c40618b8e00b2024d3db005901060588afc805b001c0488041007a003c033808f005a24b447e80ab128e146c030402d800e0244020803d0022003c033802d011e08c40b880a100920182020c011001e00b4020819707f601ac03f84a3026a01a203fc0210022311438781871f1101ae048808f032e001c00884830b86033408183a30c46059c08780e5188901060488011001e00b402083fb01064744158806b01f2003c0168091002201041fd808323a201ac158807f02da3b2203fc00f0122010404191d1005a))) (q (ReplayFast.packedGroup 4 0xb407080f32662008c0f192210be207e408580ed03c900360678039001e001c0008531018200b41d487251f9a003407080f32662008c0f192210be200bc0fc808511fd003629880e904ae005a005c091000214c4007800d0df6041c00e800f006e003400085310df603dc00d80c1010214e4005401b800e0a82006c01b00190076a408204801b024400080c1001a5204012400d801a020200dc037001e001c388811505410036005853700363ec2005cfaf034e385a000c001011e0032000c00f000e002c01980390002023c612802704050006007800b044a023c0038033165a3094101948d1836495c00080fb1a8649fc6eb801f0fc2149400e400d801e002c0198c25165a495c0038203005a3084006802b007a200460f400d984230945968033044a416c048803d1255002e008800b011e03040078007001a080c01b80030052033c06d86fb00da3eb40b68d9f05423ec2014d3ed0d9e05243928fcd010d002e0478029000e066400582028053023c20c808f0062002e16380c1012200440068641006a025c0058641090e01b46ad8fb70cf2071ca4787da80170a9c008800d05b2022c0a4802926f24d9c3a087470e6a1f8433b86790b9a11a400585e504124d3c2fb8b4c806b026405395231ae2022c8a687328063144c163803100ca) (q (ReplayFast.packedGroup 3 0x3dc045821302ea05e421f80da800f03547d8870f02da3eb2002c0010006003c0cc81a900662ce44dd81490a16022a001c0110002002c0018013261e01f2001c00b000600240058091006e03040078007000a00346cf801b01a900360008531001e00ec00680ea800b003c00580070012024400080c1036606b40198015001a001428a805c802b031ca2b80ca800f00dc00381290db60a82006c02d01ee022c10980db02fa4aa2004c00f000214c400586fb020e02bc01b800701ee0a841028129094a002417a84830072068c2358091018200340d98033002e03a40808075023600542b48ed2802f033c00085310182) (ReplayFast.packedGroup 1 0x42003c0608001000600640cc801107f6001400385170326022a002c003000214c404880ad001e066400c80c1005a0fec00280070a2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35870 : (runProg 6 (evenMask 217) (s35870,get4 s35870 0) p35870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h46 h52 h64 h79 h84 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s35870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4103,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z895,(R Z5050 u127 127),Z895,Z895⟩,⟨Z1819,(R Z5702 u117 117),Z1819,Z1819⟩,⟨Z2914,(R Z6820 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u102 Z292 102),Z4649,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1110,(R (R Z5309 u117 117) u127 127),Z1110,Z1110⟩,⟨Z2073,(R Z5848 u117 117),Z2073,Z2073⟩,⟨(R u126 Z3303 126),(R Z7058 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4809 u117 117),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1341,Z5415,Z1341,Z1341⟩,⟨Z2339,Z6192,Z2339,Z2339⟩,⟨Z3498,Z7411,Z3498,Z3498⟩⟩,⟨⟨Z689,Z4945,Z689,Z689⟩,⟨Z1650,Z5617,Z1650,Z1650⟩,⟨Z2632,Z6508,Z2632,Z2632⟩,⟨Z3716,(R Z7690 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4251 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5217,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1853 108),Z5799,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2955 121),Z6858,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4699,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5344,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5864 u117 117),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3328,(R Z7132 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z551,(R Z4845 u117 117),Z551,Z551⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨Z2415,Z6264,Z2415,Z2415⟩,⟨Z3548,(R Z7452 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4964,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1692 65),Z5635,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2669 52),(R Z6600 u31 31),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3778,(R Z7753 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4343,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),Z5252,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1957 102),(R Z5816 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3030 57),Z6893,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4747 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5383,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u108 Z2225 108),Z5988,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3380,Z7237,Z3380,Z3380⟩⟩,⟨⟨(R u108 Z590 108),Z4880,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1438 84),Z5485,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2487 108),Z6340,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3593,Z7515,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z788 79),Z4997,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5651 u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u126 Z2809 126),Z6716,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4503,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5292,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5832 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u108 Z3116 108),Z6939,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u106 Z473 106),Z4786,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5399 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6060,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3433,(R Z7297 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z654,(R Z4897 u127 127),Z654,Z654⟩,⟨(R u79 Z1585 79),Z5501,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u121 Z2548 121),Z6428,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7604 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),Z5033,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R Z5686 u127 127),Z1771,Z1771⟩,⟨Z2842,Z6780,Z2842,Z2842⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4115,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R Z5056 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1825,(R Z5706 u127 127),Z1825,Z1825⟩,⟨(R Z2926 u116 116),(R Z6840 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4663,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1118,Z5315,Z1118,Z1118⟩,⟨(R u57 Z2097 57),(R Z5852 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3315 u127 127),(R Z7073 u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u79 Z520 79),Z4830,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5434,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2346 u110 110),Z6208,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3505,Z7422,Z3505,Z3505⟩⟩,⟨⟨(R Z700 u110 110),Z4949,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1654,(R Z5621 u117 117),Z1654,Z1654⟩,⟨Z2656,Z6532,Z2656,Z2656⟩,⟨Z3739,(R (R Z7733 u28 28) u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4279,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5221 u127 127),Z943,Z943⟩,⟨(R u108 Z1862 108),(R Z5803 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2959 121),Z6869,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4715 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,(R Z5348 u117 117),Z1184,Z1184⟩,⟨Z2200,(R Z5868 u127 127),Z2200,Z2200⟩,⟨Z3339,(R Z7142 u31 31),Z3339,Z3339⟩⟩,⟨⟨Z574,Z4868,Z574,Z574⟩,⟨Z1424,(R Z5453 u127 127),Z1424,Z1424⟩,⟨(R u79 Z2431 79),Z6284,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3566,(R Z7460 u31 31),Z3566,Z3566⟩⟩,⟨⟨Z758,Z4983,Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5639 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2677 52),Z6628,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3801,(R Z7769 u31 31),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4435,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R Z5257 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1966 102),Z5820,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4768,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5387,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6004,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3386,(R Z7249 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z599,Z4884,Z599,Z599⟩,⟨(R u29 Z1464 29),Z5489,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2500,Z6360,Z2500,Z2500⟩,⟨Z3613,(R Z7538 u31 31),Z3613,Z3613⟩⟩,⟨⟨Z797,Z5021,Z797,Z797⟩,⟨(R u102 Z1750 102),Z5674,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 Z2816 126),Z6732,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4603,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1076,(R Z5297 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5836 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),(R Z6972 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u106 Z479 106),Z4793,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1317,Z5403,Z1317,Z1317⟩,⟨(R u108 Z2288 108),Z6092,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3445,(R Z7322 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u46 Z661 46),Z4901,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5506,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u52 Z2576 52),Z6452,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3651,(R (R Z7643 u28 28) u31 31),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),Z5037,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5690,Z1788,Z1788⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6784 u31 31),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4203,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),Z5201,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 Z1834 52),Z5791,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2930 u116 116),(R Z6847 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4675,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1124,Z5321,Z1124,Z1124⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5856 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3320,Z7083,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z531 79),(R Z4834 u117 117),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1372,Z5438,Z1372,Z1372⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6232,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3522,(R Z7435 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R Z704 u110 110),Z4954,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1658,Z5625,Z1658,Z1658⟩,⟨(R Z2660 u116 116),(R Z6552 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3754,(R (R Z7738 u28 28) u31 31),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4291,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z5241,Z958,Z958⟩,⟨(R Z1895 u38 38),(R Z5807 u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2963 121),Z6885,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4731 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5356,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u44 44),(R Z5872 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3353,Z7194,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z581 108),(R Z4872 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1428 84),Z5476,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,Z6304,Z2454,Z2454⟩,⟨Z3572,Z7473,Z3572,Z3572⟩⟩,⟨⟨Z775,(R Z4987 u117 117),Z775,Z775⟩,⟨Z1706,(R Z5643 u117 117),Z1706,Z1706⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6652,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3809,(R Z7779 u31 31),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4451,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5280,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5824 u117 117),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z3058 121),Z6906,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z443,Z4776,Z443,Z443⟩,⟨(R u121 Z1271 121),Z5391,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2275 108),Z6028,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3413,(R Z7256 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z621 u15 15),(R Z4888 u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5493 u127 127),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6392,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R (R Z7588 u28 28) u31 31),Z3617,Z3617⟩⟩,⟨⟨Z811,(R Z5025 u117 117),Z811,Z811⟩,⟨Z1754,Z5678,Z1754,Z1754⟩,⟨Z2827,(R Z6754 u28 28),Z2827,Z2827⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4619 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨Z2047,Z5840,Z2047,Z2047⟩,⟨(R u126 Z3208 126),Z6985,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z483,Z4797,Z483,Z483⟩,⟨Z1326,(R Z5407 u127 127),Z1326,Z1326⟩,⟨(R u46 Z2297 46),(R Z6136 u31 31),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3469,Z7342,Z3469,Z3469⟩⟩,⟨⟨(R u46 Z670 46),Z4928,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1634,Z5590,Z1634,Z1634⟩,⟨(R (R Z2610 u116 116) u122 122),Z6468,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3665,(R Z7649 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z882,(R Z5041 u127 127),Z882,Z882⟩,⟨Z1799,(R Z5694 u117 117),Z1799,Z1799⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6788,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5213,Z910,Z910⟩,⟨(R u108 Z1846 108),(R Z5795 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2946 57),(R Z6853 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4685,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1128,Z5325,Z1128,Z1128⟩,⟨(R u121 Z2125 121),Z5860,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3324,(R Z7119 u31 31),Z3324,Z3324⟩⟩,⟨⟨(R Z543 u67 67),Z4841,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1389,Z5445,Z1389,Z1389⟩,⟨Z2406,Z6248,Z2406,Z2406⟩,⟨Z3534,(R Z7445 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4960,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u1 Z1672 1),(R Z5631 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),(R Z6576 u31 31),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,(R Z7745 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4311 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R Z5246 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1951 102),(R Z5811 u117 117),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4743,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1219 84),Z5360,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2220 108),Z5972,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3372,(R Z7205 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z586,Z4876,Z586,Z586⟩,⟨Z1433,(R Z5480 u127 127),Z1433,Z1433⟩,⟨(R u46 Z2469 46),Z6320,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3578,(R Z7502 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R Z780 u15 15),Z4993,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5647 u117 117),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6688,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3833,Z7798,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,Z4485,Z141,Z141⟩,⟨Z1027,Z5285,Z1027,Z1027⟩,⟨(R u7 Z1984 7),(R Z5828 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z6923 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R Z462 u42 42),(R Z4780 u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1288,Z5395,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6044,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3424,(R Z7264 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z638 79),Z4892,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u126 Z1544 126),Z5497,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),(R Z6412 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7592 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),Z5029,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1758 106),Z5682,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2834,Z6761,Z2834,Z2834⟩,Z3882⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4631,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5305,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2055,Z5844,Z2055,Z2055⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7021,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z487,Z4805,Z487,Z487⟩,⟨(R Z1337 u122 122),(R Z5411 u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2306,Z6176,Z2306,Z2306⟩,⟨Z3475,(R Z7357 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z681,Z4939,Z681,Z681⟩,⟨Z1640,(R Z5594 u117 117),Z1640,Z1640⟩,⟨(R u52 Z2619 52),Z6492,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3690,(R Z7655 u31 31),Z3690,Z3690⟩⟩,⟨⟨(R Z890 u20 20),Z5045,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1815 u67 67),(R Z5698 u117 117),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2888,Z6795,Z2888,Z2888⟩,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4107 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R Z5052 u117 117),Z897,Z897⟩,⟨(R u52 Z1821 52),(R Z5703 u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2920,Z6828,Z2920,Z2920⟩⟩,⟨⟨(R u102 Z293 102),Z4651,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1113,Z5310,Z1113,Z1113⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5849 u117 117) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3304 126),(R Z7059 u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z515 u15 15),Z4811,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1355,(R Z5416 u127 127),Z1355,Z1355⟩,⟨(R Z2342 u110 110),(R Z6196 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3500,Z7412,Z3500,Z3500⟩⟩,⟨⟨Z690,Z4946,Z690,Z690⟩,⟨Z1651,Z5618,Z1651,Z1651⟩,⟨Z2651,Z6512,Z2651,Z2651⟩,⟨Z3718,(R Z7699 u31 31),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4255,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z940 u20 20),(R Z5218 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1855 108),Z5800,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2956 121),Z6860,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4703,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5345,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5865 u117 117) u127 127),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3331,(R Z7134 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z557,Z4846,Z557,Z557⟩,⟨Z1421,(R Z5450 u117 117),Z1421,Z1421⟩,⟨Z2418,Z6268,Z2418,Z2418⟩,⟨Z3550,(R Z7453 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4965 u127 127),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1694 65),Z5636,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2671 52),Z6604,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3780,(R Z7754 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4347,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z5253,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1960 102),Z5817,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z3031 57),Z6894,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4748,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5384,Z1235,Z1235⟩,⟨Z2241,(R Z5992 u28 28),Z2241,Z2241⟩,⟨Z3382,(R Z7238 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u108 Z591 108),Z4881,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1439,Z5486,Z1439,Z1439⟩,⟨(R u108 Z2497 108),Z6348,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3594,(R (R Z7522 u28 28) u31 31),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z790 79),Z4999,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1744 102),(R Z5652 u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6717,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3858⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4511 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5293,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5833 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6950 u31 31),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z476 106),Z4787,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5400,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2285 108),(R Z6064 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3437,(R Z7298 u31 31),Z3437,Z3437⟩⟩,⟨⟨(R u46 Z656 46),(R Z4898 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5502 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z6432,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R Z7633 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),Z5034,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z5687,Z1773,Z1773⟩,⟨Z2843,Z6781,Z2843,Z2843⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4119 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),Z5193,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u52 Z1828 52),(R Z5707 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2927 u116 116),(R Z6841 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4665,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,Z5318,Z1119,Z1119⟩,⟨(R u57 Z2099 57),(R Z5853 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩,⟨⟨Z522,Z4831,Z522,Z522⟩,⟨(R Z1365 u28 28),Z5435,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6212,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3506,(R Z7424 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z701 u110 110),Z4950,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1655,Z5622,Z1655,Z1655⟩,⟨Z2657,(R (R Z6536 u28 28) u31 31),Z2657,Z2657⟩,⟨Z3742,(R (R Z7734 u28 28) u31 31),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4283,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z5235,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1867 u116 116),Z5804,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2960 121),Z6875,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4719 u117 117) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,Z5350,Z1196,Z1196⟩,⟨Z2202,(R Z5869 u117 117),Z2202,Z2202⟩,⟨Z3341,Z7171,Z3341,Z3341⟩⟩,⟨⟨Z575,Z4869,Z575,Z575⟩,⟨(R u84 Z1425 84),Z5473,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u79 Z2434 79),Z6292,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3568,Z7461,Z3568,Z3568⟩⟩,⟨⟨Z770,Z4984,Z770,Z770⟩,⟨(R u65 Z1701 65),Z5640,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2678 52),Z6632,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3803,(R Z7771 u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4439,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5277,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1969 102),Z5821,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4771,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5388,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6008,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3388,(R Z7250 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u29 Z605 29),(R Z4885 u117 117),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R Z5490 u117 117),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61)⟩,⟨(R Z2504 u110 110),(R Z6364 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3614,(R Z7568 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z800,Z5022,Z800,Z800⟩,⟨(R u102 Z1751 102),Z5675,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6733,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4607 u117 117),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨Z2030,(R Z5837 u127 127),Z2030,Z2030⟩,⟨(R u126 Z3199 126),(R Z6973 u31 31),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z480,Z4794,Z480,Z480⟩,⟨Z1319,(R Z5404 u117 117),Z1319,Z1319⟩,⟨(R u108 Z2293 108),Z6100,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3446,(R Z7334 u31 31),Z3446,Z3446⟩⟩,⟨⟨Z663,(R Z4902 u127 127),Z663,Z663⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5507 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6456 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3656,(R Z7644 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z859,(R Z5038 u117 117),Z859,Z859⟩,⟨Z1790,Z5691,Z1790,Z1790⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6785,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4205,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z5203,Z907,Z907⟩,⟨(R u52 Z1837 52),(R Z5792 u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2939 57),(R Z6848 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4679 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1125,Z5322,Z1125,Z1125⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5857 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3321,Z7084,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z532 79),Z4835,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1373,(R Z5439 u117 117),Z1373,Z1373⟩,⟨Z2401,Z6236,Z2401,Z2401⟩,⟨Z3527,Z7439,Z3527,Z3527⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4957,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1659,Z5626,Z1659,Z1659⟩,⟨(R Z2661 u116 116),(R Z6560 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3756,(R (R Z7740 u28 28) u31 31),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4295,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5242,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1897,Z5808,Z1897,Z1897⟩,⟨(R (R u121 Z2964 121) u122 122),Z6886,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4735,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5357,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u44 44),Z5956,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3355,Z7197,Z3355,Z3355⟩⟩,⟨⟨(R u108 Z582 108),Z4873,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1429 84),(R Z5477 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2456 46),Z6308,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3574,Z7482,Z3574,Z3574⟩⟩,⟨⟨Z777,Z4988,Z777,Z777⟩,⟨Z1712,Z5644,Z1712,Z1712⟩,⟨Z2732,Z6664,Z2732,Z2732⟩,⟨Z3823,(R Z7781 u31 31),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5281 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5825,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3059 121),(R Z6907 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z452,Z4777,Z452,Z452⟩,⟨(R u121 Z1276 121),Z5392,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2276 108),Z6032,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3415,(R Z7257 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z626 79),Z4889,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u126 Z1539 126),Z5494,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z6400,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R Z7589 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),Z5026,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5679 u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2830,Z6756,Z2830,Z2830⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4623,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5302 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2052 u38 38),Z5841,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6994 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4798 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1328,(R Z5408 u117 117),Z1328,Z1328⟩,⟨(R u46 Z2299 46),Z6160,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3470,(R Z7344 u31 31),Z3470,Z3470⟩⟩,⟨⟨(R Z673 u30 30),Z4929,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1637,Z5591,Z1637,Z1637⟩,⟨(R Z2611 u122 122),Z6472,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3666,(R Z7651 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z884,Z5042,Z884,Z884⟩,⟨Z1805,Z5695,Z1805,Z1805⟩,⟨Z2878,Z6790,Z2878,Z2878⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4235,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,Z5214,Z915,Z915⟩,⟨Z1848,Z5796,Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R Z6855 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4687,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5326 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z5861 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R (R Z7128 u28 28) u31 31),Z3325,Z3325⟩⟩,⟨⟨Z546,Z4842,Z546,Z546⟩,⟨Z1390,Z5446,Z1390,Z1390⟩,⟨Z2407,Z6252,Z2407,Z2407⟩,⟨Z3545,(R Z7446 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4961,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u1 Z1677 1),Z5632,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2665,(R Z6580 u31 31),Z2665,Z2665⟩,⟨Z3764,(R Z7747 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),Z5249,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1953 102),(R Z5812 u117 117),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z3021 57),Z6890,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4744,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1221 84),Z5361,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2222 108),Z5976,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3373,(R Z7217 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z587 108),Z4877,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1434 84),Z5481,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6324,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3579,(R Z7503 u31 31),Z3579,Z3579⟩⟩,⟨⟨(R Z783 u15 15),Z4994,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u102 Z1739 102),(R Z5648 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6708,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3835,Z7803,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z152,Z4487,Z152,Z152⟩,⟨(R u29 Z1032 29),Z5286,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1986 7),Z5829,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6925,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z467,Z4782,Z467,Z467⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5396 u127 127),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6048,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3425,Z7275,Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4893 u127 127),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u126 Z1545 126),(R Z5498 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2541 121),(R Z6416 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7594 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),Z5030,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5683 u117 117),Z1765,Z1765⟩,⟨Z2836,Z6764,Z2836,Z2836⟩,Z3883⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4635 u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1103,(R Z5306 u127 127),Z1103,Z1103⟩,⟨(R u102 Z2067 102),Z5845,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z3237 u31 31) u61 61),(R Z7043 u28 28),(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨Z493,Z4806,Z493,Z493⟩,⟨(R Z1338 u122 122),(R Z5412 u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2308,Z6180,Z2308,Z2308⟩,⟨Z3488,(R Z7364 u31 31),Z3488,Z3488⟩⟩,⟨⟨Z683,Z4940,Z683,Z683⟩,⟨Z1643,Z5595,Z1643,Z1643⟩,⟨(R u52 Z2620 52),(R Z6496 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3691,(R Z7657 u31 31),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z891 84),(R Z5046 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5699,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u52 Z2897 52),(R Z6808 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4111,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R (R Z5053 u117 117) u127 127),Z899,Z899⟩,⟨Z1822,(R (R Z5704 u117 117) u127 127),Z1822,Z1822⟩,⟨Z2924,(R Z6830 u31 31),Z2924,Z2924⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4655,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1114,(R Z5311 u127 127),Z1114,Z1114⟩,⟨Z2083,Z5850,Z2083,Z2083⟩,⟨(R u126 Z3305 126),Z7061,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z518 u15 15),Z4826,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1361,(R Z5417 u127 127),Z1361,Z1361⟩,⟨(R Z2344 u110 110),(R Z6200 u31 31),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3501,(R Z7413 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z692,Z4947,Z692,Z692⟩,⟨Z1652,Z5619,Z1652,Z1652⟩,⟨Z2652,Z6516,Z2652,Z2652⟩,⟨Z3719,(R Z7702 u31 31),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4263,Z35,Z35⟩,⟨(R Z941 u20 20),Z5219,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1857,(R Z5801 u127 127),Z1857,Z1857⟩,⟨(R u121 Z2957 121),Z6864,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4707 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5346,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5866,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3333,(R Z7138 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4847,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),Z5451,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2423 u15 15),Z6272,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3563,(R Z7455 u31 31),Z3563,Z3563⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4979,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5637 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2672 52),Z6608,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3783,(R Z7760 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4363,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R Z5254 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1962 102),Z5818,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4749,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5385,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5996 u31 31),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3384,(R Z7239 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u108 Z592 108),(R Z4882 u127 127),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u84 Z1440 84),(R Z5487 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2498 108),Z6352,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3595,(R Z7528 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z794 79),Z5000,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z1746 106),Z5672,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2813 126),Z6719,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4595,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5295,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6952,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z477,Z4790,Z477,Z477⟩,⟨Z1315,Z5401,Z1315,Z1315⟩,⟨(R u108 Z2286 108),(R Z6068 u31 31),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3441,Z7300,Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4899 u117 117),Z657,Z657⟩,⟨Z1606,(R Z5503 u117 117),Z1606,Z1606⟩,⟨Z2560,Z6440,Z2560,Z2560⟩,⟨Z3647,(R Z7634 u31 31),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),(R Z5035 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1782,Z5688,Z1782,Z1782⟩,⟨Z2848,Z6782,Z2848,Z2848⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4191,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z904 84),Z5196,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1830 52),Z5789,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2928,(R Z6843 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z306 7),Z4667,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,Z5319,Z1121,Z1121⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5854,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3318,Z7075,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z525 79),Z4832,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6216,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3517,(R Z7425 u31 31),Z3517,Z3517⟩⟩,⟨⟨(R Z702 u110 110),(R Z4951 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1656,Z5623,Z1656,Z1656⟩,⟨Z2658,(R Z6544 u28 28),Z2658,Z2658⟩,⟨Z3747,(R (R Z7735 u28 28) u31 31),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4285,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z5238,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,Z5805,Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6882,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4723,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,Z5354,Z1197,Z1197⟩,⟨Z2207,(R (R Z5870 u117 117) u127 127),Z2207,Z2207⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z579 108),Z4870,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1426,Z5474,Z1426,Z1426⟩,⟨(R u79 Z2440 79),Z6296,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3569,Z7469,Z3569,Z3569⟩⟩,⟨⟨Z771,Z4985,Z771,Z771⟩,⟨(R u65 Z1703 65),Z5641,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2680 52),Z6636,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3805,(R Z7773 u31 31),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4443,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5278,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5822 u127 127),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z3047 121),Z6903,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z436,Z4772,Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z5389 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2273 108),Z6012,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3390,(R Z7252 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u29 Z609 29),Z4886,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z5491,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨Z2507,(R Z6368 u31 31),Z2507,Z2507⟩,⟨Z3615,(R Z7578 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z803,Z5023,Z803,Z803⟩,⟨(R u106 Z1752 106),(R Z5676 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2825,(R Z6738 u28 28),Z2825,Z2825⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4611,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨Z2035,Z5838,Z2035,Z2035⟩,⟨(R u126 Z3201 126),Z6975,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4795 u117 117),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1320,Z5405,Z1320,Z1320⟩,⟨Z2295,Z6108,Z2295,Z2295⟩,⟨Z3447,Z7338,Z3447,Z3447⟩⟩,⟨⟨(R u46 Z665 46),(R Z4903 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5508 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6460 u31 31),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3661,(R Z7645 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z864,Z5039,Z864,Z864⟩,⟨Z1791,(R Z5692 u127 127),Z1791,Z1791⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6786,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4035 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4219,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,Z5206,Z908,Z908⟩,⟨(R Z1840 u44 44),Z5793,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z2941 57),(R Z6849 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z313 7),Z4681,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1126,(R Z5323 u117 117),Z1126,Z1126⟩,⟨(R u121 Z2121 121),(R Z5858 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3322,(R Z7097 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z535,Z4836,Z535,Z535⟩,⟨Z1384,Z5441,Z1384,Z1384⟩,⟨Z2402,Z6240,Z2402,Z2402⟩,⟨Z3530,Z7443,Z3530,Z3530⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4958,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1663 1),(R Z5628 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),(R Z6568 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3758,(R Z7741 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4303,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R Z5243 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1902 102),Z5809,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),Z4739,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1207 u20 20),Z5358,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2214 u44 44),Z5964,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3357,Z7203,Z3357,Z3357⟩⟩,⟨⟨Z583,Z4874,Z583,Z583⟩,⟨(R u84 Z1431 84),Z5478,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2458 46),(R Z6312 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3575,Z7487,Z3575,Z3575⟩⟩,⟨⟨Z778,Z4989,Z778,Z778⟩,⟨(R (R Z1734 u38 38) u42 42),Z5645,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2735,Z6672,Z2735,Z2735⟩,⟨Z3825,(R Z7784 u31 31),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4463,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5283,Z1023,Z1023⟩,⟨(R (R u102 Z1976 102) u110 110),Z5826,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z3060 121),Z6920,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z454,Z4778,Z454,Z454⟩,⟨(R u121 Z1277 121),(R Z5393 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2278 108),Z6036,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3417,(R Z7260 u31 31),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z629 79),(R Z4890 u117 117),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u126 Z1541 126),(R Z5495 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2524 57),Z6404,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,(R Z7590 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),Z5027,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5680,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2831,Z6757,Z2831,Z2831⟩,Z3880⟩⟩,⟨⟨⟨Z247,Z4625,Z247,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5303 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2053 u38 38),(R Z5842 u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7003 u31 31),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z485 106),Z4801,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1331,Z5409,Z1331,Z1331⟩,⟨(R u46 Z2300 46),Z6168,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3471,(R (R Z7353 u28 28) u31 31),Z3471,Z3471⟩⟩,⟨⟨Z679,Z4934,Z679,Z679⟩,⟨Z1638,Z5592,Z1638,Z1638⟩,⟨(R (R Z2612 u116 116) u122 122),Z6476,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3670,(R Z7653 u31 31),Z3670,Z3670⟩⟩,⟨⟨(R Z886 u20 20),(R Z5043 u117 117),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5696,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u52 Z2884 52),Z6792,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4245,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5215,Z917,Z917⟩,⟨(R u108 Z1849 108),Z5797,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6856,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4691 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5340,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5862 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7129 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z547,Z4843,Z547,Z547⟩,⟨Z1391,Z5447,Z1391,Z1391⟩,⟨Z2409,(R Z6256 u28 28),Z2409,Z2409⟩,⟨Z3546,(R Z7448 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4962 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1678 1),Z5633,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2667 52),(R Z6584 u31 31),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3775,(R Z7749 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4335,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),Z5250,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1954 102),Z5814,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3022 57),(R Z6891 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4745,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R Z5362 u127 127),Z1223,Z1223⟩,⟨(R u108 Z2223 108),Z5980,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩,⟨⟨(R u108 Z588 108),Z4878,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1435 84),Z5482,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2485 108),Z6328,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3589,Z7505,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z785 79),Z4995,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z1740 106),(R (R Z5649 u117 117) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6713,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3837,Z7809,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4493,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1038 29),(R Z5288 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1987 7),Z5830,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3103 108),(R Z6936 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4783 u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5397,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6052,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3427,Z7291,Z3427,Z3427⟩⟩,⟨⟨Z652,Z4895,Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z5499 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z6420,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R Z7596 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z845 65),Z5031,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1767,Z5684,Z1767,Z1767⟩,⟨Z2839,Z6771,Z2839,Z2839⟩,Z3884⟩⟩,⟨⟨⟨Z290,Z4643,Z290,Z290⟩,⟨Z1105,(R Z5307 u117 117),Z1105,Z1105⟩,⟨(R u102 Z2068 102),(R Z5846 u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 Z3301 126),(R Z7044 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z496,Z4807,Z496,Z496⟩,⟨(R Z1339 u122 122),(R Z5413 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2310,Z6184,Z2310,Z2310⟩,⟨Z3489,Z7372,Z3489,Z3489⟩⟩,⟨⟨Z684,Z4943,Z684,Z684⟩,⟨Z1646,Z5596,Z1646,Z1646⟩,⟨(R u52 Z2623 52),(R Z6500 u31 31),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3692,Z7666,Z3692,Z3692⟩⟩,⟨⟨(R u84 Z892 84),Z5048,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5700,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2912,(R Z6809 u31 31),Z2912,Z2912⟩,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4113,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z5054,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1824 52),Z5705,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2925 u116 116),(R (R Z6839 u28 28) u31 31),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4659 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1116,(R Z5312 u127 127),Z1116,Z1116⟩,⟨(R u57 Z2095 57),(R Z5851 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),(R Z7072 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u15 15),Z4829,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5431,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2345 u110 110),Z6204,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3503,Z7415,Z3503,Z3503⟩⟩,⟨⟨Z695,(R Z4948 u117 117),Z695,Z695⟩,⟨Z1653,Z5620,Z1653,Z1653⟩,⟨Z2655,Z6524,Z2655,Z2655⟩,⟨Z3722,Z7724,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4267,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5220,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z1859 108),Z5802,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2958 121),Z6866,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4711 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5347,Z1182,Z1182⟩,⟨Z2189,(R Z5867 u127 127),Z2189,Z2189⟩,⟨Z3337,(R Z7139 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4848 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1423,Z5452,Z1423,Z1423⟩,⟨(R Z2427 u15 15),Z6276,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3564,(R Z7458 u31 31),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z754 79),Z4982,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2674 52),Z6620,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3799,(R Z7767 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4367 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),Z5256,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1963 102),(R Z5819 u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3033 57),Z6896,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4750 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5386 u117 117),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6000,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3385,(R (R Z7248 u28 28) u31 31),Z3385,Z3385⟩⟩,⟨⟨Z593,Z4883,Z593,Z593⟩,⟨Z1443,Z5488,Z1443,Z1443⟩,⟨(R u108 Z2499 108),Z6356,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3596,(R Z7530 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z796,(R Z5001 u127 127),Z796,Z796⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5673,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6720,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4601,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5296,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3195 126),(R Z6961 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z478,Z4792,Z478,Z478⟩,⟨Z1316,(R Z5402 u127 127),Z1316,Z1316⟩,⟨(R u108 Z2287 108),Z6076,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3443,(R Z7311 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4900 u117 117) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z5504 u117 117),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R u52 Z2564 52),Z6448,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3649,Z7636,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),Z5036,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z5689 u117 117),Z1787,Z1787⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6783 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4195,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),Z5199,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,Z5790,Z1831,Z1831⟩,⟨(R Z2929 u116 116),(R Z6845 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4671 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1123,Z5320,Z1123,Z1123⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5855,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩,⟨⟨Z529,Z4833,Z529,Z529⟩,⟨Z1370,Z5437,Z1370,Z1370⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6224,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3519,Z7433,Z3519,Z3519⟩⟩,⟨⟨(R Z703 u110 110),Z4953,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1657,(R Z5624 u127 127),Z1657,Z1657⟩,⟨Z2659,(R Z6548 u28 28),Z2659,Z2659⟩,⟨Z3752,(R (R Z7736 u28 28) u31 31),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4287,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),Z5239,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1893 u38 38),(R Z5806 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2962 121),Z6884,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4727 u127 127),Z387,Z387⟩,⟨Z1198,Z5355,Z1198,Z1198⟩,⟨(R Z2210 u44 44),(R (R Z5871 u117 117) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3352,(R Z7192 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z580,Z4871,Z580,Z580⟩,⟨Z1427,Z5475,Z1427,Z1427⟩,⟨(R (R Z2448 u103 103) u127 127),Z6300,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3570,Z7471,Z3570,Z3570⟩⟩,⟨⟨Z774,Z4986,Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5642 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2683 52),Z6644,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3806,(R Z7777 u31 31),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z87,Z4447,Z87,Z87⟩,⟨(R (R u84 Z1020 84) u116 116),Z5279,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5823,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z3048 121),Z6905,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4775,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5390,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2274 108),Z6020,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3412,(R Z7254 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u29 Z618 29),Z4887,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z5492,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2509 57),Z6380,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7587,Z3616,Z3616⟩⟩,⟨⟨(R Z810 u72 72),Z5024,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u106 Z1753 106),Z5677,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2826,Z6743,Z2826,Z2826⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4615,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5300,Z1082,Z1082⟩,⟨Z2036,(R Z5839 u117 117),Z2036,Z2036⟩,⟨(R u126 Z3203 126),(R Z6983 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u106 Z482 106),Z4796,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1322,Z5406,Z1322,Z1322⟩,⟨(R u46 Z2296 46),Z6116,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3454,Z7340,Z3454,Z3454⟩⟩,⟨⟨(R u46 Z667 46),Z4925,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1633,Z5589,Z1633,Z1633⟩,⟨(R (R Z2608 u116 116) u122 122),Z6464,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3663,(R Z7647 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z873,Z5040,Z873,Z873⟩,⟨Z1794,Z5693,Z1794,Z1794⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6787,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4221,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5210,Z909,Z909⟩,⟨Z1845,Z5794,Z1845,Z1845⟩,⟨(R u57 Z2945 57),(R Z6851 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4683,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1127,Z5324,Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,Z7107,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z538 79),(R Z4837 u127 127),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1388,(R Z5442 u127 127),Z1388,Z1388⟩,⟨Z2404,Z6244,Z2404,Z2404⟩,⟨Z3531,(R (R Z7444 u28 28) u31 31),Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4959,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u1 Z1666 1),Z5630,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u116 116),(R Z6572 u31 31),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3762,(R Z7743 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4307,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),Z5245,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5810 u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3019 57),Z6888,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4742,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1208 u20 20),(R Z5359 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2219 108),Z5968,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,Z7204,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z585 108),(R Z4875 u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1432,Z5479,Z1432,Z1432⟩,⟨Z2463,(R Z6316 u31 31),Z2463,Z2463⟩,⟨Z3577,(R Z7491 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R Z779 u15 15),(R Z4990 u127 127),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R Z1735 u38 38),(R Z5646 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6680,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3830,(R Z7788 u31 31),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u29 Z1025 29),(R Z5284 u127 127),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u7 Z1981 7),(R Z5827 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3069 u127 127),(R Z6922 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z461,Z4779,Z461,Z461⟩,⟨(R Z1282 u93 93),Z5394,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6040,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3422,(R Z7262 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z632,Z4891,Z632,Z632⟩,⟨(R u126 Z1542 126),Z5496,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2525 57),Z6408,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3632,(R Z7591 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),(R Z5028 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1757 102),Z5681,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2833,Z6759,Z2833,Z2833⟩,Z3881⟩⟩,⟨⟨⟨Z268,Z4627,Z268,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),Z5304,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2054 u38 38),(R Z5843 u117 117),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7006 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),Z4804,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1336 u122 122),Z5410,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u46 Z2304 46),Z6172,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3472,(R Z7356 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z680,Z4935,Z680,Z680⟩,⟨Z1639,Z5593,Z1639,Z1639⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,⟨Z3689,(R Z7654 u31 31),Z3689,Z3689⟩⟩,⟨⟨(R Z887 u20 20),Z5044,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5697 u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u52 Z2885 52),Z6794,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z5216,Z935,Z935⟩,⟨Z1851,(R Z5798 u117 117),Z1851,Z1851⟩,⟨(R u121 Z2954 121),Z6857,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4695 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5343,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5863 u117 117),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3327,(R Z7130 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z548,Z4844,Z548,Z548⟩,⟨Z1392,Z5448,Z1392,Z1392⟩,⟨Z2413,(R Z6260 u31 31),Z2413,Z2413⟩,⟨Z3547,(R Z7450 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4963,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5634 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2668 52),(R Z6592 u31 31),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3776,(R Z7751 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4339,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),Z5251,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1956 102),(R Z5815 u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z3029 57),(R Z6892 u31 31),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4746,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1226 84),Z5382,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2224 108),Z5984,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3376,(R Z7228 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z589,(R Z4879 u117 117),Z589,Z589⟩,⟨(R u84 Z1437 84),Z5483,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 Z2486 108),Z6332,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3591,(R Z7513 u31 31),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z787 79),Z4996,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1741,Z5650,Z1741,Z1741⟩,⟨(R Z2745 u61 61),Z6715,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3841⟩⟩,⟨⟨⟨Z163,Z4501,Z163,Z163⟩,⟨Z1046,Z5290,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5831 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u108 Z3107 108),(R Z6937 u31 31),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z472,Z4784,Z472,Z472⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5398,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6056,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3428,Z7295,Z3428,Z3428⟩⟩,⟨⟨Z653,Z4896,Z653,Z653⟩,⟨(R Z1547 u93 93),Z5500,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2547 121),Z6424,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7598 u31 31),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),(R Z5032 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,Z5685,Z1770,Z1770⟩,⟨Z2840,Z6774,Z2840,Z2840⟩,Z3885⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4647 u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨(R u102 Z2070 102),(R Z5847 u117 117),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3302 126),Z7048,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z503,Z4808,Z503,Z503⟩,⟨(R Z1340 u122 122),(R (R Z5414 u117 117) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2321 u61 61),Z6188,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3491,(R Z7402 u31 31),Z3491,Z3491⟩⟩,⟨⟨Z686,Z4944,Z686,Z686⟩,⟨Z1649,(R Z5597 u127 127),Z1649,Z1649⟩,⟨Z2626,Z6504,Z2626,Z2626⟩,⟨Z3696,Z7672,Z3696,Z3696⟩⟩,⟨⟨(R u84 Z894 84),Z5049,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,(R Z5701 u127 127),Z1818,Z1818⟩,⟨Z2913,Z6818,Z2913,Z2913⟩,Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35870 ok35870)
