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
private def s29731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 702645113209454616) (lf 90117) (lf 90117)) (node (lf 10847144912193109417990) (lf 8855401025763917086774) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906513037) (lf 1130500274499485732) (lf 15906513037) (lf 15906513037)) (lf 2056429)) (node (node (lf 9887652990688889487364) (lf 7379472334386467536924) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 385067) (lf 1026926276613275712) (lf 385067) (lf 385067)) (node (lf 16711868617) (lf 8191075019440519381000) (lf 16711868617) (lf 16711868617)) (lf 3178789)) (node (node (lf 14429642899) (lf 85770363551772) (lf 14429642899) (lf 14429642899)) (node (lf 106115288703129) (lf 9150666042126304673878) (lf 106115288703129) (lf 106115288703129)) (node (lf 15369789603) (lf 7305631310497920057364) (lf 15369789603) (lf 15369789603)) (lf 3178845)) (node (node (lf 1319067) (lf 9150449850652492824628) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 138001058430984) (lf 1614019) (lf 1614019)) (node (lf 16108085478) (lf 8781650066171335786528) (lf 16108085478) (lf 16108085478)) (lf 1035926877187244043))) (node (node (node (lf 1597587) (lf 8486322012608304431128) (lf 1597587) (lf 1597587)) (node (lf 12416589961) (lf 8486529194683838267446) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 1130500274902138922) (lf 7449862223) (lf 7449862223)) (lf 3187075)) (node (node (lf 2214731785) (lf 8486322014807327686684) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 9150548940839411433544) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905947) (lf 8191237149027105013768) (lf 52232909905947) (lf 52232909905947)) (lf 3244337)) (node (node (lf 10268893333) (lf 819749698637578284) (lf 10268893333) (lf 10268893333)) (node (lf 12684992669) (lf 1080983764853407834) (lf 12684992669) (lf 12684992669)) (node (lf 6912794663) (lf 6493992586751244533782) (lf 6912794663) (lf 6912794663)) (lf 3539307)) (node (node (lf 10625756967207516209168) (lf 981883681927544884) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630687948871) (lf 1130514566540247052) (lf 56630687948871) (lf 56630687948871)) (node (lf 141303419117745) (lf 936849888971980842) (lf 141303419117745) (lf 141303419117745)) (lf 105560230330375))) (node (node (node (lf 11074084997) (lf 8855337958876459368472) (lf 11074084997) (lf 11074084997)) (node (lf 1409195) (lf 8043681241621995257920) (lf 1409195) (lf 1409195)) (node (lf 1761491) (lf 138003608961118) (lf 1761491) (lf 1761491)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 8043681221830785957916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 9150611991234194735176) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825498701911) (lf 7231790286609372577804) (lf 69825498701911) (lf 69825498701911)) (lf 3244351)) (node (node (lf 10404368996933625331722) (lf 8855446056262632734764) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 106115288670369) (lf 1117015860944126048) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016421) (lf 6272613645666841002010) (lf 8121016421) (lf 8121016421)) (lf 3187075)) (node (node (lf 11476967587) (lf 8855473082258443518004) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 1130500273559961622) (lf 4899528773) (lf 4899528773)) (node (lf 2056419) (lf 999913478834339920) (lf 2056419) (lf 2056419)) (lf 1117012562409111563))) (node (node (node (lf 9739988966106397196292) (lf 8486511163792654336024) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 8265123235300205346880) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672326) (lf 6493884492663606050824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277079)) (node (node (lf 12147990677) (lf 9150566931048665137180) (lf 12147990677) (lf 12147990677)) (node (lf 828762948696850582) (lf 9150566962934502342742) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321425) (lf 7305631306099873546252) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 10477894764999764770828) (lf 7379517383576880857140) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161584323) (lf 9150666050922397696102) (lf 14161584323) (lf 14161584323)) (node (lf 1974509) (lf 8781397864592202580000) (lf 1974509) (lf 1974509)) (lf 981870486713761803)) (node (node (lf 99517413499043) (lf 9150449851752004452406) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495625) (lf 1130514567479771162) (lf 13490495625) (lf 13490495625)) (lf 7986667575) (lf 1117019159478976523)))) (node (node (node (node (lf 286727) (lf 7084360455804573614104) (lf 286727) (lf 286727)) (node (lf 15503646887) (lf 8412697182392592056374) (lf 15503646887) (lf 15503646887)) (node (lf 129756332376204) (lf 1130514568150859812) (lf 129756332376204) (lf 129756332376204)) (lf 1941693)) (node (node (lf 94568470126724) (lf 8043591149838238384156) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 1035933475868033088) (lf 1450033) (lf 1450033)) (node (lf 1843353) (lf 7305649318299359805448) (lf 1843353) (lf 1843353)) (lf 3227943)) (node (node (lf 1253401) (lf 6715425585324827770924) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 8486511200076538052698) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 828753600833699860) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1826971) (lf 8412616116499787612212) (lf 1826971) (lf 1826971)) (node (lf 15369576645) (lf 1130517864806744072) (lf 15369576645) (lf 15369576645)) (node (lf 16108085478) (lf 999900283352629284) (lf 16108085478) (lf 16108085478)) (lf 864791188308672523))) (node (node (node (lf 872488965) (lf 8265006119719660945432) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 1026920779055136822) (lf 101166211170440) (lf 101166211170440)) (node (lf 12396644407632502259728) (lf 1130514568553513002) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260675)) (node (node (lf 5436088337) (lf 819740902544556060) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 8486484168583169130568) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967331868826) (lf 8191246156226359771144) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3391797)) (node (node (lf 12416393367) (lf 9150449846254446313516) (lf 12416393367) (lf 12416393367)) (node (lf 1040449) (lf 1080983765792981082) (lf 1040449) (lf 1040449)) (node (lf 127008828350631) (lf 6494019608349008805910) (lf 127008828350631) (lf 127008828350631)) (lf 3482023)) (node (node (lf 15100813469) (lf 8412724202890844700724) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768226848774) (lf 1130491477332590612) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9445818464107209818288) (lf 8781541985277836836906) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 105561572507659))) (node (node (node (lf 13221601413) (lf 8265105198911463276568) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 900825485704495168) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 1130514570432561222) (lf 14698602707) (lf 14698602707)) (lf 3293453)) (node (node (lf 10182728842672787832836) (lf 8855337961075482624028) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846777897163571364) (lf 9150620998433449492552) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364418639) (lf 8191020978444014092300) (lf 69825364418639) (lf 69825364418639)) (lf 3408193)) (node (node (lf 14698111123) (lf 1026915280154820652) (lf 14698111123) (lf 14698111123)) (node (lf 869298094524989600) (lf 1117015861346893920) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 8121016393) (lf 8781370839695903424538) (lf 8121016393) (lf 8121016393)) (lf 3383707)) (node (node (lf 12013854883) (lf 1116991671688314932) (lf 12013854883) (lf 12013854883)) (node (lf 4899528713) (lf 1130514567211335702) (lf 4899528713) (lf 4899528713)) (node (lf 1859763) (lf 7674755369545411149892) (lf 1859763) (lf 1859763)) (lf 1035951066443415563))) (node (node (node (lf 9740205143287027277830) (lf 8486529178191163850776) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 9150566950839874437184) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134423) (lf 828744803935240200) (lf 14430134423) (lf 14430134423)) (lf 3195163)) (node (node (lf 47832447000599) (lf 8855446047466539712540) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986675685179542) (lf 8855446079352376918102) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101206689) (lf 828759097855049740) (lf 15101206689) (lf 15101206689)) (lf 3195211)) (node (node (lf 86322065875085) (lf 8412535051706494795828) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 131949851967594) (lf 15235342531) (lf 15235342531)) (node (lf 1941677) (lf 8781442900588476366880) (lf 1941677) (lf 1941677)) (lf 1080949679992307723)) (node (node (lf 15369347237) (lf 8265042165009354391606) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 1130493677161185312) (lf 58829979639883) (lf 58829979639883)) (lf 16577781975) (lf 8456585227)))) (node (node (node (node (lf 286739) (lf 8412526029114077249560) (lf 286739) (lf 286739)) (node (lf 12416508069) (lf 9150566945342316298294) (lf 12416508069) (lf 12416508069)) (node (lf 5436465223) (lf 1130500274633703462) (lf 5436465223) (lf 5436465223)) (lf 17249018097)) (node (node (lf 647179) (lf 810733701947621404) (lf 647179) (lf 647179)) (node (lf 91882494649641645491191824) (lf 9150666030031676768320) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711950537) (lf 882806691161735176) (lf 16711950537) (lf 16711950537)) (lf 3162411)) (node (node (lf 18143619751945) (lf 7084369473998944649260) (lf 18143619751945) (lf 18143619751945)) (node (lf 417835) (lf 8486529214475047567450) (lf 417835) (lf 417835)) (node (lf 129757741859012) (lf 936849887495585812) (lf 129757741859012) (lf 129757741859012)) (lf 3391845)) (node (node (lf 35736342732825) (lf 9150485879449511854132) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907571875973) (lf 1130485979237498892) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584210993) (lf 891813892429758502) (lf 7584210993) (lf 7584210993)) (lf 100062672109579))) (node (node (node (lf 1409392645) (lf 8855301930079440338968) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 1035927978309894198) (lf 3154485291) (lf 3154485291)) (node (lf 15101206729) (lf 138001058758704) (lf 15101206729) (lf 15101206729)) (lf 3514795)) (node (node (lf 1812111379) (lf 8265006121918684200988) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 8412724213885960978504) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 5534689831825006821388) (lf 745501) (lf 745501)) (lf 3522869)) (node (node (lf 101715631349897) (lf 900814491930394668) (lf 101715631349897) (lf 101715631349897)) (node (lf 450607) (lf 8855464099248444571744) (lf 450607) (lf 450607)) (node (lf 135805189808295) (lf 882806692101259286) (lf 135805189808295) (lf 135805189808295)) (lf 3539315)) (node (node (lf 123708011454621) (lf 9150593965840568942644) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023044291) (lf 1130500273425743892) (lf 127008023044291) (lf 127008023044291)) (node (lf 811091) (lf 891820490707484740) (lf 811091) (lf 811091)) (lf 1080981565829988363))) (node (node (node (lf 7231862348606289805445) (lf 963853891597418520) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 8043744292016778559552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 1130517869235929162) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 12147925139) (lf 8412679153700431380508) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163456660) (lf 109959619362888) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967070935) (lf 6493929530858903093260) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 18143888236557) (lf 8855473077860397006892) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027619828400288) (lf 1080989262411546724) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8121098313) (lf 8191120065332397817882) (lf 8121098313) (lf 8121098313)) (lf 900803493189845003)) (node (node (lf 8338730055520019054755) (lf 1116991672091082804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416009) (lf 1130491477735243802) (lf 5436416009) (lf 5436416009)) (lf 8121147495) (lf 1117015860944044043))) (node (node (node (lf 109961364447364) (lf 8855473066865280729112) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709976289488486540) (lf 1008911876761583680) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430036119) (lf 8191029983444245594120) (lf 14430036119) (lf 14430036119)) (lf 3391773)) (node (node (lf 10256777044238889312274) (lf 1026906484061798428) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 101717107974297) (lf 8855464093750886432854) (lf 101717107974297) (lf 101717107974297)) (node (lf 6913040483) (lf 8781541968785162420236) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 103914654638229) (lf 9150404814656219037748) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 1130484879457419272) (lf 1613893) (lf 1613893)) (node (lf 62129856929871) (lf 999900283084193824) (lf 62129856929871) (lf 62129856929871)) (lf 1008900880973791243)) (node (node (lf 99517413499013) (lf 8855337975369133785142) (lf 99517413499013) (lf 99517413499013)) (node (lf 14631395522) (lf 138001058627616) (lf 14631395522) (lf 14631395522)) (lf 2039929) (lf 136347898544139)))) (node (node (node (node (lf 1204357) (lf 810731504266543128) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 1008906379203444790) (lf 12416508041) (lf 12416508041)) (node (lf 6375989323) (lf 1130514568285077542) (lf 6375989323) (lf 6375989323)) (lf 17248952513)) (node (node (lf 1140957193) (lf 7084369465202851627036) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 8265105225299742343240) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1071957875511640072) (lf 1794139) (lf 1794139)) (lf 3457325)) (node (node (lf 1261025489527668744) (lf 8486322023603420708908) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12953559213) (lf 1026940570264436826) (lf 12953559213) (lf 12953559213)) (node (lf 129757741613220) (lf 828750302432985110) (lf 129757741613220) (lf 129757741613220)) (lf 3359083)) (node (node (lf 53328528744465) (lf 9150548929844295155764) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369543813) (lf 1130494775330652172) (lf 15369543813) (lf 15369543813)) (node (lf 141303419363537) (lf 1071957877524906022) (lf 141303419363537) (lf 141303419363537)) (lf 981890277923356679))) (node (node (node (lf 4630683653) (lf 8265042148516679974936) (lf 4630683653) (lf 4630683653)) (node (lf 7181033515) (lf 9150666024534118629430) (lf 7181033515) (lf 7181033515)) (node (lf 131956429430984) (lf 1130534360165761072) (lf 131956429430984) (lf 131956429430984)) (lf 3227913)) (node (node (lf 12013707411) (lf 8855301932278463594524) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856932) (lf 1008916276150272072) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034775) (lf 6124985642184786214924) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 6789122479188201341064) (lf 9150548925446248644652) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 8855473106447699329120) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 1071957876451164182) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424633)) (node (node (lf 2885984291) (lf 8855464075059188760628) (lf 2885984291) (lf 2885984291)) (node (lf 126458200129735) (lf 1130491477466808342) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056439) (lf 936857586492899398) (lf 2056439) (lf 2056439)) (lf 1026940568519524363))) (node (node (node (lf 581639) (lf 8855419023669752184856) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 963875880487796800) (lf 97318390292645) (lf 97318390292645)) (node (lf 14094467220) (lf 1130534363252768862) (lf 14094467220) (lf 14094467220)) (lf 3227925)) (node (node (lf 99516071190661) (lf 963856090620674076) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512780695877238806) (lf 8265123247394833252438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338081) (lf 7231817308207136849932) (lf 6510338081) (lf 6510338081)) (lf 3342661)) (node (node (lf 1946378253) (lf 94566456573996) (lf 1946378253) (lf 1946378253)) (node (lf 5033730115) (lf 1080989263351119972) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545428901930) (lf 7674728324857902694426) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 83571339624459)) (node (node (lf 10773348923200854310916) (lf 8265006136212335362102) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614601) (lf 1130500273828397082) (lf 114912455614601) (lf 114912455614601)) (lf 8523800663) (lf 1117018059967332363))) (node (node (node (lf 614411) (lf 1116976278525526040) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8486529200181396406336) (lf 3288719399) (lf 3288719399)) (node (lf 2040023) (lf 828750301493461000) (lf 2040023) (lf 2040023)) (lf 3244321)) (node (node (lf 12282175639) (lf 8855473069064303984668) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 8855473100950141190230) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459523) (lf 7231817312605183361044) (lf 7181459523) (lf 7181459523)) (lf 3408215)) (node (node (lf 846764701413228692) (lf 8265006135112823734324) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459221259681832964) (lf 1130493675550572552) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 69826438324327) (lf 7674737335355692335136) (lf 69826438324327) (lf 69826438324327)) (lf 864790088797028363)) (node (node (lf 1368103) (lf 8265105215404137693238) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 1130525562998865952) (lf 13624713357) (lf 13624713357)) (lf 17249018041) (lf 8412417942723020161048))))) (node (node (node (node (node (lf 155653) (lf 7379472332187444281368) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 9150548930943806783542) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906414733) (lf 138001058660388) (lf 15906414733) (lf 15906414733)) (lf 2056381)) (node (node (lf 10537246853) (lf 8412490002516081475612) (lf 10537246853) (lf 10537246853)) (node (lf 385063) (lf 1035933474525855808) (lf 385063) (lf 385063)) (node (lf 16711868569) (lf 6272631650169745866760) (lf 16711868569) (lf 16711868569)) (lf 3195173)) (node (node (lf 118209782145171) (lf 9150666010240467468316) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184565) (lf 1080981566769725526) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007363) (lf 7674566191972782178324) (lf 15504007363) (lf 15504007363)) (lf 3211615)) (node (node (lf 1319063) (lf 864790092957876276) (lf 1319063) (lf 1319063)) (node (lf 15369543875) (lf 1130511267736879112) (lf 15369543875) (lf 15369543875)) (node (lf 16108085478) (lf 828753601907441700) (lf 16108085478) (lf 16108085478)) (lf 1080962874132037643))) (node (node (node (lf 1597603) (lf 9150404799263056248856) (lf 1597603) (lf 1597603)) (node (lf 828759099600830600) (lf 1026920777712959542) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712209) (lf 138001058709546) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 3288473609) (lf 819740901202378780) (lf 3288473609) (lf 3288473609)) (node (lf 434227) (lf 963880279876485192) (lf 434227) (lf 434227)) (node (lf 52232909840411) (lf 8781532959386884407304) (lf 52232909840411) (lf 52232909840411)) (lf 3260721)) (node (node (lf 88520954929289) (lf 7379562415175108132908) (lf 88520954929289) (lf 88520954929289)) (node (lf 864795044384964764) (lf 1117012562409242714) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 61029808136231) (lf 828752501456273430) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 10625756967207516176400) (lf 8855419039062914973748) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 98530627489893313900199942) (lf 1130525561656688652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153054011731837136) (lf 999900283755282474) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 105560230330379))) (node (node (node (lf 13221568645) (lf 9150485864056349065240) (lf 13221568645) (lf 13221568645)) (node (lf 11544125602) (lf 8265042170506912530496) (lf 11544125602) (lf 11544125602)) (node (lf 1794259) (lf 138004682702958) (lf 1794259) (lf 1794259)) (lf 3195149)) (node (node (lf 1220629) (lf 8265042150715703230492) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 1026930674659786824) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909938767) (lf 7305577262904345001996) (lf 52232909938767) (lf 52232909938767)) (lf 3277119)) (node (node (lf 10537361555) (lf 9150593961442522431532) (lf 10537361555) (lf 10537361555)) (node (lf 141300197695665) (lf 123153758896224) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040457) (lf 828750302701420570) (lf 6913040457) (lf 6913040457)) (lf 3219847)) (node (node (lf 12013838499) (lf 9150620987438333214772) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 138001058545686) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 1071971072872398928) (lf 2056403) (lf 2056403)) (lf 119855223881739))) (node (node (node (lf 79791760533807327459983364) (lf 8855446045267516456984) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 8412697187890150195264) (lf 103915728511117) (lf 103915728511117)) (node (lf 12618104422856248672278) (lf 828743704423596040) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293463)) (node (node (lf 12147925125) (lf 981870489130188828) (lf 12147925125) (lf 12147925125)) (node (lf 1107986675685277862) (lf 981902374967394390) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 17248821471) (lf 828753600296828940) (lf 17248821471) (lf 17248821471)) (lf 3293511)) (node (node (lf 88521223397525) (lf 7896026217641687826484) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1080990362862747750) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 828755800662294560) (lf 16175177901) (lf 16175177901)) (lf 1026906483658555403)) (node (node (lf 125905692565667) (lf 864791192469504054) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399305) (lf 1130517866014703642) (lf 14027399305) (lf 14027399305)) (lf 16712130791) (lf 126452293746699)))) (node (node (node (node (lf 155659) (lf 7379508360984463310872) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 8486484158687564480566) (lf 127005875298467) (lf 127005875298467)) (node (lf 129755929673868) (lf 1130525563267301412) (lf 129755929673868) (lf 129755929673868)) (lf 140754267504828)) (node (node (lf 385041) (lf 8264952078723155656732) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 1080969471202246720) (lf 62126769446957) (lf 62126769446957)) (node (lf 2040009) (lf 828753600028393480) (lf 2040009) (lf 2040009)) (lf 3260711)) (node (node (lf 18143619768341) (lf 7379508371979579588652) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184537) (lf 8855446081551400173658) (lf 136902151184537) (lf 136902151184537)) (node (lf 6778806309) (lf 6494019607249497178132) (lf 6778806309) (lf 6778806309)) (lf 3375457)) (node (node (lf 1826967) (lf 8486403092794760036404) (lf 1826967) (lf 1826967)) (node (lf 13490495621) (lf 1130525561388253192) (lf 13490495621) (lf 13490495621)) (node (lf 1958118) (lf 828755801064947750) (lf 1958118) (lf 1958118)) (lf 900819985864507403))) (node (node (node (lf 1409359877) (lf 8412580072309605793816) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275464) (lf 1035927976967716918) (lf 101166882275464) (lf 101166882275464)) (node (lf 12396716465226540187664) (lf 1130517867088445482) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293443)) (node (node (lf 5436219409) (lf 7379562406379015110684) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 8855419050058031251528) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331803290) (lf 7674755336560062316552) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3424565)) (node (node (lf 88520954912905) (lf 864785694911365164) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362526767) (lf 1117012562812010586) (lf 4362526767) (lf 4362526767)) (node (lf 135805726941383) (lf 828755799991205910) (lf 135805726941383) (lf 135805726941383)) (lf 3359091)) (node (node (lf 12953329817) (lf 8486511179185817124916) (lf 12953329817) (lf 12953329817)) (node (lf 98531217821735768159698950) (lf 1130493676355878932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153054011731607728) (lf 891813893100847152) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1035937872303685643))) (node (node (node (lf 11074183301) (lf 8486466127796380549144) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 8855337980866691924032) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1130517868967493702) (lf 14430134467) (lf 14430134467)) (lf 3326221)) (node (node (lf 86321931657363) (lf 9150485866255372320796) (lf 86321931657363) (lf 86321931657363)) (node (lf 846777897163571348) (lf 1035937873914544200) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12913153249393756520526) (lf 8781316788803793485836) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3440961)) (node (node (lf 119857237680274) (lf 9150611975841031946284) (lf 119857237680274) (lf 119857237680274)) (node (lf 1153027620096901296) (lf 8855473108646722584676) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8121098341) (lf 828753601236353050) (lf 8121098341) (lf 8121098341)) (lf 3408255)) (node (node (lf 15235080355) (lf 98964503085108) (lf 15235080355) (lf 15235080355)) (node (lf 5436416069) (lf 1130517865746268182) (lf 5436416069) (lf 5436416069)) (node (lf 1728691) (lf 8191291225207982391364) (lf 1728691) (lf 1728691)) (lf 123152416636939))) (node (node (node (lf 10268778629) (lf 8855464059666025971736) (lf 10268778629) (lf 10268778629)) (node (lf 6936768500368374268044) (lf 981890280339488832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14967038151) (lf 7231799291609604079624) (lf 14967038151) (lf 14967038151)) (lf 3244315)) (node (node (lf 47832446984211) (lf 9150593952646429409308) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107986125593821334) (lf 9150593984532266614870) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345375905) (lf 891813890684928012) (lf 141302345375905) (lf 141302345375905)) (lf 3244363)) (node (node (lf 103914386186389) (lf 8486322028001467220020) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161633475) (lf 136347898544234) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 882806692772347936) (lf 1957999) (lf 1957999)) (lf 1116978477548142603)) (node (node (lf 12148056197) (lf 8412616117599299239990) (lf 12148056197) (lf 12148056197)) (node (lf 58829979607107) (lf 1130494776672829472) (lf 58829979607107) (lf 58829979607107)) (lf 16577781943) (lf 1117024657037197323)))) (node (node (node (node (lf 548883) (lf 8486313005409049673752) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 981884782781349942) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 138001058676774) (lf 6376005711) (lf 6376005711)) (lf 17249018081)) (node (node (lf 385031) (lf 8855247889082935050268) (lf 385031) (lf 385031)) (node (lf 11216124835161333678096) (lf 1080969472141819968) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101141145) (lf 891813890416492552) (lf 15101141145) (lf 15101141145)) (lf 3375405)) (node (node (lf 1261025489527685140) (lf 7379517379178834346028) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 352283) (lf 1026940568922259546) (lf 352283) (lf 352283)) (node (lf 129757741858980) (lf 999900282278887444) (lf 129757741858980) (lf 129757741858980)) (lf 3424613)) (node (node (lf 53328528777241) (lf 900818889976905780) (lf 53328528777241) (lf 53328528777241)) (node (lf 1876165) (lf 1130488178260787212) (lf 1876165) (lf 1876165)) (node (lf 62129856716849) (lf 909828290939273254) (lf 62129856716849) (lf 62129856716849)) (lf 1116992771199516683))) (node (node (node (lf 2483134469) (lf 9150449835259330035736) (lf 2483134469) (lf 2483134469)) (node (lf 58827026571307) (lf 1080963973644107830) (lf 58827026571307) (lf 58827026571307)) (node (lf 16174948553) (lf 1130512369932877872) (lf 16174948553) (lf 16174948553)) (lf 3383707)) (node (node (lf 1812127763) (lf 8412580074508629049372) (lf 1812127763) (lf 1812127763)) (node (lf 819754100241744018) (lf 8486511190180933402696) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794653) (lf 5682263784414951669772) (lf 794653) (lf 794653)) (lf 3359031)) (node (node (lf 10805780617) (lf 8412679162496524402732) (lf 10805780617) (lf 10805780617)) (node (lf 1040439) (lf 9150612004428334268512) (lf 1040439) (lf 1040439)) (node (lf 1108016365720846534) (lf 891813891356016662) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3252619)) (node (node (lf 1008911880453062808) (lf 1008905281033994292) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 117661167575234) (lf 1130517865612050452) (lf 117661167575234) (lf 117661167575234)) (node (lf 811059) (lf 936856486981271620) (lf 811059) (lf 811059)) (lf 117656200593419))) (node (node (node (lf 73735) (lf 8265123213309972791320) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 8265105220901695832128) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728709) (lf 1130525565817438282) (lf 1728709) (lf 1728709)) (lf 3260687)) (node (node (lf 86321931657349) (lf 8486466129995403804700) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 9150666034429723279432) (lf 1499191) (lf 1499191)) (node (lf 123160269373654) (lf 828744804203675660) (lf 123160269373654) (lf 123160269373654)) (lf 3178821)) (node (node (lf 2214830107) (lf 9150620983040286703660) (lf 2214830107) (lf 2214830107)) (node (lf 9445602263833815416992) (lf 1117018059967381604) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030076604459) (lf 8781415875692177211418) (lf 61030076604459) (lf 61030076604459)) (lf 1008889885857349643)) (node (node (lf 1351717) (lf 7379562420672666271798) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 1130493676758532122) (lf 114912455614661) (lf 114912455614661)) (lf 8121147479) (lf 123153758814219))) (node (node (node (lf 106507) (lf 9150620972045170425880) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 8855446067257749012544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798001593970114710) (lf 7231817306008113594376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440925)) (node (node (lf 10256777044238889312262) (lf 8855464061865049227292) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 136901614297269) (lf 9150611998930776129622) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181475939) (lf 828744804740546580) (lf 7181475939) (lf 7181475939)) (lf 3260753)) (node (node (lf 103914654638221) (lf 819754096684089396) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459205866317692932) (lf 1130485978969063432) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129856929839) (lf 1071957877122252832) (lf 62129856929839) (lf 62129856929839)) (lf 1035922479140667403)) (node (node (lf 125906229502117) (lf 9150485880549023481910) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027415749) (lf 1130512368859136032) (lf 14027415749) (lf 14027415749)) (lf 25233924214) (lf 6641530511643681980440)))) (node (node (node (node (lf 1335429) (lf 7084369463003828371480) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 8855446061760190873654) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 1130517866820010022) (lf 7449731147) (lf 7449731147)) (lf 17248821441)) (node (node (lf 2214731789) (lf 7379517370382741323804) (lf 2214731789) (lf 2214731789)) (node (lf 16174817457) (lf 8412679177889687191624) (lf 16174817457) (lf 16174817457)) (node (lf 6376087627) (lf 7305793433487435923464) (lf 6376087627) (lf 6376087627)) (lf 3522861)) (node (node (lf 88520954929301) (lf 819749697295401004) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559197) (lf 8855473103149164445786) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 7231844335302459260950) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 53330676293657) (lf 963869284760207412) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 1130496974353940492) (lf 1630279) (lf 1630279)) (node (lf 141303419363505) (lf 828759099868315690) (lf 141303419363505) (lf 141303419363505)) (lf 1008911876090232843))) (node (node (node (lf 4630814725) (lf 8412616101106624823320) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1080963974583681078) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 138001998348358) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856916) (lf 8486529204579442917448) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034767) (lf 6272559594774731063308) (lf 53332690034767) (lf 53332690034767)) (lf 3473723)) (node (node (lf 1269787) (lf 963864886713696300) (lf 1269787) (lf 1269787)) (node (lf 4362477601) (lf 9150621011627589025888) (lf 4362477601) (lf 4362477601)) (node (lf 1108016365720617126) (lf 8781532967083465801750) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3449251)) (node (node (lf 2886000675) (lf 9150611980239078457396) (lf 2886000675) (lf 2886000675)) (node (lf 126458200121538) (lf 1130493676490096662) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023651) (lf 999907981276201030) (lf 2023651) (lf 2023651)) (lf 1035947767908483083))) (node (node (node (lf 1122313) (lf 9150566928849641881624) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 8855401031261475225664) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 10268876933) (lf 8412697168098940895260) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 8412697199984778100822) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332689952801) (lf 7305604284502109274124) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 18143888187405) (lf 9150666019036560490540) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1117018060370149476) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 7231862355198526914592) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 774704900767711243)) (node (node (lf 11611185315) (lf 8412580088802280210486) (lf 11611185315) (lf 11611185315)) (node (lf 13490512009) (lf 138001058578458) (lf 13490512009) (lf 13490512009)) (lf 8523800631) (lf 125352782102539))) (node (node (node (lf 1155085) (lf 9150666008041444212760) (lf 1155085) (lf 1155085)) (node (lf 401455) (lf 1026926275271098432) (lf 401455) (lf 401455)) (node (lf 1761433) (lf 7231844327605877866504) (lf 1761433) (lf 1761433)) (lf 3277089)) (node (node (lf 14429659287) (lf 9150620974244193681436) (lf 14429659287) (lf 14429659287)) (node (lf 12416639129) (lf 9150621006130030886998) (lf 12416639129) (lf 12416639129)) (node (lf 7181459491) (lf 7305604288900155785236) (lf 7181459491) (lf 7181459491)) (lf 3490135)) (node (node (lf 846764701413228684) (lf 8412580087702768582708) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495683) (lf 1130494775062216712) (lf 13490495683) (lf 13490495683)) (node (lf 61030076833871) (lf 8191246169420499304480) (lf 61030076833871) (lf 61030076833871)) (lf 900818886352863243)) (node (node (lf 10846928735012479320070) (lf 8412679167994082541622) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906463885) (lf 1130534359092019232) (lf 15906463885) (lf 15906463885)) (lf 140754200477880) (lf 8486204919017992585240))))) (node (node (node (node (node (lf 286725) (lf 9150359763266782461976) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 963870384271835190) (lf 12282290339) (lf 12282290339)) (node (lf 129756332376260) (lf 1130511269615927332) (lf 129756332376260) (lf 129756332376260)) (lf 2105581)) (node (node (lf 11610988677) (lf 9150359765465805717532) (lf 11610988677) (lf 11610988677)) (node (lf 7449468967) (lf 8855473088855513284672) (lf 7449468967) (lf 7449468967)) (node (lf 1843401) (lf 6493992579054663139336) (lf 1843401) (lf 1843401)) (lf 3162407)) (node (node (lf 14429905047) (lf 1080949680932519964) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 1117010363788755030) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 6272631656766815633428) (lf 15504007331) (lf 15504007331)) (lf 3244383)) (node (node (lf 1826977) (lf 7896107282434980642868) (lf 1826977) (lf 1826977)) (node (lf 15369543875) (lf 1130512367248523272) (lf 15369543875) (lf 15369543875)) (node (lf 16108085478) (lf 828755800930730020) (lf 16108085478) (lf 16108085478)) (lf 1116991671687872523))) (node (node (node (lf 106663500726404) (lf 819738703521300504) (lf 106663500726404) (lf 106663500726404)) (node (lf 101166882275492) (lf 8855464076158700388406) (lf 101166882275492) (lf 101166882275492)) (node (lf 53331750412361) (lf 1130511270018580522) (lf 53331750412361) (lf 53331750412361)) (lf 3227907)) (node (node (lf 5435957257) (lf 8855256896282189807644) (lf 5435957257) (lf 5435957257)) (node (lf 450611) (lf 8265123239698251857992) (lf 450611) (lf 450611)) (node (lf 12765570287405265141786) (lf 7453376393276635529224) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309873)) (node (node (lf 101715094462601) (lf 8043645201829859950636) (lf 101715094462601) (lf 101715094462601)) (node (lf 532535) (lf 119855224012890) (lf 532535) (lf 532535)) (node (lf 131407143526599) (lf 7231862349700968775702) (lf 131407143526599) (lf 131407143526599)) (lf 3309935)) (node (node (lf 10805813401) (lf 9150566944242804670516) (lf 10805813401) (lf 10805813401)) (node (lf 98531217785703672605851654) (lf 1130485979774369812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153054011731837104) (lf 1071957877793341482) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1080969471201902603))) (node (node (node (lf 10000375941) (lf 900803496814116888) (lf 10000375941) (lf 10000375941)) (node (lf 1400994) (lf 8412616123096857378880) (lf 1400994) (lf 1400994)) (node (lf 1728707) (lf 1130512371275055172) (lf 1728707) (lf 1728707)) (lf 3244301)) (node (node (lf 29138736029715) (lf 8412616103305648078876) (lf 29138736029715) (lf 29138736029715)) (node (lf 99517816152213) (lf 1035937872572366920) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451415) (lf 7453151215494289850380) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 14698127515) (lf 1008900882987483180) (lf 14698127515) (lf 14698127515)) (node (lf 141300197695649) (lf 9150666047623862812768) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121098343) (lf 7231844337501482516506) (lf 8121098343) (lf 8121098343)) (lf 3416479)) (node (node (lf 15235063971) (lf 1035926878798266420) (lf 15235063971) (lf 15235063971)) (node (lf 5436416071) (lf 1130511268676403222) (lf 5436416071) (lf 5436416071)) (node (lf 2056371) (lf 1071978769453793374) (lf 2056371) (lf 2056371)) (lf 1026943867054456839))) (node (node (node (lf 9740205138888510980100) (lf 9150593950447406153752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 981890278997311552) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104419007622332438) (lf 7305577260705321746440) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3408153)) (node (node (lf 6641530511650192507012) (lf 8412724189696705167388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107986675685277846) (lf 8412724221582542372950) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101321377) (lf 828755799320117260) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 88521223397517) (lf 8043600170231632674868) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1117019159881777254) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 8781415878990712094752) (lf 1941733) (lf 1941733)) (lf 1035913683047514123)) (node (node (lf 12148121765) (lf 7896107283534492270646) (lf 12148121765) (lf 12148121765)) (node (lf 936859236700815496) (lf 1130525562596212762) (lf 936859236700815496) (lf 936859236700815496)) (lf 16712130775) (lf 131948912394251)))) (node (node (node (node (lf 286731) (lf 7896017195049270280216) (lf 286731) (lf 286731)) (node (lf 126456052375714) (lf 981884781439172662) (lf 126456052375714) (lf 126456052375714)) (node (lf 129756332327052) (lf 1130534359360454692) (lf 129756332327052) (lf 129756332327052)) (lf 8523735135)) (node (node (lf 647185) (lf 8412526031313100505116) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1116998268758081600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1646745) (lf 6494019600652427411464) (lf 1646745) (lf 1646745)) (lf 3309863)) (node (node (lf 13745439023113) (lf 8486313016404165951532) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 9150593986731289870426) (lf 16711622809) (lf 16711622809)) (node (lf 6778560549) (lf 882806691967041556) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 122056529363094) (lf 900818888634728500) (lf 122056529363094) (lf 122056529363094)) (node (lf 15369576645) (lf 1130534357481406472) (lf 15369576645) (lf 15369576645)) (node (lf 1974385) (lf 828759099599880230) (lf 1974385) (lf 1974385)) (lf 1008906378532012043))) (node (node (node (lf 2483101701) (lf 8486367048604578218008) (lf 2483101701) (lf 2483101701)) (node (lf 101166882259080) (lf 8855473083357955145782) (lf 101166882259080) (lf 101166882259080)) (node (lf 12396716473473078771728) (lf 1130525563669954602) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3318163)) (node (node (lf 1204243) (lf 7896071240443822080028) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 9150566955237920948296) (lf 12148170899) (lf 12148170899)) (node (lf 1126020317460381850) (lf 8191291192222633558024) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3473717)) (node (node (lf 10805780629) (lf 8486403088396713525292) (lf 10805780629) (lf 10805780629)) (node (lf 8523358263) (lf 8486529217773582450784) (lf 8523358263) (lf 8523358263)) (node (lf 135805726941351) (lf 8781415873493153955862) (lf 135805726941351) (lf 135805726941351)) (lf 3391859)) (node (node (lf 15101075617) (lf 1008905279691817012) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 1130494775867523092) (lf 127007083520195) (lf 127007083520195)) (node (lf 1153054011597390000) (lf 936849889374634032) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1008923970718318603))) (node (node (node (lf 13221666949) (lf 8855401009271242670104) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 9150485886046581620800) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1130525565549002822) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 10268876947) (lf 900805695837372444) (lf 10268876947) (lf 10268876947)) (node (lf 828761849185206420) (lf 1080973869248757832) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12913288357932669026382) (lf 6051207673089068548108) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3473729)) (node (node (lf 1286173) (lf 1026915281496997932) (lf 1286173) (lf 1286173)) (node (lf 1153027620096901280) (lf 9150621013826612281444) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7584129097) (lf 828755800259641370) (lf 7584129097) (lf 7584129097)) (lf 3473791)) (node (node (lf 12013887651) (lf 9150666023434607001652) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 1130525562327777302) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126035161941164210) (lf 8191291226307494019142) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1080987063388209163))) (node (node (node (lf 13490004101) (lf 9150611964845915668504) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 8412724209487914467392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14967038103) (lf 7305586267904576503816) (lf 14967038103) (lf 14967038103)) (lf 3277083)) (node (node (lf 10256632912558071889926) (lf 1008892086894460956) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288719541) (lf 1008923972731666518) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564843680) (lf 909828289194442764) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178833)) (node (node (lf 103914386186381) (lf 819754095341912116) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235375299) (lf 1117024657439916144) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929895) (lf 891813892027105312) (lf 62129856929895) (lf 62129856929895)) (lf 85770362912779)) (node (node (lf 15369412773) (lf 8486403093894271664182) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 1130496975696117792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577650871) (lf 131949851967499)))) (node (node (node (node (lf 548899) (lf 8855247886883911794712) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 8412724203990356328502) (lf 12416589991) (lf 12416589991)) (node (lf 7449747535) (lf 1130511269750145062) (lf 7449747535) (lf 7449747535)) (lf 17249018049)) (node (node (lf 647215) (lf 9150395794262824747036) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 1116998269160849472) (lf 12953460909) (lf 12953460909)) (node (lf 16711753881) (lf 936849886690279432) (lf 16711753881) (lf 16711753881)) (lf 3391789)) (node (node (lf 1261021641035644936) (lf 7896026213243641315372) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 172626681348122) (lf 8855464095949909688410) (lf 172626681348122) (lf 172626681348122)) (node (lf 125909249589412) (lf 8781650059574266019860) (lf 125909249589412) (lf 125909249589412)) (lf 3457381)) (node (node (lf 53330676293661) (lf 8412679166894570913844) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613957) (lf 1130491476795719692) (lf 1613957) (lf 1613957)) (node (lf 7583965233) (lf 936849888703545382) (lf 7583965233) (lf 7583965233)) (lf 100064014286859))) (node (node (node (lf 4630618117) (lf 864774699795087384) (lf 4630618117) (lf 4630618117)) (node (lf 7181017131) (lf 1116992771199942710) (lf 7181017131) (lf 7181017131)) (node (lf 16175079633) (lf 1130514568956166192) (lf 16175079633) (lf 16175079633)) (lf 3178761)) (node (node (lf 10134659219) (lf 8486367050803601473564) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8855446071655795523656) (lf 1482805) (lf 1482805)) (node (lf 191321466421276) (lf 5903624713299868942348) (lf 191321466421276) (lf 191321466421276)) (lf 3359035)) (node (node (lf 12416458905) (lf 8486466138791496826924) (lf 12416458905) (lf 12416458905)) (node (lf 1040431) (lf 1026943868799320160) (lf 1040431) (lf 1040431)) (node (lf 1108016365720846502) (lf 936849887629803542) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375481)) (node (node (lf 1335331) (lf 8486529193584326639668) (lf 1335331) (lf 1335331)) (node (lf 126457260597442) (lf 1130525562193559572) (lf 126457260597442) (lf 126457260597442)) (node (lf 679987) (lf 999906881764573252) (lf 679987) (lf 679987)) (lf 1008926169741606923))) (node (node (node (lf 188423) (lf 8412697165899917639704) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 8412679173491640680512) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728661) (lf 1130534361910591562) (lf 1728661) (lf 1728661)) (lf 3293455)) (node (node (lf 99516339658901) (lf 8855401011470265925660) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691307031) (lf 1080973870188331080) (lf 3691307031) (lf 3691307031)) (node (lf 1843297) (lf 6272586616372495335436) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 15944730714125) (lf 1080958476085968940) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 125352782151780) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098570) (lf 909828290133966874) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035911484024225803)) (node (node (lf 55528894341157) (lf 7896071254737473241142) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 1130494776270176282) (lf 13490512069) (lf 13490512069)) (lf 8121147447) (lf 1035953265466703883))) (node (node (node (lf 221195) (lf 1035911485635477528) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 9150593972437638709312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843415) (lf 7305604282303086018568) (lf 1843415) (lf 1843415)) (lf 3178785)) (node (node (lf 10256777044238822162438) (lf 9150611967044938924060) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 1026938371241181270) (lf 12953526455) (lf 12953526455)) (node (lf 6778806307) (lf 7674521155976508391444) (lf 6778806307) (lf 6778806307)) (lf 3342673)) (node (node (lf 103914386137229) (lf 7379562419573154644020) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940559313576148996) (lf 1130488177992351752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826572574823) (lf 7305793446681575456800) (lf 69826572574823) (lf 69826572574823)) (lf 1116987273641295883)) (node (node (lf 125905692565637) (lf 900819989488533558) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906513099) (lf 1130514567882424352) (lf 15906513099) (lf 15906513099)) (lf 17249018103) (lf 8043483061248158040088)))) (node (node (node (node (lf 1597573) (lf 7379517368183718068248) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 9150593966940080570422) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 1130525563401519142) (lf 6375989319) (lf 6375989319)) (lf 1157561459784024256)) (node (node (lf 3288473613) (lf 8043600157037493141532) (lf 3288473613) (lf 3288473613)) (node (lf 131954281685164) (lf 8486466154184659615816) (lf 131954281685164) (lf 131954281685164)) (node (lf 6107521051) (lf 7453367386077380771848) (lf 6107521051) (lf 6107521051)) (lf 3178801)) (node (node (lf 84122774184073) (lf 8855256905078282829868) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 9150621008329054142554) (lf 12685058221) (lf 12685058221)) (node (lf 7449927751) (lf 7674566193072293806102) (lf 7449927751) (lf 7449927751)) (lf 3441003)) (node (node (lf 10625612834976674545680) (lf 8265123228703135580212) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 47834058006599) (lf 1130500272888872972) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507191877809) (lf 882806693443436586) (lf 132507191877809) (lf 132507191877809)) (lf 1026926274868150283))) (node (node (node (lf 9463472261) (lf 8486403077401597247512) (lf 9463472261) (lf 9463472261)) (node (lf 11544125602) (lf 1116992771602710582) (lf 11544125602) (lf 11544125602)) (node (lf 6107619411) (lf 138002266783818) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 12013723795) (lf 864776898818342940) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 1026930673317609544) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 6493920523659648335884) (lf 69825498701915) (lf 69825498701915)) (lf 3506491)) (node (node (lf 6107144219) (lf 9150566939844758159404) (lf 6107144219) (lf 6107144219)) (node (lf 175926222913568) (lf 1035951068054077536) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 8191246163922941165590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)) (node (node (lf 87650737709102135901454371) (lf 1026919679543509044) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1646665) (lf 1130494776001740822) (lf 1646665) (lf 1646665)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635)) (lf 119853881704459))) (node (node (node (lf 13745036271621) (lf 981868290106933272) (lf 13745036271621) (lf 13745036271621)) (node (lf 95119232770189) (lf 9150548936441364922432) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470535) (lf 6051162634893771505672) (lf 52232641470535) (lf 52232641470535)) (lf 3211543)) (node (node (lf 12147957909) (lf 8486484144393913319452) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 8486484176279750525014) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223393) (lf 828750301761896460) (lf 6510223393) (lf 6510223393)) (lf 3211591)) (node (node (lf 2214830101) (lf 1116987274044571692) (lf 2214830101) (lf 2214830101)) (node (lf 13356277955) (lf 1117019159479009382) (lf 13356277955) (lf 13356277955)) (node (lf 13355938164155175485482) (lf 8781388857392947822624) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 810733698323546123)) (node (node (lf 12148056227) (lf 8486367065097252634678) (lf 12148056227) (lf 12148056227)) (node (lf 14027399365) (lf 1130511268944838682) (lf 14027399365) (lf 14027399365)) (lf 7986798679) (lf 126450951569419))) (node (node (node (lf 80999653353768227677749252) (lf 1080947481909264408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 8855464081656258527296) (lf 7449485359) (lf 7449485359)) (node (lf 15101255881) (lf 7305631303900850290696) (lf 15101255881) (lf 15101255881)) (lf 3326241)) (node (node (lf 118209782161559) (lf 1035913684658733084) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 1035945570495938646) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 828750302298767380) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 846763051944411276) (lf 8486367063997741006900) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490495683) (lf 1130496974085505032) (lf 13490495683) (lf 13490495683)) (node (lf 69826438324303) (lf 8781541979780278698016) (lf 69826438324303) (lf 69826438324303)) (lf 981883680853491723)) (node (node (lf 10847144907794593103878) (lf 8486466144289054965814) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906513093) (lf 1130494776941264932) (lf 15906513093) (lf 15906513093)) (lf 2056411) (lf 8855139800492854706200))))) (node (node (node (node (node (lf 548869) (lf 6715425574329711493144) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 8265123229802647207990) (lf 15503515811) (lf 15503515811)) (node (lf 114362766885004) (lf 1130512369127571492) (lf 114362766885004) (lf 114362766885004)) (lf 2105533)) (node (node (lf 11611119757) (lf 7379508363183486566428) (lf 11611119757) (lf 11611119757)) (node (lf 909359) (lf 9150620994035402981440) (lf 909359) (lf 909359)) (node (lf 2040033) (lf 7231862342004387381256) (lf 2040033) (lf 2040033)) (lf 3211559)) (node (node (lf 963870386017198226) (lf 1116978477951549468) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526425) (lf 8412724223781565628506) (lf 12953526425) (lf 12953526425)) (node (lf 1035953273856082082) (lf 6493992585651732906004) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277151)) (node (node (lf 1269911) (lf 8265042163909842763828) (lf 1269911) (lf 1269911)) (node (lf 1646789) (lf 1130514566271811592) (lf 1646789) (lf 1646789)) (node (lf 1966319) (lf 936849888569327652) (lf 1966319) (lf 1966319)) (lf 98964502642699))) (node (node (node (lf 1089541) (lf 7379562404179991855128) (lf 1089541) (lf 1089541)) (node (lf 96768164659336) (lf 9150611981338590085174) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192777) (lf 1130512369530224682) (lf 62128917192777) (lf 62128917192777)) (lf 3252619)) (node (node (lf 3288604689) (lf 9150404801462079504412) (lf 3288604689) (lf 3288604689)) (node (lf 417827) (lf 8412697192288196706376) (lf 417827) (lf 417827)) (node (lf 1126021967331868874) (lf 7674737322161552801800) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3375413)) (node (node (lf 10268893321) (lf 864785693569187884) (lf 10268893321) (lf 10268893321)) (node (lf 532527) (lf 9150666044325327929434) (lf 532527) (lf 532527)) (node (lf 131407143526567) (lf 828753600967917590) (lf 131407143526567) (lf 131407143526567)) (lf 3342703)) (node (node (lf 12953329821) (lf 981883683269722164) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821732469624815622) (lf 1130488178797658132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1085498367919390896) (lf 8781532978078582079530) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1116998268757737483))) (node (node (node (lf 11074117765) (lf 8043744270026546003992) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8486403099391829803072) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 1130525565414785092) (lf 1728659) (lf 1728659)) (lf 3260685)) (node (node (lf 29139004497941) (lf 8486403079600620503068) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 8855473093253559795784) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451407) (lf 7674512144379207122956) (lf 69825364451407) (lf 69825364451407)) (lf 3375425)) (node (node (lf 120407060603027) (lf 8486529189186280128556) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197630113) (lf 1080987064327864416) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584145481) (lf 7305631313796454940698) (lf 7584145481) (lf 7584145481)) (lf 3359103)) (node (node (lf 11476983971) (lf 1080962874132480052) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1130512368188047382) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859795) (lf 7674737355146901635140) (lf 1859795) (lf 1859795)) (lf 1026943867054456843))) (node (node (node (lf 9740205143286557491204) (lf 1008889887871205400) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 8855419045659984740416) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248573974) (lf 7674512142180183867400) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3490073)) (node (node (lf 1237015) (lf 8486511165991677591580) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 8486511197877514797142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821457) (lf 8191120057635816423436) (lf 17248821457) (lf 17248821457)) (lf 3162443)) (node (node (lf 103914654638235) (lf 8264961099116549947444) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 1117024657037197418) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 7674638256163890004000) (lf 15906676909) (lf 15906676909)) (lf 85769020735499)) (node (node (lf 11611185285) (lf 8043681236124437119030) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1130534358689366042) (lf 1663051) (lf 1663051)) (lf 16712130743) (lf 136347495776267)))) (node (node (node (node (lf 548875) (lf 8264952076524132401176) (lf 548875) (lf 548875)) (node (lf 11879637157) (lf 8855419040162426601526) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 1130496976098770982) (lf 5436465227) (lf 5436465227)) (lf 1720444884563640414)) (node (node (lf 385035) (lf 8486313007608072929308) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 105561572851776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2039961) (lf 8781415865796572561416) (lf 2039961) (lf 2039961)) (lf 3326247)) (node (node (lf 18143619768329) (lf 9150395803058917769260) (lf 18143619768329) (lf 18143619768329)) (node (lf 9150449853405433594008) (lf 1008926171754922074) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1603336999258325028) (lf 891813891221798932) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539297)) (node (node (lf 1318945) (lf 8855337974269622157364) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 1130484879725854732) (lf 13490495621) (lf 13490495621)) (node (lf 7584211025) (lf 882806693175001126) (lf 7584211025) (lf 7584211025)) (lf 1035927976698888203))) (node (node (node (lf 4630585349) (lf 864774698452910104) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 9150620988537844842550) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 1130534359763107882) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326211)) (node (node (lf 1543675923) (lf 8043645193033766928412) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 981894678385999944) (lf 12282388643) (lf 12282388643)) (node (lf 794715) (lf 8781650052977196253192) (lf 794715) (lf 794715)) (lf 3506485)) (node (node (lf 10268876937) (lf 9150485875051465343020) (lf 10268876937) (lf 10268876937)) (node (lf 8523358255) (lf 1026943867457142880) (lf 8523358255) (lf 8523358255)) (node (lf 131407143297191) (lf 828759098526138390) (lf 131407143297191) (lf 131407143297191)) (lf 3424627)) (node (node (lf 106113677893785) (lf 8855446060660679245876) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023060679) (lf 1130496974890811412) (lf 127008023060679) (lf 127008023060679)) (node (lf 974947) (lf 8191291214212866113584) (lf 974947) (lf 974947)) (lf 1035945568885194763))) (node (node (node (lf 13221798021) (lf 9150548914451132366872) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 900825487046672448) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1130534361642156102) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 10537312403) (lf 8043744272225569259548) (lf 10537312403) (lf 10537312403)) (node (lf 846776247694688404) (lf 1117002666804592712) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12913288357382577635406) (lf 6272568601973985820684) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3522881)) (node (node (lf 18143888236565) (lf 1035922479409578028) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620096835744) (lf 1035953267077333092) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 8121000009) (lf 7674611231267590848538) (lf 8121000009) (lf 8121000009)) (lf 3506559)) (node (node (lf 15235113123) (lf 1080962875072053300) (lf 15235113123) (lf 15235113123)) (node (lf 4899512329) (lf 1130534358420930582) (lf 4899512329) (lf 4899512329)) (lf 8523817079) (lf 1117015860944044039))) (node (node (node (lf 13490135177) (lf 1026904286380720152) (lf 13490135177) (lf 13490135177)) (node (lf 8707655931444491223180) (lf 8486511185782886891584) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16577650887) (lf 7674521149379438624776) (lf 16577650887) (lf 16577650887)) (lf 3293467)) (node (node (lf 10256777027746147745798) (lf 8486529180390187106332) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639157) (lf 8486529212276024311894) (lf 12416639157) (lf 12416639157)) (node (lf 1859683) (lf 936849886958714892) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 88521223348365) (lf 8855256909476329340980) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 1130480481410842632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574827) (lf 936849888300892192) (lf 69826572574827) (lf 69826572574827)) (lf 864785690750451723)) (node (node (lf 15369281669) (lf 900819988146356278) (lf 15369281669) (lf 15369281669)) (node (lf 14698504387) (lf 1130500274231050272) (lf 14698504387) (lf 14698504387)) (lf 1117028512710705334) (lf 136347898544135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150395792063801491480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 8486511180285328752694) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 1130512369261789222) (lf 5302214727) (lf 5302214727)) (lf 17248952545)) (node (node (lf 9961593105863934033926) (lf 810733703289798684) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 16174686381) (lf 8043744296414825070664) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867253129368) (lf 999900281473581064) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3440941)) (node (node (lf 1261025489527685128) (lf 8412535047308448284716) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953559221) (lf 9150612001129799385178) (lf 12953559221) (lf 12953559221)) (node (lf 1062975421309026468) (lf 8781343815899115896854) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539301)) (node (node (lf 35736342700049) (lf 8855401024664405458996) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543813) (lf 1130493675819008012) (lf 15369543813) (lf 15369543813)) (node (lf 132507192107217) (lf 999900283486847014) (lf 132507192107217) (lf 132507192107217)) (lf 963875879145439243))) (node (node (node (lf 2483200005) (lf 8043681219631762702360) (lf 2483200005) (lf 2483200005)) (node (lf 3154468899) (lf 100064014712886) (lf 3154468899) (lf 3154468899)) (node (lf 132506252353737) (lf 1130525564072607792) (lf 132506252353737) (lf 132506252353737)) (lf 3211529)) (node (node (lf 10403094675) (lf 864776897476165660) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 9150593976835685220424) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 12416393353) (lf 963864885371519020) (lf 12416393353) (lf 12416393353)) (node (lf 1432213955031777326) (lf 1035951066711900256) (lf 1432213955031777326) (lf 1432213955031777326)) (node (lf 1071983720075411622) (lf 999900282413105174) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408249)) (node (node (lf 2617548835) (lf 1026919678201331764) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575462789314) (lf 1130488178931875862) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1666396739890462770) (lf 1071964475802632260) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026940568519524359))) (node (node (node (lf 319495) (lf 8486484142194890063896) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 8486466149786613104704) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1613973) (lf 1130525566220091472) (lf 1613973) (lf 1613973)) (lf 3326223)) (node (node (lf 10537345173) (lf 9150548916650155622428) (lf 10537345173) (lf 10537345173)) (node (lf 7986405399) (lf 1117002667207360584) (lf 7986405399) (lf 7986405399)) (node (lf 6510338129) (lf 828747003226963980) (lf 6510338129) (lf 6510338129)) (lf 3227973)) (node (node (lf 1946378261) (lf 1116987273641803820) (lf 1946378261) (lf 1946378261)) (node (lf 4765294659) (lf 9150666049822886068324) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098538) (lf 936849887898239002) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116976278524854279)) (node (node (lf 55528894275589) (lf 8043645207327418089526) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399367) (lf 1130496975293464602) (lf 14027399367) (lf 14027399367)) (lf 8523800679) (lf 1080989262411497483))) (node (node (node (lf 352267) (lf 1080947480969691160) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1008911878103760960) (lf 3288719403) (lf 3288719403)) (node (lf 1761481) (lf 7674539163777948139528) (lf 1761481) (lf 1761481)) (lf 3211553)) (node (node (lf 100615582834835) (lf 1026906485403975708) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 1035945569153761366) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181492323) (lf 828747003763834900) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 720662262378037388) (lf 7896071253637961613364) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940559313576148996) (lf 1130491476527284232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856897071) (lf 8781532972581023940640) (lf 62129856897071) (lf 62129856897071)) (lf 94566456066059)) (node (node (lf 8412526040113556504708) (lf 8043744286519220420662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027415693) (lf 1130517866417356832) (lf 14027415693) (lf 14027415693)) (lf 16712130745) (lf 8264843990133075312664)))) (node (node (node (node (lf 1335443) (lf 8412535036313332006936) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 1008906380545622070) (lf 12416491657) (lf 12416491657)) (node (lf 7449731143) (lf 1130534359494672422) (lf 7449731143) (lf 7449731143)) (lf 3162371)) (node (node (lf 5435957261) (lf 8412535038512355262492) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8855401035659521736776) (lf 1466419) (lf 1466419)) (node (lf 52232909905995) (lf 7674728314962298044424) (lf 52232909905995) (lf 52232909905995)) (lf 3211569)) (node (node (lf 101715094462613) (lf 9150404810258172526636) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058205) (lf 1035947769519194202) (lf 12685058205) (lf 12685058205)) (node (lf 7449927719) (lf 6272631657866327261206) (lf 7449927719) (lf 7449927719)) (lf 3457387)) (node (node (lf 10625756950164750401552) (lf 8412697181293080428596) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687899719) (lf 1130512367516958732) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057660081) (lf 891813892698193962) (lf 132507057660081) (lf 132507057660081)) (lf 1035933474257109003))) (node (node (node (lf 10000343173) (lf 900803495471939608) (lf 10000343173) (lf 10000343173)) (node (lf 11544125602) (lf 7896107289032050409536) (lf 11544125602) (lf 11544125602)) (node (lf 5839151171) (lf 138002669437008) (lf 5839151171) (lf 5839151171)) (lf 3326217)) (node (node (lf 14161207443) (lf 7896107269240841109532) (lf 14161207443) (lf 14161207443)) (node (lf 169328347742228) (lf 8855464086054305038408) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690001999) (lf 828743704692031500) (lf 53332690001999) (lf 53332690001999)) (lf 3522875)) (node (node (lf 6107127827) (lf 8412724198492798189612) (lf 6107127827) (lf 6107127827)) (node (lf 106115557105825) (lf 1080987063388291168) (lf 106115557105825) (lf 106115557105825)) (node (lf 7584145509) (lf 8781650060673777647638) (lf 7584145509) (lf 7584145509)) (lf 3539321)) (node (node (lf 11208532131) (lf 1035926877456089140) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 1130496975025029142) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023603) (lf 936859785516154954) (lf 2023603) (lf 2023603)) (lf 1117012562409111559))) (node (node (node (lf 40133852274697) (lf 8412724187497681911832) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059277) (lf 963875881829974080) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641372183) (lf 6272523563778688778248) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 10537312389) (lf 8855419025868775440412) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669463) (lf 8855419057754612645974) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457250336) (lf 7231844329804901122060) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227975)) (node (node (lf 2214830093) (lf 7084369478396991160372) (lf 2214830093) (lf 2214830093)) (node (lf 13624713411) (lf 126452293779558) (lf 13624713411) (lf 13624713411)) (node (lf 16175177957) (lf 828753601639006240) (lf 16175177957) (lf 16175177957)) (lf 864776894657298443)) (node (node (lf 15369281699) (lf 864791191127326774) (lf 15369281699) (lf 15369281699)) (node (lf 114912455598217) (lf 1130512368456482842) (lf 114912455598217) (lf 114912455598217)) (lf 7986798647) (lf 1080990361923141643))) (node (node (node (lf 9887580933094851559428) (lf 1116976278928293912) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 9150611986836148224064) (lf 3154468903) (lf 3154468903)) (node (lf 15101255833) (lf 7674566185375712411656) (lf 15101255833) (lf 15101255833)) (lf 3522851)) (node (node (lf 12282159251) (lf 1116978477548781596) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 1117010363385987158) (lf 12953526453) (lf 12953526453)) (node (lf 15369789635) (lf 7231844334202947633172) (lf 15369789635) (lf 15369789635)) (lf 3490139)) (node (node (lf 846764701413179532) (lf 864790091615698996) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125907571876035) (lf 1130500272620437512) (lf 125907571876035) (lf 125907571876035)) (node (lf 110621361578709332299202606) (lf 8781587015776552484896) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1026919677798285323)) (node (node (lf 10847144912192639614982) (lf 963870382929657910) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027366541) (lf 1130496975964553252) (lf 14027366541) (lf 14027366541)) (lf 2105595) (lf 9150287705672744402968))))))
set_option maxRecDepth 524288 in
private def p29731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18047798bfe92db08c477786b50e921a9c123896d14460ca477482411845288e1188ef1030e288a774c5c10c023ba417a82ef12fe0ae40e985131e053ba62e0860113be3ba415c81d31df125b611885c50b7225b2777c5c50b7208c418a82a512db0a8c51181871de20ca44b68efb04223ba417589de92db17142dc8eef1dd23814172896c9ddf180c2e2897f13be0bbc1644a23848e0c461208bd6846308c41888eff1dee0ca45118bdb1dde084410d8b7517aa2f6402980a31c7a092c346868517261c243a0863d0d3a0a4c2ca8be307fe2f741e7802f00c9288e5e98bdb0b8218042898f0313be288c0ea8ee89e070bd4177897f03aa29ea77bc5c10c0228dc7788f0317a63c141778ef69e0b180c2e285c10c020b2477b4f0397b6086c17a8bd9151e0cec780c18317a13bfe18886030bfe0ccc1928a8f1dfe2f6c108821b17aa0d3c16a8183176d3bfe2e285c10c022f4c7028ef793963bce0ea851316a90c4618886030b8217fc3008ef306660c945478ef51dee0c245b58181069e0a6c5b485131dfb152c5aa4ef78c0617fc77b4ef58c0617fc77b81d306120bfc5b589cb05721ac4368873f1ba13bce0c383110b8a16e477883291de6074c77d821105d6277c7748309146a0ae42e78ef49df7061c30185c50b7217fc77d4ef3830e180c2e285b90bfe3bcc77dc2e513be3bde0c0834c9de7171477982ef1c0a277a779c1871de217043008ef312da277c1848a350b9e3bdc77cc1d50a26288a77bc2b91deb1ac4368873f0be53bce2e285c10b72180417582f505fa082454685131506150453d4ef18b8a17042dc8601146e0b9417582fd042208245b5851316be15045aa4eef8442087c5ec824917a53bb605480969dd717f405b816902953ba617a82ff12d93b9e5eb855317c137b66f68b749dcb17042dc85390b153b8e13b8279181d3b8674a8c0f184e14841004edf80aa2df4613810f079201a2763c41d08323b1a5d5cbab02162eea769c0ed016602bc5d34eb59da63ad45cd4edd8bfa381c7578bc700523b6e08780609db317f46148e07184d3b5e757802900fd3b5639986889da7093c1258bfe9da319e4767c7330c713b360a7819c9d9717f45c38e0717093b262fe841b083e3b1e60c8e07182d3b1602a80971cee03d2761c7490d693b062fe824500460fc275fc24118513af61af840c9d7701cc12780809d5f17f47038eae9d73029c0518b769d6f2a0c73d8575151d3ad61248b96825700fc0954eb39832148c6244eb18e86190a71cce39051d3abe62583f7173d3ab62fe8bd517c2148c7038bde9d57147460b4ea9808e022273ace750d113a9e02b8e8e9d4b0544751c09700fe3a8632687410c813a7e01e80888247180c74e8071024604740bc4e9d8c0600f401f817c8c5b106c20f8c488c431a1434686210c5a18d4371823a9d37194404b4627812e193432886210c4e18d436f823b8476019274cc7330dbd3a5e34687090dc53a5602b8059182d3a4e0fe8e91836a0912747c1bb03f90eae1ad845f07553a3628f81fc9d1717f420d841f186a381c6194e899c0e3132743c65f01d93a16210818518593a0e5ef8e0717c13a06030800301d90a4614880968d3f190c3a1869e9cff39dc04b46a58d4a025a73ec7330cbd39ee5498a8b0af22a1273cc6010bfe169273bc65f1ceb1ccc32846a58ca637dc07642918caa0a44348c62d0d4908ee00383a4801309f42fe828d1c761a74004805500b218845df8bc70d22381c11d8553179139ce03a807717ad39c61c185109cdb39b46014e6f82de38ca736c249184539ae3a0865a9cd3015401680a1021e38d603080971c6a18d2733c591052519b6391866c980b30145bc83c3180d399613681c7838e0912723ce470d0938fe71d8e311c7d398e3a086849cc31d0c3344e5f8c06180472ec2711cb709d472cc1c10489395e3a086da9cab19d40cf4e538c4218d40304e5183f6393e3308e4d8e461a2a725c0ed00c2392632d8e478e8218d2722c62d0d19390e3a5871b8e8a1c6a720c68d012e18b432a4e3f830a316271ec1bb03f538ee1468e39812e38de34e8e358e821932719c045011138c62fe841d0832313c7038c549c5f17fc2dc8e2d85fa17ea715c4b709d938a61c985109c4f17042dc8e11841214d23a3c1ed1c09072e70886b4839307240e585cc856f030c0e982b68c6718cc3a34e2581fa0b9a711c2a31c4317cc15d8e1f8e6e1aa63a286a88c6718cc39a85f29c3b0aa41654e1b81860aea70cc6110bf5385e2e785f29c2b071401246c78c661b1a359c7490d65384e3a38e118e921a9a397c2a10575199e39785b68c6318c433346f78e921bda707ce0d0b991aae39d86aa9c1b007c01085069c1715941c984049c130b1405c80e49c0f0d941f84e0585fe380e18b82c89c0302d40724dff8d0a1d0434e4dfd8632182a6fdc3b50bd20eca095c12b00e137e63708df78e4619820e2c1c3038a17326fac1331be70f8c0384df182660f840384def8e821bb2275c4eb0c1537b65c384a3171537ae1e9835d076937a61ec83b487bf0f7c0384de787b20eca6f2c3210c15378e2e18de18636182a6efc1c704791c463a287109bbb170c6edc5690c1537662e585bd030e0b926ebc52f1b9d37563a487469ba7174c2f94dd18baa17ca2b9c445088e00922b8c5710ae6025a6e7c1c70419) (ReplayFast.packedGroup 6 0x30ec1aa83c907493016029805b0bfa302470383f1180e0d541af845f180a0e8a796c1c7184608445ff4f0d8476014c1d581c70bfa3cb46148ed91e1a0fc2796c077075608ec0c080530bfa0a047348bf51c0e0fc45f98f0d86aa117c1e483a28757071c11d813b0462060403c83ab0aa62fb41438c2304221b0e7348bfe87570b4c11d80530d863c3428d83ab1e5614bc603821118753cae606821118853c36106858b037e3032361c079038e08ec0c08f0d0b1601e40e380530a360eac2978bf30d86309a786cbfb185e1b0e1408e68847707e409d8231030206240c38053177a2ee45e681c701423c245df80770502025c32686510e821ccc31a86df0d860b4c7868bc90aa608ec5e74f0d80a617f470383f1178e008c1aa835f041a2f1428d8ea987860e92361c18703122f3478481f9177a071c5df828103022ee4050805300ee025c32987230d86194439986df0c9a1d0431a823b179e183419b833b178608545e0423b80a6162c297851b178e0f2411d4ba589b610ba0fcc1810312061c0298ba51d522ee45e680a105063c240fc8f0d012e194439986891e3f38f40fd8e91177d07e60c38ea9050606045dc80a1174a17142dc81f905d604ec11880530c0617fc1a78bc106761e247874ea98302016c78f8ea91e53028475c8bee9d532e940c08189030e014c2fe82831e462d7c0878ba917f23bac05b8b95029601cc0a68f270d1a1c247544f279c7a07ec7488bec9e47014c74087090d1a07ec00880051c953c7e5d281810312014c1418f231e3e2fe40878e810e121a3471e81fb1e4b3a446164e8180a618f43318e809e470a0c5d2818100a6028404c8b951dd63bfc5d48bed021a02bc71e8e4f01d93c7e1418ba500a63c7c39186530d1607ec100800d0a36025c2c58f21884238c278fc283174a061c2e285b903f20bac09d82310302014c78f8f191e421e5479182970b0e28ec5fd856d0ae239d673a82009e470904490823517d93c865d281870b8a16e40fc82eb030206242e085ff0c1a131425e8bfb0b16161c2ce853917ee13b41e889f9075e27a278fc67b0cc22e940c385c50b7207e417581810bfa284c78e860d13ae3c1c14d858717f53c762fe832914253c6e5fa8e0717e53c6633d866100a617f408780ed01e602b425c814b1e2f05340cf4f15812e0cdc32987230d853c465f68ef717d13c1e02985fd021e03b40ce80ad1e0d2e9616a813b046206040c380530c0617fc5dc80a105062e941a78f0506763c3c19987a89e1f061c0c08bb9067606245e68f091c76091c1208235177d2e960c38189179a3c2414181811772028402985fd1e1a025c32687410c823c3c5c880291e222d7c5d280b70296053403f4f1397961d3c5e74f11830e3c3c5c8802903122f34784828303022ee405080531e1a38d2729ce530c993c3e0c38189179a3c241418181177202840298f0d012e19343a086351dd62e94015811100c13c3603b8073177e3c2e77f8b909e1317f420c841d1792381c5e34f07829a052a782c2d517813c0e6008e5918413c067808be69def070477b4f01862630ba36bc7330dad1b9636286e49dff096c1204ea19d42025a77ec64f012d37be04b842f1bde193277dc0a103022faa77cc0b1015e2f540c38bbc9da717f476980ed015a052a39cc73906793bde12c824296bf04345af4ef5945a0ccc5b14e1f8b8216e470f4ef180a602647784ef3814202645f78be904c22e52778c07d00c63b3c3224eef816603b276bc18102fd3aa632a8649012e104c20c841d1dae2fd235bc7450d6d381602980a1033a03b45b4ce7d0cf12d7e0888bb895071bd4362864a946f1c24324426184c23aa239cc7390d9528361e18bdc92b31c243154955803200f40bf814a924f1c8c329411b8c0617fc08f811b06991d3e2ce85868dfb1d1437e47398e761ce237dc655012d1b1e37d870d0e9d131e15182ba846308c436384c7030e180c2ff89271c0a29ea493c6030b8a16e430082eb05ca071c10882f504da25641948926898f1b1c11886030bfe28345ea84c706960d3c17a8954941b180c2ff81c7146e28344ac8329124e0bd41a54a0d8c0618045064a378c0618047798a0d84da08445ed49558bfa060c0c281ad176e2f9416a8a37141a12f450c494f80ae38f40fd8e9117ad131e4a784c71e01253e2e285b905d629ea263cbd500ae1b1c5ec827b046217f42e285b90676029c3d18a65151e29ec71d82eb098e062c5f249498d1207ea363c2310b8a17042dc860112920a5c14a8a7b0d8e0ca45b4894f05c6083c104851316be14fc5aa494f8b82180410d82fd0a263bf45b546c79506252414a8a7b052e17142dc894f04121b1c171494f8b063adc5f349498b8a17042dc860112b20ca4199892712360a6c17a895505c6083c1048513129e14fc4a44a838b8a16e40c38eef042a0bac77a8a7b94f60c947784a7b946e0ca44ef46c78b82086c30085131dee08542dc892714f60a5c545853f1c3e2a0a35ac6c70d693bde14a8309053625544a4854b12ad3bbe0c385c50b720b947778ef5852a3bce4ac833312353bbe2e285b905ca3bbc4ef8ef186662a3a777c5c50b720b94774c329064a28da70fc5870a6938160c0834e9447387c15c496d85460ae2188c1c1048508c6123823112da0a941998325151e0c4412385c51dea38144e582410b82)) (q (ReplayFast.packedGroup 6 0x2640528bd917262f8c77f84e907ae3b9c21c859d17cd12ee0738091096e063478e85fd0b72170c03a80b309460ca409e88a9034a06a44128a1f097212ec5028ec508e6029402f8e0713ea0f5c628465b81d6039c04885fd0b8a16e45ea8beb030a0bac60e865b0d46128c60c83f10046091472546a3864a3c7232dc0eb17d6061460e83ab01ce17142dc82eb01222f5403a80530bfa196c60f85870b1a1a8c60782450482008c12383f11832128c5d682991822028c13d8290975b17f44eb833314d51a8e048831317a9196e0488bd51c9603ac5f58185183a183414383ab01222f5403a80530bfa09141208023048e0fc460c84a314d6304c1a08c11014638ea1d3c053074d03ae35180eb021e02841418f2281d71a8c04880eb021e02845ea80b30cb638145d68b988d470244075810f01420b545ea865b17321a8c5d6c14d029e2eb47198c3b1c970c4c6074c3b848e014c77f825d18222ff413d802d051a018460acecf0d411a8e32d8b9901222f54075810f0142067433d833106261c8c60786a304823bfc123828d1821196e0488bd500ea03ac08780a102a2067433d83130e46303c3238241048e00a403e433587aa0eca119c35d076507e6029806881d70c9408780a101ce024402980eb03f22f5403a8eef0cb619843a087230c6a194c1198097066a2ff41d3c02d00c10cd6050805300c2009c0148b9904c20224608825d1dc508ee01483a6846717f42e285c10b723b2460f858b05d63c7477483e91832381c29c41f9821e0284048833503f22f6411d8bd31dee08cc5eb423b821e02840488053036e3c8c74082850e122f9c3468c1483f30cd40fc810f0142014c777865b0e8218d411d8b9d0052018219ac10f014209e4791423b80a6043c77786610e461a2c32d87410c6a028411d8f2300c20a14002802d066a30560ff8b5f8a36162a1d3c15100f90cd66178ef7181908ee08780a1046709fc79140eb81d6180c0c7809102f607e6029810f03f23bbc32d87410c6a1984391868b021e02840298f2300c209e413f8285000a00b478181ff1dfe146c2c58c2e83f3043c05080911e4609e413f8bd91dfe2f5a075c603031e02440bd814d021e028407380530bfa2f5403a80b31dde196c330865f0e821c8c39986350ca619ac0a080eb1832381c1fb83f9182e306c60a83c7005e018a075c0750b8a16e41758ee9064e0fa404b40918bfa17142dc8187031206040fc823b012203ac1758efb183a2fac61d8ec7181e09041228247003e008c0a583f1029a306403c823306763c746088f191dfe1c8c5cc864700f908ce0878c3b1df60674702867b1df21c8c5d686471dd601f45cc40eb847606040c481870c0617fc30081c701d60cd411984190842104c20e8e311db2162c2c3852f17e6312c624859d1d5e0fdc1f9834f04e230cc2198c450676092c1e78922866b17f42dc85ff0b8601dc039807917da2e6c6148ed91c0e0fdc22f847309da30ac26d87ac846703ac0e38091047606040c4818700a608cc5f680a1021e0cd404b8651074e1ccc0018e86866b071c5f685b90bfe170c143827b185e30842c585870b3a14bc2768c2b08e6309c26d845f066a2bb21d3c23b0302071c5f6810f0142394a119c23b0302061c02985fd074e08cc5af810f17e2190c5d48281005202dc04b814b0c9a05343a0864100fa092c7974233874e024411d80530466000c07682811cfd08ce1d380910476014c2fe8233029602b472543a78302016c0508eb901320e9c5f742338302016c1198f29050208e60298e34846704ec118805304660e9c7298239012d394e0298e528c872e547758ba8874f04ec1188181014202945fb8b9507ee3c345fa4233829a04ec118805301320e9c1198e34874f0264029807d0c861d0c3278281012d03ae0e38091047606040c4805317f230b40508077050203ac04b864d0ca21d0439986750cbe3c1c19d8c41042a30da075c1c7031230b403b823b03022fe408785fd1e66314c70383f1189a00841af8411083e052c6238c5718b2053401783c307ee161c5d1859d1de2092c61b4091847607e40c0818900a617f41698091183a2fe40e380a1021e30b4620807705020844605802d037239a403086350e821b6c30f8f3318a6381c1f88c4d00460d541af820d002e311c28d80eb07860e9a799c4170836313462c8edb8a5e162a048c23b03f2060402985fd01223bec5f5810f075630ec7638c0f04820914123801f0046052c1f8814d183201e476d87430c8601f45cc8eff18220cec13d8e3a9db7193c33b809706560672763c1f918760eac11d818117d6043c77d805300ee0a0471a4c3b805200ac5cc8eeb1759301e029802f079e018a1d5c5fd1d8d024611d81810bfa071c1d5809108321084209841d1c623b642c585870a5e31245f98c4b07e23abc08783f30b3a00840148c451866052c1e7824b029a3bc21d5cc07005a0eac36d87410c6a071c11d818100a630ec5f680a11db53cc61438c2e98770eac36f87330ca20604029805b00ee0a0461d809701423ae4797c21517dd3c362a9874f17f5301e1d586df0e6619440c080531e1a08447968be900ee0a046034f0d87561b7c3998651038e060461180771877014c1408bf1180f028404b4c0586760a4a1d5c2d30476014c2fe83ab1e1a30140df8211041a30f428d8e0707e2) (ReplayFast.packedGroup 6 0x17f411d823117aa1cb47398bd71dce025c2a98e0707e219447568bdf06aa0d7c3998bdd0dbe3aa2396c09100a6091477f8023036a2e4c0398029012e15ec326851b0a461d045ef865b8c6a1cb211dc421068201740c1805300ea025c32686510ca61d0439987230c6a1b7c3448707062615c411d8beb17ea2fb4788860d094609141d384cf003e3c9c084845b05a6041a11dc4210682014c03a80970ca21ccc36f83130ae2194c39187070c9a1d0431a86410cb618344a484a31852090477f824704762e824a4c34100ba060c2e085b9099e133422d84db1292309c61583d7129f14d41dc49498122180c2fe8eff1dee05ec471819302a20e9c5cb465b88420d040298075012e194439986df062615c432987230e0e17042dc839b0a7a196c60c86db8c1a128c26c84cc8cb710840298075012e194439986890a463a4c324c5fd185218342518b1e8ae3014c2fe83e707e2008c1aa835f048a30946078ed90a463aa2264c3c708510d0602e818301220284051809917a22e545f7405d81d601740488053176e2ef45e6807509923c241a08bbf0ae22f3c142851f0af6028c04c8f0b178115c602e8091176e03ac5e68341177e2ef41208f09099201d4029858b0b0e146c2b8857b04f20a5c5e0457b9c8207f21a0c05d01d62f347848bbd099202445db807500a609fc1a08bcf0b16161c28d81fd0d1a1c2432a80970ae3028c0528bc10b3a2f2a1a0c05d177a03ac5e68f0901222edc2fe83411792128c2a9860d16490d0602985fd1c0e0fc45e3835506be148c5e2802f07860e9436d87410da60dca075c05d03162ef42648091176e01d41418185177202842e285b905d6014c2fe85c101d60cec77486a317820d045e7858b0b0e146c2ce81fd0a722f2c3468e070e122f2432a840f012d0d062648091176e01d414180a100a60d0434687090caa18f404b83e9082a107c76e8bc886830a0c74640eb80ba062c5de84c901222edc03a8283030a2ee405085c50b720bac02985fd01d607f428d85710b162f045e78523178e381c5e4841b012e19343a08641068115c62648091176e01d45dc80a100a6180c2ff8289069e29ec61d8bcf0af637fa264c1b5037609145df40eb80a601740c58091176e2ef40c28bb9014203ac03a82830b8a16e417586030bfe1a3434287090e82195434e84c91e0a0d3c1498a7b0b1a15c42c38bce8993062c02e8091176e1a34384864906830d0425dc313177d0d06048818b176e01d40c28bb90142090477f824704762e42075c075050617f478f868d0d0a1c243a086550d3a025c1898bbf048a0904011824707e20a345e48bc10836103c789405d8b8a16e407380eb0cb612ec16a82eb129e01742648099068206144a48b95972a3bfc360c31317d90d0616a80e7012206341a080b305aa0a0c0298313066e08040fd851b036a06dc2c582451e062ffc6178b9b0c1a09840d389e2866f17f434686890e121ccc33186c101ea0cdc26084c5175a06b450344c985aa253c05980750506039c04880531c7e06341a08c03036e07ec34686890e121ccc32a86630d82025c07a84c9066d38fe16a8283129e02cc02985fd030a2524793868d0e1218f433180f508b60c4c2698f1109c200b45fb83d100c928de2fe841b083e3c6a1a0c091031a310461b8341146e2eb202ec0eb0cb612ec16a80e70b8a16e4175894f0506014c14480a3176a01744a48e3f18b1252616a894f0c0617fc0c2834f175a25244ef4e3f80ea0a0c71f8e53862630b271fc5fd048a0904011824707e238ec20d8c5280bb014c14182d501462ed44a780750122017471f860d08423c5271fce3f1e0239361238240976b162c2c3851b0b1a2ed4100494f85060244261894f0d1a1a1434487090e821ccc32a863d0d3a1b0419b860d17ce161c2c68e4d17b2028c1494e4d8b0e0244029859d17c6029420983d1012e00040324c0386263c0c6018341175a278c09e84bd113206a44ec4c0398463bdc6014dff850a014c05180970c9a19443a087330d3a1a2414981fd0b1a15b428d8eb6987709e42c585870a3616340fe8bb59bfe0a4a5d1c24517d91cb61da83bd00c919be3a2872d0b6d017602980b317462fd4251841900ea016c793868d0e12195431586630cde025c77780f502823ae4052805d08b6117c0a68bf717e63bcc1eb81b707660d5400b4ba38bfa381c1f88bf30046117c12280f517da198413f8e4d1c7912ee32d80eb01ce024402986030b8a16e4300828305aa0bac78e8ee90976130c03a8949031a30ec61b80a31e4604345da8ba3062604f461688a9048a09040b781c104e92e8e2fe8ba304021a343848655012e0fa42be8c5318b2381c7724c3b85aa28da5d1c51b0af2162c62c4a3780ea0a0c0298313027a30b412282411dfe06d41238ba303f60264014807d146e1a324a4c2d505060614059807500a617f461d8bf312922fdc27084d308b603d433087230d163c9a4a4c18500a6029420889489877061403a80530bfa381c2358bf509a60fa42708bf7014a252604b86510e661a2479344c397ca06145e844bb9dd20b5478e828301ce024425b818d09760ca404880530f2a252422f84c317be30ec04b86510e661a244a749498f2a12dc073809100a617f42dc85c3140a11cc7038be1083230ec04b8ec50ca200443998948987717f470380910146))) (q (q (ReplayFast.packedGroup 6 0x196c0c28c2d085e315a32dc63900a601740e380911ce6162c28d83c9098600242c3859d0b1a2fb45fb842f850210bc04b84d50cae1b9432d463980a601740e380911ce6162c28d83c90986161c2c685fd0e5a18e421784d50cb61b7c37087330e461944330809705022f5c616818b09a62efc22d810f016603ba32dc0530bfa0ea41d2845b06b6134c32d4639879200242c3859d0b16146c048805d038e39cc31c472d80a601740e380911ce6162c28d83c9098600242c3859d0b1a2e9431ccc2b050208ea261c5fd0de21bd439986c50dbe195c1d2809706aa0d6c14083f118510eae3a086ed085501a676786f0801301740e38009184202441898bd88013024402e81c71ce601a4004858b0a3614bc13d83ab030a130c31c83c9047518e6048805d038e18e2261c05d038e0244261863997be189e1898c26898701740e38091083a394c26143ab80ba01a404881c70e5908ee029862680130eac02e81c704f601a4048863904760024396c6c117a108ee20d823a8013024402e81c7030600245df8313176d0026048805d038e39cc13d8053012e0eac32687410d3a18d40c180690c72180c300800918463cb4108802d04da0a340308eb5021a39bc5d74009812201740e38e73062608c411a80088c73024402e81c71ce6014c5fd8c2f030a316471880970c9a1d0434e8f2b04920a321d5c05d038e024478080530122017403481c704f639cc2fe83ab0c72154c11d80970ca21ccc36f831317a2130c5f081831c0e0fc45db8bdf06aa0d7c22f8a0d0745196e02985fd18a6381c1f88c4d06aa0d7c32d423b8bfa28dc210823a8c7339cc5f68bd71d0a060c0c28097177e30b432786510ca602cc3a187330e4619a432f87070c5a3b6422f832501e918b630680b30946050425984cc875739cc2fe82311dd20b4c1898bed1d0a060c0c28bbf185a02cc762860d08be2c942518ed88477107c0c2872c827f381c629406980d204fc2c3809100ba071c2c88f00827f17fc301818f00ba01a42c3834f038e02442fe823b06762a4c5338a8b046a30bc5eb860d027e04f41998c2d03162efc0878e04847701740e380690b0e09ec2ff8603031e0d3c0488053067639cc1488a93151615f478040698bfe180403485a481d718b4627841718a901a6075823b0756092431c80688d03193404b463980ba1a040c58c0b04223102034c23b0756092c2ff860100ba16b42c5852f00d20eac13b858d0c721ccc3508c048d03043c5dd8211178501a60298069180e0f2462283ff173d0eae02e858b0a5e03ac2c681c700b630b40c5827b177e301460a8ede847717fc300805d0b5a162c297858d0122071c73980530c0608ec13883f70756309c614841704f638e21d5c5ff0c0201742d68603038e08ec13883f70b1614bc2c680911ce6014c13b831306762f7c5f08417052108ee02e858b031e180c2ff834f067624ac1998209122103ae0c7805d038e024430185ff0c0203ac2098421083210745cb8e311db2162c29785ad18920fdc1f98eaf086605ec1388c4502a2092c1e7888081d71634048805d038e39cc029827b05250176048805301d601740c1823b0b0e1634340894917aa2fac60e83ab00ea028404b864d0e821a745e28c0518212f1602e818312922fac050809117aa01d4340805301d630741d580970c9a1d04376823b0b0e16342ce8c1b1747136c1e8842e92931a0411d858b0a3601740c180eb0122014c4a48be517f201d40508bc5179630dc19d8c3b036a06ec5d14bcb8b0e162c2fe85c10b72167429c8c571c0e103c6294bc5812e194439986890af63a3c7924ba3848a30b24a4c6810476162c28d805d0306024402985fd12922f440508b971742091401181b507e215ec03c8be0974339cc5eb81bb0af52e5e2fe8419083a3a0a4a4c6810476162c28d858700ba060c02985fd00ea25245ca8b970af6106420e8f1a972f028c0528bef0b3a2fda5cac1b503762e8a4a4c0750d0208ec2c5851b0b0e014c2fe85c10b72028429c839b1c0e25240da8011000a06ec1228ed90832128c04b864d0c9e194432987410e861ccc39186350cd21a243838061028208041998193099925262c6857b03fa104c20c868518a21d042ce869d180a30d2149c097067638dc1494681850608ec2c3828104f6303c6088571852e090211dc23b06830a1c1418c1e84770d04075809100a608ec60f8be718b238c403a80970c9a1d0431a86810ae230bc1228241036a07041238c0d005a15ec032854303b115c6048831317cd08ee1a080eb012208ec60e8be50ae2394a396ce8918a5196e7548c468ae302445f2807500a617f41228023036a07041f88c0b18a600b420d857b012e146c291864d189a1d0432d423b868201740c180530c0617f42ff842104760d3c396894900ea025c32887330dbe15c45ca8beb183230443068b96972b2e542ff860303060d3c2fe81b5036e0914781860d17da30a45cbc33b094629aa5cac42100a601d404b86510e661a242ff860303060d3c0fd82d30c1a2e545cb8bf509461a8a5cac60d172e0cec5ca86a2972f01d421085fd14d637fc5cac4a3186925262ff860300ba060c1a7842101222f545e88bd917ae183419d82450f5206d46ff472d8bfe180c02e818304760d3c210809100ee0c4c5ea8bd117b206ec19d8dfe847710841a0809100a6) (ReplayFast.packedGroup 6 0x5ec45046398b8a16e450682eb1dca0c4c3248639048128362dc8ee50c0617142ff81830316283411082e3069a302c5d2472d85d62f2416a8a2b14620c4c194856f185227743968a2c89770b5425d4a3786262f7a4fbc00906262df2324c649185918e631c8a3718ad18e62dc85c10a7a17f431c8c1f182e3074251851d141518e62e185b908e617f424e8a0b13ee147c31c8c4e941b16e42e0853d001217f45bd8b8d170a37b45068b8a98af0a545d246258c4a1912626c6010811312e7508080946f128c51b82d5183931262fe8c2d0986311e3068a1297bf17f42e085b9184e14f45ef849d1415311630084091867101401e8df0984b08841714c1b80122ddc0548b888c9330bc2e085b9184e14f45ef8648976f0a045db4c0b89463102601ce1f0b052fce5f98bce97ff0a0413d8c2097ef1a2c71e4bcd8b7217041cd853d185a2f7c5e64bf38aa62efa5efcc2f0a46303a5e6cc2f181e2efc30682d514612ede1418c0e8757025c1d5864c975b395c31a4ba58d462eb25d1c33b17592e6617d82e296d33a2c61c4b218c1a16942c88b28951714d458f4a0d8c1a148c58f49498bfa2ca459085791635193e04b86e90c9d22ae5b481a2910339d404b472d85320902382c15114191ba63a186e88dbf014c04b864d0e8218d403280050af51b0e6078eff17311b0677f84088cd3025c73b80ee8cb70f342144657886a16b2048c075012118b619d88aa8c4f06d42bd44cf88b63b1209fc2d51e45046e13d82831821024605982d51d89017e014808080bb17f41f84009812200240518099014a01745ec8b9317c60fdc3a78ba480bb0c4c02e80090146029409f862d0c4e046c0c281c70bfa309c6168c2f1856183402f83d7155e0ecc1ae83cf1849017e02e80090146029409f862d038e30bc08d8185185a18340c18bbf016630ac6138627011a014c2fe845b099e0f5c3828aaf0e66017c32f80ee8c5b161c76d8c330b3a312a09fc11b030a060c02e81c7027e189c189862c8c73316422f8bce8c5b170c2dc839b08e617f45df8c2d185e117c3068ae28c4f046c0c28009014a026402e81c7062610be6168b9b1856128c1fb8c28827f002405280a300ba071c2c3831318421674615411b8012028402e81c70d81002602e80910bfa10bc0048bdf1c0e3b6c5d24009885e0024048805d038e39cc029811b03060614440813f012e193c32987430e4619a438386271db60c4c76c8bbf185a18b4617411b823618e432b831300ba10bc4408091038e39cc029872d1292025a32bc14d062618e402e842f023622040c581c70e5a1b0a31cc05d1db62a2a08dc05d023610bc440411b8c720174004842f027e196c04881c71ce6014c04b86530e461c1c32787430cd239cc0c6811b0282004c189864f0e861ba41f68ed882370c4c2fe8bed176e30b4617860d099a06540c98a6b0236217231cc05d001210bc09f8091038e39cc02986390dea1b144408657012d196e217805d038e1b7c0c2865a946f2f342518bc88dbf10bc02e88810dbe0c4c51b4a8b885e01740e38626946f071c6138edb0e59220614081c7184e3b6c44046df812201740e38e7300a6025c36f84b10626252632887330cbe19343a0867500ba071c51b8bec8c4b1ccc312472d9db2106c61746c3812201740e38e7300a6025c32887330cbe19343a08675085e002476c8bed177e30bc54582610d851b7e02e842f038e196e18984c2827f17f432d8f21189a3ccc09f465b8b0e3b6c2ce8c4d0826312a31cc42f001201742c38edb0b1a16746268bf31746312a261ced9094630b2217c4c3085e024402e81c71ce6014c44080970ca2194c39987230dbe1c1c31c865b0e5a06140c1805d038e024402985fd1e020c4c4a48c2b177e30b461483c708be0fc41aa83a2809317f43008089003a01241f884049797025c32687410c6a019232dc42f012217f45d283f10cb60d7c5ee472d86261cb431c809100ba071c73984c300a610bc44080970ca21ccc32f864d0e821bb433a8c2b17da0f1c51b8c2d09b610a25e2c04901112ede5f6814f175d1cb6189814d0c72024402e81c71ce6130c029842f1102025c32687410dda18d40048c2b17da0f1c0a88b9b04c22ffc01684290326018a36dc053021e03ba31cc09100ba071c73984c300a610bc44080970ca61c8c38386510e66197c32687410cea1cb45d28bb7185e30a44a48bed15161b6c32687410c6a002402e81c700a605341308bff005a0ffc31c8c24976f10bc3968313174b01740e38091173f08c47738be68db728dc36d8c2c946f024402e81c717ae014c51b4a8b80ba071c5f6809117ae014c3018b9b02f605445068c2d146f062c5df810f1dde0c940ce4a0d8bfa183425188e29293060c0c28bbf185a117c30684a3099d22061408f308e5b130c217809100ba071c739805307e61cb46178c25050e196c04b472d8986024402e81c71ce6014c14080970cb60c4c5ee465b8c9a1d0431a8053005e18e61e18064898710bc02e81c70122107c780442f801201740e380910b0e1674217841118560c4c5f1442f8012161c2ce858d0b16146c048805d038e39cc02985fd0792130c31c842f0cb60ea41d2845f06aa0d6c1f88bc903062fd232dce730dbe1ccc3288097050210ac615442f80a601740e380911ce6162c28d83c9098600242c3859d0b1a)) (q (ReplayFast.packedGroup 6 0x14d42c8851f1cf60ca45b141a18b8216e42ff860103410a462e285b918b2128c5d2818305d5065e07580490b8216e42ff8601032e306461a8c5518a618340fec5a50a6a164428f8b62832f17fc0248603069603c407585c10b7218040cb81fd183a06862d28535034107f60cb818d0b8216e42ff860105ea169429a85910a3e3bd20d0c5fd094618344a48b250ada2c7a0cbc0090bfa17042dc85ff0c022e3460f8c59043e128c17a85a50a6a144c0cb82d503062f3a0cbca0b141e14fc504418d987230dc251860d187230442fe85c10b72147c54540f181d6012408d80750c0617142dc85ff069e03c460c8c3518aa2fd402b833b014e0684629818b05d62f2453d82d513c60c4c2be856f1852393414840f1809203c40c585c50b720bac2ff8603069e065a078c5ff0c0601241a780eb001206345bf8c1117de2da461c8c3700ae03c20d0c009170e2fd462a80750bfa3c84306809714d6193409e8741117a19d474e81a1033a136c0848df318a1065e24e8ba4831b17fc3018049069e03ac2fe818d03fa0cec0cb8c1f1d923074251879901e107f62ff85fd0c022fec5fc84a31641065e2ff8603069e17f419d8197093a2994535856f1cf2299a0cbc0a700ae046c03a8c591e42128c04b847f1746194416987330d12087c0fd81b71819063600485fd171a2ddc6f68b8b06761834535412580ae07f207dc6030c02396c12040f1823601d42fe85c50b72128c306847f174a29ac175812510ba066c0cb84cd012e249c38340eb8c020124075824501e206d400d811b0b8a16e42ff81830b16161c175851b0c9206140c1800916f637b45c58b7300ae1a8c0fe80b305aa0cda078c0eb048a06d402480f1085e3062078c5ff009218040758241048a06d401182470b8216e42c5858701f6062c078818d0b5a14e42358de6831b00245bd8b771d72015c19d8c3a81e3146c0da80230036046c00485c10b7217fc3008b7f18222f0478280570166080c2d685390d1a0f646f3870900e2116c331810901e103ee2ff8603069e008c00d811b00ea17042dc8601031a194c2b885ad0a720f646f380fb00e115c60048b8b083215c2329c023001217042dc85ff0c022dfc61b84a30b5a14e45d281051bcd15c60048b7b16ee3ae402b833b1c7503ae0758570885f015c61a8bf50676029c61d40eb8b1601242e285b901d6060c1758313085d19266fa85ac885f06140c1851b0236303c6168bbf00ae128c05982d50d460cdc10040eb809203ac0c58313023630846078bed177e015c19d80a705aa2ed2075c3130bfe180c024834f181e10bc0754571862630a2261c12b08b112ee3298096885f015c2ff860300920d3c4fb84bb062600f403d85ff0c060d3c211811b00ea17142dc8c2117da30b421780a71746106423f809705a60bac32881250e6601c434483d91dc112ee301817b062617f46108b9b17da30b40a8833b094622ba23fc6030b8a16e42ff82e306962e92091c47f08fa01c2075c5ff09da17f46108bed185a30ac19d84a309b62982024c00901d62f845ba8bd500f2015c1418049173e2f9c77b8eff0482091420d8bd31726091c00d80331896027c04d8be31bea2f42024cbd50506015c5f080790e9e162c5f1851b081e012477f8245172606d4091404997c21d3c5f1840f0b16146c7728bd500122dd42e285c10b86130c04f80a917262f4401e8049030612ea261c28300ae2e8225dc1a502de01c410e80c1075a074401240498b0e1d3c0244123813e15ea075c0eb00122e1c1108c3c81d712ec1a080eb0b8216e4261818502463bdc77f8245004615c4324807500122dec5c68b7716f22dbc02b841b0066026c752457182463bfc6264123898616e409184bb068203ac2e089f70ae20f6429a863988d60ee22b8c313185e303c28f8638898717142dc812305d612ec075839b0b82130c77f8245004631342b886498a6a37a22b8c0090bfa2dec5b98b8d1bda2e2c16a8c4689870c4c6178c0f177e0b546244123897603ac0c1818b098615c41ec81230d82006c01e82450c911b062e085b900e203ec4a74649862630bc5cd8bed0e0a30b22b8c0090c062e345c58b7706262df477f817b0e0a2dba261c18b030612ec075839b0c0215c432486c1098519262e285b9184915c62ff84ed001217f45c68ded17162e245bb860d09b62c3a25dc58709760c4c2b88c288a7b0d7423883b28977161c2b884bb0b16146c3a78bb70a7a0c4c31c4049852e012231cc18500ea30ac5f68c0f177e103c054862580ae0b54440453d8b8a16e425d82eb0e9e0024300818d189a14f45d28c331bd914f62c3874f034e0a6402444bb8b0e15c40c5874f030603ac1cd84bb09870c4c2ff84ed0bfa30ac5f684c3185a136c5038333161d12ee2e285b905c608844fb40eb8b723b942e0853d0b8a03ac60c8c551d661cb47728c551d6616e42e0853d0c0617f40c1818b18a6183458f8313027a30a447e8eff02f503ae77283410b72170429e80eb1d2a01d430185c5141a0bac31c81850c9212ec1178ef71dfe0904122817b048e06d451b8b91182e2ef45f586c317fa0d6c05981510066026c00b862500f92e4616a8bc717722e44291809b0af528de51b8eab0a3e28de2fe8a0b027a228225dca370976392a324c5b90b8214f430185fd183e2f3c62782d50a42282c780813d1dfe) (ReplayFast.packedGroup 6 0x1bd610086e79d2e0e922bdc0570af51b6602b88808dab00fc6f9462180b2188232dc0a50cb51b4613d8c0481230a0c048405f80e6017a367c0091bd90196029806480c3014c030406780a6019a031c05300c507ee02b81fa810301cc040414180ea05021d2c059074901f6039807c874701641d143a980b20ea20ffc05703fd080e02b82028403015c10040f580aa03d2077c05501dd03ce02a80f287db01e41f6407f80e601fa333c73b0ccd1b1639d87128d2b1d1434a46718e8a19c232cc7330cb11a063a086808c3f1d0430f46c38e821b9a0dec6d103791b0636886ce8d7f1b4435f46b18da21ac234dc6d10d351a8e38686fe8d331ca438f468d8e521c52317c7490c5d1a263a487188d0b1b1439346838d8a1bd233fc6c50db119ee38487248cc31c8c33d46238e86188a32fc7430da919563a186828b6f1cc42db462f8e5616da25ac701096906f633f81bc802f18bc00b46298c52005a311c623002d187e30f80168ca702cc076c05501d919460258e08895317f425444ab8bfa12aa256c5fd0959129e2fe84a68c9b0f9c024464980123b2a321c365076518ae0218df08c4f00245c6458380122e2a2bec009170d15c60048b848aa700245c144cd80122df224dc00916f511fe0048b78885f00245bb43eb80122dca1f4c00916dd0f7e0048b7487b3100430543518aca182a1a4c61d0c150d063948698866f185c2d64293863209b2118c61b1bf907f618e856904d906ee13d80a706760a3208dc569080903ee02b82d51ddd03ae1eb8438815b0d443038348812f10cc202404981f630f40248181009202b407d81a100f204ec2e285b9030e0b9411885ff0c060d2c5d283e9012e071c1098bff01d62ffc6188bf100aa029c19d8e6d1c7503ae03c818717722f04217833b07bd025e024813b0b8a16e40c380fb05ca08c42ff80ad0c060d2c5d283e9034201e414981bb023603ac0fe8c31066e2fc472c80a7067638ec04b8651046a1ccc5d7865f06810cde02486011dd61024205812f031907f60c38bb91782029c78740fb8092060402480ad01f600245c382191832087c60481b70236061c5e4805505aa07ec34287410d3a30d409d823117ea029c19d828d046a091c75f40fb87b2086410f818101d717fc301834f030e0a4c2e285b905d60f6403c813b0462046c5d283e907d610bc0758bef17d62fa416a8b951e4e1a3438486550c56025c04e8643015e0cda075c11b030e0a4c0758eeb08fe029c19d80971c761934123874104823a7c33a814d093503ae07580fb03fa0cec75a8e3a83fb2e746008c21049a07f224ec01712b21a3224dc19d02162eac1248bae88ff0a4c6088bb118023c140db8e51068110be0c38bb917822eec053833b1c76091c1248241177d0f6603c813b0462061c00486030b8a16e42ff8b7f16e6060413d8055069e3ae45bb83d9067609040e3824705d638ec1f48ba287bf071c02c87a1178e3b6c5f943d980f2061c0048b7f1d722dcc5bb805506760f645b880af021606245c58419012e193432887410e6619d432f81a301da03bc16984b917490f660048b7d16fe180c2fe86011dd62dbc138824b124a062424d8b8a868302bc08580ec815b00240568215042e2e0219bc037002d02b60248181015906ee19b8bc2834300245c040ad8092180c2fe81a107be02b477f8245003e052c0bf847f189902b602481870b8a16e417581a1044217040dd8535043a0d04056849d085e042461e8187027608c430185c317e60cdc60983d902fe0ffc22c449d87be11fe0978df287b3061c14985fd02963b4c0c480210cc237a43918bf707b110be6f983df807e180c2fe895487b32f3461341bb809206843a78221043a300c14b8241015b180c2ff834d0092061c2e285b905d62edc61e85c10b8a07445d28187052604ec118860100f20fa41f58c2317860cdc20484051dd600f460981bb1c7a1a3438486550c560f64084807106f60094056801707be2ea401b8be887bf3bb461f43d98caa198c04b80ed015e2ea40548bb2866f0b54609429380aa015c5de41a1827608c40c3800916f62e1c5bb8b7300ae0a0c03c82d503422e3420d855316fa090477b8eff048e2de45b7809b03fb00cc62541a180f2015c004874f1712306c20780970ca21ccc3448b5f040606d40dd824516f90126004804903422dd410c8bda83430c4c02481c700122df410c8c22826303dc06040eb814e026c5ce404983fa06140fe80eb17c201e40248be503422f9c306829317b62f9c5ec800916ea17042ff86010262087c0c68bd30b4a144c5ee85910a1a2d62149c009188a2dd20d0c29317b62f545ec8be5172e00245ba811b0262087c5e981a1013a2e4c01e807107b23b920d0c1b703410a4e5f28b9717aa015c08d8bd900122dd42ff860117c602ac5ed821f17a616b40db857b0a36160a0fec0eb17aa015c5f080790092046c5ec82310c0617fc1a78bd10676029c0fe8b9f17ce106c04b864d0e821a7471d8c05048e15b4313824283fb029c19d8bd500ae08c40fe83e917460b4c5da41fd80f207f4148c58d0b0d07f605380570525068602b8b5f0af5065e00d8070831b010c1ef40f18b2a38e2075c0f1030a03ac024818d18aa314c3068c55186a30642e085b90bfe18040fe418d832e03c40758049052206340d08c1d0b8216e42ff86010b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x13f42894c498782327a09fc283027d14ee35482be8a6f14ec2dd8536988f34c40878d6a988b0f0c6d94c3b8b3e08aa61cc3d1192530de6cf824b1b5530d60ad87e2986730cc6a3815519c130ce0ad814f19b530c62208ba0985f173c3074c2b8ad2021c2064c2986b60fb23f1c7e300fd309e60e8c92941b00540028a0c984b157c2884c21805e018c1ba865f0c6d307e18c829906a530761e383cd1b610be62f382f917b125661ab8958851f30541474c1b821631a260ccc19021e04446794c1999fa043468c4c178406393c07a4c1198de042c633466d8cda0502607c10f1ae1303664b8d37021a344a3b9c3210ee5302e087811119e91bf62b381f30dfa0b22604c4fd0a71001e31d86e1078e0e8c00380628c4318840924c05850a0492384c4290e121bc2601c03d00e130061f683730dae1baa5ffc0b102aa05025fec0b301e91bee02a86fa8b570db42e645a78b4e18142d54bfb941e10225fcc6890d4d2fde2208bf58bda17325f9c2f10f3d2fc622484a7170a11ca5f7c5551c86183a5f6c30917b12fae27e851097d30ab406882ce87230c842b4808704e10dfe1bf839100492f9e6db8c99078636f25f2cc8b1b1e0f0c6c84be38bc62f623c7c78f0e2d2f7e0f282d0868f0d1c0324bdd849e33925edc5e30bf52f6630a85fa97ab07544b64bd3853616b25e8ccfd19ee054465f4bcf8d1a1ab25e6c2a1018e0aea5e4c6ab12d92f1e39b86a912d92f0e11a83150aae2f0634c86ba977f301c72480ec8b5f16bc2d88460977b07340e785cc977701e420c868097730a0c74d4bb7808201c25d8c54f0a962b1a55fc5450a92150455f4ba989e6143a4aac95507452e2e25183ec96ef0ba40324b258a5e0832545c35d080d19b6336864700fd1f8e1b186448fc3159428847df815e02cc65947dd8c4618da334c0550cd11f5602780248f9304cc03847bb8a0617ac2e6469f8d3e0a3a079ce7f01e51e7e154831f05951e0635586ca8ee7021c0bf476583ca0b22180c0dd06020b2a34dc449095119c634d87650ce21f8425984870f911a6e34d87bb17522dda34dc6710fc21f742fe869b0c1618543cf83290fc51a6e5db87df0fba01cc03b86050f021f542b38b8b0ee61c8434d82530ce21f84144828b0f3e0c241a547818ad21dcc5928605176e1f7c3ee86710fc201cc03b87210d3609541298bb115160754144879f0f921e040d8830306a52ede3ee85fd0ce21f845dac6110e591f7603a807900e601dc3048321063e1dcc3c082a3062a1aec1a0869904aa074c0ea87d50a261f745d5c4ef0ab52ea633884870fc12e161b283b48f5f184430547ab8abe16b23c7c6b105711bf62e485168ce31f8c33887371c2d19c637e878f0faa19c43d78459070e153c3d547af8fc601d403c843b088611043dd87af094b1314252478f8ce22e1439b86b717561f243c7876509622ea25d9c44308b12ec6039807716e12e2e3f1807900ee157c5c587de975719c45d54baf86020b425d5c4af17531eec5d1c44317430e4c22c4b9f8bda11ca5cec5ed05c92e6e30c829b0b492e5e18b81ed05a12e5630b860a97270c5c3054b6985520b3234ac317059519c63f185cf172a17cc3b28b930f7617f403c807300ee1cdc34a86b70e362c94338860b16d21dcc12a81d30fba2c842ad87d509de1d561c985168ce301cc06180750ce2058425987c90c361e7c0c884890ea92e56070878101862e1439b86a9098d2e4e06187e300ea01e425784b10f921d940708781170a1cdc35486fd057616d425284c508ea1eba5c8c6b90d56131a5c6c4b709512e2e3ee85598ade15623c7c7e300ea01dc18a833305461e3c19487810f3e0bb418f861b171306c41a64b878a0200925c2ce170fc52e0e30c829b06a52e0632f86ee96ff1cdc2f94b7d8c32182a5bdc0df08b12de628084ff00492dde25787c896eb110c2534b6980ea01dc18e8b6896e703841674b718516094a5b7c69b04a92da63c08b5f85460c52592c5650fba1f54590c07900ee2992545c60900f201cc03b84b30eca15842b485650fbe1dcc3ee87d509e6156c390869b04aa094c0e981d505161e043cf80e114f70bfc1684a67852a0d2a532c4f30ab528de02b86e31d32391474d800d02490cd61ae8334941f3af41f84a0d874a2eb40324a0b9cd619024fbc02f01460f3c0324959805e0f0c1d28955975a018a4a7c5690815252616a80ec85bf11c41eb810705be0eca493c08702f5249601080b901760eec292c5250a561732440c5070b9909967378265067d0b7e16d82df0f430da41b385cc8f3339bc0b7826504c613ac19f81b2868f391c09240fb85aa03ec72781fa867f0d1c19f860a8e9f0f5c1dc474984c605d474f474588e2041a393c72703fd1d0e15482c88e830f6c038473b80520f34399c2e900c5166e2b0859b0c15168614a8e9e8b3f16842cf860a8e63026401480608e5b1584305472b86ae0e8a394c19f00fe3ac433b47279d2e0ea2314c0ef1bee18a2134c26904ce182a392c46b07650dde32f83768e47117c07a471f8d02395238cc01f03ed1c560cf83630cf11c4e1ae83ba8e1b07140fb47099d9e0192383c521066f0d5c1d2426f88620cda135c26f0c1209aa382c04704ce05cc04447019d9e07e21b1c65901910d861b183610b991bfe0308e490ca50ba631b8eb100fd0b8617085bf05d1) (ReplayFast.packedGroup 6 0x3a4413482f93be20bc0748a589f2b173c2e98b029f2715042a589c09f230d741db4f8f939a15344c84f8d89e615527c5c22b176e08927c4c54316c13dde2ec8f769c57063c7154f879ed60b227c2c95b03aa27327bac5d91eea183a2edc5d90bb6280a7c1c30306993d762a18f5c9f031ba43774eb783aa3adc5d44f7f8a9e25d27bec4451e313dee2f485cd1be7140c6f940978ac20e1c04b4f418a0a3d027bcc4451ed93dde37b843d098a118c07382ea9eeb1b1c2314f7385ea3b2a5e9c56108662f4a765c6191d951e3e3c78ba88d8b1b1435582bf0572030c2d98f718a1e11627b7c5731edb0e0422c4f6b83ba07ac0124f698bd6082428183ad0a713d9e2198f658ac210327b1c44b0f752a0e54184289ec31b0c3204b7f8baa2dfa7acc2f31eb13d7e503832d161d3d16041817e9cf739ec7a28b469ebb2c6c7adc30917c53d6607082ca9eaf0a2c19e450f86e2143a56fc4bd09822b7a7aac4af1651211e25e84c1108d294625e8a509ea713cc2ab4f51895e2c527a7ce1b0cdd199635486649e9b0dac1f84f4b843a0f927a4c7a107753d1e05f810697070c245c14f458ada2cf27a1c4491e313d0610385389e7b17ac79e4f3f8abe146279ec3af0a710cf60cd833c9e77010c1134f3983de146279bc4f70af2155a79ac3b30a6d3cce28081df0a2d3cc606784589e5f13dc2b685569e133c2422c4f2d8b0e14ca795c55113153ca64e3855113193c9e1f8840a9e4b07bc28a49f98ba617544fc4f238b9e3882790c56f185d3c7e2f5820909fa14d270dc43b0b6a386a528c4c114a13c762af87ae9e3713146174f19876614e278ac5651d09386e70d84589e271594788c39317d52d4674f83e4957b2d442a5855115792d465a8854f15993c3e2b585a49e1b12cc47f4e9d897a3a7244bc4b3112d3c2e2608e429e13035c24b4f078bd614142e64f05962e12bc5994f03898a12f4575499f933e2c3425888ea933f12bc25988e0933b020c1ca840c9117267c25789a89113222444584b11339222625784b311113c061508e209dff28542578a089df712bc4714ef9818614ea457c8af095e22c277ace9f08193b8e2628ae4857b1aac36282bd1dc6143a779ca751de312cc45d4eef8a02077c2894eed9cde1032774c5e90b992f3e5e78ba89dcf17ac10482ea9dc70dc406184589dc326c425988949dbf110c76ec04f1db3012c22c4bd38c322f4a75fc2891d7d390e75c8e431da715e42eb860e96ff0a843378b7e970f130430743978a32144c1cb8b869d970a6c1a54bcf979e0afa764c1d51447288c6e84ec78c2238b2760c43509d93afe0c7833c9d7b10d42d14e2d8bce38b22d5c1d505420ae21b5c36b0b553aee0ea82be9d7313dc2bc85549d6f2f3c15e4eb586da141a759c2970b593abe0f4826c94470a845114ead832a064442f4eab852a0894113830700e139ce18c8e728a7714ec2f94ea9819e0092753c54b0a9e263a752c54b0a9e2322750c2970b4d37c66f888b29d3b130456d4e978a9615345674e95872a2dea749c2f505c13a3e05b80e49d170e1c7454e8d84ba096c1114e8b88b212340724e8995aa2d8c2a18b5896bf04ec5af47398e7217ca743c36d07e116a621a86170b51395627b85d71ca9073e0e781c10a253a161c48bea9d07074c28b4e818bae15d43074e7f8d560afa563c56f0af22b1a73dc56f0af22ce22d4c2970b5114ee29d87369cf3131457347818f020cf21d5c0ab075539de30b84ec83972d7c0e5896c9cab39542aec4f70af2157273ac71d0ab539ce14a8274958b2b145664e6d81ce118a734c04f08190e2e1c5840c989b31346e84e558cce1c72729c549165903ce02a80f29ca307a428c4df1832620aa384c3d70a6d0b7e0528708825304a416f4c6f813631ba003c0a5000d2ee602b8bb881f70a0c07d4cf380663aea5d8c5411761307e04f807e894b10f4252473b813e1cea368c0a70da12fce2078df097c300c46794bd78c32307a180c31706012e5e17f8b9680bf026402f476780ea01e45f080771d822f5a3b1c5fd029600841f8804881ab03545f9475b80e601dc3b3875b16de1d8a727c04703ed393611085a69c97148c3104e4980ea01dc5af4e4788d60cd2720c1d504a92dbe59081d516de1c823bdce410ef615843c185650a9a1dfa720c5610f06122c3c285650a961dfa71fc5c90a7104fe087813e9c7b39240314a0d849206ea310ca0d0c4138de2ee85d30bb22d925a6c54d0a8e15445a64e31958a2b2c2b68ad0958b15d42b78ac49c3f210c2a2883c9c1314fc2a6854b15912afe5608abf157538161f18c029bff06dc14181fa9bfb110c2544df58b9a0d846f9c505004937c61ac83ec9bdf00ec1e5850d06e91bf618e86fc9bdb0c84326c6170c9906fe0df820c9b5709ec05585951bdd2e061b98b81085130162918c049a8f12a41f846338c66183a637c03118dd05760ae819e9a33117c0774cfd85160cf2629c3cf18a533de10d851299eb05cc30544e789ce182a679c15b013601fa670c4fd19b71584289466b8bda0baa32cc6590cd531be0ad8728986b00c404d8c3498d30e4c2888c678b8e116262bc49718ab110422c4c499892326c1e58ca687b3139c1ec4c49878a3122629c3d11b8d31462af8bea989f06dc0fd427f84fe3a9a326c5630c1515f6326857c989b1cdc354872e9897)) (q (ReplayFast.packedGroup 6 0x425e0c08cb4a1170fcc66043478a3e0d1c8455095843e32fa1a3c001001a0d1a66bc211197d09b62b1829704d92f4666b8bd0a1270ca453f4e4b9c9642461928a30a11f28a47cec32515013486194833313b524861948e4a9223248448883331255248619483251241334640d8325106920960df822c9037206c4124ccd9f663e724ecc33313b10936666824d04923342666cccd04963482623cc47192142361b38458a1170a1436f4ee980260e8a40dc3291035384e502832514bd341e70982be99f711047744ceb841208aa642c24d0496341a5d6c029175a3402630c5bf0b9214ca629c3c918a5317e1c98518986f30dc6754c33986633ea62ecc5f190a31741248c60990b092c1268c849c7f16fc71f4c8d996e14346604b938c322e4a641c151033d299e18c8a6698bf317c641824f19190e5e2b283969d67181c3048eb29ee3008c01082b28b6310ec2d88f70832f082414b8225044e0bec601826b032e09123d7c5630f5d319e1c98c670ea94226227907091c7238c2598b0e915f22bc25984b114c1421e0d780d70ee5253e1c083ef129d09b618e81e504d9421612d8e9ea1072eb481050819d622f8283fc411085125560528954a0fb15144354fab902e07544364847908e3eac433507b8bd60baa83cc2a3046a0c5283bc2ff1d9541d62358642a0e702ec0125071895a41be0c484a6a0db1594714506b8ace07cc625451383d2159c2895069844a089c037830ea0cf100c67a490d921a08d44df4c15982a0e9a830c54b11dd41662fe860a8e2b02bc38a435f80ba0d7c0244cd7a0c2416466b50658aca1462831c2ef0e8541860ad8cd6a0bf0a0c100505d87de0dba82dc5bd1f591bd629082830de93d062f48f4120660092725ca89066627726a2c41f1c95340604c806499bf0bd4104822499b333640aa814f19bd336666c815b1a8933ee67d8cc299f333e40a88cfe99f734040a88cfa99af33740a78cd6a0b305546a15057803e039282ac0b301dd414e05d80e4833b043c0ce4c15982a0a32828c76307bd413e1e98232a09b00a4031504b87ce129a824c07700ea3352823c02300420acc1b048ab915603b2325c67f0c951fee47387fb033622d2822c8c70a9a23e2406c80f101a130440c5043830605e2700c03f1c0128de083801900e115ee1b283ba801f28dc1d2800f002a15ea820d04114ee20d40c988bca0834104476819110cd41060cd8195100140fe60182228527158c149411f823e40f605a8106a0770374168428f81460a3c0324e25a0663edc7125039881e10aa81bc04f03ed40d62df85c90bf6181428950338a060ec429c503181c21e7a381c5fd0f5d132e26581411cc21c0a7acc2a91eb140be1998a14835706ac0565029862e40a2816c2f7035e02b2815c2ed1c3940a617687429c7702ac2098e3aa04f17f45c946e58946352a00bc6e5002d2f2e0298bcaa04b279c25789e8a04700ac058814f014205047ee8062a043105c1ad83a2a03f02c40a0501d870e386a80dc5d31c4540660618bb29a6f110c7684c0f9a6e303c64b4523883e06dc2915017898e030c768c38708b10676050819d1da2018a80ac38d1849404e30c872ca0230a8c317500f8d520a8c70d862e8fbb1f74032500d8bd6402e58685c905d540262b38c670a2d401e2af8e84a00b2ef4122449d836e12746ff40078822001a801c10b1fa133ce043894e980b159c72847558aca1d52373c09d19e5078e2b381e28d4b015435245238a461b9c6024955879a00bc0314003821e001c1e38df70db6004c00189548f031e042635001852e07941164fff818e131a7fec03f00e11d9618e87649ff71444777837e9ff30c746ed4ff7863a182a7fac3211bb53fce1518ff1818e38827f7c58b0b453c9615882af09fa3da41bf8f251f6d3fb61c9855f0c2e10d42d18c510b153fae7f0855f1dde0e4c73885110b8e3aa422c4fe985ca08441754fe7895e2ada7f2c0f705cd3f8e2f582091e3139c627f8e709fc3157c7efc3991e713f7673086369f9314b42e64f03863606c40bf4b0d8bd614e20f1c50103c6144a0e7c1cf04892b867818ae116193e767e48a949c6f38dc7ce4c1b85521eea128c23504a1306660c8c791836318a5fccbf90aad3f6e1cf8b049b370e1422284589b0b181c0bf4bdd9b362f746c24fd99b6a18346db4fd78c0e16925fac5fd1f6e2fd24b9c32512e53d0e2de8f429fab14dc7cb86429f3f051c7cf4bf588922fd279acf971e69307e01a8c1e9f9b05ec0bf8fcd016e01340248fd386be00927e8c0af01dd3f3e14c82749f7b3ef44874fcd8046017602e80489f97050c0bc818301813eee7dd895c9f930c9451e4fc787de10127e2c14509513f0e2f58fb70b993ece1948fb29f8300ac0314fbf85ce02fc2e64fbd846a27227ddc23516d530e61e28c389f730aac15680249f6f0abc15880249f6b162c2d346338b9e18ca7d9c33313c12b862608ae0834b2fa416782ab0049032e0a180cb034a05da335c18b0cd538962f68e249f63021c2044faf81fa0b827d6c5cb05c5211e4238853098a21227d5c85d1f5312e44284fa7828a12b25cfc105173d3e962f38fa2817702e405d85cc8bb7173c2ed4fa385620b8a7d0c18502f1384e709860e9f3f11442544f9d8ba22bf24afc33312bd3e6e21c840c9f330fd43054f978bd214d24efca3f13a6) (ReplayFast.packedGroup 6 0x23c4554001800a331c04680110002316c00580fb196a003c66181bb1972015c14184bb0cc20034658818b1992136c04781a302120f6c23883b3003a01c2047c33b213900360dd8cb9000a331c046800b05061892005c005198e02340078cc3037632e403c8075011e33146598365030e32c4006845b07b60eca000c0fb196a0014663808d037632e407580750002002c65981871962043c71e894881d70014663808d002206ec0758cb881f70014663808d002206ec65c81ff0302316c659807501d70a0c36f408d814a02a40df40118a36003c661801118b60f6c0078cc3000a0ed45c28a8a8023146c0dd8cb90406162c665400f800a331c0088cb1030632d40548411030e32cc03a81bb1972015c14186810dda062c66484db001e132462d400f837632e402b8005198e00446588183196a02a42088187196601d41418e9b1daa3a640468127001e01c41698043146e330422d8091877e1caa046c005198e10440088cb1030e32cc03a81bb1972015c0c18cb501520a0c74d8e99012100460028cc7082206ec65c8057002232d4054808d08be33240c48cb30fbe0a0c16a80751d361a9474c8ed50212043c62d800f01230ef41f087071981003e0dd8cb9176e003a046c005198e004465a8411015206ec65c82830a420032008c005198e10440dd8cb903fe06040c28c5b19663324052845f012100160088cbd000a426c62d4011800a316c1f180110119025616a8dfe811b06ec65c8279000a316c0c68071176e323400d801d004e32dc0db808d024a1a1c32a81d9048e092411f8cba811b146c2908de9198500460dd800518b6425414481370449003e6ff8cb6800b06ec65c800f014232d40c18181196232cc16a80110ca603ec3318df7000a391431d86850a36417a008c1bb1972023400780a1196a060c65881851992004466180a3197a03ac66583d709d200562ce843880230b5429083c908be1bd400a8726801f02340dd8cb90022330c29083c90506003a008c1bb197202345c78095198a01e41eb8bb91daa00446588471076600840948cbe80230a0c16a86d903f6146c00884cf077102561eb809484070a141a3409586ca06ec65c8b8f170a190c6fd851b07e6330401783cf00ca18d4731827f1976381c2249004811b023409f8cc90832331404a83cf21150256046813f1992107466180950c6a10646628065005e422a09fc1bb027e32e204ace63012a06ec65c82030a3609fc0928e91197508ee1eb8642840702340dd8cb90406332409fc18b030a32c409f8cb4840710641d38cc4837706ec1018cb5189e06040c28c5b196633240758075199632fc10a8211197a32dc051827b005a08ec663828d1796107420c8cc3198a14bc1d3c3d717090a361e783c91982330c2978dea84770f4421042038df606ec08780eb014232c46658cbf030e062c10882151966332465b8cbd04f601d401682030476331c1468cc3079210745e5428d8a5e0f5c23883b88477014c1e884131b55080e0dd810f196232fc16e8211196e061c6598075042a32f413d818b199203ac66580a109aa136c6638203141a1b4465d858d1b9e375c21c851b19860ef420e823a8407014c350869d1d9e2eec4fb90a28377429c0dd80a7014606fe65a8c4f18b506ee65f82190422316c65b81bf0c7a1a441018cb1030632d450681bb1976091c6ef4203997e086413d8c5b037e18f4348841f1992080c1088cb7074e39ac33d8c15199632d40c0868f0fbe0a3468c82491986375c65d468f864a194a1d3c6350df606fe8538203014627dc0fc83a719820f2465b8cc3037e14bc19a8ccb08e219ec658420399ae080a342c06100ce02941e783c9198e33046f58cc2840732dc10190a68ca7060c0c08cb10ca632ca101c20318b600b416980a3197e0b7465886ff182a425c659457f87a20294210c4131795107e0c28c15196903ae20f80ea84030cd484683b281d7108465c82850a3e38d4658810f196a06040c28cb30fbe332403a860d05aa080436c868b0d1e02946fb8685198e1c8c2bf84e9198616340754e35850a060c65a80a11c6a0d1a210c0530cf60a1c6588187030632cc65a807501421a0465f869d1ccd107e20f8421082a106c6618cc9198e33141eb90749c6b0ef41e483cf198614f466046fb8406316a33dc20318b619ec03a8cb3030232d40878c148cf7316c1438e35021e32fc65a82150422061465e8cb71992028c2c8802d0842183437d8bcb0cf60f241e783d10afe330c6608cc70a3637aa71acc5b050e305465a8181030a32cc66484211c6a00b465b820f214a028c65e4e35830a3324210828700aa38d405190a7a14e32f260ad0a7197a316c19d827b0142335c65b8c15048e09246ef8cbaa14f085465f4e67842a32f419d8e66a14b01d411c802d214d313e0ff8203843232fa0ffccb903fe080c66141ff83fe060c65846e38b2a40e20ffccb90a4218ac66083c106ae0614664841d074a1b8c72286e11bee0b540ff80110e45305e1ac8dee8407060c1418181196232cc16a82030cc6391462790a484072ff422d83db0f9200741d9400d80aa0b540068e9b1d8a3b540088202801b002c0068c168b27164c1d550a7997e084465b50a5a12a32da851d08b1989428613d86809bcf0d946f347d586c21f5284fc0a500c9427665e909b844232fa84cc1270319))) (q (q (ReplayFast.packedGroup 6 0x35a618c832108f20a342f68bf10bd235a459e84770a922ae26b4c3190642398c190828d0bda12cc6b44e63896622f25f8cbf11cc629d41968a1c9cc73bc42598325114d38f67db80c0851b112414684d109510a360c4828c9a4723342a788f6851b11dc1464051810a01425f8c90709662d22146c18717e2112414684a708e60d9469181e71f6e38f2691c18717e20a340cb8449051a180c0c38bf1199e129c2398365029218240128085072a3e6a33dc67b10f520de691850d1a610a3623b8321030e2fc418c84490292129c239836508f2182414688371cc629b4733c329166920de73188371ccd3a4653b8e6d864a287a41bc54f106d399e53a83291691398e2598397872e0ccc19288bc872f22a41948898851b0e5c27e81e3051935fe7538f8e9ad30ca419288a89acf35a46b385911afd35a62ca858f1ad139164d584b3111d38f6301800d05d538e61948b5885030a0c1408d8a9063218c41881950ff938de0f48f3e9a4334848474e359d4a23ca70ac5bf0b8a172c8024e09887a13142304a058baa173c5024e018bb6178451e4dff95c22caa066c0cd01b600925c3c5d9170d37ae1f790889a53171c6944c29882e30a24dfc569137d07ce30c81f28123104404845338bd214ca07dc12f01f507c618e81f0823b04747004de981324132149c299052534060148d009bbf17a48194dd7829e407a0d5c2f70355335e2f88cd699a3158c6684dcf87c61f7a6d7c0732091367e1588fbe9a7f15347ae4d29889e3d0a68fc6031f99335e2e78e3699a30c647e74ccf855e3c1a641c35d21192a5e54b8aaf09822a92412c8250455309e0258e1497e7026c64149cb8832136c5f98f810cb5272630284048d3f0c8411e407d813a1a7c03e49c7984e36e24dbc0df019e37ca4bfc5631bc90ea61d4897f1395263622c8e951d5122461c98c04875322441d48891138e122c4db898c87530ea44e44cbf888211ca4d6c43b1cda133a4d0c31b0c324162448c619197e26b425989a1063622424d0ccbf135a12bc4d08ccb8ac2416265fccbf090e27222c2c2090b0932fe65f83a98752271a664c2f50849331e321811a998b13f43aa49bf871239424dbc5471eb626fa1d4cf290752152c78a89b6997f272c65f8cc1035a25fa661c4450d0a3db2660c6171d8132fe21a86170ac2168c24389c9096e15ac31989ca997b0e4c6284cbb8ace0c6414a8eae997332e45b0857916cd32e62b7857516b932de5b28b6d0ada2daa65acd731a72043c64c4cb389a23f12658c505048932be122826a969b0c64765424d969a09346674c8d81d2199262dcd5f1a4e043c64542f385e61d0a627c31f1eb13096152866e982b10442154bfb922a38b449c464b806a0dcc325807e9797173c29d4bbb978e385a5dccbc90e392ec61f38b74975f076429a497f865225fa5cac54d0a962b5a5c7c04b0451000e208800297170444811437f8b920ac4157837f18492e2634285071c1a006c07244f189e217742db4b858c2a0c5c7c14b7d871241925b9d06f02952d3603d824d1a3e093c6944b0f8f420eca584c56f1ea52afe1928333149d2a2e20c8b8a941b08d479741f38632158c82c41a5863a07cc0d24665818e044c332872e92930bcc70e48ab8f420eda41cc32913a920de4f483251485206e5708b48811f023c5a6881b0a9e15245a5481b969a2d5c2848b4d1f1119b601a809b02a219b23efc12f1ff91d065bc85148e4f15845ca4725888211147f147079ff63bbc5bc837f1e711bfe30c8563053216b237dc5150a32172430482ce8deb0e5422c42f1862e2eba06cc2a905e2036416643af875e1b7e10485368db318c439e45338a060ec429946a18b9e1a8458746a5852e158c32b46a18b9e174c23a8ae28d230c740f290628d1f18245fd468580420074072467b9206031c4e646638c0a18241a546559a6a34440868c948ca7163c2c88dae8c7b12e4581462595ba130458445b396162b7c594452f906e12bc41c4517870e1032267c5bd0b960b92264c235073e367a25dcd3f195e043468a44258c360c6c5c44421830e125c2f382e4883f01cc13b824b1c710ea64df8545138d0e9e1508ff0856f16cc27783930eaa0adc22c43478ace145a19dc0c31c450cde18f8b72851b07bc7e9851084ff0fbc1d6836e83e307c407182ce84f33dbc01242498c0a080e044840a83ff15a47d841fb95c2183a0ecc5c90b760b8a0dfc56703d2312a0ddc31b16f904fe40d833319a104a618d834e81f700fc3a040f38b3a0a72075c3172055023e55f8bb11c122b4a046c51b0751019e01783cd213d004620883bf066d003e6fb863b00cd003629485310b99002e2938fc8800b18fc341865a800306ec65c8005198e0234000801118b6313c65a800d1992062c0c48cb119661f7c14182d500ea003c35284250015003e0068cc90022316c00083bd001e330c0848071003a1c92006c01118b600041de8005198e0034084807100860f2c660400d800a331c0088c5b189e32d426d8413011a06ec65c8057001a32c40c38cb3050601d425d8661011e068a006c005198e104c0088c5b00020ef4046800f198606ec65c828305aa003428d83b9170a116c662807901e50046000800507a2331a000c005198e023400084131992004409f8c5a802300146638001081e33142098cc9001e330c1ed90748017) (ReplayFast.packedGroup 6 0xbd42f987370d5225b40e9822900da01be7db82e280d7251c44185f1219a06bc17b806b00dd03f62fe8edf0e19034e17b90b680df1544037848d131101ae10485eb01fa3894069806b027101be10485eb0be22f1c0e9822900de2e545cc8a9a978f2f1c5dd8af4978f2f1c6e94b99a04a15ac4738b98928f15144418f3d136a29e486788690336251c5778f8f8be211dc04749478a8a174c6e987390e6e0a2414586a91f1e251a867c5f1219b123404750c7984e1162531d01b095e030c69b8a62a14f039c83d4f3d8aa2220c86382fb214e3cf42e784af065225ec53190c99c46030c69b4f3d937a2a04437819b1e7a174c6e987390e6e0a2414586a9129a3e3e7c7896ca18f154481390a78be2432a813c2090bd60b8c7d18f691f6e01b4675822911320a7279ec47715e93c1e25988f291073c1c47988e511e215442a288c511de3da42f582091e7a22cc85382a905de1a4417388830482409c11a81b30ff2066c6b150a791ca2234257838711b611dc22188d1214e116279ecf0711e6151447782090aa2231447888e505ea23dc2b7902511a2076479e4f079e0e12cc598854516593c1e86490c70be2154478390cb972a0ca45224f07a18e08242f58f69096629b486589a905520bbc34882e7127e09048138f070366217c0c88d62a1970a8c23b8ae5091a174c7f8885ea19312cc59850c7a18e12cc55850c785ea08242f58f69218a12cc59a89a90546123442f80c71e45409e03780d9204d431615480eb1ffe430e05a82e6a04f409c07b80249e7b082479e50b7841241de07c82e0a04f08140ee822881b307ac06c4ab1956215445985025898218ca7ffcf6b2051112e2258f7a9f9f0a248584ab389662aca38ac10b0e29309619b845894f716c485d489b8b6242da388c561173516c644d83330b61199614d86578ac2195a2d8c89b1f9e42bc2d888cd0e22233430c848908ea211455180e90536279c4c98665031e0d3c304865693cf0c5c83b489b8b6227a47e785b1215e27d470b87370d52226c30c89e709123ffc2b090268e2312cc55c45b1a15e3f3c861831b0b620ccc30c8ccb204916c656189f515722b442ea84f30be61cdc3888c250b62264c7648931095e07cc55745b18636038453d85b0a18742bc7e7829b2161430654b84bd098a2a6285fc321124d330625b8cc0a17b0c6c070833705fe1a5422c82d1055a0aac0278278a17727cc85cc33315ad42de56b8a4d065a27ca7e7cb9506663f3a85ac235161140fe14a903f1ce542ce14a90b18c3606c40944a7b83a629ea7e7cfcf13d52e565618b9515a942be8578abf13a542be192832913e92ef65de8242a15b0c1c5a650ab8966261a854c3230e59429e061901a991b064c64650a589de155a178c0dd05e1428e2208f7a9fff20747ff8960a13f12c4555509d832233f284dc4b3156d425e46284b3156127a644d84b313d1425611a8a64a11b0304845c6f50049279e44d84b113cd42268158ab69e9b17347a6845308093b5e76b817ca0e70e0401246cb99fa1b14365506f9d2a09e282fcfb705cd3afe3b98ebf1edd3f761908fdca09b01c411450499dc608a2821c18720851e7e070879ea0673dc458747258b8e1c92815c4b31195408e18d8bb4a03f3b1c4894ffb852a3dba7eec569010e09ca7e7c9f10a9627ca7e6c5e9092d3f266e98a949f8f021c3b98fbf830205f27d8c35706e5148e1ab85229f1f074c7b74f8981ba125a167cf81059d2e4e2b08b929f0710441d14f818b96116226fc19b09bd3dbe19080870ad209d2180c61706013d76070831f1e8711642e582ca8603158c7fb42f186020bc41568f431ed53d6614d808e9e870c042e58f6c98d315946344f3987ce390a797c3890fc13ca60bf860908193c1e11a8b2e9d2f046c74f4abd957a2d4c74b8b6699d33c1c67780ab19d13c1e04e809f1b593bee0938a369de311ec0384ee3808601c2502c5d314093b562b9845886ef0ddc36e445188a2113c0124ec195220ca45b64e399c7229f2757cb3115e213045ac4e3d9bae3f7403042dd844e08b410682dd1c792f7e18e8bde9d4f39ec59f46e381560f2c3714ea580ea1a02731c3fb19e932e67718b34996f12f425c8aa28d3700fc83944d18292134434d4593882a164a642cc8500012f161bd8fc680c300ac050811100c12a9665c8cb691c710d4471479f85de1e7a19bc5cb088a111c7b5833691cf16fc2e4853491c710245e2840491870c8418c88c191760ca44834889840a08a2429c387011d1fde25989aa8e7f12cc407428d8e7e11d4146832108f2267a39fc28d0fee222439f84b31c4612c4350473f918211d4190885311121fdc26386b10e7e11d414683211c2e12bc47148c1851a0c8446184b308ee12bc46048c388ea0a341908477118612c4552488988ea0a34190831d11111fde23a828d063a0c844448319064211d43fb828d115d1fde23b87f690a7153c2a488e5037e239a3fbc47b051a0c843fb885306523bea429c4b30fef11d414683211cc6214c25887f69cc711d419080c3018e110422c8e6307262392731c32108ea031c2a788c2995f07a414b8f3f03c61eac1ff8cae9ad3040c0604a419482153c531489983b6079c012400d8392003410482b2851b11d46b483291cc635a418c8321051a17b419984b31131398e6b48319051a17b44ecc32913b1)) (q (ReplayFast.packedGroup 6 0x402a0cbc4b7035218ca07cc3af0412075c07c8329032d06a62b586de832f23646918a4b0ba6374c36c829e81f301ac08b80f9075e1b7c2b581a9032e33043194197875e292c6e987370e361aa403583af0dbe15ac392854f15a23d4c4b6823503a6065c49847259ba61cdc38d86a90e4a1b7c2b5820916aa406c4b680c303a611640cb8335129a2c3411a90a48dbf08242f58e2711ce2c3c29b43af80d6045c24280f8822f0bd414d8b4d19be33ac08b8bb703570a6c0d5411780820bd410485eb1ed243141d781f681f317c436f84970dbe045c10482fb01f220044148baf112f261c2a789a8905326142a789949003264c2a789bc8dbf045c414880105ba25e410486df12ed20a61948801822e200416e89b29003045c40082dd112d20067b485eb05ba1b1c25789a70bfa110c69b89b70b99045e1048117100226b441486df115b29542a78a3e905329b42a78a429003045c400882914aa294c52c8e1709661cdc456871b139e15ac3198f8d096e2ec452848299002173c08b81d7117a29b44148a711c2e1cdc39a871b14c23fcc4584a619ed208242f589cf0d8e15ac7bb86331f1a298425b8bb0917b082436f4801822e17c40358a8f14be29dc5408fc90e6e12cc38d88011179045e0eb85f1022e125a36fce170e6a1bdc6ea85cf0dbd292e57a854f15452366437854f1089045e1948116853f031c7f8819102260a7c85346df970e13042b586df11ce0e6c83d80e708cd20064e784f30ad615541f38096822f3da40eb82091562016c0368fb720f6039c525904111b2374c39e8631022e219c2598800949708247b48ab100da3edc83d818700ba292c0c58aed1bfa12bc5714ab183ae2ac48208ab511b32bb425988d8956b08242e98dd30e721cdc14486a9044e074c4b64ab19ed201ac10486c7139e01745258aed095e2b8c1c38433088614941f24a4b8bd6174c6e987350dee2a9c2e689b71da1035e06b906e935b293c2a78a8081fb110c07e48bf896622b2249c4b31165118625988be875f0abc17141d785f642da07cc2fb041217ac07c406b80d63e3c0eb406b88c2075c2f6806b0a9e17c410482f51bbe43141d78b951afe173c2498e1717761cdc39a81d30a164124807449385ea08247d7446180d6152c2a78461149601ac2a785f106522e52230c47703af11844d681d688c301ac2a581d70a9e2bc424982090bd601ac2a5854f0be22ac417a8b1b172a35fc8628461162a2aaa07cc2a901f20b9a249cab500d6152c7ca854f09262c6c7f98840953702dc0a54461887a17ac17184c50b921182249c1d7156a0824035854b0a9e124c54d8b99213d2c6e24281d6956b2ac4035854b03ae332455a4af1890a2a7a55ac4851c692ac60eb806b0a96153c2f88485172a19be1948a4a851f1aa4151896d0a1619ba0ebc06b0a9615040eb8b39096601ac2a0854b03ae23e403585410a96075c57c828f1671231619d8458851f01ac147879f1f250a3e03585410a9612bc58d85d30be2432404741d78be2075c24b806b0a96153c0eb8ab50be2082454f8b9505f62eba0ebc06b0a96123446285eb04123da45588ae910c6174c0eb82f5218a3fcc4d741d78ba6152c431854f14e6374c0c8873d0e7218c413d902705de26bc063853b0232075c0ea828e956312cc462c06b0a9608244628ab105ea2bc44748baf11a91b1e2e58fb7071e2dea230c5cf0bd62c3429a839b0ad611843638c2e95e3161c4e74ab1918a01ac2a58ab1065222e2558c06b0a96385c39a8dd5139e15ac1948a73170e296a4e7c2090bd61b7c29a85c7136e0f5422c48c580d6152c16e8b471606273c80d80c31a6e3d52441c7370e6a0e1c807406b80d611d44628882935b17c4242808e918b306c4628af1156221ac2f585d3135a23cc10482f51fe62cb44dc4c1b918a38e25e3c0d100492e6669490709537190c4c6c5870a6d2316441855100d623142428a9a918b174c4c685eb0aa226b4035820905ea2ac424288c510763fcc4c48b2d85520b8a58ac5fd1a52306a558c48900d52a9e2f5843b0b8e172c58682eb0736039c2324a7d85623f92441c5f11106023a4d6c06b199238e40358cc9131b15442f890cb11071214035c06b156211dc0358b310a8a2cb416e89a915623da42f5820915ca174c4418a6d05ea2cd41518dd31c422eec39a80c303a634dc1148b0700da3edc7bb48839cce01ae035879f1105251e1058b0c85bb17ac15482ef01a70824171406b80d626e40698f8f00d62d2c2e885f1011e123443585f30e6a1bdc4418af11c46030c16e8a7d05ea2d6475790250a3a26b42338459021a0f541f08c9285bb2d2c2e885f30e6e1aa44b681d31c46030c2f8808f03361ce42578289162a110c22c838f06fa0f841138205004a051c16e40d3841201ac4dc894705ea2d6415180d31e462ebc5dd80c315e2074c2208477209211624a3ce3900d7220c3cf85450be201ac04789b5169e0a8c79184af018634dc588406b928e0bd403585510be208244c683af172a26241518f23177612bc06181d3154e41246948458875f161c1d7498d8412251c17a8551110617c44c68b95175e2a6a4c6c20905ea263457a89950b9e388c5dd84af0186074c56d822908860f8422c498d9ed22e6444585fd070e26325d7c5eb098218cc2b58bae931b110c667898c9733174c7b482090bd6) (ReplayFast.packedGroup 6 0x1c4447e84af1622269e2b089a08417158c105497d89661c42450c97d1142263e30b855f086a0e4c32b840d04c23cfa450c97d02ae22844c2c5d5109b0e4c63480c3109922862a4804f114212cc50b497d82ae153c2a488ef0966236438845b18be23fac2d848c9918e1514464497b809e27b42a289f091fb153c0ab832511f91f26851849682af3c4c0ab8747809e17c42d841579e26055a319c33b172e1d1c1c282ab032d0a4e3e480ac82af055c2a8854f0c662d620abc15700de0a4a4a6c4350dfd0a4e0ab81bf052524fe6298c48918b30e464a83c91b710a4e14988c491c72c6425c8af485270a4c0ab85f1215a125a149c157169a0a4c10881f31bbe0fc40ab83190c32012439642938526334404281c71d55055e7898157118b013c2a78d20912f0ccc7ce4861913e12cc50a415793ce055c332c6190cc9055e0ab831b0c32153c4308ccb111521860ab88610baa3c04061831b0c3215846f1872d06be1162430c1570c320a6c32b854f0ac2013c4d08efe82af186414d86570a9e21840ab888d0966225a0abc54f02ae2cbc25988f082af17542f987371e02153c46284b302ae24fa462c33311ed055e35b815720f121862a78619009e227c14d84b310c116961ff8d1f0e71168e2d2820f0b46413c29b4841908228a2430c6571429210619489da8c6715442a7804f066628922e7cdf30a690e0e109821f05cd082e0f48c5e80d713f473885111e32082c03540ff89fe03fa0efce1f108103fe1c187e080d70e1407f404f80d6013c0ef85cf071a0cec23e86330a8a12144d584b303de223a319c06b0b9e0e3419d804f03be18cc0f788928c67121425989ae8b9f077c027806b0b9e11f41bf45cf85de07b45b4845706750dfe1bf85451e550dfe4c7854913810cee0f6837e83bf013c03585cf03be11f466b887683bf01ac1c985cf03be15442a28861153a335c5658e310c661314554833b1765173e0ef85510a8a013c035847d08ee2b2c1c9806b18aa419406181d31795077e03581df009e173c7ca887796fa31a40e98ef883bf077c1c9806a83bf173c02781df0a922b3454f8ad50af2385c3198737096e131438d8aab16ea0f9c75c41df809e173c7ca81df10c201ac43b88f9116315946349065019e14922e7c06b0b9e17441c988b08b9f01ac1c9804f10c22d8c2e788b18882231243bc0c7109b14ec0e9906483bf218402788e303be123443e887710e221342bc9025090a218a0f7c56518d2033c38341df90c2238c02788b100d60e4c0278f9500d625340e981ef03be14ec0618ed492ef1224784494d8a2a171c27f8501019a1162471c477009e11ec458c8710a922102430c04f08fa01aa39cc61b1bc11bee1f2857b080919ae0f6906288fb161c78f443783de077c0124389896e412a1bfc5150df60a3e27f8501032d09be2dd82ea81ff13f41cc866a809f01ac2af828f009e09bc21b870700420dfc07f847d07760e247a58f3e81ff157c38385eb19c2082410d80fe8a4b39c428885c70b8216ec863404f80d60a3c30b8caf00d60a3c7f5804f11b103fe07f82e6809f17ac62884fd04120e0c78c8ce10abe185c21a85ad04c2314402784fd17ea283c471428f851e149403546a585ee41da292c3890abe10cc7f08e510a4a3fac04445258abe1032267c7fb03220654430428f851e17c40358feb0abe125c1c98c6920ca1444025865116f2040c2f68fe8851f01ac2af81ab9ce20e4c63485110a02033205dce0d017501ae147848500d501be30b86a480d701ac03781ab051e133c458852511f9133e14781ab00de12142a0854f099d149670b87351baa173c30b85250cae10d42b582890c1e38ac39c48fd94f2152452248d98b161492388c54f1ca5124e2bd8b5108190a3e1478493166a06ac1948a6c89271c442e88549051e124c56185f30e6e1aa425988f70f3e26f42578b1911a3110c80b449386521c442a4828f0356291423b8a55092623443cf897a91a315245318a44916b12cc46844938356124a388c28f00de2d3c03781ab065229e2147c541035601bc1478a6f06522cf2147c7110a8201bc45a847719ae17cc39b828f138a0bbc81884b311f90a3e354901d051d22d61948541035601bc46c897d05de40c425988b491b3173c5dd8e170a16220a388c06f0a82153c0d584cf948e0ca456541ab80d6186433281ab0e2201ac2f882f5053602b40c281831d26133c76d8b9f17a6125a0d5c1ab00d522f62b085ac8e231c4403548b1958615245a748ad99722c1a414c18305c120065c49052889311246594725834e0d3236fc44320e11b662fe84430b9919ae2b98fc283af18247eb41a9851a09ca0cbc0e3178d045e0c484ac81f334d40878c9480df17ac035820901f2377c08b82f505360894675804100dd045e08b81a905ba065c0eb45258c2e158475e43af8c2e195a0d4c0f9041206a429b88e70bd611c417541a981f208240d4866b041211ac71f41a9841203e46ef805d035211042928b9e835303e403584410412377c2f585c50b920ac41578fb703520a7c22c8c270d36089a14fc04f1e7506a615a82970b363a54191411788ee03e60358117075e03e416e81a903af3dfc4bd41a981f20ebc16e81978652200207cc06b022e0ebc07c89ad0412065c0d48e170e6a1bdc6ea88ad0b9e17ac78d8a41154e129c2548643030e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107e04e841e88cb09f42c9444f814e4282142c2851a8910fe083844708b10e9e45987f90336239219dd03d020e0ab434a41fd85fe2f7c071829503f90cde00e8085009a3c9a139c24504e507f60f281fd038e0794038822285cf174413acc0304e90b3e2e58447088a3dac16641ef90b212bc4314199855217ac177820905ce040c7b18f6a82af22dc2598a70824b0b342e58f6d00dd03160cb8f6b05a101be15581970dea3ee201bc2ff062e172c22384451f0d005e0f7804f00de055c2a58017006e25a4242847713f6374c39b8eff0d52234201bc06f090a01bc0ab8017070e16c42a5804f10c1005e0cc853b03de055c2a5806f059e0e1c00b885f102212bc626901910a9005e03781570a9615140f7853b059e20dc1c385d50be61cf431887350dee37541de8125095e0cdc07480170186313408983a909b23c844de401781d212bc2ea8459176610ec4458b130f721edc2318b7f08ca288c62684bf09f613e41d28037018a005a19bc995105e2b6a092c5d50be61cd44d487c50f8e2cbc57282a11446313401b80c502490b3e037847700de0cdc29d81570a9607bc167804f1ba21cd46ea833b11ca23c447b837b8ade2e1a19dc4b3205e2cd2167c8b515c9049635980e905b206dc14181250d0e188c27c843f0c5d09fe28183ad06f6113c82e41ef80de14ec19d81ef074d0666246806e82af01bc246815700de013c43b8199146628942798477059e09fc4b788830be50666037847700de0e1c2ea81570a7617cc39e86310e6a1bdc35987370e361aa413f8877033231345118e1b01862dfc5d9850b1ea22cc20ccc1570baa01bc1de83a9102a26bc4dc8997095e150427980e913462ecc0618113022a066426c846708c616d416c82831a8a188420b855484ff01bc13f833781c20cdc7684877914209fa3fec7e516421f5a13fc27f10ee0cee037838d067509fe0ab827f0ffa22e40ab804f114a0cb448247fd80de12143fe483788ee01ba3fec157009e224c2ea827f02ae01bc23b889f0be61cf431884b314e62ba40c880e9022612c41c380c317662c2a13fc06f090a055c02788c9114a1ff444688f310ee0bfc03788e9095e11dc1c388df11aa2ecc22180e901c640f4068827f106d2326037848502ae013c46484b3143523260ab84b306662d1a44fc1570966218a13fcf6b1be609fa449ca1b09662292446c8db0a8a418243bc3a70a77121403743a780de0e9c29d838d08ee3c542b28e0b081a15ec1f289bf1d3d0e9e44f888d02ae01bc02788930a8a152c1d388771e2a391243bc477009e3c541bf887691270e1c44988c9135e25040e981d516fa2cc246dc8f90a8223ca464c8c91126288c4d748c99126286a446c88d113f10c4037488d80de26fc29dc06f009e14ec2a583a7870e11dc44689a9142a23944fc83a7091a217a446c4af0966236c446882f113d14ee0ab806f070e11dc02782cf0a75231e25988d48a77055c02785f30e6e1aa429d889314362cfc4d782a109e63d3a449c4af0966237c4528893105f2ecc0618c4c8a773c1c59842cf8ba61754500415780de055c46381570ac601bc742804f052e10cc23b8387012e2f4c75985a7091a281461583e70ad614ec0f282cf0186174402d85f30e6e1cf438d86311a420e5c09f8f8d022a04640c8882e8fef12cc433453b80de10cc0ab8297012e158c1c3840d010a169c2b583e7009e11dc5028eb317a63a142f885f30e6e1c6c3fb81d303b6348476a8f8d018614ec1d448c788660a5c7da488f9d3a22b2426c4a31c791fde73290688ba33994113438b9242392a1bfc5d106fd055e03781570716157c80a838d1fbe171c7988b788c4b189425e8e7887170e2c3fb806f17a621323fbc38b111e0e2c03786190fed1c4617f8710909b2134027908f0a820c94544488f809e34842a08920909b013c51485411461124e2b0843308ee0e1c24980968fef15842198fee8e8f0a6c412471181c20c7c7ae82cb0caf0e3c1be8fb88717055c0378387071616c60708c24871701bc5e9809707ce013c23b8a05200e17cc39b86a90e3616c432b8f9d07160c944954657809e01bc19985b1a00e2f4c4208477140a17cc39b871b0d52025c1f38911071742541c541bb8abe06ea1c5cbd5075106ae041838a82af01bc2198561070e025c2068e9f07ca381c7198bb280df06ac0ab85f1011e01bc2a4c1ed03bf0e4c83241ab809e077c2d8806f0356077c0ab88d90fed077e037815703be15242a7804f1fd628844f388fc86ff174c2ea89fc83bf15242a7806f02ae06ac477897d02ae23620d5c561072631a479f80d10a4901be32b804f0be229ec450865702ae01bc464837f12f6175402785f114f615940d583a703bd01be0ab806f0cae262c2a089891fd601bc32b8157131615044c488870966263c4c3406f80de3fac32b874680df1c4410587110cae055c03787f7a12e150455988c68e231fdc38885d110991fde38885410cae055c46c90968e23013c0ab86570e2226144f64711925a27b47648aba8caf055c2a785490cae0dfc4da8feb0a92223c2a789b5131e1fda32bc5490aa2153c0ab865716961c44450c39311611c4632b81570aa2152447c804f145a17542a78b4b0aca06ac1d388708caf22847f587110a92153c0ab804f1442185c32b829b11f91c464508feb0a92153c0ab804f1442) (ReplayFast.packedGroup 6 0x16ce14e822c8a9f153c44645938c263fe22a7c5510a9e21aa0d2c1a50897121c1fac03703fb005c66641a583fa2f7c3b282ab032e0fd480080370b2604fc5ef81a508ae112c23c8765006e06cc1568107215e18cc1b286df09a616ca2c9c3f5200210e2225c76507d3171401b8592875b1ffc259886483fb19ac0ee81eb10c23de433581eb011219ac16281dd03d621840f681fd006e06cc7fe83e9215e0eb45da8496875b008422583ac87d3414421783e902a20e5a335c1fd07ea0b2416884570b8a07bc7198f6483fb0fd40fe4625875a42ba0fec62503ba07ac4308f79006e18940f681dd03d642bc430857308ae19ac2dc85bb0d36023c23c85f50c1607f41dc86328d37178c7e6466b8c4a0b1401b81dd03d621841cb84b109662e941b586df1ebe22ba312c3f505920aac5f480c5006e42bc16880e30872115c319836510e916ce60785b30a9a34821d6c38b0a8634821b6c4cf10590da66f58024862f2a946e242ff875a16ca01bc037052712140ab403785fe00dc0ab83170596172c32b8458806f038401b4199905202b201bc0d1006e055c245819903cb013c4cf41999bd63ffa01bc15717a642f40cc862502ae122c2f780d1062e0a4c0ee82ff018a0df401b8369058a07940f58317069617fc2e6836d0491189606883170526077417f80c502ae2f8c00b827f133d140e2578b4488df2ccc25988f486d342f414981dd03d60bfc18b836910c10eb61d6846f0a7e3a74471446f8c4a2c7c25c8afc875b0eb429f88ac875b189459e43698526055c23b848b006e0b141b482ff08dd0da61d6857b06d217bc02485cc88df083c10e898d0bde11bc36f889288df0db40d085cc88c32b8440d8dff09722c12149c1570e220bfc70185bf17b20a4c18b82d10b8a1724155889f0d350a4e17f8293053608b2149c2ff2052217c70182ab055a055c18b80c5075a161c630419988ee055e17f81570332087402082928333055c18b87df05a1055e0cc847502ad066617f81a103310bc6300835f081906660ab8479062e404c0cc82f1062e19ac047419985e240a40cc815685e322940ab844105e20bfc18b846108de315c06885031166309c16287a091670bfc42f45038762140a452cb9305fe0c5c23088b303da2292459c31705fe118414788a594f610e449f489f9bd6224e00b899e90bf380c11482ab0419140e2818cfb055a0aac062436f8dfa32d2037c0e100dd0cee2dc902282af42f40ab41ef8b3e08b20abc2ff05e20c5c1fa83170676380c16882ab01c621841c081570676380c243831705a2038c2e4902903de217c28a836f14f5217e0ab861b062e13a41a6433b93ce0cea3eec89f191518f60868d32867718f40ab848703da023c18b81571e86038c19d81ef0fba263432188748fbb186c18b820f035a0d4a19dc7dd062e055c7a18455090e186c27484e106a6083c0f6808f062e0bc419d80170a06161c7ea907114f6223442f8c0e911b21ec2a6886c8fbb055c0f684870fba082404747dd911a023a0abc2f1092e055c5f1889286df1f7443a41fd87720dba0f7c2f103f9055e17884970be20ce40f781568fbb190c49f46fd8dfa1f72430cfb910c1228e451851f0a4236f2451cd910a3a366244fcd91078e3652449c2f90e8d2236154888b8bd60b8a443d0c1152e32dc55c4883805600a400046fd9c621bf243bc0a1034521d6044840690d3084478c47f98ff20f441e58c9090bf217c2a68af3162e13145ad485f96022c9c2628b6c87eb2edc03880e305a10dbe1fa836e8c7b0c5c2304633938e18cc6228c9488c3115c037c38100dd07be24381ef090e3d6c2c082f105f218f4718885f08c22a6242fc303067634e45c281851b8a0ee422f8dbc8c7b2b542b6c33313e107be0f78f5b0b020bc418182f906763d6c18b83b917b216fc16482cb176e115c2b645b38c7a16ca0f7c1ef118e2ba20f7c2f103fa3d6c1818b85030a0ee40c08241030637f40f790290552179c7f441ef90be07ba431c5c906dd140e2e485030a0a21860cb82ca90bf21840748d2b1a660e7c42f4861945a132448e485f846a254242cc9ed0a7e27aa2b6cbe710b215b42b78afd10ea03a451848599a620f0469948558a8e21a241bcb490326241a37ecac715a916ce5748b47098a16ca31ecadf0c7a16ca319cc1d077e32420abc157091623fc242883682af055c37e8633157920de2598b40905f3c345a046fd85f21bf23fccc95079e36ca37ec4870dfa12cc451833312011bf650c8333168506960d286fc8fbb2b145684157951a121c0ab46c38bc60c142fd404798ce0e4c2b28d9b1e4e011c76a81e3011112d625a86c307d91f166f58fb68f771eec6f98fc28f6f40147ee476994ca3d4c1ac841b18010e2675c83891da51cf60a380248e6f13bc74141f598ce0e4c0f181f51da91cd605484288d2b42ac443406f80de0b2a343c1d316f90c062fe83008c431f3425987688be706441c245d598ce1d542e9c0df019e2de22dacc2b1fa607fa2d8c27b1c75164e30e8ff889ff12cc57343478ace07a41a390091e6613fc06f8ea88a77041c05e8fca8a1739c41db428f8eaa0a3c63343859172066c47441a5870a0e6422b81a4874f0e9c7568df114d901be2e5806e89f70c847e344f98ba6380226cc5d91c11000e0508002893b10d47b2405780ae127225fc0530fb9)) (q (ReplayFast.packedGroup 6 0x9c2135c89904d50c762b381e91976071c81f42cf856211320afc5e70c2617ea0a9c6131c5903ce244847d0c3638b42b2839319863ccc1da8047154a1604121845502a603cc3334153919623fc47d88d7063a2212079c581154a03cc4cc893915fe2bec11a84f705462f0c3a681531ac903ce2588aa50b02330c1da850101e641c41f3874d02be0b3c564895316ba08d41e08da6859f0b3c1cf8991159e0a8c11a8e4308ba39520afcd7d02be38cc678474d89d23bb2079cb2301e62c7418e8aac8ccf2b5c5828b651f760e7c6d4450195a6256c5808b6116ce0c761cf8854859f24bc2a3895283f72d2457585d9168a26c44a18b41054607ec78a8b3a83f715bc27b8a0d17861c7434c813b0cce1d3421d8e81171a07ea101c4af0405034e06984af09660b3c2df8501063a20e446b4501907223ea18ec8390966241c41786df09823ce2167c8a111c1034e2f58f2501a5080e06d8aac819b0334280906c81b7110c2b28393092e3ccc5d9831d059e036c10140cd81fe0334634420387de080a42ac2351b5120ee42a883a886f179c2fd860517d6312c2ff84fd041230246cf835d086d21862f386d90faa07dc81b8ed8858f179c36c81f71c9e0b1a000c001190a093c685485f820a0b82429c685190520a641485bf10710c160c28304857b20bc15e81dc90730e1c3e4820505c120a6224849690370e440ed82448e4b0c6c392462581be18923eac5e71f591f265d984431d2a033c06c8024871f08242f5806d071e0b8c11485cb1db11e864e6853f13851e7e321823308150af627981d5088641c41f382a3046a0af473a40dd81ba2d921becbb3092e0e3c1be83e1111200923b2c04b03ed11362268d688e3332c40e38b0c89f7030c27d4711835a02b2386c5fd088637ac66780cd21151b66157820505c507e603481f88d9f020c734417f88ae05fa2d2c3fd0b491a4606f8f448bc316e430545df85120eba2eec04b0e320392283c2090a0d174e09e90508b470a6c66f431d88f60c722a4c5fd172513e622d84f889a306140c086ce899f1b647a6400d806e0032035ce8500d511467bc908c889700dc38643618672133a18ec48f12ed0c160c08dfc85df3dc41b542dd86364162167cbb3019a125a164c5c70ba61162163c0df1dad09260d380ac83e3185c82c41ed8c3641620f0c361038a2202071c1f1063a0b240f0886081a3034450185dd145d03462ef85e115f5011e5d18046809b16441284037809a0b7401b80d1189e0132068c04d03da00dc2f382a90d220c1406880e305c6081471685ff08ae09220f6c037009a179c1828e1d0c0e17ea0eec8850966250a06cc45107de3e9a01bc0370f3e013201bc037009a0aa41778105173900de02682ef01b2013401b86910926236424b40dd9fb62b5a01bc1ed009a0bbc071803703ba0b1c06e8deb10c103762d182cf01b9065e62c860a81bb1524047403783da01341778691006e03746f5819681bb07b42d180dd059f12144cf40dd809a03741778691006e13420f6c04d05de2da40f68853059d092622582488113006c04446c3a1262d6a162c2c516a50b0616089028d37336467c80008cd7302c608465780360832312c38f176504c67198f2681ef321468240d981ba2da40ee8f7901b20aa42b98f6b01ee04c40c081390b93084c17045a3809e0132268cffd0b65065e0cb82050ec9013601b804d060a07f21fac2891e1d0da64ec8e9085570aac1b4819b11d50da641982ab11750b362b084330a2d0b0e1f08656858312cc5a2424d8b0e239a0f5c24d021a31720cac87910f615bc43f4149832a1ffa079c885096224f2026c04d091e0fd2037c149018101360378387006e07ac02680f303da336c2e482cc851f2dd442341259c3216f422c406f859e013622b806f03d6013418e831f092600dc03782c720ca03ce312804d809a0e1c167806f063a07ac026831f01c602247b3404d80de07ac14782c3009a3b8c23a831d0c0e1b0c3018609006e04940f682c10b46226c23a803708a60cd400580f311890b0e147806f03d60b3c18e831f01c6022424e428f80de0a3c18f86070d861a6c24b86030586077416087d5002e13444cf42c3851e0494026c06f058e01340689049040e41ca147c2cf00de181c36186030586034407187c883d707ac1c3828e83d719ac1b481dd03d63b521b4c3690cd700dc037831d051e1824163831f0b663a7c32bc3e30819112e1b58024851f112c14745bf830e062c6fe43699f020b32167c2cf08b10a3e01b806f0c0e0a3c0f683690d8618921b4c06f006e0c7c1b443e9944e0ccc5ad4369802e2fc2168cb4905970ccc50e42c5846a252a147c125058a00dc1478624858b01bc30386c31f1201bc161860319f6038c0688df2818b172c431406f818a01bc7ae80c4855b384c199883881e714dc079822a834b083411440c5834a037481d82cb03ba0ab47bc80c48557064c0c88a7483df14fc43d41a5834a12140f7426d911e2c642578b3483df069413682cb01a2122c0f781eb03ba0da4449426d834a195c0f782c51e8506564328195106507be16481a5090a122c0f783e9052e09b40e3822483df0b242e281a505560f8c0f7866a85570b4422b87111d3e3d940d2871107b60b243d082ab0b9216fc796820c8f4300dc3b2c29d04491c46168845701c602247b2866b806e) (ReplayFast.packedGroup 6 0x7404d80f71b26360c0c58d8f0a1a0ddc083905b1a8d0dde01c845b08e23644333835707820ddc39541cd87c2010c826821d1f1501960c58d971bfa02d4084805b191600fc0388477020e122c242804f08c1016e0c7810900b6044462d8d09016a206c6cb81cd00ca11c43a281871116352c389857b0772363c6c983d70946272c6ca406582220194684486990d2338a032c05b08ae363c5f280648c97192c67140659b2200bc05088290c6e0192414c65f1f61073602d818f18b6073415788291107061c6a54829848a220a0e6c1cd19c6016c0c7881b0222342462d80b5021240f43a2845b1b22199c4148863110b0d5c5d683a2847b18fc68041cd80b6063c40d81111a12316c05a80a100a604240c38d4b047a40f43a286671b22116c03a8045110607340128355110a0e8c74c8e9b04f63634443c25b047d22163ee83ff17c908f60c38d4b055e08f4441c3131b1508f6746823c91032a0c60f462d9b1a357c056862c90eb2e2c6a54711991604343884873881e364a434c1510c95163e2598428882b10542c7486388ae363a12ec25d062120c60938d269053115c5f2481b8316316a392cecf13ed1c4622b8d088d2f09445e4869686070c0c5f1422f82fa08bc5af465b898e1a9c76182a306423f747b7822f05120c543c0813b031e249a1c2c81b1edd0db61c2883086c30d841b645138b82144a0f1c0870642159c0f181e904e5036e5b280db06522a1a06dc0db145e0ccc5b240db8e221c9430c861b1676196c2578b1d091a11ec06d808e8cb7196c388829520591c9632d871105ee1c92388c7111676196c2578b1d05ea20a232dc0370cb521862c08da490ab17f41a8465b8cb6270a429ce592051196e47d865b10e612242598b3a8cb723ec15a81090966196c59d41eb8902055a07bc35915163d8403f400183d6000407b48398036415a3fdc01715491f561cd87d5042e228a3eac51d1931163e2c7842a8f93005c51c474d8932134a265c4a309951c4601b866f8912196e23a80d28ca3037c2b945b3a02a125a291c523002e2b4a2b6c47508f9148e56a85230ad913f627e85e310d1148e56a82f90cdd11f6551852308fa3b1c0278aa088fb2a8c2d98a3f08fa0ccc17c89e488fb2a7c550847d0a8a2a722f9c23517f2131a2d9c329154514be1848b4c8a470ccc4f24501970604cc3a3447d88fa005c550447d95463d6c1948a3e88bb05c4191444d95ae10861948a4c876f220c031438f866621fa1c6c05900f2105c74d436182121fec1b0819314dd0e161c281930be629ca18ec9b708b10c5e00b846083cb07941e083cf18f907060e0803703ed0bfe30d8350858f40cc1d942bd83aa0a8c3c74285890a300a13ac23510090936207865a84930efc60a42239cd6395c22f841d1dd234620fdc4e5030212a20f2cd75079231ea08ecd0318fe043468e40f390a60eda028c051092e3b1c079824d111503ce079811d1ffa300c24b85e7041e17ea08ec0f3092e179c02881e5023a00fc342905e83cb125c3ea81d99dc61162079c0d300a2125c1dc85e70db23b1c07981d908ae1f2421c88c5089907660ec832120860b820eccec710c20762079c0d300a2125c2f380f30d0a079411488990ca2430a0f2c5e70db23b1c3b281d9853a088a079c051092e1f542f386d919861bd47d2802480a30144763849680a3076424b85e7040a15a42fd860701e6014410b821304e903ce07980df019e10e42da40f3810e083a028c20900a2115c22a8439092e179c2b4840d008a03cc07240518412330c1db80d30366081412484d303ca0e9c0fd88c500a2079c1428ed480a308240d982050492134c0f282bd0ae6114c02842bd876e23141d381b30dea1164142cfb707fe10845e885430ff507ee0d981fa8493125c2f3844301e6422a0fdc4d303ca221c64b8d13022214ba0ecc4970bce17ec0ec8c0303f63ff4107c6071f7e36120fdc1d91806125c2f385fb0c0a3e6c1048497198607642f382050086114c079802483cb0bfc6b841d9892e034c0ec85e70bf6181c16385b283b3179c2fd86051986034c10285b301fa393c81b8f2681e70ac470740d3833203cc242838d180a2f4c02782f905ea034c0fd40f3809e0bd422e842505ea066422e831d03b20a6c07941d988ba0bd4388419980de12140ec406f83b201bc03682f503323da41048fb7111506660ec806f05ea066414d821705c208741de85bf031616241c383db05fe365c6c48dc51b76148c6da419983ca0bd40cc41e583b201bc17a824905ea02b403682050ae606140c084a905f20792037c1d905ea01bc2f5820919d61b6414a8229071e07da037c06f08fa076410782f505360ef417081830b7e02d40c58589057a1c9430283870df60f5c17f8c971ae2365c6e28dbb01420a1215ec2f5171e0392107c2f5041e0be417a82e10b7e0792037c06f08fa081415e80df019e009414d82f905ea036418b42bd852a0be414d81e5009e11bc15e87a086fb3eac402406f83b20bd4037820f8636069c0bc8dd91da101be23e820f05f20bd40f285bf06fa110c158806e862f013c2c084d308c20c5a23ec2f504920be4056830503c9006600f801903ed076622e82f5084a0be423e8501041207646618fe28ccf364420e8d968a030bd47ac80ac88fb06b422ec2f9092d113626985810dfa221c6e243b5841e))) (q (q (ReplayFast.packedGroup 6 0x16c37840fb89c609a2017c863002213a46af84e11b2e05c464580a10cce03c46c8805909aa00fc1e1802f00c618d431d8ecf04461984693887702421d4474d832f108903c62428010800b004426a803f000a255204dc03f08ae363c0de8d950136338c0b78d5f002213540a680a9033e19e47678955191619f434180fb01e241fc6c841bd8136338c0ba801118260f620b9c3f910e610a204dc09b10c5050623887dc813700440a0809f0132026c6ca8c8b1abe10c40954141806a00440a684d5007e05c4645873b1b2a13a40a04171890a1f7a0a0c7291abd04be6f4809905d104b60178055007e02840ce8c070c6a0c9c34040ef9cae39ac1d1801301dd0496054803f00521cca051c0a9007e07e2033ca0b20a9016e645803f0e01004602d8d95007e304c22b84551b1e04942468477091604b464580fb1b2205040b28011114604bc7b28067044a1d242cd406780b6365422a84571b1e049423b812d191603ec6c8848d02ca004401f848b028204bc28d80910146019a0b2c3570dba3a6432f86f11bde360c10e8d8d01561654124412f825e41f443641418aca22846028ef4825f15040f7412d81e200fc60980a5005e255431b863f0cbe1a0c7d8837306f236441aa83591b2615ec20a850d1b32360c492852b184d049602d8d9508ae363c078803f024a11ec0978c8b005e255431b865f1f620dcc6c883590c86364a092c05b1b2a115c6c780f1007e3ff4645802f12aa18d431b8e6b0cbe3ec41b98d9100260d646c9864308b611c40778d2681e30efc1e68d9101f6322a051c04b08aa00fc60985bf1a4e117c6cb818505c217bc2258bd7027d019e01f84d3108e365a02dc05b007e304c6e784571916363c01780f100ce04946c88be51f6219fc31f8de900c6338c05187991b19049622b83d7087215843968171036606140c08157169a37f46618e6f1e4d019e6c78dcf1916019c6af405b80b603c609680f080b7016c078cd5f1b9e115c6458d8f00cf0f3c0508067005e00fc03186350c6e39ac32f8fb106e636441aa80130766116c23886db1a4d019e017803f077a0f5c0318d91105218da02dc03f00b60ef41c38d8f0306349c1f183d7191636440178fb10da6017e111808080b73ff43038c13187610e201fc06719c603c4645803f1b2a016c6af81850306365c693805f077a0f5c1ee8d910cce363c22f888480bf03c4645805b1abe042401f8d9509d204940d9806719c6304c21c8561169a0cfc6c6814100be1b9c1258d830622362a0a0c05b1abe042401f8d9509d204940d98c1301e2322c0c18d27021a342421c8561067e363422b8d8f0e4a1912092c14d00b6357c01f8d9509d2019c67180f1191600a404c8c13024a05c461d8141077a2dda0a0c03f08723652092c05b1abe03c411e8c8a81e300fc6ca805b1abe04240c683e31b9e13a462b808d89d2049421c406780ce322c029803f1b2a0ffc6c7805b1abe04246098181030a060c6a58d971a4e01d40868d090f3236341fb80a304f6364c1ac84190c9e2a2a033c03f1b2a0424702403f80ce00fc084828501e2364402d8d5f0306349c0c28d9708be108c3ee84850ad9019e03380f11b22016401f805b1abe04240d98181030a0ce46a58d9700ea023474f85a1048e16c46c6408d81e2364402d8d5f0212019c0c18d27030a365c22f81811a9601d40d9841100b200fc2118c1319161f74052810d1a1239bc1328b4d1b1a119413d8d991d36162474c808c80cf00fc02d8d5f02de34240e0810901e2364402c803f00b6357c0b78d0900ce349c0e68d8f06ae05946a5807518060ef4058803902e605347d08d9708be024436e86e11cc2197c3118df702820c4c6f7837509ea0a9c39184a1037a0b5c2db40f1807e042407883db180503c601f805b1abe0b7c6848e6f048e322c1368d8f005e029402981851b2e104c0c08d4b00ea10ac6c6827b01e110ae12d8377850215fa16fc05b1abe07060e08c8a84db016c6af8457047b34240e0c10d075500fe01f8d8f00ce349c388803f1b1e016c3158d5e80cf016c032c1831abd00fe1e58ce3007e322c01a805b1abe070403382df0c6e3ac42598c1e808319fc11e403f99c60194020803f1b063424286803506ee016c6af8645183e055413643ab8306349a032c05b1abe01940e08ce3043a360c286803506ee027c32286f10b1e307a1bbc6d706f101966718d8d00ca0892136c1811a9501962ca809f00b6357c032842b0383104c040c1851b2d019601a809f0de21bbc36b8eb10102091c1258d8b038214241bc405b8212016c64580651a4e042c68480fb039a00fc6e78d911b1e36541ab83bf006e02a41368d4b10d2019469381090216342402d8c8b007e07346c78dcf1b2a03ec6c88357077e00dc054826d1a96104402a837700ca349c084810b1a12016c64581cd1b1e373c6ca80fb1b220d5c1df80a9082208746c18def0dae1bc426e842886ef01d46c682250b2a0eac13b825d1b1509b605b80e5029a05a43254065830e016c645810900ca02fe13680bf039a1162136c1cd1b1e352c684814f00ea063c0c58d9706ee0ef41f183db1b2a364433380a909b601644408ce3007a00dc23b810701a6416c6d583131b1a362c10e825b210a360c3a0829d1f8a143473b826c86ef062c6cb8d09039a363c01c8d4b029e2edc601807119c6) (ReplayFast.packedGroup 6 0x1e46ca80a920723bf42c6851b0aee16246cc40bf9b1e000c6c9803d1b22105c0028d09007e13542708d95015200b42148c8b0dde1bcc758866117c2338c051cf171d2d027e04680031b2600f46c8835b082e1b7474c86f10122135427087351b29024637480031b261d341f6408d807a36440018d93000a0244684405f811a017a048c45b08da408405f8d26811b0ef40028d09007e0f741f08d95191602a401580630c6a39ac0c4818b1a96349c058814f033a0c94076405f877a000c6c9803d1b22105c03c80051a12363c02f83e3191606240c58d4b1a4e053c096405f807a363c6c883e500be02260c48d4a80bf000c6c98d95000a342401c835b00b201e401f80b1029e00c467180890dc6017c6c68d83182e1b4c189861f1b1606d44434089829e02a4379866109ba067a02fc0031b261b8c10e8d8c807b000c6c98079000a342401f8e471b1e00e41ac80131b2a02a4207803d077a0f6c6458955184218fc28686831b0606243718d4b1b1a3bdc0588239097e08dc6c54053822e134a01ec46b07660d9c0028e4708b1004e23583d70401000e029803d19c6004c6af80051a12056c01880031b1e00e401f80f700be322a029c0131abe00f467180051a12056c018823b000e197475880f0807b0fdc6ca80131abe04bc6cb84db0826027c05483fb0006363c01f8c13012205340d1833900a6023431a86ed12aa10a42168c8b077a163401e8e9f1806048c14684830691014e1fb8d950026357c0978d9709b6104c0448d910152014c321842907b6028c645412f811236440098d5f000a342483a8189077a0f6c6a58c8b1716126470340918026357c054803f1b2e027c26d819e8113004c6af83f71b2a0014684803f0122352c03a814f025e0594140827b1b1a096c044823e82cb001468480131abe02446a5814f00ea0fdc6ca8003007e30ac0978241050104be20880590152137438f409183120fdc6ca80031b1e0efc20880131abe02a40028d09007e365c04f84db033e10a40a786f11a963a6404d8090817f37e4801409f8006363c01f86790cea3b3c04689551916027c6c883db0c85027e33a808d00a600fc0018d8f0cf23b3c4aa8c8b1d32365c0098d5f000a024404d802f0446019605f8d2680a7000c6c783bd077e190c6c840138026338c1fb80031b1e00fc6ca80651916014c05289550c6a027c0c18d27030a06046cb8d4b177e104c1988ea4815712641f8409f800a342405783aa80cb004c67180031b1e00f40998071077a0f6c6c883570822059403283a5013e39ac01f8183030a349c68c8d96813f0d5c0028d0900721b4c3768def06ea360c29f821d049202ac6c6408d88b6000c6c78e571cd602440038d908027000c0028c550025017e5f2812e8027000c0028d090302352c0aa80310022004c1de864317c9004e00280031a1206046a58155006200446458d8f0072004a008c4e902660f8c046849680070014684803f07f2338c00180111b220fcc6ca8031013e056c6af862b19161f741db86350306017c6934125800a34240c1818710ea357a077d08300c501fe09381508087093c13e859100f900c60028d09008600c2033c0b1110500c66ca809f000a3424018803f0fc501960028d09008702bc05888831a4d004e01f812e80230f543214007800a342401f845b08e23f44693400388b600fc00383bd07aa0f841ee8d91191636546f484110c6a395c1d180130006349c0778064800f116c0028d09007e001c03384711a4e3f4432e8df71d6218ec6f48c8b0c5601fa003c011000e010c6454007838203bc0038d5e81df0014684815b0249001e22d8d910382027c01f80051a1200c403184110c6a395c1d180130756000e01f80071bee000c68c80811abd010e1fc8ce303823644208845b008601c40028d09007e18ac0938d5f1a4e2f8407786408383108c22d80051a121f741fc862b039a338c6af812717c2349c3228e7d2005019e1de86430382019c0218ef083830ef4321845b07f2338c0a081bd88e2349a0a0c0051a1200fc7e8865d03023ac403fcbe11abd019e64583bd0c86116c0028d09005600fc6a583f307f236540a08ce3013e349c0aa806700fd05460028d0902b600c401f8d27015e0d8c0a841718c222f6a0a8c0051a1219145f0414b800a342480190810cb903de0028d0907e60fdc0788d8f19c619143238e7d0cc2052c6a580f7030e379c693845b2005052e0028d09007e02c45f984af0cd903de0c48d91000a342401f8d9701363f4404c4061800a018468440f1800a34241fb8be119c5026e22f8099830e349a034c4a317fd00be22f8830805b2554034824c80230fcc6ca400590c600440b88c8b005a338c0148099007e00146ca84e909c2357c6cb802f1b2610641ac80f11a96026c07b86ea813702dc6c9809b07da048624c814a81ef3b3c39840f182a203da017c011005e03c4090400581e200bc008817119160014209840f1b2e41d46c9412188ea190a07dc36716e500b6008809b02e2322c01f8c131c6615a407d8d83005a04846ca84e909c20fdc2738d5f1b2e364c131825f0142106403c8d8d1b1609dc11c41218022026c719802f0846121423a8457198d03ee008809b1c6615a40b88c8b1826099c07d84e71b2e3654209800510c500be0088171191613546c8802f1b2a1f7420880a50852)) (q (ReplayFast.packedGroup 6 0x106c7514091a16a07545dc408d89d210e2045c2fd1c5a17fc23c80508103020482288ee8103150c2a388f280d3005c06d406383a607545be8b1680c31234245801700c21214246848b002e018c034883300ff0ca443f406990ca019e25789a710b5018e0318017091a122c1c38067116221b2033c48d091611dc2428063070e019c00b884f10ca21e4279887b10fe06542ec837b17de1d2c1f3871b19e609d45844067802e12342458477109e121443284c110fd018e00b848d0916018624283ac802712cc3fa4011888612a45d98edf1d1d003e00788150022202c00988131e26153440840138022202c00785471029004600788150916018440b400f80260044245880b00ce003a009c7f300261cfa007c3bd002620342b08011114220440078bb50e06170c2698e9500e2160a009c0630025019e0318479102d019607f84fc80c717c400840618aa215142a5880b10263c54408405f8a4a146202dcc7d021631b201fc037132100f683287ab031a08b2018c95d065224a2017c47b198500b681e8f470a7500ae5ec85bb20d9007602280b702d20392008c017102d003e00b8817001e203c0088818801f003c248880a801f153440a800f1d8e201a009c487102d004625987f306360ca4404400f90320ebc196829b1011001e1908087045e3f72002c18703163d1c2544003800e0ef40028d090022322c015802d003a357c0018d9300f200fc1eb83d51b2a363c052895506b2308431f850d0d06360c3718d8d1dee06141bb8d96800f004464580131b1e0f3c01780051a120044645802b005a00fc0078006805f00b41d983670026001422c4013805a0d74009845b0765004e01680031b260014684802f1b2a413c0188d2707fe338c0098d97000e050432e8d4b1cc201a2018c07f005900be0088c8b005a0f4423e81bd007e004464583d1000a342401580a500c618d47358fd080230044016801d1abe000c1ed81330c56300c2034011803a357c002862b18aa0042016c01d1abe060c6c8801d1abe349c01780031b263644018865d0dd230a40168d970946352c00e81811abd00c669380051a1200fc7e8402f88be0202016c01d030a357a00ec02d1b1e016c02f8d27007a14f402d801d0062338c6c8802f0fba049c601402f8006364c1ad8ecf1d3200746ca80a9000a342401f8f83005e3f04645403d803a00f46ca84db01520014684803f0cf2067c0a7888280bf007401e8d9509b602a40028d09007e017c73e867902b9017e0028d09015e00b46c7805b007a00fc8018d1908b608cc6c8402d803a00c4671803d1b2a136c0018d93083200fc0168c8b07960dc405484290de61984051405b807a00746ca84db0152000c6c98419000a34241de805b1b1e00e41ac8b8080b70ef400e803119c600f46ca84db01520f8402d86f102e500760018d93000a342401f805f1b1e00e400e8061077a0f8c1eb8c8b1b2202840318ecf071901860028d0900be363c01c803d0006364c01f80651a9602c40a784a300c20322032c0051a1200fc609806509aa31bc671808b0142029c6458d8d0802139c13180668117026403284d5003a0014684805f1b1e00e40018d93007a106403c803f015e1c54334814d08b6117c6c883b3004203ea032c439000a342401f8c13030e349c0578c3519c6019405080a7191636342cf829700cf05b474f4065800a3424057801d0006364c01e841900f200fc334845b08be0242030c6591bad00760338c8b00c20f8c22d802f1b220ecc00e80710046304c093815119c609ec14082871b1a421434f8d9907b20052017c03d000a026c22f802f00c9019e04580051a12017c6c78039007a00fc04683bd00c618d41eb8d910446019c693408d80be018422d80051b1e00f4046809184023642046c03f0116000c6c984190736256428d827b1b1a228c2ce858880cf000c6c981870dca0492030c08b000a342402f8d8f0072000c6c9803f00c2349c0338c8b011a02446c88be501dd024623883cf08f902360028d0900be363c01c80031b2600f420c803f077a018c31a8e570e560f5c6c8406787c6018469380051a12019c0308d2704f6363404682871b3102360018d93007a10640028d09002a061c26a8d4b029e132a030c0930006364c02f8d8f06b20014684803900f200fc05790030c520184645814b19c602346c682771b160974112408d836a08746c181b9110e362a030cdf70c76018202fc0912132017c441407f88e2413a02fcc8b000a34240018d93109a00f66cb803d1b22017c03f83c51b290226368844f0d3901fe02f8d97007a364403f83c11b1d01fe6cb805f007a36441ff8ce3011201fc0e640898792322a02fc03f000a34246cb805f191600ac05080630c6a39ac0018d93007a364420b805900f2022469380af01da0cc434040898316365a02fc0051a12017c0a7808880bf027c0188ce300be02340c78089039a049c05f862d062642146c540bf827600140bc831b05c242ba018c0051a12056c018409f811a0734093809187fe0544671408d80be000c6c9803d1b220d6c20b809f074a02fc078808d0142029c6c680150fa902360018d93007a364420b835b011a02fc04886770cba0014684805900f200fc77e818b1a4e02bc07681891a960cac76640f18006364c01e8d91082e0d6c04680bf01221bbc04f83a500b2) (ReplayFast.packedGroup 6 0x303202cc29b1d96162c0eb403d853618642c681091d8e2f8c70c852f0bca1d1c12081050772300c51b8103013600f40748d2f1a6634ac669805902360e8420f411b84960164496839d083d00f60848c030772090423e803d126a2bdc61b8235078a0f046d0818d1b3900f623e81090772090408e811b007a162c6de403d8212150c29089330006084c01e411d980630dc29080030cae01c204dcc030772090408e809b122a27fc61b82350a422f741098002823b300c5158919046a2edc5ee409b9806090404d89ef12360e7c61b409b9806090404d89130a86245c5db803c813713dc61b8059073e147404d878b007217ca081c3a9020625844b589090992258a081c10301d234bc6998d2b19a62434125839f121504165f18ec70e8e0a6c30c83e30cc616b2081c33313350216259875c8097131c045403b80d62642011c4790046006c0fe81a7217d008e23c802301c2033c06f847b08ee006c220804b007617a46f98071034233ec15981c30f6d00ee01180df08f611dc0388105009600ec011816308f6061c23b80850205041623a803b08ee10e2042c08500961fe2081c58106de0242042c4570045012e23d801b01620a541c8847b003602c40118169052a058c146834f0c0a396a01dc2970046158c0b4828d1cb900be335811c80470a347e3401b88ee008c00d803b04360e12011c03b004611ec00d8891005e17b4220804b17ee07140f08eb519e500ee011847b0036224423c802f0bda110401d808517ee078401b8b8908b1021623a81b30096087c217804f0251012e5db81a08077008c0ab803b0bfe024a01dc47b0036224401785ed08822fdc0f08b8918a9008e00d81e7005e17b4011820902060baa011c023005e428a011c01b08823b74011805d004200ec0d082111bbe017201dc2131e81008e1d8805c803711ec23b84410036116401d802304120bd4824403b8ad2110400d8459051a0b9c146803b18060fe4025857d0c15012e23a8479025900ee220802308ea06a401d85ed200900ee0d485c10bfa071c38c8f971c0e005420440238036110437a889108f20a34025401b8ad2008c00d828d008a09ca011c891005e17b4220802317ee00ec04281c90a0d021608285ed005e0baa01dc023005e17b41b58457006e33cc3424023820a0a34038845705a6116c23f855307d600ec02a805d00460d541398eeb0ece0f7c5fe80b30cba188c0db81b90936071c266404b811e158c14b80710ba100be15482af05620214017804b08f6315401280e506ca33ca017c47b010a00bc15882af055211040258c5501ca050485f4085810a115c0974085855e012a017c2af005e012e14684410ad2021437a804b04e500be2e2828d005e376a0a5c2af056214cc012402f88ea3edc154802f1ef218142e2814b067e17b4146844102de4014138414b88f6052c302828d0366053c7bc816f020a38541da82e0829f11ec0d985c50bda11043db414b85620abc012814b07020d1423d8cf30365052e16d85ed08820d940c284728293087c2e4414183122e7a097c2af056209e2096c2970c3904a61558148824f153c0484125834e04a2091c5db09f22c1208dc93b0af224da08bc3190f5d043609581d881e3181c30486031bca0c640d980f1088607ea078c3190c0e18243018de5036603c438284e90d1d03c630386090c06379418c81b3030203c42728dfc81e3181c30486031bca0c640d984e901e103ee29f85430a4503c634786070c12180c6f2831901f603c413181b3090a300c11640fb8632181c30486031bca03de24381b281e30c6405883190c0e18243018de50366181c30486031bca06047fb8cc309d213946fe868f07e2021412f811b03063edc22b845308a2081413781d081df07dc17a86d881db34ec651810f1aed036624984331d4103462a580da8193346c63d810d19fd02fe73d8b36816300dc18740af85fa00dc23c848b00a1024641f8845006e003c057882701221424196806a815f02bc17c881d06662112048c0af013202440588f5b0a5e20f429f8522816302c442240918122200a058c329104d024601b800f0132211405880910a4502c642280af1d8e0ccc40e40af802e210a054c4c7001d029e2828946814b0dfc06840a3802e273204fc02301b10036298800c80d7026404d80a305fa029471686051dde0be4717809f1122090c23c85e70a46029c03583291245029e1948a4880d715bc11a8da500d61602052c2fd013e10dc1c9906d18d2301427780c312622b4437e85f28147028c0278ad7056a11d424480d30841028e00b8ab72056005c5678ad7156e028c06184c70d5a1a9c25786991baa2ab478984430712036a051c017156e078c6188202813f3fb47638feb002e422204dc0990136148c4508fed13d1026e04c88a1013616344f98f1312f5026e24389e88133027c4f580990135028624481988133027c4f5809905f2291204fc3331585026e0278ac081330ca4561409385ea299a032c5e30c2217ec0328ce08117005c4d8808b12ce02647ad809a8117005c4d8848b002e26c4049848f0115024e00b89b10132024c4b3809d85fa10da04cc9ab013226bc00b89b10a8e122c4c3409b864a25e204cc01713623b1c4b38093866626ca01cc1d509e60a8c11a896d03961e3c356803906821a6472082510aae156c04e8155050e)))) (q (q (q (ReplayFast.packedGroup 6 0xe61d6800f805601cc03f883310f200dc0078757008e3fec40280a910da00e403c40a980fe20cc03980470636186c1a885c10ea901e601b800f00fe20cc03980471ff6201443c837d057e1ab41a08fcf04a1011e3ff807310f200dc0078079100a09d443f80470d5a1a9c1a086991d863cdc83c80db02b23314720886c808f011c01b80a880f315a403f88330632011c3ff861b090a376c82c876310b604f45d383df066e01c2023c7ff00fe20cc30d8879006e003c3ab80c3008e01844368085100a0c642b48ddd1bb6416437a885b00e2174a039c07f106601cc332887a809b01342f9407380e6163403c4085805600e2039c1d3010a040c35686a706823b0c0398037001e21e403f8833100a09d4128907904aa0a240aa90b10ffd040e0e9803712da003a042c1d3006e003c73f807f10660214075c3190a260bfa042c8050e3a21e47f6887b141a021206ac0c3000d021678980da80f3121409340778b7217042c380170a6a2a9431340118726159428c88a101fe004409840758c12100c0bf4073818607d2015c01700e600ac08d810309660412039c07300f2046c07584b30ee101ce081848f01d6046c03b807309661d4a039c0eb006e03540398085011501ce08d819101d6040c03a8073018e058433986ab179a12cc3e68ec70f1901de075811b00e601dc5b883410d9a12cc84e87528237035408d876c80f301e406a811d0f8612c43b6411d823a01e408d80eb09621ed208ec07901aa12cc257876080f3035403c876d00f2040c25984870fa50416243879a81d7121c081407980560494075811b005601e408e84b30209047619487a4820b0ca43cd83010ef101e672480eb023601e403b86bb0d322c842ae8671025a041408e412da0d61f5c25983010f8d047606a8783010a1dfc7f6808a820b040c08284b3090e1f1a082c07500ee159c62581d3039503ae07584b3023503ae07581048237035401583290ebd03ae03c80770ab21c8435f832902060354075802b0f3639242c98778820b040c24387ca820700ac3d383290fe1035601580d50f4e00dc3c281030eea01d403b8e49023a072c35b80c303a61b2475f410381aa00ac3d3807500f201cc03b80370f0a39240e586bb03a607541a086990fb22dc43f58cdb17561f9a06ac02b090e04b417e8105025a035403a807900e633b46aa816d02d225240814105825a035408d82fd00ea01e40398c3d19da35541948104825b04b40a78329025b05043d440d581aa00dc194810382361dbc3bc807500ee04740e581d50186074c633879c81ab046c08187a90eee04b406a86c90d6e39243c38311063e0bca06ac7d300e601dc76387ed05162dc419e86930eb23b0c06a8e490f0d04b60a787a88207040c0c4812d0f5204bc0a7c3250f2904b6081818900ea01dc194812d0281040e03b815b0206053c0398ce7185a046c082810300ee056c194814105fa368a0a0c3330f11049619487a28207056c0a7811b08f2040c0a087d309721f0c2fe8125020b05b40b48104828313040a041258f5201cc03b8325024a1e52082c07500e601dc3d48777064a1e544a487871c92072c35d81d506821f6c5b88f1d0209056e08d824082a3117c156414f8236090403a80771aa2053c03b80751aa6054430687d282a301d403b8daf07ee135c6a7414f80ea01dc6a8814f0c22161a0a7cdaf0ece01d403b83f71a9e050426d8e631a8105063cd83290fa504be03b8075025b0bf46a6412585fa339208dc08706423b5c06180e1023604741948778823704743c341058f4a0ca43f641038f2e0ca43d940ad82f606146fe402b8056121c05640eb8ec61d9a056c0ad0eea1f9c01580eb0fb2049403a807900e601dc149878520f21aec1a086990206095439b855a815b0494056876b00560c640f684b10f8103ae09287e716421c8435f810501d61dd2082c105023504963f3802b0c36180430480370f0a376c1a88775020a1f62075c319015a00ac30d807500e601dc72483150f0a0a943c981ed05da1d0c0758a9b0696098412c8cd4820b01cc03b8b6e815b00ac85882950eea1fc401590b1051201e4039807705361fac12986930d1215643f3402b815a00ac01b84af020904765c88e48820b1df403a80771c92072c35c86bb03a61aac34c84c70186319c3de8b210f7102b601587d1006e1ed423c87ad00ea01e40458e490d7a1a8c25287d28057041401b802b022e04740568e490d761a6435c86ab00f201dc22181250fd22c842ad82b70fb5049603c80770ab20ccc3c840ad8c2a02b208ec07900ee022c3e987cb1c922f042ac411788f2123c069402b823a049401b807900ee00ac04587d30f96392435d86990aba2c8433887c700cb122c23c8064805717f401584b3022e1d6c3ae402b861200aa092c621023b185403c831b20b204743f687cd0fca04940f583030f623c2c33841258ef6392435d85650d321ff208ec5fd204504162fe807900ee1fc4082876b006e1e143f38e490d761a642ac8b210fd606ec3ec411b806e1e12082c4b30fa1040e03980771c820e4c3ec40ad8ef60b74042409b8c32049202cc29b0c3222f201ec29b0c32198c2d680590212063401e829b07c6373c05681ad18ad016602c8b4d007a0a6c116822b19d6081c3318b9b0a5a149c59280ad030a060c0d68109197e0c142d98765062e) (ReplayFast.packedGroup 6 0x54e0ea86cb1de500a606184c70d521b240148b671682255c7ab8a8c8053030c26386af0c621ab434c8341054612640a9895b168a2a4411a8eb7033639043b480290231054e06184c70d4e3754169804d17f6250c1bd895c809b13cc26386ad06820754026414f9376252c5ab8b3314fe0a2c0cd8780824b122c24280170aca3c1400b848b001e00dc2b484850ac211dc28184af1286022c24681d501a604941458a74822f00dc2b4848b090a005c2b28561070e2ecc22c85bd0b8e3c1408b856b1c222a9208bc00f095e2d044a187cf011613cc04285f281df3b7422540758e7206c403a40998046125a033c5e70bf5003e03380ef0132003c19989d6802718cc01d400f8026003c450815300ce053c08b803b1a7e004a0a9c33b17d9053e0778333141105062b783a8822f122c00940fb8a8e00ea077c0ef01f6004c71685ff091e02bc00940fb9142003a077c4870025035627d84c680e71adc354896d098e074c06a4013802e003c0098b2700e63fac58b407380ce01cc1998a1081a30a641c2407380262c9c2b0800f01f60c6c30c860b00e624f404382991cbd01ce00780fb00262c9c18d8b230c32158430587bf046a01cc4d2885305da308a039c4f30c320754042869707ea17ca009c013162e0e4c0078013162e0b2400987e1162d018e2a6803a8027019c2a6803700762694009893d00c62c8c5dc90b48027019c0078321010e15a40098271052a0ca453440138a9a00ec01f858d001e161c0e385371c0e07fc1e98cf2800f001c32d400f81a21224009801701a2121c007401381de004c03980fb813229a2039c0fb00e6034426a86a11fe501ce01b80ef00e503ee077801711c103be24380d1802622bc04cc32900cd004e0688099009e004a068c2f9002502664cf80370cde004e00b801314220ccc0334073802e2692009c487091e11e4039801300cd01ce0398ad8802700dc009833312c9004e06884d30026026406383331139026624584c1007600dc7ad830910ae0e7c0798dba8027004c26085d9091600ec259889d01d21cbc35386f708ce0e7c04c40d18666281a04ccf5b11b9024e2a3855101b501ae2908068807f14fc068403b8076121c0358037029e00dc01f806b0282262a048c03701a501ae04882d3007601ac284848f1c5a17fc05740078186001a048c03b01223d6c8574091807e03bc4f6403f812203ec01d8615012600fc03382dd013100fe01d84af007d03ee08b8091006e264c169803b1d8e03ea08bc09113ea0c945274099919a12cc01f40918666024401d803712c23b1c0a9809881230ccc04881590a46045c01d8ec70a5e42ba08bd01f007503ee07d806a813303ec04c4091822e0244291815502b314fc0354117806e05544b083290076045c4ba41538076054c45086948123055401d8ec7006e123c048803d0652274a0aac32d02aa026407d803705a6175c01d848f012200f44ba85ab05421a9c6ea86b308f211f44ef848705b2290c28f8b8682ab2afc01d809317da16ec714414f92ea0ca44c94093812642bc3028e2d007503ae17e80508127024c30480eb029e159404c414f812614240a7814110b1053e2c6814101f603ba0a0cf5b007503be1998aca81d7148c0ab803b1eb60c2401e85010121024e17c803a807f121c55c403b802e11340ab8ad7007e1424199803a807f03bc46584b1155a2b5c2218157132200fc2918093125e02640ea86c50e3a0502049c14f156e186c075809314f503ae0a780eb156d053e81580ef82ae2644077814f0a1242e4035414f925e00fc291809915ae07544b686ad0d32050685a8ace81df03bc0ab802303c6421c0378a7a81df332485d403f807e2ab47f3844d01de253449740ef806e00fc556844d02820b4c0a786191322091c01f8aad0132075425784b1156e232c24481b10636158434887270bc201c4077847e829f142401d414194f63fb47f3403f807e2b5c0a089a70841050646581411fda426a0a0c8cb056a05042fe814f09662adc30b90a8829f232c53d82b509662adc23a80a0828307cc226411d88be047209ec6cf03ed04e6580853f15e503fe259808a80cb00dc032855f01fe162c5cd40ff9122184407f805d06a222841914131995234f40878d7a825f27441948980825b25b4045412780d2121c093812f14ae3b1c09689fc825f04e45778131025e2b9a09cc03700d204e4425848b027904e609c88d3063601a430a8495061606bc23e83530a9a0a6c57c413d88fa153401e8af8827301a424384fe8263121c034412f80d2185425984af11a62b7418d8854825b0cb457e403d861200f2093caf915ce122c23e84b30a9a234c4508aee824b022c5a0869712850226104818720f500ae015808880af00ac02b411d80563b1208dcc19027200e2082c01b092d040e2f58f2c81530e542b9407f9e260e4c7f68e37019a2284249849680f32f6c3028c4a80e712cc4674007800e1ad475f4067802e2cac033848b155d019e00b8b2b091e019c00b8b2a80cf01cc0338a6a80e700dc42e83091eb600f458f85471651019e19c807316523b1c033407380e638b424385ff015e02742a38b1e80e729ac033c3251425011e2348f46807301fc4198047001e21940338038808f011c0308126808f065443c807f10660e4c01c81e305921d5413a8311071e208c78982f510c1)) (q (ReplayFast.packedGroup 6 0x38a003c00500460ca41518007022e074c3c780d1895e0dc400784431e1102b6068802309e604bc0ae816500221764260816d00e61d2c769806901aa021c19086a7202212bc21d800f1d2a17f44a780ad199e1cf2035c54d1142005a030c06102b60ca406b4017802e01aa036c01700d9010600b80408237005c08d4039802e00e2091c0170245066600b82c08063005c0184197802e230206ec01701b9065600b8fbc8323005c7c2418f802e3b820bfc01703b905ee00b8ef282eb005c7604173802e230a0b7c0170cf505b600b8fb282d3005c3f74165802e29d20b0c0171205057600b898082b7005c5464159802e27820aac01712b5054e00b8928829f005c4ae4141802e2d1209cc017143904be00b8a948253005c5b64125802e2c1208bc017169103b600b8a3c81c7005c4e840db802e241a06bc01716d5028600b88a680c3005c5b5803701c6018406b84750666028451a40d7802e20ba030c01701ae2d9c18d8f7300c1035e00b803701c601ac030853f01b617ac17a8209084a0b8c7d1905b0b8a0abc00280d710be0142071c8a101c6005c244882e81c7005c01b8b6b105e11d419980d3146903862a1803a81b3005c4ad89570ade257205dc01713a2050405140b78952003a052cf9f001d027e221800e81332ecc0074083863a1732040c4a7001d01be6fe800e80d7020415a808300de29fc0358b5b08ea0ccc0cc8a2681071224035cf0500d611ba037c3390d8501ae5ad9093006e17f418d901316b601ac04182c516a601bc1998a2705ee2d5c2b782410b0e3692041c33901060fa2035d0b3210e01aa037c3e9089201ba04bc005092d020e6648a7e810300dc4dd406b800a0262030ca3506662daa026c29f044e114c225404598e6128c64e401d810200ea008c01d14b6004452f8ec70666275200ec01d14aa00a60028062803b004400e848714a5007645088be8023005c52e400b807600162458485001600140078017095e0b42002c3871766002c008800508660b3471986ff03f9001600880051e2a0e1c5d984850016007400b80c303ba00dc770846f00d60134417401d802e1214008830500c2002c00e88370596064c19988a6803b17f4005856903fa0c646ed801d068639742fe800b03fa0c646ed801d0686025c2c38d6700d500761c38bb30022001413f848d0052011400e8fb901c5007641c801d1a8609141898d62805315a40144011890a17f40088087010605547fa406d80da2db2008c011070e2ecc07080051e2a030c005801700d601b4199891f146a289c026897080db27445ad895d009a2daa035cb6d06661f22008c00b0ac226840fe4005870e2ecc030800b08ee123400284430bfa00dc2f78011114201ac00e80870b162ef40368bd303f901b600b80db154a04e404f80e91a5a0c4c68b406b8022002c0fe831b00d9004623b800b0bde00dc1c38bb3091a17f46618839016e0044602856901760b0c44c8e7301620692008c477070e123400585ef006e2ecc41c84430bfa004405d8b8905661732008c477070e123400585ef016e0b3401b8bb300c20294061800516fa159400881d30586061425b8017039e01aa05bc037176617f40228801180a38ca04fca390a7e289a04bc443070e2ecc24683f7095a00dc00e4083810e0c64036c145015901ae2c08aa5009e3ef46838fba809f323c6b2810f1a59002e027800a8083266406388d680530e1c6b583bd0a2e33741f183d7006a31e46b680411f61002e2468029090a122c4cf803700521214661848b00720e1c23b8bb30b7e034c41c81290366002c2dd85eb1e5e04bc0358493024901ae1c38bb3088601ac05b858b048a03645528d4906263592035c387006e3a2c44c806d008a0b342c08aa51aba03b428686c2801700dc014848508ee0e1c08b85fd01a606cc2458129176616fc6618083180a002c04b851707ae01ac10481c70b0a2a9405d826b042a35ca035d00d0b022a946be806b1ac1025e01b85fd0b7e01143e28ee71001002e1c38c05006e17f42df8443176610cc1668297008a169c3e2880100160baa041c0370052121423b838701a6122c0948bb3010638cc1664083891600dc0a94029822e11dc1c38091005210cc0d580830bfa2ecc22185bf178a033c36380250f7608142c586fb1c9a0b82041c48b08ee12140488029012e118400783e707e23da406d84af1682390c5a440298916121401c8387022e00dc23b83bd0c3a020c2fe8bb3088618947fa80c3019e027c3838025029e333c01487a081071214245861d00720e1c08b8477001e134c23081590106056c363815d08b23b5421d85bd0b86171c1028cf502c2160426783d7014d058629a8aa51a2a3604257810b15d63dd45a4415d890a122c30e847709a6118408b800f02b2056c04180cf02ea009430585e10db2160c36a85030442161c3298c5882b7045c2458f691ef216045528175032d0566245800f022e0e1c2058f271d0e3da47978f05007e140a0aac2cd0c39054e7708125891612141c38bb30186110c0ee82c10916054c09286c919fa3bca092c48b0d520afc343846e822f00dc24586050aca15a42b08485002e045c0618125091a00e423b80d3029e0ef40aa890f01160ea4051898109e612cc0cd8cfd112a1b2438d8fbd141a155c06d856b0bd608244db853482ab00dc06980290071) (ReplayFast.packedGroup 6 0x572050c2f5012611dc18d80750fbe0684809809308ee01d40db844101be033c0d08f7b0b0e052a03ac479012601d423c844108b20dc423a80a1002e022c051c1d50099028623c844108b211dc74a8f790bda3edc2578105036e37d40a382ce80eb11e400d8077014201d203bc479012501d603a801708ee018a03ac4750882050403a82cf08ee024c2578e9504f2041466781b680eb04ec00d8155002e110401b80a303221b1435c907900c101966ad8c87021e3492027c0cb1b7d00fe02380b6805b3ff40d04015802a42c4071401588ea121c04981ad00ca0a5414d8289006e121c01c801509aa053418d80610b0e090421282f5042a0884091802d0a6e01dc17f801700da13cc00283b306aa00fc027819505460aec35686a70d32375431785550c1e106424f84b4807f02ec06c81d5007d01960328487053616243fd8565090e01d439c809280eb170467b8c4280cb121c0324041808234347c88d0f031e3b8c631404182f60ee4687403f80c202ec34b80d8802b19940618487002a121404984871e0606c418d8489180605e40c3811a802b04b424380c30c360c1c03a84ed05ea00fc023801508b100fe03a848701860c1c01c8485006e11d406b84590b7a170c2e385cb013e2c3c06d816f0082032410f82190a2a14e401f801681b7116430d84ed0b863c0c2008de081af01d430d848709da035c04940418082131406d40c982620324638810b1901032606181ab0222032203ac18b00e904ce0998d79031e31fa099c1af032e31f203ac0c3060e121c01c84e1090a11d403a84590b7a170c2e58b0f026600bc09b80c9033200ec63e41378222042c635803b18d904ce24280c300ea11642e38307090e00dc10f8c031e0605bc28a8063002d01d60618307090e121403a8c031e06024a03ac307090e00e40718075085e042c1f5405b832e06bc02d412d8362038e243809281b7038c06380da823b33bc6d6824f1b0d040669a810b1add032e6e084a31aad002e002800a80470fcc029400b802a002c2f18bed004502c6247818c804700542438023087100a61d3806306d9008e22983f3004604e40c48080804700543088e2d002a121c0d140158726005c0148005002a00dc051801706e2008c0c8804d85461e3c0304023804612241ff83fd0702008c005818d009a141410381db045239cc05884751fc501361ff83fd002a00dc00b80a306e20a8c030878f03a609cc19080928047070400ac093072a0f740058015040e01342f48381004501360058015040e082401b83ff009a0094067814302ee069c0fe404d86be411a011c025086a0ffc0658496802b0f7400580150b7a171c2208f7c802b3fac1ee800b009a0d748278dfb004611ec1f98435031a01240778227002a3cd447385cf0a0a26dc080814308a101367f58017006e002c1b8853700c216742cc85971dca37844bf83ff08ae01340c68133026e12240bb8225023a074c5d484af0e2e1ac4096404d809a17ac0fe4127827604e2032c005036d002e00580050371002e0e184330386019400582d3091e06340e5889701c20b4c1c5400b838a071c0dd8393144a002c09341bb8376123c23c8037091638b417e85ff072601420e3cec7038e123c0c681cb86121d1a0e3c0651082049c21980e0824f07140dd81c7142e28b4518861108f2049c2608423091e208401e89dd09be1c2c3878dd50d822e1c19e83fd07e9071e0e281bb091e0be40c6848b1d8e2ce44388a85011a066c2178393015d07162c681c3837607060028438837700140dd41bd903e038441041bb890e06e61c981b780d2038400b41b5813e020201dc3bf007506be1e2803a83570f0c01d41a9878e00ea0ccc3cd0075065e1e8803a831f0f2401d417f879600ea0bdc3c1007505861e7803a82b7109c01d4145873e00ea007c4ab001d04e6256800e823b0514007410d87de003a082c5fd001d03f620e811c80ff019403f4043800a0432019c0330085035e0d885a4807b00dc01e40d389ce30aa050c03106363dca035c00500d600ea049c09301a605840508665032d034e0698029002d034e04980a11fda035a049c093020a00dc258800f0142034c2b081f10cca0ebc14b832281a704e407e802902520ccc3e4803701a605d209cc4890141035e06b8160820b3c4c00b40fd88ea0282049c005007601a40498543002d024e049806901423fb406b839302aa0584258800f17661fec03080c309ee00dc2f980a2812702842b480fd001e12c404981610b1616a2049c005012600ea07ec0a10ad203f430b84351fdd03f600280a10ad217f4118803b012605d206bc00501fa00ea050c0050076028406b819901fb3c4c04940d78142224c03084431742030c06b8cbd0dbe01a41f38eb90e3a0ca4355817b0a92131c0c740a1802e035c002803b1126110c01b818f027202840ad810502fe075436285430e3a01a42f580fd0352168c0cc90b500c106a606b832902f5041609c80a1000a04120adc017027202844498005007606a40ad41398666035a050c139096602820d4c2fb041217ac53e870c834712bc1b4419f83ca00ea0cec7df08b1002e2a1800a80f707545e78ebb06e21ab424e834100f6177c12b417382e6193206bc1170966036a056c20b00c2005c06b80ac828f051c007416d81ae01820adc54300d1035e00380d58652))) (q (q (ReplayFast.packedGroup 6 0x13c0374003800e122c0848003004e04047fe8d10804f001c23c8007003a04240c38027000635bc61f84870916300c51b80af02ee3b1c04e836d01f60d82013c00709163ff2001c0070006179c0848c3f004e060c1728149206a02ba013c00702be000e0038487000e00740848183030a34d46e08003180612041ed81511b71000e0848cef0006009c01a807107c236ca001c01d19de04240d9814d00ae000c10982171b0e36b408e803304f601f41488dc280af060c69a810905aa0a0c0c08d57016606146e0862b1b66015c6c3821d176e33a41ed80fd1b71015e16a8057012a0d541ab868b1b7237dc1ed83b308b603d202cc01b0465012e004819b095e027c259858d02122e841c9856500ee00742b2839300be22840ef906d017202d40d988a90b760e0c0cf4009803a001c53b80090c2238b47364009806e2d1c004806316690026004808b168e0e4c164804b03c6251428a8b4303a61a5a025c01d14ee0a2c1a38944801300744768a7700fe00740d9801d000e016400d904101121fdc06384b315da2cf45a3804b0d5e1aa431886c90232044c67e800901d2251450f81bf01d5012e063804a8113007482080590036146c049808f0111024e00d80f2811f05142598aec8113022407d887c8113001c6b680fb16062d1c17e8c8d14750216003801d01ed01fe247800680f7121c0034059800e121c07f403d85fa001a01cc69b02f630ca016c02d035e00e2016cca9194a128c63a401d800e0c2403d800b00f60e4c02c8007007a122c0ab8f5b00f6115c016848f090e006c020801d018e03fa02cc059000e01ec1c9848f09163d6c03f886b01c221c203fc0631075006600f8019034901ee0038bed0b7a122c247807b1ffa116203dc00700fe01ec5f685bb0b7a3d6c18482f9005a122c0ab848f0c2a0d3430484590a2220e42ee81a480ff001c5f685bd06123d6c245848700360ee403f829b0872130c009407f800e2fb42de8f5b06120be424584c3104901ee00383090c2a299a03ac01b023e10fa032c06502c205ec644402d800e0c24016407382c205ec653406b832e05fc0d78c9a808b0184022806b02c200e601c8c7680d737242518d58808b065c0bf804480c301840cb817f1941018665681611b9500b600380610c2a17ec2de845909161f7c0168be3003601aa016c007063600b45da80070916121c21c406d887201ae1dc8012805b001c030848b091e170c016845880c3001c18d861500c217845f64061800e0c2403040699ef2006c13c8df303923c62030c00709162f8c2478ee307fa006c7c880610063015401840619926002c02a404d96c60ca45424017802e3ea44334017898a005a018c1971b7100960bd81611925005e25e8848802b006c03f400781262284049808f0062009400a8005002e006c08b8061000e01d40a74025804a00c40a78169056a005c030808500f601b2018c329002900960438015065200c424e80248063001400d8569010e1e7c018804d1bda15c43158d1e809b0054194802580d604a200ac14d0062005400d8011025e013401280730df21364082817300d605d2012c015054604bc00d8011000a00c400b815303aa0ae43538ec30dee0ccc26c8159020a027c74a806906e2116406781b7199e0094030810d024e41e2034c0150146054a026c015054604bc00d8011000a00c400b8165098201340a981d505721ab435384af0d1a1bdc04f85af0a1e3c22026c015003604bc00882b5006201cc37c84d900d100c6049808f0062013415a801702da00540b284af00d304147fa80ad0c39013604980310642006c0268069012e121406e809b010e3a547bc817d1f6e022204dc01503f9025e0498031009a0054097801b064a03b406f80cf0736001406e80a7017501a600d8093009a049400a812f011e0a8c1cd80170876025c0618651098e1ac4278832500d2029c0764097812600c42e1832108a615a43b984eb18550136026809300620c84047839b002a006c00280730ad20ca437c8011066617640a2815900d2029c04b843d08c6039c04d85c30152034a04dc093073600c40538e95013602ee2da8df3086a040a04dc093019e0ac404480c0812f15a41908105013e3fd42738e9509c602942da404d802a024c1cd801b096e001404b83291d2a004419984c5028a056405280691be6013204bc0150036027c26283290021013608285eb1f8617341c0810d018900c60188005011e005c0ea817b009900c600a8030811f005401b80ba80eb034415e401581260054047806b00e902463a68dc0802b0054104801b0d4a0242047c29b0136024a00ac01517a6006c03f81b6802b005404b848d019a023a04bc01b012d020e2578098801b116404180cf18c20034473408188aa058c0278080814306a431e8d0e80ef190c21c840480ab063c0d78c94807700ec0cc8c928037015423c801b00ee07f414d809a80ab11e402a8017000a018c00d80758f920ccc09440158912005202ac8a100ed00e665584a31959006e23c80390036037c049401b8072006c1cc8c548073006c6188039019e024a01cc47b003600dc45080e4805736cc64a81ab1b71006e01b8479002e01d4061806100360014050847b0072110405d803100c6075475d8bcf0d8a1abc0b0871d0c62045408c805503aa13cc2f98697212a106c01540bb81aa) (ReplayFast.packedGroup 6 0x2ec007801f030e12e40bb83f90019003e012800f005d00b603f802b9dc60672013c019003600dc3218049058d0096099805b0cd5008603d80c6800701d4001401f804e000a00ec219000500660518002802700cc0014001800604d40008084801f06bc0cb8c64800301ec00d8000801b00b4010818f1b9900060018005026a00cc04a80010ac20614006818100de004c601800f19ea0fdc2684013800600f401b840d08160f9c0558f7905de1b54324817b0aa500360018001030a00f42b08033006e02541af904708a6419c05481671a8e002c2044001800a023404a8587030a000400782f10026027c006400f800604d40c08c03001e0022009c003007a00dc178840705de02aa000c003026a06142c3803d000a023401981831e26025422b862b06be114c1ca8ff520ce03140778bbd00d2023c0528073015e12bc25d80010ca62502008c03d00050026035804c800701ec002800300fe006c0048037002602740284003803601fc0028013000614240088008802700242ff8066802300dc02840038032005400180050022056c05f4011800a000c0088019002a009400e803f16c6066c0a283b9072635b4009808b176e175200ec0050022006400a801f028a007200fc011000613040028019002a007a012c0050006004400c801510e221f40a284c1003f0ee41c98dbb0e9a02643ef806c8007001400c80150012160405880b90c0a142c6de818f035e05ec64c8003000e36da008c0190022007c42880151606002416980050095007e1948010803300140048037003e00640288c4100e600aa00cc009006e006200fc009006e1d3400cc10500a10026002807f003e033400a8009006e030c04b8efb020e006414b8824803f006c03f801e8043065c016400f8c860cd4022800e803f002408380210316011c0c3803b0c0a007c2c38d47004a14dc1d983350e121012012c009020e008401d80bd00ba011c04d85cd003e029c0128529000a10e4018401f8012041c010801f0076026c02e80bd041a16247a48034807700240838021003e017c04a820d0b120eec01ac8a30165009600d8009000a3bea009c439002500260028009004a03243028f10804b01fc004803503d20054020802480630154001803b006201f2020cbb7006b002403c803500823bbc28c807f041a4122020c565001100d65be8008804b023c412400980fe009401a8009103e0cb4044400980fe00940028035001206f4070832d00ed0096002801b006a002401283b90082010c22b812b0025010e001801b000a0ee40c280a100861624027862b02fe3f62027cc0d0c1a3262021c01b000a0ee403f80c30b7a11641b88ee300aa01f2020c07f00f6061401b80050872158404980c3030217842de80b701e2032c0218c0d097a031a012c07f000a006c00480250772015c6e7818d009e024400d800900fe001401283b900ae373c027818d008205ec6984041803601fc01280571b9e0024002810b0081013e699804f1ad9015e00d8009000a0ee4001806302fe015a031c005035d015e6998db11ada115c027c10b1a1d00960028c1908ae311c012817f000500960028c1908ae311c00d80090e9e009201ac005006a00240318057009e03845144057800a01c40048057006901c600280350186025c0708af480c7001401a807f01c221ba02bc0fb1d11013e22d814501d2015a01ac0350012424201ac0350036004201ac03500fe020201ac04f001203a422d8035000a051402bc3b91a650026002809500be181c03d800900c6021c02b8c2b08ae3b5a02bc07b00ad018e066843900fe025402f8605019a2674038808f012a017c3028037045608b4103813c8013002404a805f0c0a033403d8063017f10e4001409182f635aa031c15b003601fc04580c1035e065c6b68c7918061e7a02bc0cd0871002603d80050012015c05f8063065a024205fc00500f6018c50a405780f6033402b40b1801202fc2ba8ea680af015c1968a1a80fb36c47718c92805300a44b9807c80e712e42628008809b01cc64f818f1b8d007600e804c800f02c4003406780ce001a03cc079000d03360b880068197007422e40c997b6001a04ec09d000d031e00e8368818b007415640c39c32001a060c01d06d902ee00e8396817338b400340b5803a3482059c01d071502be00e813e815b007448840a9976a001a053c613000d028e2fb8006813717d400340978bca001a04ac5e3000d024e3088006802300740084091803a29b2047c01d0539022e00e81b2811300744154081803a20d203ec01d130501de00e882c80bf17ec0034057803a29ca027c01d13c500fe00e8a92806b007454440338bf2001a015caf5097a2b92014c01d0652257a013c00705fa0c340c3818b007d000e003848b000e123c001401798063ca2001c007004e006c2438003002e00ac6dc8ee300a9005e003801d090e009c2f18171002e17ec1c980591b720154601862b041e00a46b74017800e121c00d80270007026400180170121009e00380270036115c01586430bc627242fd402b800e006c3218487000618e41478dc0804f36e40bd84571b65000e00180050066195400d80270c86115c0154027800e121c00e80271ade00cc0018655021206cc0c280808067009c0c18d6e804f00140018c95022203e468884570026062c2388643030e)) (q (ReplayFast.packedGroup 3 0x3140108009001e12e403f8003015e04c40c7817b1941003e009810500de06d404c816b1f310036004807f0032006c01b802109aa004c0c5874d0872041404f8015058e014c01182ef08b206740cf8029015e02d40c980bb019e3fd461380ad03aa0192004c07f0042135400d800d0e9a027c015801b0032003401084d50e9a041400b807f0316002422b800f015d005e01b82c6801f027c22c80591dc6003a006c01b00fe0064010800d0b86171c2e5845308aa111c04f8445018a12e40308c03003a005c78c8121017622ac01c401780fe00342298455002d003600d807f0042009c06280af005a04cc004819308ae) (ReplayFast.packedGroup 2 0x22008426a8003000202d403f88a1011500060018001000a03840594003800a00840048003000e1f7c04140038012002c03f80af003600340108193000602ea006c019006e067c21782c68007006c062800d00120064010800f0972160c00b800d0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29731 : (runProg 6 (evenMask 217) (s29731,get4 s29731 0) p29731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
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
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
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
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h46 h52 h64 h79 h84 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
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
  have good : Claims4 f s29731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4750 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),Z5478,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1966 102),Z6360,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z270 u38 38),Z4925,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5642 u127 127),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u108 Z2276 108),Z6790,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3488⟩,⟨⟨(R u79 Z532 79),(R (R Z5053 u117 117) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1432,Z5814,Z1432,Z1432⟩,⟨(R u121 Z2542 121),Z7075,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3742⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5350,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5992 u28 28),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7487,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4295⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),Z5494,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),Z6452,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318⟩,⟨⟨(R u7 Z339 7),Z4961,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5678,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2308,Z6860,Z2308,Z2308⟩,Z3547⟩,⟨⟨(R u108 Z576 108),(R Z5221 u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u126 Z1546 126),(R Z5832 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2623 52),Z7204,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3809⟩,⟨⟨(R Z782 u15 15),(R Z5393 u117 117),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1782,Z6080,Z1782,Z1782⟩,⟨Z2924,(R Z7647 u28 28),Z2924,Z2924⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4846,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5590,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6560 u28 28),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3372⟩,⟨⟨Z436,Z4994,Z436,Z436⟩,⟨Z1319,Z5696,Z1319,Z1319⟩,⟨Z2407,Z6893,Z2407,Z2407⟩,Z3609⟩,⟨⟨(R Z621 u15 15),Z5295,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1649,(R Z5848 u117 117),Z1649,Z1649⟩,⟨(R u52 Z2668 52),Z7295,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3866⟩,⟨⟨(R u65 Z843 65),Z5409,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1821 52),Z6192,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2958 121),(R Z7760 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4643⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4884,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1114,Z5625,Z1114,Z1114⟩,⟨(R Z2210 u44 44),Z6720,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3427⟩,⟨⟨(R u106 Z485 106),Z5034,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1388 u95 95),Z5794,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2485 108),Z6939,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3647⟩,⟨⟨(R Z673 u30 30),Z5315,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1694 65),Z5866,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7422,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z4091⟩,⟨⟨Z895,Z5441,Z895,Z895⟩,⟨(R u108 Z1859 108),Z6272,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3034 57),Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z952 84),Z5482,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6380,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4944,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1182,(R Z5646 u127 127),Z1182,Z1182⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6799,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3501⟩,⟨⟨Z546,Z5193,Z546,Z546⟩,⟨(R u84 Z1438 84),Z5818,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2560,(R Z7097 u28 28),Z2560,Z2560⟩,Z3756⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5357,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u102 Z1750 102),Z6012,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7528 u28 28),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5498 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2052 u38 38),Z6472,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3323⟩,⟨⟨(R u7 Z343 7),(R Z4965 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),Z5682,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2344 u110 110),Z6866,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3564⟩,⟨⟨(R u108 Z582 108),Z5245,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u31 (R u29 Z1557 29) 31),(R Z5836 u127 127),(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨Z2655,Z7227,Z2655,Z2655⟩,Z3830⟩,⟨⟨(R u79 Z788 79),Z5397,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1790,Z6112,Z1790,Z1790⟩,⟨Z2928,Z7672,Z2928,Z2928⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4869,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5594 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z6632,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3378⟩,⟨⟨(R Z462 u42 42),Z4999,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1336 u122 122),Z5700,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2418,Z6898,Z2418,Z2418⟩,Z3615⟩,⟨⟨(R u79 Z638 79),(R Z5299 u117 117),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1653 u95 95),(R Z5852 u127 127),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u52 Z2674 52),Z7306,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3881⟩,⟨⟨(R u65 Z851 65),(R Z5413 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1828 52),Z6212,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2962 121),Z7803,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4655⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4889,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1121,Z5630,Z1121,Z1121⟩,⟨(R u108 Z2219 108),(R Z6754 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3443⟩,⟨⟨Z503,Z5039,Z503,Z503⟩,⟨(R Z1392 u95 95),Z5799,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2498 108),(R Z6982 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3663⟩,⟨⟨Z683,Z5321,Z683,Z683⟩,⟨(R u65 Z1701 65),(R (R Z5870 u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7443,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4111⟩,⟨⟨(R u84 Z903 84),Z5447,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,Z6296,Z1885,Z1885⟩,(R u121 Z3058 121),(R (R Z4719 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),Z5486,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1984 7),Z6408,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z310 7),(R Z4948 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1206,Z5650,Z1206,Z1206⟩,⟨(R u108 Z2285 108),(R Z6840 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3517⟩,⟨⟨Z557,Z5209,Z557,Z557⟩,⟨(R u31 (R u29 Z1458 29) 31),Z5823,(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7132 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3776⟩,⟨⟨Z770,Z5361,Z770,Z770⟩,⟨Z1754,Z6036,Z1754,Z1754⟩,⟨(R u52 Z2885 52),(R Z7590 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1025 29),(R Z5502 u127 127),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u102 Z2067 102),(R Z6496 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3337⟩,⟨⟨(R u1 Z392 1),Z4984,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5687,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6884,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3570⟩,⟨⟨Z589,(R Z5257 u127 127),Z589,Z589⟩,⟨(R u31 (R u29 Z1564 29) 31),Z5840,(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨Z2659,(R Z7249 u28 28),Z2659,Z2659⟩,Z3841⟩,⟨⟨Z800,Z5401,Z800,Z800⟩,⟨Z1805,Z6128,Z1805,Z1805⟩,⟨(R u57 Z2945 57),(R Z7741 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4611⟩⟩,⟨⟨⟨Z87,(R Z4875 u127 127),Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),Z5617,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z6656,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨(R u106 Z476 106),Z5023,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1340 u122 122),(R (R Z5704 u117 117) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u79 Z2440 79),Z6906,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3620⟩,⟨⟨Z654,Z5304,Z654,Z654⟩,⟨(R Z1657 u95 95),(R Z5857 u117 117),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u52 Z2683 52),Z7340,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4003⟩,⟨⟨Z859,(R Z5417 u127 127),Z859,Z859⟩,⟨(R u52 Z1837 52),Z6236,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 Z3020 57),Z4667⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4895,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1126,(R Z5634 u117 117),Z1126,Z1126⟩,⟨(R u108 Z2224 108),Z6761,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3452⟩,⟨⟨(R Z516 u15 15),(R Z5043 u117 117),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1423,Z5804,Z1423,Z1423⟩,⟨(R u57 Z2509 57),Z7021,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨Z690,Z5325,Z690,Z690⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨Z2828,(R Z7450 u28 28),Z2828,Z2828⟩,Z4227⟩,⟨⟨Z907,Z5451,Z907,Z907⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6312 u28 28),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3071,(R Z4731 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4798 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R Z5490 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1992 7),Z6428,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z335 7),Z4953,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,Z5673,Z1223,Z1223⟩,⟨Z2295,(R Z6847 u28 28),Z2295,Z2295⟩,Z3531⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5217,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R Z5827 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7192 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3801⟩,⟨⟨Z776,Z5388,Z776,Z776⟩,⟨(R u106 Z1758 106),Z6052,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2912,(R Z7596 u28 28),Z2912,Z2912⟩,Z4437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1038 29),Z5506,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6532,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3353⟩,⟨⟨(R u65 Z421 65),Z4988,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5692 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z6888,Z2402,Z2402⟩,Z3593⟩,⟨⟨Z593,Z5283,Z593,Z593⟩,⟨Z1606,Z5844,Z1606,Z1606⟩,⟨(R Z2663 u116 116),(R Z7256 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3860⟩,⟨⟨(R u1 Z817 1),Z5405,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6176,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2954 121),(R Z7749 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5621 u117 117),Z1103,Z1103⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6708,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3415⟩,⟨⟨Z480,(R Z5028 u127 127),Z480,Z480⟩,⟨(R Z1365 u28 28),Z5789,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2458 46),Z6924,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3641⟩,⟨⟨(R u46 Z661 46),(R (R Z5309 u117 117) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u1 Z1666 1),(R Z5861 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7372,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4047 u127 127)⟩,⟨⟨(R Z887 u20 20),Z5436,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1851,Z6252,Z1851,Z1851⟩,(R u57 Z3030 57),Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4899 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5638,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6783 u28 28),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3471⟩,⟨⟨(R u79 Z525 79),Z5048,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1427,Z5808,Z1427,Z1427⟩,⟨(R u57 Z2524 57),Z7060,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3718⟩,⟨⟨(R Z701 u110 110),Z5345,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5976,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2836,Z7469,Z2836,Z2836⟩,Z4263⟩,⟨⟨Z917,Z5474,Z917,Z917⟩,⟨(R u102 Z1957 102),Z6340,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u108 Z3116 108),Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4772,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z5479,Z943,Z943⟩,⟨(R u102 Z1969 102),(R Z6364 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u102 Z291 102),Z4931,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5643 u117 117),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u108 Z2278 108),Z6794,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3489⟩,⟨⟨Z535,Z5054,Z535,Z535⟩,⟨Z1433,(R Z5815 u127 127),Z1433,Z1433⟩,⟨(R u121 Z2547 121),Z7077,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3752⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5351 u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u102 Z1744 102),Z6000,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7491 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1017 84),(R Z5495 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2030,(R Z6456 u28 28),Z2030,Z2030⟩,Z3319⟩,⟨⟨(R u7 Z340 7),(R Z4962 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5679 u127 127),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2310,Z6862,Z2310,Z2310⟩,Z3548⟩,⟨⟨Z577,Z5235,Z577,Z577⟩,⟨(R Z1547 u93 93),(R Z5833 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2632,(R Z7205 u28 28),Z2632,Z2632⟩,Z3823⟩,⟨⟨(R Z783 u15 15),Z5394,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1787,Z6092,Z1787,Z1787⟩,⟨(R Z2925 u116 116),(R Z7649 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5591,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6568 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3373⟩,⟨⟨Z440,Z4995,Z440,Z440⟩,⟨Z1320,(R Z5697 u127 127),Z1320,Z1320⟩,⟨Z2412,Z6894,Z2412,Z2412⟩,Z3610⟩,⟨⟨(R u79 Z626 79),Z5296,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1650,(R (R Z5849 u117 117) u127 127),Z1650,Z1650⟩,⟨(R u52 Z2669 52),(R Z7297 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3868⟩,⟨⟨(R u65 Z845 65),Z5410,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z6196 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2959 121),(R Z7762 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨Z163,Z4886,Z163,Z163⟩,⟨Z1116,Z5626,Z1116,Z1116⟩,⟨(R Z2212 u44 44),(R Z6738 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3428⟩,⟨⟨(R u106 Z486 106),(R Z5035 u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1389 u95 95),(R Z5795 u127 127),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 Z2486 108),(R Z6961 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3649⟩,⟨⟨Z679,Z5318,Z679,Z679⟩,⟨(R u65 Z1695 65),(R Z5867 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),(R Z7424 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4099⟩,⟨⟨Z897,(R Z5442 u127 127),Z897,Z897⟩,⟨(R u108 Z1862 108),Z6276,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z3046 121),(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5483,Z958,Z958⟩,⟨(R (R u102 Z1975 102) u110 110),Z6392,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R u7 Z305 7),Z4945,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R Z5647 u117 117),Z1197,Z1197⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6808 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3503⟩,⟨⟨Z547,Z5196,Z547,Z547⟩,⟨Z1439,Z5820,Z1439,Z1439⟩,⟨(R u52 Z2564 52),Z7107,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3758⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5358,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u102 Z1751 102),Z6020,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z7568 u28 28),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4323⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5499 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z2053 u38 38),Z6476,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3325⟩,⟨⟨(R u7 Z344 7),Z4979,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z5684,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2345 u110 110),Z6869,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3566⟩,⟨⟨Z583,(R Z5246 u127 127),Z583,Z583⟩,⟨(R u31 Z1558 31),(R Z5837 u127 127),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2656,(R Z7228 u28 28),Z2656,Z2656⟩,Z3833⟩,⟨⟨(R u79 Z790 79),Z5398,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1791,Z6116,Z1791,Z1791⟩,⟨(R Z2929 u116 116),(R Z7690 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4871,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5595,Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6636,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3380⟩,⟨⟨Z467,Z5000,Z467,Z467⟩,⟨(R Z1337 u122 122),(R Z5701 u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2423 u15 15),Z6900,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3616⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5301,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1654 u95 95),Z5854,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u52 Z2677 52),(R Z7322 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3882⟩,⟨⟨(R u65 Z853 65),(R (R Z5414 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1830 52),Z6216,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2963 121),Z7809,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4891,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1123,(R Z5631 u127 127),Z1123,Z1123⟩,⟨(R u108 Z2220 108),Z6756,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3445⟩,⟨⟨Z509,Z5040,Z509,Z509⟩,⟨(R Z1393 u95 95),Z5800,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2500,(R Z6994 u28 28),Z2500,Z2500⟩,Z3665⟩,⟨⟨Z684,Z5322,Z684,Z684⟩,⟨(R u65 Z1703 65),(R (R Z5871 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z7445 u28 28),Z2825,Z2825⟩,Z4115⟩,⟨⟨(R u84 Z904 84),Z5448,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1888,Z6300,Z1888,Z1888⟩,(R u121 Z3059 121),Z4723⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),(R Z5487 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),(R Z6412 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z312 7),Z4949,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1207 u20 20),(R Z5651 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2286 108),(R Z6841 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3527⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5210,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u31 (R u29 Z1461 29) 31),(R Z5824 u117 117),(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7134 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3778⟩,⟨⟨Z771,(R Z5362 u127 127),Z771,Z771⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6040,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2888,(R Z7591 u28 28),Z2888,Z2888⟩,Z4363⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4836,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,(R Z5503 u117 117),Z1027,Z1027⟩,⟨(R u102 Z2068 102),Z6508,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3341⟩,⟨⟨(R u1 Z398 1),Z4985,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u93 93),Z5688,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6885,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3572⟩,⟨⟨(R u108 Z590 108),Z5279,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u31 (R u29 Z1566 29) 31),Z5841,(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R Z2660 u116 116),(R Z7250 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3854⟩,⟨⟨(R Z810 u72 72),(R Z5402 u127 127),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6152,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u57 Z2946 57),(R Z7743 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5618,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6664,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3386⟩,⟨⟨Z477,Z5024,Z477,Z477⟩,⟨Z1341,Z5705,Z1341,Z1341⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6907 u28 28),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3632⟩,⟨⟨(R u46 Z656 46),Z5305,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1658,(R Z5858 u117 117),Z1658,Z1658⟩,⟨Z2735,Z7342,Z2735,Z2735⟩,Z4023⟩,⟨⟨Z864,Z5431,Z864,Z864⟩,⟨Z1845,Z6240,Z1845,Z1845⟩,(R u57 Z3021 57),(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4896,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,Z5635,Z1127,Z1127⟩,⟨Z2241,Z6771,Z2241,Z2241⟩,Z3454⟩,⟨⟨(R Z518 u15 15),Z5044,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1424,Z5805,Z1424,Z1424⟩,⟨(R u57 Z2512 57),(R Z7043 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3692⟩,⟨⟨Z692,(R Z5326 u127 127),Z692,Z692⟩,⟨(R (R Z1734 u38 38) u42 42),Z5964,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2829,(R Z7452 u28 28),Z2829,Z2829⟩,Z4235⟩,⟨⟨Z908,Z5452,Z908,Z908⟩,⟨(R u102 Z1951 102),Z6324,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),Z5491,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),Z6432,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z336 7),Z4954,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1226 84),Z5674,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2297 46),Z6856,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3534⟩,⟨⟨Z573,(R Z5218 u117 117),Z573,Z573⟩,⟨(R u126 Z1542 126),Z5829,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,Z7194,Z2613,Z2613⟩,Z3803⟩,⟨⟨Z777,(R Z5389 u127 127),Z777,Z777⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨Z2913,(R Z7633 u28 28),Z2913,Z2913⟩,Z4443⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z5507 u127 127),Z1046,Z1046⟩,⟨Z2083,(R Z6544 u28 28),Z2083,Z2083⟩,Z3355⟩,⟨⟨(R u65 Z422 65),Z4989,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5693,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2403,Z6889,Z2403,Z2403⟩,Z3594⟩,⟨⟨Z599,(R Z5284 u127 127),Z599,Z599⟩,⟨(R u31 Z1614 31),Z5845,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2664 u116 116),Z7271,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3861⟩,⟨⟨(R u1 Z823 1),Z5406,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6180,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2955 121),(R Z7751 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4631⟩⟩,⟨⟨⟨Z141,Z4881,Z141,Z141⟩,⟨Z1105,Z5622,Z1105,Z1105⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,Z3422⟩,⟨⟨(R u106 Z481 106),Z5030,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1370,Z5790,Z1370,Z1370⟩,⟨Z2463,Z6925,Z2463,Z2463⟩,Z3642⟩,⟨⟨Z663,Z5310,Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5862 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7403,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4055⟩,⟨⟨(R u84 Z891 84),Z5437,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1853 108),(R Z6256 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z3031 57),(R Z4691 u127 127)⟩⟩,⟨⟨⟨Z247,Z4901,Z247,Z247⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5639 u117 117),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6785,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3472⟩,⟨⟨(R u79 Z526 79),Z5049,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u84 Z1428 84),Z5809,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2525 57),Z7061,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3722⟩,⟨⟨(R Z702 u110 110),Z5346,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u102 Z1739 102),Z5980,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2837,Z7471,Z2837,Z2837⟩,Z4267⟩,⟨⟨(R Z938 u20 20),Z5475,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1960 102),Z6348,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R (R Z3119 u116 116) u122 122),Z4746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),(R Z5480 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6372,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u102 Z292 102),Z4935,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1148 7),Z5644,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6795,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3498⟩,⟨⟨(R u79 Z538 79),(R Z5055 u127 127),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1435 84),(R Z5816 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2548 121),Z7083,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3753⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5354,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u106 Z1746 106),Z6004,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z7502 u28 28),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4307⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4812 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5496,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2035,Z6464,Z2035,Z2035⟩,Z3321⟩,⟨⟨(R u7 Z341 7),Z4963,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5680,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2321 u61 61),Z6863,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3550⟩,⟨⟨Z580,Z5239,Z580,Z580⟩,⟨(R u31 (R u29 Z1554 29) 31),(R (R Z5834 u117 117) u127 127),(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨Z2651,Z7207,Z2651,Z2651⟩,Z3824⟩,⟨⟨(R u79 Z785 79),Z5395,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1788,Z6104,Z1788,Z1788⟩,⟨(R Z2926 u116 116),(R Z7651 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4459⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4848 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5592,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6604,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3375⟩,⟨⟨Z443,Z4996,Z443,Z443⟩,⟨Z1322,(R Z5698 u117 117),Z1322,Z1322⟩,⟨Z2413,Z6895,Z2413,Z2413⟩,Z3613⟩,⟨⟨(R u79 Z629 79),(R Z5297 u127 127),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1651,Z5850,Z1651,Z1651⟩,⟨(R u52 Z2671 52),Z7299,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R Z5411 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1824 52),Z6204,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2960 121),(R Z7767 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4649⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4887,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1118,(R Z5628 u117 117),Z1118,Z1118⟩,⟨(R Z2213 u44 44),Z6741,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3433⟩,⟨⟨Z487,Z5036,Z487,Z487⟩,⟨(R Z1390 u95 95),Z5796,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2487 108),(R Z6972 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3651⟩,⟨⟨Z680,Z5319,Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z5868 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7433,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4103⟩,⟨⟨(R u84 Z901 84),Z5445,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1867 u116 116),Z6284,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z3047 121),(R Z4711 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4790,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5484 u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6400,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u31 Z3231 31)⟩,⟨⟨(R u7 Z306 7),Z4946,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),(R Z5648 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6818,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3505⟩,⟨⟨Z548,Z5203,Z548,Z548⟩,⟨(R u84 Z1440 84),Z5821,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u52 Z2576 52),(R Z7129 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3763⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z5359 u117 117),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u106 Z1752 106),Z6028,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2878,(R Z7578 u28 28),Z2878,Z2878⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5500,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2054 u38 38),Z6484,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3326⟩,⟨⟨Z387,Z4982,Z387,Z387⟩,⟨(R u121 Z1271 121),Z5685,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u110 110),Z6875,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3568⟩,⟨⟨(R u108 Z585 108),Z5253,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u31 Z1560 31),Z5838,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2657,Z7237,Z2657,Z2657⟩,Z3835⟩,⟨⟨(R u79 Z794 79),(R Z5399 u117 117),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1794,Z6120,Z1794,Z1794⟩,⟨(R Z2930 u116 116),(R Z7692 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5596,Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z6644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382⟩,⟨⟨(R u106 Z470 106),(R Z5001 u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1338 u122 122),(R Z5702 u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2425 u15 15),Z6903,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3617⟩,⟨⟨Z652,(R Z5302 u127 127),Z652,Z652⟩,⟨(R Z1655 u95 95),Z5855,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u52 Z2678 52),(R Z7333 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3884⟩,⟨⟨(R u65 Z854 65),Z5415,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z6224,Z1831,Z1831⟩,⟨(R (R u121 Z2964 121) u122 122),Z7824,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4663⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4892,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1124,Z5632,Z1124,Z1124⟩,⟨(R u108 Z2222 108),Z6757,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3446⟩,⟨⟨(R Z514 u15 15),(R Z5041 u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1421,(R Z5801 u127 127),Z1421,Z1421⟩,⟨(R Z2504 u110 110),(R Z6995 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3689⟩,⟨⟨Z686,(R Z5323 u117 117),Z686,Z686⟩,⟨(R u65 Z1704 65),(R Z5872 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2826,(R Z7446 u28 28),Z2826,Z2826⟩,(R Z4119 u127 127)⟩,⟨⟨(R u84 Z905 84),Z5449,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1893 u38 38),Z6304,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3060 121),(R Z4727 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4796,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),Z5488,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1987 7),Z6420,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z316 7),Z4950,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R Z5652 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2288 108),(R Z6843 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3528⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5213,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5825,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7171,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3780⟩,⟨⟨Z774,Z5384,Z774,Z774⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6044,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u52 Z2897 52),(R Z7592 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4837 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1032 29),(R Z5504 u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u102 Z2070 102),Z6512,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3351⟩,⟨⟨(R u65 Z415 65),Z4986,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z5690,Z1288,Z1288⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6886,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3589⟩,⟨⟨(R u108 Z591 108),Z5280,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u31 (R u29 Z1568 29) 31),(R Z5842 u127 127),(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R Z2661 u116 116),(R Z7252 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3858⟩,⟨⟨Z811,Z5403,Z811,Z811⟩,⟨(R (R Z1814 u67 67) u103 103),Z6160,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2947 57),(R Z7745 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4877,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5619,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6672,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3388⟩,⟨⟨Z478,Z5026,Z478,Z478⟩,⟨(R u31 Z1358 31),(R Z5706 u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2454,Z6920,Z2454,Z2454⟩,Z3633⟩,⟨⟨Z657,(R Z5307 u117 117),Z657,Z657⟩,⟨Z1659,(R (R Z5859 u117 117) u127 127),Z1659,Z1659⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7356 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4031⟩,⟨⟨Z882,Z5434,Z882,Z882⟩,⟨(R u108 Z1846 108),Z6244,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z3022 57),Z4675⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4897 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,Z5636,Z1128,Z1128⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6772,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3469⟩,⟨⟨(R Z519 u15 15),Z5045,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u84 Z1425 84),(R Z5806 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2516 57),Z7048,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3696⟩,⟨⟨Z695,Z5340,Z695,Z695⟩,⟨(R Z1735 u38 38),Z5968,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2830,Z7461,Z2830,Z2830⟩,Z4247⟩,⟨⟨Z909,(R Z5453 u127 127),Z909,Z909⟩,⟨(R u102 Z1953 102),Z6328,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u108 Z3103 108),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),Z5492,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z6440,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z337 7),Z4958,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5675,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u46 Z2304 46),Z6857,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3545⟩,⟨⟨Z574,Z5219,Z574,Z574⟩,⟨(R u126 Z1544 126),Z5830,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2619 52),Z7197,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3805⟩,⟨⟨(R Z779 u15 15),Z5390,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1770,Z6060,Z1770,Z1770⟩,⟨Z2914,(R Z7644 u28 28),Z2914,Z2914⟩,Z4447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4844,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5508 u127 127),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2095 57),(R Z6548 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨(R u65 Z427 65),(R Z4990 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5694 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,Z6890,Z2404,Z2404⟩,Z3595⟩,⟨⟨(R u29 Z609 29),Z5290,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5846 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z7275,Z2665,Z2665⟩,Z3863⟩,⟨⟨Z833,(R Z5407 u127 127),Z833,Z833⟩,⟨Z1818,Z6184,Z1818,Z1818⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z152,(R Z4882 u127 127),Z152,Z152⟩,⟨Z1108,Z5623,Z1108,Z1108⟩,⟨Z2200,Z6717,Z2200,Z2200⟩,Z3424⟩,⟨⟨(R u106 Z482 106),Z5031,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1375,Z5791,Z1375,Z1375⟩,⟨(R u46 Z2469 46),(R Z6936 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3644⟩,⟨⟨(R u46 Z665 46),(R Z5312 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1689 65),(R Z5864 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2745 u61 61),Z7410,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4059⟩,⟨⟨(R u84 Z892 84),Z5438,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1855 108),Z6264,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z3032 57),(R Z4695 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z4902 u127 127),Z268,Z268⟩,⟨(R u7 Z1139 7),Z5640,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2273 108),Z6786,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3475⟩,⟨⟨Z529,(R Z5050 u127 127),Z529,Z529⟩,⟨(R u84 Z1429 84),(R Z5810 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2535 121),(R Z7072 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R Z703 u110 110),Z5347,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1740 106),Z5984,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2839,Z7473,Z2839,Z2839⟩,Z4283⟩,⟨⟨(R Z940 u20 20),Z5476,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1962 102),Z6352,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u126 (R u121 Z3156 121) 126),Z4748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z947 84),Z5481,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6376,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u102 Z293 102),Z4940,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5645,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6798,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3500⟩,⟨⟨(R Z543 u67 67),(R Z5056 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1437 84),Z5817,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2556 u117 117),Z7084,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3754⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5356,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6008,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z7526 u28 28),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨Z35,Z4826,Z35,Z35⟩,⟨(R (R u84 Z1019 84) u116 116),Z5497,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2047,Z6468,Z2047,Z2047⟩,Z3322⟩,⟨⟨(R u7 Z342 7),Z4964,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5681,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2342 u110 110),Z6864,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3563⟩,⟨⟨(R u108 Z581 108),(R Z5243 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u31 (R u29 Z1555 29) 31),Z5835,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨Z2652,(R Z7217 u28 28),Z2652,Z2652⟩,Z3825⟩,⟨⟨(R u79 Z787 79),(R Z5396 u127 127),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1789,Z6108,Z1789,Z1789⟩,⟨(R Z2927 u116 116),Z7666,(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5593,Z1076,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6620,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3376⟩,⟨⟨Z452,Z4997,Z452,Z452⟩,⟨Z1331,Z5699,Z1331,Z1331⟩,⟨Z2415,Z6896,Z2415,Z2415⟩,Z3614⟩,⟨⟨Z632,Z5298,Z632,Z632⟩,⟨Z1652,(R Z5851 u127 127),Z1652,Z1652⟩,⟨(R u52 Z2672 52),Z7300,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3880⟩,⟨⟨(R u65 Z849 65),(R Z5412 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z6208,Z1825,Z1825⟩,⟨(R u121 Z2961 121),Z7798,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4651⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4888 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1119,Z5629,Z1119,Z1119⟩,⟨(R Z2214 u44 44),Z6743,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3437⟩,⟨⟨Z493,Z5037,Z493,Z493⟩,⟨Z1391,Z5797,Z1391,Z1391⟩,⟨(R u108 Z2497 108),Z6979,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3661⟩,⟨⟨Z681,Z5320,Z681,Z681⟩,⟨(R u65 Z1700 65),(R Z5869 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),Z7439,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u84 Z902 84),Z5446,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z6292,Z1871,Z1871⟩,(R u121 Z3048 121),(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4792,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z997 84),Z5485,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),Z6404,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4947,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),(R (R Z5649 u117 117) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6828,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3506⟩,⟨⟨Z551,Z5206,Z551,Z551⟩,⟨Z1443,(R Z5822 u127 127),Z1443,Z1443⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7130 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3764⟩,⟨⟨Z758,Z5360,Z758,Z758⟩,⟨(R u106 Z1753 106),Z6032,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u52 Z2884 52),(R Z7589 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4351⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4834 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5501,Z1023,Z1023⟩,⟨Z2055,Z6492,Z2055,Z2055⟩,Z3327⟩,⟨⟨(R u1 Z389 1),Z4983,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5686 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6882,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3569⟩,⟨⟨(R u108 Z587 108),Z5256,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u31 Z1562 31),(R Z5839 u117 117),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2658,(R Z7238 u28 28),Z2658,Z2658⟩,Z3837⟩,⟨⟨Z796,Z5400,Z796,Z796⟩,⟨Z1799,Z6124,Z1799,Z1799⟩,⟨(R u57 Z2939 57),Z7724,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5597 u127 127),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6652,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨(R u106 Z473 106),Z5021,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1339 u122 122),(R Z5703 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2427 u15 15),Z6905,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3619⟩,⟨⟨Z653,(R Z5303 u117 117),Z653,Z653⟩,⟨(R Z1656 u95 95),(R Z5856 u127 127),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u52 Z2680 52),Z7338,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3885⟩,⟨⟨(R u65 Z856 65),(R Z5416 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1834 52),Z6232,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z3019 57),Z4665⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4893 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1125,Z5633,Z1125,Z1125⟩,⟨(R u108 Z2223 108),Z6759,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3447⟩,⟨⟨(R Z515 u15 15),Z5042,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u84 Z1422 84),Z5802,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2507,(R Z6996 u28 28),Z2507,Z2507⟩,Z3690⟩,⟨⟨Z689,Z5324,Z689,Z689⟩,⟨Z1706,Z5956,Z1706,Z1706⟩,⟨Z2827,(R Z7448 u28 28),Z2827,Z2827⟩,Z4203⟩,⟨⟨(R u84 Z906 84),(R Z5450 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1902 102),Z6308,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z3069 u127 127),(R Z4729 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),Z5489,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),Z6424,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4951 u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1221 84),Z5672,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2293 108),(R Z6845 u28 28),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3530⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5216,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u126 Z1539 126),Z5826,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2611 u122 122),Z7187,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3783⟩,⟨⟨Z775,Z5387,Z775,Z775⟩,⟨(R u102 Z1757 102),Z6048,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2907,(R Z7594 u28 28),Z2907,Z2907⟩,Z4435⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4841,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1034 29),(R (R Z5505 u117 117) u127 127),(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨Z2073,Z6524,Z2073,Z2073⟩,Z3352⟩,⟨⟨(R u65 Z418 65),(R Z4987 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1309 u28 28) u30 30),Z5691,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2401,Z6887,Z2401,Z2401⟩,Z3591⟩,⟨⟨(R u108 Z592 108),(R Z5281 u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u31 (R Z1578 u15 15) 31),(R Z5843 u117 117),(R u31 (R Z1578 u15 15) 31),(R u31 (R Z1578 u15 15) 31)⟩,⟨(R Z2662 u116 116),(R Z7254 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3859⟩,⟨⟨(R u1 Z814 1),(R Z5404 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u67 67),Z6172,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7747 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4625⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4878,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5620,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6680,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3390⟩,⟨⟨(R u106 Z479 106),Z5027,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u31 Z1360 31),(R Z5707 u127 127),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u46 Z2456 46),(R Z6922 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3635⟩,⟨⟨(R u46 Z659 46),(R Z5308 u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u1 Z1663 1),Z5860,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7357 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4041⟩,⟨⟨Z884,Z5435,Z884,Z884⟩,⟨(R u108 Z1849 108),Z6248,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z3029 57),Z4683⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4898 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5637 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6774,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3470⟩,⟨⟨Z522,(R Z5046 u127 127),Z522,Z522⟩,⟨Z1426,(R Z5807 u117 117),Z1426,Z1426⟩,⟨(R u57 Z2518 57),(R Z7058 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨(R Z700 u110 110),Z5343,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1736 u42 42),Z5972,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2832,Z7467,Z2832,Z2832⟩,(R Z4251 u127 127)⟩,⟨⟨Z915,Z5473,Z915,Z915⟩,⟨(R u102 Z1954 102),Z6332,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u108 Z3107 108),Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4807,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z5493 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1996 7),Z6448,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3317⟩,⟨⟨(R u7 Z338 7),Z4960,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5677,Z1235,Z1235⟩,⟨Z2306,Z6858,Z2306,Z2306⟩,Z3546⟩,⟨⟨Z575,Z5220,Z575,Z575⟩,⟨(R u126 Z1545 126),(R Z5831 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2620 52),Z7203,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3806⟩,⟨⟨(R Z780 u15 15),Z5391,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1773,Z6076,Z1773,Z1773⟩,⟨Z2920,(R Z7645 u28 28),Z2920,Z2920⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4845 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5589,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2097 57),(R Z6552 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3359⟩,⟨⟨(R u65 Z428 65),Z4993,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5695,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2406,(R Z6891 u28 28),Z2406,Z2406⟩,Z3596⟩,⟨⟨(R u29 Z618 29),Z5292,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1646,(R Z5847 u117 117),Z1646,Z1646⟩,⟨(R u52 Z2667 52),Z7291,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3864⟩,⟨⟨(R u65 Z840 65),(R Z5408 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z6188,Z1819,Z1819⟩,⟨(R u121 Z2957 121),(R Z7754 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4641⟩⟩,⟨⟨⟨Z159,Z4883,Z159,Z159⟩,⟨Z1110,(R Z5624 u127 127),Z1110,Z1110⟩,⟨Z2207,Z6719,Z2207,Z2207⟩,Z3425⟩,⟨⟨(R u106 Z484 106),Z5033,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1377,Z5793,Z1377,Z1377⟩,⟨(R (R Z2479 u44 44) u64 64),Z6938,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3645⟩,⟨⟨(R u46 Z667 46),Z5314,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1692 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2809 126),(R Z7413 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4071⟩,⟨⟨(R u84 Z894 84),(R Z5439 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1857,Z6268,Z1857,Z1857⟩,(R u57 Z3033 57),Z4699⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4903 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1141 7),Z5641,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2275 108),Z6788,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3486⟩,⟨⟨(R u79 Z531 79),(R Z5052 u117 117),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u84 Z1431 84),(R Z5812 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2541 121),Z7074,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩,⟨⟨(R Z704 u110 110),(R Z5348 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1741,Z5988,Z1741,Z1741⟩,⟨Z2850,Z7482,Z2850,Z2850⟩,Z4291⟩,⟨⟨(R Z941 u20 20),(R Z5477 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1963 102),Z6356,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 Z3195 126),Z4749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29731 ok29731)
