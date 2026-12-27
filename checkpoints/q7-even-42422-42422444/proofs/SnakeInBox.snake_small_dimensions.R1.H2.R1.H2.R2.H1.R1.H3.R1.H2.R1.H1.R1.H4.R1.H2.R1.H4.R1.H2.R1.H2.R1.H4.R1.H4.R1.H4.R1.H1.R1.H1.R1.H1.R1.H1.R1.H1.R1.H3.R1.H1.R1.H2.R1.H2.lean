import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32080 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 10920940892388331929636) (lf 8456306728) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972619) (lf 9150539929242110165056) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 882786895388737556) (lf 1007715) (lf 1007715))) (node (node (lf 774704907278172292) (lf 116553870131211) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622125) (lf 8265096202707324796972) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332425) (lf 1117012562409111628) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007277) (lf 891797393312579610) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 774704900767809564) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 1117009263874179124) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 1026943868799320160) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 999900283486847014) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 56630151028807) (lf 15033172022) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643239) (lf 7231790286609372577804) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195211) (lf 7969876249829001691198) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 864776894657298443) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 1026943867054456872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329751184) (lf 126456722931776) (lf 123159329751184) (lf 123159329751184)) (node (lf 1728691) (lf 882806691967041556) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 954868679756480523) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 1008900882987483180) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825607806998102042) (lf 1117009263874195540) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 891803990382395424) (lf 3162371) (lf 3162371))) (node (node (lf 118759605059732) (lf 8412490002516081475612) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691421873) (lf 16643981364) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214430691536) (lf 1103472078054785036) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309867) (lf 1044936280029069354) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516225552) (lf 1035913684658733084) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852103) (lf 105565599039546) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 7674539165976971395084) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 7969930297422576746566) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 125351036780555) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 1008900880973856812) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076821) (lf 1035944469373550664) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800631) (lf 8560226080294565445652) (lf 8523800631) (lf 8523800631))) (node (node (lf 1712273) (lf 119856096297036) (lf 1712273) (lf 1712273)) (node (lf 11437512784544503480342) (lf 864793387331960884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321749) (lf 14228111444) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 972891874627551264) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 837755296490635292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 1035933474257109046) (lf 5570617411) (lf 5570617411)) (node (lf 57731139264549) (lf 792723702625468452) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506485) (lf 882809992917844030) (lf 3506485) (lf 3506485))) (node (node (lf 29139809902627) (lf 105557411659816) (lf 29139809902627) (lf 29139809902627)) (node (lf 14698504387) (lf 12482953274) (lf 14698504387) (lf 14698504387)) (node (lf 16644907238) (lf 828759097855049740) (lf 16644907238) (lf 16644907238)) (lf 3490145))) (node (node (node (lf 614411) (lf 102258474123275) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 102266124582956) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 125352782102600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445854497302812360920) (lf 936849887629803542) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7748434236364146507923) (lf 1026940568519524363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 125351037042740) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690001951) (lf 16643981398) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 972878685588357156) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186381) (lf 105563585773596) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 8456339510) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 1103509465343000646) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 999907981276201030) (lf 3408193) (lf 3408193))) (node (node (lf 30239321546787) (lf 864793387331960872) (lf 30239321546787) (lf 30239321546787)) (node (lf 1695823) (lf 1008911876090298432) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 7674737324360576057356) (lf 1941733) (lf 1941733)) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 622632) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 12885606464) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 1044916484389994516) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 125351036895243) (lf 647185) (lf 647185)) (node (lf 35737416572945) (lf 9150539918246993887276) (lf 35737416572945) (lf 35737416572945)) (node (lf 12691792317210438565960) (lf 1035953265466703948) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1941693) (lf 828753601236353050) (lf 1941693) (lf 1941693))) (node (node (lf 10256777031044682629126) (lf 85767007567900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405471) (lf 704564) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517664) (lf 15033417824) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162407) (lf 8560145025396877279270) (lf 3162407) (lf 3162407))) (node (node (lf 12819095707) (lf 1008892084881113116) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 125352782102582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 7969660049559096819724) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490125) (lf 8560181067388035842110) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 954848888546885643) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 15301640232) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1116998269160849472) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 1044936278552674324) (lf 958549) (lf 958549))) (node (node (lf 927837191354318986) (lf 105561572507659) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12550824099) (lf 126455380754476) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 8412724220483030745172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 108863999754272) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 774704906270769180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 954865381221548086) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 1103472078591655956) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 891813893100847152) (lf 3457325) (lf 3457325))) (node (node (lf 6644080675) (lf 94561624227880) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874309) (lf 102263037689914) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 855760899175350284) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178841) (lf 8560289158177139441734) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074183301) (lf 94561490010123) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 837764092583657516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 119852807929928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 7010456384819777716246) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 622603) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 102263037575220) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 1035947767908483158) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 7969741127546529169444) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 981870486713974812) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 5100863542) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 999889285082234916) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424567) (lf 972881985465417790) (lf 3424567) (lf 3424567))) (node (node (lf 55528357437477) (lf 426024) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928551710789) (lf 123157785346106) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040878283) (lf 855785093665898508) (lf 16040878283) (lf 16040878283)) (lf 3424613))) (node (node (node (lf 1663115) (lf 5100699659) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 105564659515436) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470487) (lf 1032264) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854496202495295672) (lf 7969849206241004863510) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 46732801187861) (lf 1026943867054456843) (lf 46732801187861) (lf 46732801187861)) (node (lf 855786745484361882) (lf 116553870311476) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418591) (lf 8486511200076538052698) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195163) (lf 7969930278730879074340) (lf 3195163) (lf 3195163))) (node (node (lf 990895282651873428) (lf 10469572636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125908377182403) (lf 14227767350) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041038983332) (lf 1103509466014089296) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 1044946176573243466) (lf 3547567) (lf 3547567))) (node (node (lf 88858040197222780681601030) (lf 1008908577555300392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 105561572573248) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 6051207677487115059220) (lf 69826438291535) (lf 69826438291535)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 1026937269984591912) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 981890280339488832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 8560027921910960783380) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 102259413696523) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 1035922479141011500) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 15435874380) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 7969849208440028119066) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237141) (lf 1026906483658653724) (lf 1237141) (lf 1237141)) (node (lf 864796144299262110) (lf 1026943867054456884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179345) (lf 136354743648356) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 8560181054193896308774) (lf 3309863) (lf 3309863))) (node (node (lf 14966841503) (lf 8265123215508996046876) (lf 14966841503) (lf 14966841503)) (node (lf 13826056386) (lf 1032246) (lf 13826056386) (lf 13826056386)) (node (lf 135805726941351) (lf 7674521151578461880332) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260753) (lf 8191327250706466537534) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483134469) (lf 10469212171) (lf 2483134469) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 16643981352) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 123151745384520) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 7969876226739257507860) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 123151745351691) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703188) (lf 105557411676212) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999920078253801626) (lf 1008922873220038740) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3318163) (lf 936853181466918944) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 85766739230748) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231151800) (lf 12482723894) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892579) (lf 1103472078725873686) (lf 1892579) (lf 1892579)) (node (lf 3211569) (lf 1044936280431722544) (lf 3211569) (lf 3211569))) (node (node (lf 11476967587) (lf 94563771711528) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098123534404) (lf 102263037722682) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500738601) (lf 972854491231813644) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440987) (lf 8781623070961850581072) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 94563100622859) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 954857684640120876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 8456421448) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583272) (lf 7305649325995941199894) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 1026937269984591883) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 1035933474257109044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853149) (lf 15033172054) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 7674638258362913259556) (lf 3293455) (lf 3293455))) (node (node (lf 51129237069845) (lf 85770363125788) (lf 51129237069845) (lf 51129237069845)) (node (lf 14161600707) (lf 126450682888246) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 1103500667102363686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 891820490707484740) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 105557411676200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162629) (lf 126456320278586) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857723248810) (lf 936849886958714892) (lf 130857723248810) (lf 130857723248810)) (lf 3359079))) (node (node (node (lf 81000833945388945089052676) (lf 119852807651339) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 11543314476) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 14227767372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007725) (lf 7674737329858134196246) (lf 1007725) (lf 1007725))) (node (node (lf 10537312403) (lf 15301640203) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 126450682921012) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373646) (lf 1026940570264436826) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326235) (lf 828759099599880230) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 1008892084881031196) (lf 1302559) (lf 1302559)) (node (lf 125357547602052) (lf 125351037157430) (lf 125357547602052) (lf 125357547602052)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 1071971072872398928) (lf 3211591) (lf 3211591))) (node (node (lf 126455515504802) (lf 12885426216) (lf 126455515504802) (lf 126455515504802)) (node (lf 6375989319) (lf 1026926274868248640) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 7010456383720266088468) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 704552) (lf 12550774955) (lf 12550774955)) (node (lf 15034097870) (lf 9150593972437638709312) (lf 15034097870) (lf 15034097870)) (node (lf 2023635) (lf 7969741118750436147220) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1026922976333217799) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 119858310889516) (lf 97318457409680) (lf 97318457409680)) (node (lf 104576584825608357357961290) (lf 1008922871206690900) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018081) (lf 891802890870751264) (lf 17249018081) (lf 17249018081))) (node (node (lf 1515669) (lf 774704901438930972) (lf 1515669) (lf 1515669)) (node (lf 35738356162593) (lf 1117018059967332404) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764496) (lf 16644030584) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522857) (lf 8560289140584953397286) (lf 3522857) (lf 3522857))) (node (node (lf 53330676293661) (lf 123155772080156) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457663250626) (lf 7822284280641524072506) (lf 126457663250626) (lf 126457663250626)) (node (lf 8781695141208057757862) (lf 7010456379322219577356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 8560181070686570725444) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 116553870016523) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 864785690750517292) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 981901281160872082) (lf 116554004594760) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 7674755343157132083220) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187981) (lf 8456306699) (lf 1187981) (lf 1187981)) (node (lf 11437260579116744491030) (lf 5771804724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321755) (lf 1026937271729553492) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 936856480001851424) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 1008892084880834588) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 954868679756480566) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 134704670638112) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 7969885249331675054128) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 11543085096) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 954865384040333370) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757367775272) (lf 828753600296828940) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3318163))) (node (node (node (lf 1138699) (lf 1008900880973791243) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 94566456148012) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 15033172040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303956185305) (lf 7969786155846221561878) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013723795) (lf 123151745466379) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 116553870278708) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 1117018059967332438) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 855785095276511268) (lf 3227925) (lf 3227925))) (node (node (lf 10478164982626875817996) (lf 837755301054070812) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 42336097181763) (lf 119852807847990) (lf 42336097181763) (lf 42336097181763)) (node (lf 130307766132933) (lf 118759604838488) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522875) (lf 1044942878038360132) (lf 3522875) (lf 3522875))) (node (node (lf 125355869642914) (lf 126450682740776) (lf 125355869642914) (lf 125355869642914)) (node (lf 100344237589254090412032012) (lf 1116994970625966138) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 7674701295563557027852) (lf 1941613) (lf 1941613)) (lf 3228009))) (node (node (node (lf 95118293049477) (lf 1138740) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 1008900880974053420) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 126450683002956) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105589) (lf 8560262110191096102934) (lf 2105589) (lf 2105589))) (node (node (lf 14295474325) (lf 16643981323) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 1008922871206674484) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 14630764634) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490077) (lf 891813892429758502) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 85770363306012) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 14630469686) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 6272559594774731063308) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 1044957171689521246) (lf 3342663) (lf 3342663))) (node (node (lf 26940786663461) (lf 5771952168) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 954868679890862144) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 7969687075554907602964) (lf 1007735) (lf 1007735)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 1333122667058085924) (lf 116553870311464) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16040714443) (lf 954868682575216704) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 891794094777696276) (lf 1007699) (lf 1007699))) (node (node (lf 139275) (lf 5771804683) (lf 139275) (lf 139275)) (node (lf 35737416622121) (lf 8412670155297269645356) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769429) (lf 1026943867054456908) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007261) (lf 936833390257373210) (lf 2007261) (lf 2007261))) (node (node (lf 47832446984211) (lf 85765396955164) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823216705591) (lf 116556688949300) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 126458870415456) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 1044936279760633894) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 116558702215196) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 123153758814262) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 7305577262904345001996) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342667) (lf 7674737351848366751806) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 85766739034123) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 15033172008) (lf 1417261) (lf 1417261)) (node (lf 15034097808) (lf 1035933475868033088) (lf 15034097808) (lf 15034097808)) (node (lf 1108019663920054450) (lf 891813891221798932) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433759) (lf 1008911876090232843) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 125355869110316) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 116556688965716) (lf 122610379350219) (lf 122610379350219)) (node (lf 3187075) (lf 101166881308704) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 8486276978811053899804) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1032244) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 936825696562053132) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 7969930282029413957674) (lf 3326251) (lf 3326251))) (node (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 9150449853951027707962) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 7969687071156861091852) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 8560226107782356140102) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 327687) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 11543150636) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972254741) (lf 14227767368) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 8781587009179482718228) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 123151745384459) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 102259682132020) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 1117009264277127252) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 1044953867785797664) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539944263818) (lf 864776894657511452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6644359235) (lf 12885426230) (lf 6644359235) (lf 6644359235)) (node (lf 59930430971973) (lf 134702523777060) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522869) (lf 891817192172601406) (lf 3522869) (lf 3522869))) (node (node (lf 29140078338083) (lf 5100699688) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982089117834) (lf 119859250413626) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16644907236) (lf 7305703363693911605260) (lf 16644907236) (lf 16644907236)) (lf 3514795))) (node (node (node (lf 1155211) (lf 105557411659787) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 837764097147093036) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 15435874376) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302812360888) (lf 972878684648833046) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 14630469643) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 589876) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701903) (lf 1032278) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 999900283352629284) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 864776898818342940) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 981901273039798326) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 972891876573773904) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 1044943977549987910) (lf 3440961) (lf 3440961))) (node (node (lf 56628540153895) (lf 102259682132008) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 1026926274868215872) (lf 5436465227) (lf 5436465227)) (node (lf 1941677) (lf 7969885229540465754124) (lf 1941677) (lf 1941677)) (lf 3342703)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 25841543503907) (lf 8456339496) (lf 25841543503907) (lf 25841543503907)) (node (lf 8781650092566125297862) (lf 1116998268757917760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 7305649324896429572116) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 442379) (lf 385035) (lf 385035)) (node (lf 11215841098488869093392) (lf 954857687458938924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930389) (lf 15301640268) (lf 136904298930389) (lf 136904298930389)) (node (lf 1810621) (lf 855785094605422618) (lf 1810621) (lf 1810621))) (node (node (lf 10256777044239291965446) (lf 954848888546983964) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 864796144299262110) (lf 8456421428) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944727638820388896) (lf 1117015861346893920) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211559) (lf 8781505954281794551846) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 1026906483659030556) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821732469624815622) (lf 15435874358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 8191020978444014092300) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178833) (lf 8781541996272953114686) (lf 3178833) (lf 3178833)))) (node (node (node (lf 873787397950750852) (lf 85767678558219) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055082509) (lf 1117018059967332392) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 116553870311496) (lf 6107619411) (lf 6107619411)) (node (lf 958517) (lf 7305793440084505690132) (lf 958517) (lf 958517))) (node (node (lf 1187857) (lf 5100863495) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1035922480751755308) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 8486511196778003169364) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 114361557975072) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 85765531271196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695665) (lf 1008908577555300406) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876195) (lf 1103478675661520916) (lf 1876195) (lf 1876195)) (node (lf 3506477) (lf 936849889374634032) (lf 3506477) (lf 3506477))) (node (node (lf 2886000675) (lf 864785690750451752) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 1008908577555447866) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500754985) (lf 882782497342226444) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227993) (lf 8781650087062056714310) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221666949) (lf 94561624227851) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 864785690750533676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974708232082422267924) (lf 123151745466440) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16645021926) (lf 8191048005539336503318) (lf 16645021926) (lf 16645021926))) (node (node (lf 5570207763) (lf 116554004594699) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909034) (lf 105558217064500) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241755165) (lf 14630469718) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 8560036937906308562980) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 1008892084880850972) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 5771952182) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 101166210785318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473719) (lf 999903583229689918) (lf 3473719) (lf 3473719))) (node (node (lf 55528894308389) (lf 136347495333928) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 1008908579568877626) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040878251) (lf 882806691430170636) (lf 16040878251) (lf 16040878251)) (lf 3457381))) (node (node (node (lf 1155085) (lf 116553870114823) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 864785694911365164) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 981901273039798348) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 8191210135125922136086) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122309) (lf 15033171979) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559227) (lf 119852807847988) (lf 12953559227) (lf 12953559227)) (node (lf 105784551419033653416149022) (lf 123159932829786) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 8191291207615796346916) (lf 3244315) (lf 3244315))) (node (node (lf 990895282651873420) (lf 954848888547278876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377182341) (lf 1117009263874179126) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 1103503968992739416) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 972891881070067792) (lf 3195205) (lf 3195205))) (node (node (lf 88859811084653856798556166) (lf 12482723880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 954868679756578880) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291503) (lf 7674521155976508391444) (lf 69826438291503) (lf 69826438291503)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 11745468587) (lf 14227767336) (lf 11745468587) (lf 11745468587)) (node (lf 12396576851988690042896) (lf 8412724209487914467392) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007251) (lf 828753600833699860) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 102259682131979) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 11543429164) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 16643981388) (lf 136354476007636) (lf 136354476007636)) (node (lf 14093884496544902529086) (lf 8191210137324945391642) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416376981) (lf 10469310492) (lf 12416376981) (lf 12416376981)) (node (lf 105565935485086) (lf 15033172020) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345490649) (lf 15301853284) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326247) (lf 7969930279830390702118) (lf 3326247) (lf 3326247))) (node (node (lf 35736342749213) (lf 8412697168098940895260) (lf 35736342749213) (lf 35736342749213)) (node (lf 126457663250626) (lf 136347898544182) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407143297191) (lf 7969669056758351577100) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293521) (lf 8781695118660283990078) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630618117) (lf 85770362912779) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 1032232) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 125351037075528) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 589831) (lf 3288604689) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 4832280628) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 990912328639266970) (lf 8486529211176512684116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3350935) (lf 972881979022753824) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 85767007666204) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231151792) (lf 1116994970222805046) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504007363) (lf 1103509462121775126) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 8560145030894435418160) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 1008900880973791272) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098593321030) (lf 8265096210403906191418) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 57731139051561) (lf 1044912086343483404) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490139) (lf 8781695136252470034526) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 954857684640038923) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 1008900880973873196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785989) (lf 1008926169741606984) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988264583256) (lf 7674584207470803320854) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403094675) (lf 14227767307) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 12885426228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305045) (lf 1117015860944044118) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7969786163542802956324) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 7084387479601361141788) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 589878) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304034852) (lf 1103500667773452336) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440955) (lf 909834889216999492) (lf 3440955) (lf 3440955))) (node (node (lf 125905692565667) (lf 4832280616) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1035930177333149754) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723052202) (lf 972878683977744396) (lf 130857723052202) (lf 130857723052202)) (lf 3424615))) (node (node (node (lf 81000834017446539126980612) (lf 125351036878855) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 94566456295468) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1117009263874179148) (lf 1777753) (lf 1777753)) (node (lf 1007709) (lf 7969885235038023893014) (lf 1007709) (lf 1007709))) (node (node (lf 14295408787) (lf 15435874315) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 622644) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 126458467762266) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375389) (lf 7969786164642314584102) (lf 3375389) (lf 3375389))) (node (node (lf 2214846491) (lf 1026906483658948636) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 704566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808365607) (lf 666609712812425228) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 999917876880851032) (lf 3227975) (lf 3227975))) (node (node (lf 15436406946) (lf 105561572507688) (lf 15436406946) (lf 15436406946)) (node (lf 7449731143) (lf 1035933474257207360) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 7231817312605183361044) (lf 16040911055) (lf 16040911055)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 1008926169741606952) (lf 11745452195) (lf 11745452195)) (node (lf 123159329751184) (lf 1008911878103760960) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023603) (lf 7305703368091958116372) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 1026922976333217803) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 8412724198492798189612) (lf 105564995960976) (lf 105564995960976)) (node (lf 104576584825608357357961242) (lf 1026937269984608340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018049) (lf 936838887815544864) (lf 17249018049) (lf 17249018049))) (node (node (lf 1777813) (lf 774704902646890524) (lf 1777813) (lf 1777813)) (node (lf 175926223028272) (lf 125352782102580) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564942040) (lf 666609718516678668) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162411) (lf 8781650069469870669862) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293649) (lf 8486529180390187106332) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120453701) (lf 8265006138411358617658) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 7231817308207136849932) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 7969930296323065118788) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155205) (lf 5771689991) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 94563100688428) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 981901273039798344) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 8560199058696801173524) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 116553870311435) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 125351036895284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 126458065109076) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 972885277557686304) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 1026906483658752028) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 105558888153142) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 134705073340448) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 7969930285327948841008) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 1116987273641295912) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 1008908577555529786) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835916005) (lf 7674593209172499939340) (lf 136904835916005) (lf 136904835916005)) (lf 3342687))) (node (node (node (lf 106507) (lf 11543085067) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 7084387488397454164012) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 1117015860944044104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303956185273) (lf 855785094336987158) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 704523) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 5771952180) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 125352782102614) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 882806693040783396) (lf 3162391) (lf 3162391))) (node (node (lf 10478164980977407000588) (lf 864776895462899740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734143692867) (lf 123151745384502) (lf 46734143692867) (lf 46734143692867)) (node (lf 130307766132901) (lf 134705745166440) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309887) (lf 909835988728627270) (lf 3309887) (lf 3309887))) (node (node (lf 125355399856260) (lf 442408) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947084) (lf 105558217130048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 7969849200743446724620) (lf 7315693645) (lf 7315693645)) (lf 3162479))) (node (node (node (lf 6346382602072256233604) (lf 8456142859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 1026915279751970860) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 704588) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105581) (lf 101165404782618) (lf 2105581) (lf 2105581))) (node (node (lf 14295408773) (lf 16644137080) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 1026937269984591924) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177917086) (lf 8486529217773582450784) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522845) (lf 909828290939273254) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 8043735265026314502172) (lf 2080595991) (lf 2080595991)) (node (lf 43435608825923) (lf 119855223881782) (lf 43435608825923) (lf 43435608825923)) (node (lf 108203214782563847118798886) (lf 6493920523659648335884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 1071984267011932264) (lf 3457353) (lf 3457353))) (node (node (lf 57727112241189) (lf 125351037042728) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966989007) (lf 8265096213702441074752) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 8559982885914686996500) (lf 974947) (lf 974947)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 1333122667527872550) (lf 123151745384488) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 14966972615) (lf 1008911876090413120) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 936830091722489876) (lf 1007667) (lf 1007667))) (node (node (lf 253969) (lf 119852807667723) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 8486457131592242069548) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 15033172044) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 972862187813208090) (lf 2007229) (lf 2007229))) (node (node (lf 47832447049751) (lf 85765531172892) (lf 47832447049751) (lf 47832447049751)) (node (lf 96111964126363120197550110) (lf 123151745466420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 1035951068054077536) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326241) (lf 1071957877524906022) (lf 3326241) (lf 3326241))) (node (node (lf 6375858207) (lf 9150539909450900865052) (lf 6375858207) (lf 6375858207)) (node (lf 56630687948871) (lf 1035953265466703926) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 7453151215494289850380) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391821) (lf 7969885257028256448574) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 85767007469579) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 123153758814248) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 136352327729216) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 936849887495585812) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 1026926274868150279) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 9150611975841031946284) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 8265123246295321624660) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 891809487940616224) (lf 3195139) (lf 3195139))) (node (node (lf 32437673631771) (lf 94568469331996) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197744825) (lf 102259413696566) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913040483) (lf 1103500665357533196) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 855785096081817648) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 10470015004) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 1035930175722291258) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 8559982881516640485388) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 8191327255104513048646) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 327691) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1116987273641361452) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 1117009263874179144) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 8560262109091584475156) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 123154631229516) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 954865381221548084) (lf 16644571321) (lf 16644571321)) (node (lf 6510321693) (lf 1008926169741606998) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 828753601907441700) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 85767007682588) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6644392003) (lf 1116998268757737526) (lf 6644392003) (lf 6644392003)) (node (lf 59930430971941) (lf 101166076616740) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359031) (lf 909831590682116158) (lf 3359031) (lf 3359031))) (node (node (lf 55528894275619) (lf 5771788328) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921925) (lf 981886981804605498) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960227) (lf 7674638245168773726220) (lf 16040960227) (lf 16040960227)) (lf 3375461))) (node (node (node (lf 1269899) (lf 4832264203) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 864785691555921964) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 126452293746760) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302812229816) (lf 1044936278686892054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801122323) (lf 14630871130) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844155546) (lf 136347495497780) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451415) (lf 136347898544214) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 1044936279626416164) (lf 3326231) (lf 3326231))) (node (node (lf 846763051944411276) (lf 85767007830044) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926090784102505085681668) (lf 1008922871206674486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 1103500669920936016) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473729) (lf 936859785516154954) (lf 3473729) (lf 3473729))) (node (node (lf 56628540137507) (lf 954865381221548072) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465223) (lf 12885491776) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 7969930265536739541004) (lf 15906676909) (lf 15906676909)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 116554004594728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523156041) (lf 8412697187890150195264) (lf 44535523156041) (lf 44535523156041)) (node (lf 111830139851395718072385586) (lf 7674584206371291693076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385031) (lf 1138742) (lf 385031) (lf 385031)) (node (lf 11215908654132681342992) (lf 1008900880974135340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272277) (lf 1117018059967332428) (lf 15101272277) (lf 15101272277)) (node (lf 1153055660864929980) (lf 972878684917268506) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 84023517546408279781031942) (lf 981870486713860124) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935583406) (lf 1008926169741606964) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025212121) (lf 126459138850916) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227943) (lf 7969885243834116915238) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 1035913683047989276) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 126452293746742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 8559955859918876213260) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 7969930293024530235454) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 1008892084880637963) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 125352782102568) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839151171) (lf 5771984968) (lf 5839151171) (lf 5839151171)) (node (lf 2040053) (lf 7453367392674450538516) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 116553870278667) (lf 2214731789) (lf 2214731789)) (node (lf 102266595197074) (lf 136350985551916) (lf 102266595197074) (lf 102266595197074)) (node (lf 999920078253867210) (lf 123159530176596) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 118759604551712) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 837755296490618908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194305118384) (lf 1026922976333217846) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789635) (lf 1103500665894404116) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 972878686393663536) (lf 3522861) (lf 3522861))) (node (node (lf 3422871587) (lf 94563100622888) (lf 3422871587) (lf 3422871587)) (node (lf 57730333810761) (lf 1026922976333365306) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273269289) (lf 891789696731185164) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 8191327260602071187536) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 837764092583575563) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 94562832269356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726246480931749908) (lf 704584) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 891795194289324054) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 981901273039798283) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 954868679756480564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 1026943867054456918) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 8560054952304818077732) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1026906483658768412) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 123151745351734) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 134702523793446) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522871) (lf 1044939579503476798) (lf 3522871) (lf 3522871))) (node (node (lf 55528894341157) (lf 8456142888) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458688525) (lf 125356808634426) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040681643) (lf 891813890684928012) (lf 16040681643) (lf 16040681643)) (lf 3506533))) (node (node (node (lf 42334217805837) (lf 116553870114827) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 94563100852268) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1008922871206674508) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 7305793441184017317910) (lf 1007707) (lf 1007707))) (node (node (lf 10182836931262867980292) (lf 123153758814219) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685107373) (lf 123151745384500) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 9150593986731289870426) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 8560289139485441769508) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 85767678951452) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125358554259650) (lf 116556688949302) (lf 125358554259650) (lf 125358554259650)) (node (lf 61029942616135) (lf 1103509466550960216) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342661) (lf 999913478834339920) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120685952352403462) (lf 102263037575208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 105558888251456) (lf 6375989323) (lf 6375989323)) (node (lf 1648378493358686254) (lf 7969669061156398088212) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 116556688949288) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292496) (lf 8486511185782886891584) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 7305658332095684329492) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 954865381221548043) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 1116987273641639980) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 1032268) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 7969885237237047148570) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1515671) (lf 85770363011100) (lf 1515671) (lf 1515671)) (node (lf 105015844126878) (lf 1117015860944044084) (lf 105015844126878) (lf 105015844126878)) (node (lf 141302345490641) (lf 136354877866086) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424553) (lf 8191327237512327004198) (lf 3424553) (lf 3424553))) (node (node (lf 53330676293663) (lf 119857237147676) (lf 53330676293663) (lf 53330676293663)) (node (lf 15436669122) (lf 864793387868880954) (lf 15436669122) (lf 15436669122)) (node (lf 9076870068535266394310) (lf 6125012663782550487052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342673) (lf 7674737355146901635140) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 3489988619) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 136347898544168) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569923) (lf 622664) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 7969885233938512265236) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 589835) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461588500) (lf 5100716084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999919527894007962) (lf 125358553464916) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 999903577189629984) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 954848888547082268) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231119024) (lf 105557948629046) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 134701180551200) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7674728336952530599984) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 1026915279751708712) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098593321028) (lf 8412670162993851039802) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500509225) (lf 7305649320498383061004) (lf 66527500509225) (lf 66527500509225)) (lf 3539291))) (node (node (node (lf 1187973) (lf 94563771711499) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 1026915279751790636) (lf 1433647) (lf 1433647)) (node (lf 121510599237829) (lf 14630469704) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988130267224) (lf 828753600967917590) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013707411) (lf 116556688949259) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559979) (lf 105561572507700) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304989) (lf 123153758814294) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 8191147092427720228900) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521685) (lf 8412553052910864777244) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161633475) (lf 8456306742) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 104465953628222) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473723) (lf 936856486981271620) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565637) (lf 5771804712) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162573) (lf 136351925076026) (lf 59928820162573) (lf 59928820162573)) (node (lf 129757540335786) (lf 999900281742016524) (lf 129757540335786) (lf 129757540335786)) (lf 3457383))) (node (node (node (lf 95117487743109) (lf 125351036878859) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226795) (lf 954857684640301100) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 116556688949324) (lf 53332287348821) (lf 53332287348821)) (node (lf 893021) (lf 8560181045397803286550) (lf 893021) (lf 893021))) (node (node (lf 117108525670547) (lf 15436177510) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 8456339508) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373598) (lf 1035947769519194202) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391773) (lf 855785095410728998) (lf 3391773) (lf 3391773))) (node (node (lf 2214846487) (lf 10469605404) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 136347495612470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 56631493189671) (lf 6051198665889813790732) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260743) (lf 1044953873154637912) (lf 3260743) (lf 3260743))) (node (node (lf 15436464295) (lf 5100863528) (lf 15436464295) (lf 15436464295)) (node (lf 7449862223) (lf 12885524544) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 7305604288900155785236) (lf 16040911023) (lf 16040911023)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 14630469672) (lf 12550791339) (lf 12550791339)) (node (lf 14027440272) (lf 125357211287616) (lf 14027440272) (lf 14027440272)) (node (lf 1859795) (lf 7674638249566820237332) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 12482723851) (lf 1302667) (lf 1302667)) (node (lf 105564995944592) (lf 8486511174787770613804) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357895706) (lf 1035944469373567060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248821441) (lf 972867685371379744) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139157) (lf 774704902915325980) (lf 14564139157) (lf 14564139157)) (node (lf 175926223028256) (lf 15435874356) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564942032) (lf 1103463281961631756) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195179) (lf 8560081977201117233194) (lf 3195179) (lf 3195179))) (node (node (lf 10625612834976808796176) (lf 125354795368476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 8412580091001303466042) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 7305604284502109274124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 8560226106682844512324) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1220741) (lf 119852807553035) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 954857684640104492) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 1008922871206674504) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 7969930269934786052116) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 5771984907) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 442420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 1035944470984310868) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 936857579513495584) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 10469408796) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 1008911876090232886) (lf 5033730115) (lf 5033730115)) (node (lf 59930430972003) (lf 134705744511008) (lf 59930430972003) (lf 59930430972003)) (node (lf 3424565) (lf 8191291214212866113584) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 94566456066088) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256455500754599946) (lf 1026922976333447226) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638249700) (lf 7969741114352389636108) (lf 15638249700) (lf 15638249700)) (lf 3408225))) (node (node (node (lf 221195) (lf 94566456066059) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 7822257251347178405932) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 123153758814280) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303956054201) (lf 882806692101259286) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013756563) (lf 8456421387) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 119852807815220) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 15435874390) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 891813892295540772) (lf 3211543) (lf 3211543))) (node (node (lf 10478164982626875768844) (lf 7822284264148849655836) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 46734412161093) (lf 125351037075510) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 1103500669115629636) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 936857586492899398) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 136347495350312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 954868679756546112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 7674728317161321299980) (lf 7315693613) (lf 7315693613)) (lf 3244399))) (node (node (node (lf 702640716170477700) (lf 102258474139659) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040583343) (lf 11543347244) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 1008926169741606988) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105565) (lf 855768595756744730) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670533) (lf 1032203) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956091) (lf 1035944469373550644) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 125359358771296) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 936849888703545382) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 8265096193911231774748) (lf 4228112411) (lf 4228112411)) (node (lf 47833655337027) (lf 1026943867054456886) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214755541699262988326) (lf 828743704692031500) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490121) (lf 7305793463174249873470) (lf 3490121) (lf 3490121))) (node (node (lf 57727649128487) (lf 589864) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040730831) (lf 8412670166292385923136) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 101165002129428) (lf 974931) (lf 974931)) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 1333122667527872548) (lf 125351037075496) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 16040714439) (lf 1026926274868330560) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 972858889278324756) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 123151745204235) (lf 385041) (lf 385041)) (node (lf 35737416605713) (lf 116559775957036) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769417) (lf 1117015860944044108) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941725) (lf 1044919782924877850) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 85766739132444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405487) (lf 125351037157428) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944728738600517712) (lf 136354475212896) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 7305766428382346068006) (lf 3195173) (lf 3195173))) (node (node (lf 10671579287) (lf 954848891365916700) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 15301640246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 7674512144379207122956) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 8191246185913173721150) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 954848888546885639) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1035953265466703912) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 12885934144) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 972878684514615316) (lf 958565) (lf 958565))) (node (node (lf 1695919) (lf 12885426187) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 1026915281496997932) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066907) (lf 119860995244116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 107764488110112) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744817) (lf 102259682132022) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778806307) (lf 1103509461450686476) (lf 6778806307) (lf 6778806307)) (node (lf 3440941) (lf 882806693846089776) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 94561490010152) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 12482838586) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498665) (lf 101164465258508) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490135) (lf 8560262136579375169606) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 1138728) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 94566456131628) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632900) (lf 116556688949320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 8560289130689348747284) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 125351037075467) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 12482723892) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1026940568519524438) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 7674593222366639472676) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 954848888547098652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 105561572507702) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1103500666968145956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 936853188446388286) (lf 3408183) (lf 3408183))) (node (node (lf 29140078370853) (lf 123151745187880) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 8412724206189379584058) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906463915) (lf 8560081960708442816524) (lf 15906463915) (lf 15906463915)) (lf 3391845))) (node (node (node (lf 1400971) (lf 5100699655) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 8412580083304722071596) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 16643981384) (lf 48934106488855) (lf 48934106488855)) (node (lf 9187586568371679461560) (lf 7305766419586253045782) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 29139004465157) (lf 119855223881739) (lf 29139004465157) (lf 29139004465157)) (node (lf 846779546229620890) (lf 8456306740) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364418639) (lf 8412724223781565628506) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 8560145024297365651492) (lf 3162395) (lf 3162395))) (node (node (lf 990878240020267148) (lf 1008892084880998428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 1026937269984591926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 972891876976427088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 972888582535184458) (lf 3522881) (lf 3522881))) (node (node (lf 56628540203047) (lf 102260353220648) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 1116998268757803072) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 8560262104693537964044) (lf 1957999) (lf 1957999)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 10994466657705893576714) (lf 1008922871206674472) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750395977) (lf 119859653066816) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 7969732111551181389844) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 864793387331960843) (lf 647199) (lf 647199)) (node (lf 11215908654132681310224) (lf 1026915279752052780) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711885013) (lf 125352782102604) (lf 16711885013) (lf 16711885013)) (node (lf 69826438225983) (lf 1044936278955327514) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10604437650) (lf 1008892084880736284) (lf 10604437650) (lf 10604437650)) (node (lf 105565935583390) (lf 14630469684) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025212113) (lf 1035953267077333092) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260711) (lf 8191246172719034187814) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 10469687324) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 16643981366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 8781316788803793485836) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 8191291221909447508030) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 1026906483658555403) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 15435874344) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 119852807848008) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 7674728321559367811092) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 119852807815179) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703204) (lf 11543756844) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253867162) (lf 9150593983432754987092) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3285391) (lf 127555697704992) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769747) (lf 864776894657495068) (lf 87421711769747) (lf 87421711769747)) (node (lf 9445602264933595545776) (lf 1035930175722176566) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789603) (lf 1103509461987557396) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 999900284157935664) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 954857684640038952) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 12482871354) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 936825693675978764) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 8560262142076933308496) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 864785690750451723) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 94563100704812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400518164) (lf 136347495612488) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872496543863466164312) (lf 1044917583901622294) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5570224147) (lf 1026937269984591879) (lf 5570224147) (lf 5570224147)) (node (lf 11585104751532957843482) (lf 1026926274868150324) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853205) (lf 1035951066443415638) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 10469425180) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 125351037042742) (lf 13624729795) (lf 13624729795)) (node (lf 107598678058756990325784612) (lf 101166210834470) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359035) (lf 1071961177267748926) (lf 3359035) (lf 3359035))) (node (node (lf 55528894275589) (lf 102258474139688) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928551710733) (lf 1026922978078392378) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857723248842) (lf 909828289194442764) (lf 130857723248842) (lf 130857723248842)) (lf 3539301))) (node (node (node (lf 80999653353768227677749252) (lf 5771788299) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 981879282807144492) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 1026937269984591948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007675) (lf 7674728322658879438870) (lf 1007675) (lf 1007675))) (node (node (lf 10182981046450943836164) (lf 15301640199) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 125351037075508) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195679) (lf 125358956118106) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293467) (lf 828755801064947750) (lf 3293467) (lf 3293467))) (node (node (lf 990895282651824268) (lf 981870486714155036) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 116561454579844) (lf 123151745466422) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 1044949475108126800) (lf 3162439) (lf 3162439))) (node (node (lf 11678310562) (lf 1026926274868150312) (lf 11678310562) (lf 11678310562)) (node (lf 7449731147) (lf 1008911876090331200) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538181550126) (lf 828747003763834900) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 123151745466408) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632502259728) (lf 123158187999296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 7674593213570546450452) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 102260353220619) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 8265123224305089069100) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909840411) (lf 136347898544204) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544365527102) (lf 7969930273233320935450) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1777815) (lf 774704901304713244) (lf 1777815) (lf 1777815)) (node (lf 1581121) (lf 15301640244) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191888) (lf 15436071014) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457321) (lf 8560262118987189125158) (lf 3457321) (lf 3457321))) (node (node (lf 35736342732817) (lf 8412724189696705167388) (lf 35736342732817) (lf 35736342732817)) (node (lf 15436726471) (lf 864793388137316410) (lf 15436726471) (lf 15436726471)) (node (lf 9076870068535266394278) (lf 828747003226963980) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 7969885260326791331908) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 3624206347) (lf 4630683653) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 94561624293420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569875) (lf 8456339528) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 8560181044298291658772) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 1138760) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 116553870131252) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 9150611997831264501844) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 891820483057057824) (lf 3514795) (lf 3514795))) (node (node (lf 120407060603027) (lf 85767678754844) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620096901296) (lf 105558217064502) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1859779) (lf 134703328296992) (lf 1859779) (lf 1859779)) (node (lf 3326257) (lf 7969876242132420296752) (lf 3326257) (lf 3326257))) (node (node (lf 11476983971) (lf 1035922479140667432) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 116560715481146) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 8560027917512914272268) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211615))) (node (node (node (lf 1179780) (lf 981879282806915083) (lf 1179780) (lf 1179780)) (node (lf 3288719403) (lf 11543167020) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 119855223881800) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456441) (lf 7674638250666331865110) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403111059) (lf 119852807929867) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 5100863540) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832803997) (lf 15301640278) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 8560081973902582349860) (lf 3195157) (lf 3195157))) (node (node (lf 10478164982626875818004) (lf 102265050841116) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 116553870311478) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 114361558327376) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506491) (lf 972885284000301124) (lf 3506491) (lf 3506491))) (node (node (lf 94569074278532) (lf 125351036895272) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114947140) (lf 12483280954) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857051963562) (lf 1044936278015803404) (lf 130857051963562) (lf 130857051963562)) (lf 3539303))) (node (node (node (lf 95118293082253) (lf 425995) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 94563771973676) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 123151745466444) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711434936395595868) (lf 7969930271034297679894) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10537312389) (lf 16643981319) (lf 10537312389) (lf 10537312389)) (node (lf 864795044787617948) (lf 116554004594740) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1008928926708908190) (lf 136354072559706) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 882806693175001126) (lf 3440925) (lf 3440925))) (node (node (lf 4228128799) (lf 1116978477548535836) (lf 4228128799) (lf 4228128799)) (node (lf 125358554259588) (lf 1008926169741606966) (lf 125358554259588) (lf 125358554259588)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 1071975470918910040) (lf 3293511) (lf 3293511))) (node (node (lf 126455515504802) (lf 116553870278696) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448523) (lf 105561572606016) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 7674539170375017906196) (lf 131407076245678) (lf 131407076245678)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 85765531074571) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 119855223881768) (lf 12550758563) (lf 12550758563)) (node (lf 123159329751184) (lf 1026926276613275712) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859763) (lf 7969786154746709934100) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 105558217064459) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 14227783764) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303889002688) (lf 101166210138144) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1777849) (lf 8264916049926136627228) (lf 1777849) (lf 1777849)) (node (lf 175926222913568) (lf 126452293746740) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564909264) (lf 666609718919331852) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260715) (lf 972878685991010346) (lf 3260715) (lf 3260715))) (node (node (lf 10625756950164884652048) (lf 126454307012636) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259987013) (lf 8486367067296275890234) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 7453178237092054122508) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 8560262135479863541828) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1351813) (lf 123151745089547) (lf 1351813) (lf 1351813)) (node (lf 103915460059301) (lf 94563771777068) (lf 103915460059301) (lf 103915460059301)) (node (lf 51133264076869) (lf 1026937269984591944) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800663) (lf 8191291198819703324692) (lf 8523800663) (lf 8523800663))) (node (node (lf 1450129) (lf 119852807847947) (lf 1450129) (lf 1450129)) (node (lf 11437512780695877238806) (lf 8456159284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869853) (lf 136353669906516) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 972886377069330464) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 85770363109404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 1026926274868150326) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 792723702222815268) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473717) (lf 8191327243009885143088) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 3624304680) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 1035930175722405946) (lf 14698537163) (lf 14698537163)) (node (lf 136355080093924) (lf 8560054939110678544396) (lf 136355080093924) (lf 136355080093924)) (lf 3440993))) (node (node (node (lf 352267) (lf 3624304651) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8264979109117012951084) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 15301640264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136904835801273) (lf 891813891356016662) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 1008926172627337306) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 123151745351732) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 126452293746774) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 936849888569327652) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 8412580074508629049372) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 622646) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 1103509465208782916) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 972886383511928902) (lf 3375425) (lf 3375425))) (node (node (lf 125355869642884) (lf 8456159272) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114897932) (lf 105558888218688) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 7969876222341210996748) (lf 7315497005) (lf 7315497005)) (lf 3285391))) (node (node (node (lf 774698310208405636) (lf 5100716043) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 94566456328236) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 14630469708) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105533) (lf 882790193923620890) (lf 2105533) (lf 2105533))) (node (node (lf 954848892909928580) (lf 136348771008632) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211743) (lf 14227767348) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018385) (lf 9150612004428334268512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 972878685722574886) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 8412670146501176623132) (lf 6375596059) (lf 6375596059)) (node (lf 47834058006599) (lf 1035951066443415606) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777123) (lf 7010429357724455305228) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162443) (lf 7674728344649111994430) (lf 3162443) (lf 3162443))) (node (node (lf 57727649128485) (lf 136347495497768) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893198023) (lf 116561118134336) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 855765297221861396) (lf 974899) (lf 974899)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p32080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca20b2c1670d1605923adc03b0172015a38fc1f905151bb638f86ec866b1ee43ad432d866a19fc19647838eba1e0a373c7ff0dcd1b2601281ee8d4702cc03090890a0a1a8c364510b818e041a884c0bb05350dd60138374a20f01940c590faa20b06bc881c27b03dd44060148374a1ff025c04d84fa8d9f10142cf40938d9e024a844c3e3211143f606183f9015143ee06183fb015143e6012810e92a741f4039494192820c044a950f784e20a6a87ac26f062943ce18c819ca1e3017c84550ef8dd21dc2876c0a7062943ae85d81a0a1d30cfc1de505d84be4172873c7710f0320043c050e580ce09ac054473581261cd408450e384da02a2870c09b014e0a6286fc40909f5437615b908aa1b7026c14d46d38da6024a86cc6c90125077e0ef81ea8fd3201c3f4860c939f0bf44e750d786320a3a86ac503082d434e18b829aa0cf1b7c37546a5802a024c83386a48e431ee439050d1814e1082867c1b1049d1de63ae8778a0fb41f404950cd8362075a365c6cb012541a6164809320d204a27f1c09308223f8c36450cb86022f5a106c2c90419432625c842b09b6126a863c4db1a0142e605190b8a18b017c10650a38c4a428a861c285063d430617e831aa17f060c0c09047059a42f640a8751900e1d4285dc6df0e011c7e3ef871ea173025c14d50b78f2a1d7436350b5868e0e42859c7210f721b12858c26d053542be3fa87628d671acc3ca50ad84da07ba855c651215319dc3f988071009429e39f87178fca1c5a35bc6b70f3942961369054a14718d432850a1902a1ebe40387aea07318ec32882bb03fa0c6a3a7d0390e9d1fd63fb87f48da31b440494799900e1e6284fc62b05460ac281ec31b207a1d3a34ac63f09be1a5284ec2a3055d426e0c48314a133168c7e95097854a0c0c16648119026204482350958c4a0a8c166874f10261fc4328509387fa02a2848c40909ed423e05c807a8e3b083c04990670e391c6e3ff871aa11b06ac2bb81ec8e1b1fbc386508b809e024c39a810ca11302dc049508790261d3a842c62b055e411432847318e3a1cc414546bf90021afa82dd05b05153f5630686771faa1f9a841c6bb0d29418631286bb208d1f1630690610f8941e602f8051035641e4107870b2103200438e507f80a241e283ec6c90ffe1af203dc063007601ea359c0930d661b4a366c6cd01251dce3f787728e231c443dc8776a0f71ac41455079835607aa83bc33f08da0e3a83ac03f00ad1cc64008730a0e701a41fb80a8a0e31cd404946af8d5e024a36fc7ef0dbd1cd636f87ef0d991abe35786ce851b024c368828d0d631ac439a46db8ffe1b6a837c1cb14851a9e02786a6a0db09e40f746e18fbe1bb2357c6af0dc2041a03ec06300f91ba640086e8a0d7100427d476f8ffe1dba834c6e920cf200436546a38d46419637e819e828701940a146ab862a09bc19b46a7819a024c36486cb0d9a1a8c35386ab0dfa1ba436f819f0256136c084470f8dc21f7c38750638dfe1b5e40086d6a0c3204c3f3505f8d621c420efc71101261ac436841d983b2006c0ef414780ca051a82ec1ab03d1051e06b8146a0b7024c39787ff0d91416604b80990629415e13c9055835e07ba829cfc90c9d41461a38394a09f007401481d6a09b01047ef504b8d261aee40886bb1007200c33b5049817e0a627e5c065028d1d3631a8fca861f101428b430d861e028c18646b98d721d32817d02f0e9d1ade35b87faa08f18d48195021a0421d3a822c7f30e77201c39d46b58fea1ad43b1831aa08709fc18d46438c860e0c2375041814e13e281fcff5005540f635d875ea077190434a50398d761d7c18e5037863a0af481ac75f0e8b204c3a250338cd61a5239ec73d063a1ad43b15031902240be4098738a05b0ac47fbc6771fee1cf2329c6250ca540ae15081e305751fae3f5860ca0531bdc3cdc7f70f351eb63d688130de5409e3d987c30ead40963cb902390261eb2810c8130fe1407e35a87490579407623787970f43204c3d0501b8fee1cf280cc2f30d19405e13a8220a02b141c211c7f50fee1efa20cc4190136108a809c64106020aea808c62908ee109c223500f8032009c1b7500d836606c41734fdd869e3f72805cbd10b5627aa334c6990cd11c2614587090ffe1cba804c2ed05cd401e04b809b09e54016178868ca0071dd4800c7df0dc13ffe0c7810e9ffb02840154ffb8c4e154c7fcc6770f923fde3fb88089feb06cc0da86229fe70ffc1c84ff1881202a27f7c6490ccd3fb61f184149fd718b43344fe987f610827f3c5c30b7a19243114fe5817e015a7f1c7ff0f153f8613885f69fbb01a41ff83c28a2b1454287868c89eb01a41a48fdc87270d1c1c944f189ea02942784fdf8182015a7eec3f707853f6e1fc83909fb319dc18d8805100e1d827ebc4990cee1eb47eac81310053f4e31286510a9a1fcc3e3c8070f8d3f461198fcf8cee1ca43f2880a9f9b12e424d4fcb8ca21a4c7e4c7f11f8f204c4084fc581be05027e0cfc1195a3f0e23c8cd09f8311f42418c9e9f7f18942da84870ca93ef6312863b0ca53eee218843300553ee633782a505f60b2a0fbc1b704e607da602c4b90cda136c2158498969b2d3423e847f17c12d365ef848718092d2e5a68b4b090e2dba5a6c47d08fe2d327dbcc0b183211ec5f34fb583c60802327c6250c9d) (ReplayFast.packedGroup 6 0x741bb51dd808e476e1a4836ea3b3198430b8562a3af0a843a182aea3ab1e7440451d3899e10bc22d51d18f321f1c2a58607088d473e263836307b9128627284a0a39b10bc22f51cb85fa0b3a8e4c2a106020af28e3c61d0ac61584026834b06dd471610c9008a387136425751c18a56173a8dfc2f905c546ee26891baa37b1e6426f87bd0a0d46ee09c84ae893b137424e51b98f3611228dbc6350ca546d613a8310a3671fcc32951b18a5e14b40155199898a46628d7c2ed0d19465625d9194a15f42bc18e51ad81f2116a8d5c0e902b546a623c919aa34f08642e851a5823a05a28d1c6770bf2194a8d0d0a90c9d467e10c82e0a33b0a8c168519ba152194a8ccc05d00b606640ac51978fea194a8cac429093d464e13a82dd2135464602887770ee6417c366800b03d53a4e03083ef0f85392e00c81d68dff067437f806e9c93011c03e4185830a05ec8c84185830a39240c18e92830b06040be81851c9546460bf817d1cd5463e35f8770a007013c2368801200604328c6c02f009e02b48c587ef0db71b6c35e518b82a601ba8c4c5310b9d0c1612d83190da20cd41825187815e0f2c0198952a30b13540b75183803201f28c0c18701ae04fa8bfc4a71f89147e2b685ec8a33147c33e8518a2fb01bc37f819ea2f702fc8bcc04100ad45de058803307a601ca8a2c5e1228945d6053841ca2e7030c14c50898a7242228b8c49509e545be26b868ca2db0d4c1a88622a0d3017c1309068a2d709bc1919162a2d30d341b751678ad60e528b2c4290931458e061829a86530ca434650658db641928b0c52b0ac1457e061841ca2bb0644185515b84de0a6a8acc3090151455e137819121f53fc60c88ff0a2ab17dc8a9c5310ba945462828410a29f0cec1c340d181a2043a887c18d221d45360cf80710dff1afc37f514b898e19da8a4c1eb00260e227f8c27d1fe1451e2028396a28b14ac2ea51438db21b028a0c6d701dd44fe1a3913d880a0e4289dc2a3059544e62b585bca26f427481782caa26b0f4c038513386e244c601481daa25f0abc39d8761063544b6282819ea257042438781eca25304248008014a24f026404b8310a24b0d1c1b7512380520dc2890c70903d5447e07781090db61b5288ec46d0219446e3e19064a23309f42fb5117888603ba833c10920ce04aa885c2c7061543a604b83148727101c1c950d986760e2286bc03b00f909362f1824a849309343448248a1ab3fe42a84fcd84ae3f3285fc0bd00f9425e06681730d7a1b0c37387030252067416383170615425605e807ea11b0d1c1b950838bc6093a83cc6770ece0c721a6c34d0696188a83bc27d0625418615d903b8e8a1ce27e6c731041d3ede40487c10a0d1c4638883888d4f05fc353495380b6254a0efc05103bd2d363359082902718ec84a480f82f642fa106c05f041920361f390d49017096c86b480780c243a2402c053211920061f690768fff19ac830474d8cd61d323fbcb4d1f6d1fbe0ba910a8fd7097c83c47e58cde425a3f1c66b2075128633684a0893b19b424e44998cda12622a7c6270a9d154631385508253017409441e980a207a2039c05b00e5083e02f820e82570174095412d80ba04b21c5c05307150e26029838880df016c03743bb80c20eea1c3c053070d0e3e029838e871b014c1c641ed80a207b20f5c05103d50436027810c8213013c084410b809e042a083c04f020d0ee603083b880e3016c03842b38c560aca158c62b05610ad631582b4889718a4225444f8c52113a226c629089911263148448855f18ac15743bd80c20ef2328c6250ca11a463358690859719bc165449f8cda127a24dc66d09351f863368fcc85a719bc16942d18cde0b42167c66f059d0b3633782cc8cab189432a44478c52111a349c66b0d251a5e33586968aa7189c2a9454b8c4e152a2a6c6270a991f7e3fb87ea8fa71fdc3e947a58fee1e923a4c7f70e911c563fb87148f931fdc3e447db900e20123c2c8070f091c9640387248deb201c37a46a98fde1aa23ecc7ef0fb11eae3f787aa8db31fbc36c47c38ffe4362350c7ff0d411dfe3ff87da8ed31ffc3bf47678ed21d9a3acc7690eb11d0e3b487428e5b1da439647198ed21c6237dc7690df51f063e187c08f671f0c3d947a78f861e9a3cec7c30f391e263e187888efb1f0c3be46f98f861be23eac7e50fa91e1e3f287868ef71f943bd47cb8fca1f2a356c8130d591f4640987d08ebb1d743f147bb8eba1eea3cac75d0f291db63ae876c8f731ee43f047038fbe1c0a3b5c8010ed51c1e40087068cef203c33b4809901a19da402c8050ced1fb640586768fcf202433b460d8fda1832356c7e70c19005635680148d531aa400a46a18d42005288ac2c902fa0984182505d80a24172886c17322194276315909ca19319b486446958cd61a5280bc067202d19a631686689fdf18b47f743c380d20f0a040c063010101fe031807e8ac718bc2b1422180ce0882330c62d0cc1116e318845a8ac318bc2b045698c5e15a22b2c62f0ac9159e317856688c318c4230445d8c62117222cc63108b1117e318845e8cc718b433146678c5a199a332c62d0cc93f160328fc4828301940a0413f80ca04fa0a2c06502893fce1a78ff2a22700fc7f25111818241d2887c27d2125443602e80c9029604a2844c53700551ca639f81678fca)) (q (ReplayFast.packedGroup 6 0x1606f8004a6971c3c08550d78172435a9a4c42f095d47ae0c591ea92a702c41f48952a68f14d401550538c6a414c3485345867a0f141dc5343862a0c4c17582e6a6831614960436780720ea42a38366a67f1004488c4a909ed24064808911122e072c4904911838e072449d4901920224440e68902a67b0864125533b8bb6152a99cc6370a4a1eb432843d989860f6299bc2a11fa94b262bb92c880df054c0375335897610a422353338f321ef428553318d223f243294dad805e36b296ac1a525a94cbe3ca8414a65b14448b8532b89520502994c17501661cd2993c1530dff02b437f44398872188a6d1c1530296368a992c183264711b40845321a63a13d2037c22b00dd4c7e0a980ad00e14c768e9836ea63703bc8a6c6d90dd536b60a9914c8efb00bc0568dac8763193c3be83b0a63308ac03953178a521582195c7f90ca90ca619583288d671acc20a53158d6e1952989c74305694c4631c8652a61f194482282b0a61b06ac0ef530ba4f2154a83fc25f20fd4c2640890a2a60f08ac82d52d583f24b52982cdf124ed499e25d9266a4fb49f484f53038bfe0ac2980c7f30e7649da97fc6b70c9d4bf63ba877320021b340048108a5f71cfc38b8202a5f314a42b1477d8efa1fea97bc5c30b8214a42b351438a4a152a2cec73b056916662ce86170b313a060ba8d6e9b5b054c8a14d9d9b3a3a040a78dac9b3b054c0a58d9ca5eb18d43485071856e0994838523582f648d2979c7f325e31cec15752ef83964272976c1cd0bba154a8a1c071228603ba975c7990f7a130428452e185de4b82947c5dd251d44be21386429f6712e45a64fab8bca1a327d4c427088d3c6e150912e9e3349e41574f0f9f523c64787856d1e353ea67d98fa90ade3eaa7d9c5710aee3eca974c2eb06614b9e18087e325cb0c6c971c76710394b8626892df827205a296ec2eb06654b6e268868ca5b3497c84f52d78a52166a96ac25903bd40de0bd817d206d035606e80d502d14b4e17682e2a5a313440b752cf86760e741c352cd931611f44cb52cb834a4b2613381eaa58f135c22c52c5803a008c01492c39f761172960c40707314afe2f985310b29129e1a483c2800b129c7e540038592089c00281290006003c85940058dde1b8439086c3041a001403752bd892e04b2859c25721654aee0bd80cd02194ae602781830da14ade12f81eca56b036c0874723841e1c8c959c75d0bd949ce93985ec9c1f18e431d8b729bd3382c70784671bd14ac60f8802101511eb63f987c70a9505663d68158a55f0bac34652a78bb64a9a802c69d20094ab62188370a55749e415852a98c120aca931c5fd0bfe498a28ec4d50a394a9e1af85af0a954a9631a864ea3ef13048fb51db8ac6158402691daa5471fb43c383dea54312e426e849886eb00641ba529f8bba07241428238a53b0c0418e529b891a474a94cc0470101454e034806722a549be315926ea52f192494ac69b0cc54a4e34d848f0cc93c867908dd7044e3cc2948c4910cc94a3e0e48552a51b0ab4311521fa43e1422306c60d25171e742235289898e466a943c06300ca135c0b552858bce1a4a941c06900ce45126f7cdfd1bde05346be52818fe61cec84f527f856249f63a187fd0ca549ee2a692798f961cfa93bc2a1056149d6179924aa4e71ee436852718c4a0c0c3a6526f9fee4272936c0a1013a01a403284f9096149ae3f992698e764272933c429089149960348065099e4972931c44924c30ac492fc7430f3d497621784b2a4b7005c01081d68aff15fc31152598fda1f2c2a55255849e027c04a829aa47f005c01081da9b5319bc3ed4d999b5236626ffc63b24a936a691f8dff029e36a280fc7510e8d39f680f88169b33366473e5257a4a60af26f8c7431be1495615e865324a71ae43fe5251a2260cda927c2a320593a4626e849a9bb73a44759814d1bb5493631d82a5056240ec15e524b80c6019426a816aa49318ec15282fb206d491e0a9814b1b4149163ef8816a37346e43f35243a3aa111a920c68b066d37c63fe86509b3337c40a98d98a47f052c0a68d7e9b63053c6d8523d808e01fa4fbca1114060d7c4fb41b9837206ec311523b80be095c3685239a12a0bd403e441f89f2025c20f50e787d60cfc1c790e7077948de1f7833f0aee0e3a91ac0cd0e6948ce0219231817608f403f522f8c7a1a4a916c407072d48ae1fc841ca45306c411052279bae00bc71452258b52168c62f481190221fc2911c63b0c9d48861e383c51b014316850849a85830f0c2eb42b9857217fc16050b3844e01bc85990c4a43f1f044045117806e445a90ec06704ea02a290dc0c7019a35c239ac04f0e694866026802aa42f095c0d38225041d48561f9856d0711484e053809b03e2484600d8056a41f061c06b810e86ef0ffc1bb507182ea41c408551b583120b748da429d85f208241704247848e02ec03f4297853a026414b520da0361d8a905c3031f7a3f248195209883a1472903cb21240b27242d88b16a4070cdc8ab8520a40347dc8ffc2f9066147f6292854ca3f7109c23a8448a3ef109c8fb51f98f82206a8fbc4750d2a11248fac79b102d47ce24891f189aa146a8f7c69b0d1947b62698458a3d7034c09f51e984ea0c4a8f3c42f08b1479624591d2a3c710242fb51e18d36477e161866486ef0d3c1cc436d86da) (ReplayFast.packedGroup 6 0x11d467f5385a70a17e4302927ea90f428ca42cfd30fe618249784f198bfe3c62a41d3a90ca9520607c8460a8ff123c8e9547d8c561bdc37d901b0cee18141584157898a055a663c4dd198d51ee180869499db07340e589b29903320425e84b9190d320667684c319014aa680d92a8a8f303e422f5477839a072c4dd547589ca1374669547395da12f458653858c4a4e12a38c625233551be2078506a8db18dc31c8cdea34318948d04f95875a0eac1d28f94a8d7187c1705469899e10bc22c91d328cf0d240258370a70b4bac3f385ff2709519632981bf2751518e7f98598a8c311fc666545f838e2882a2ec47328ba49da641cc83098613144b9545d81c6474a487c4cb121d320e64184cb132d516e0cc929c9273516c57684cb1271516e26184c512655166267842f28af0134024845ea37f411c09191bea8ab18ac8eb545386023f62a28c2851fb1513e31587da8d6b1ad4328544da02a4a92a25c3011e3551262158ca0a51717743ed47cda5161f324d5c1cd039626aaa23c16304a13f563dc87768a7f14fc7ea54458bb60d8c921544389020d842234eeb89ba3baaa20c429248546ce15087e9236550fe1b191d0a87b1394666543b8976130458654398976131c2608c7ca86f11e466a53b183324ec26eac06d1ba950d630786110b2950ce0e38a10a4c3498422754318d0e19ec248851aa85f072c4de542d803642b2a15c4df0d2150a626387eca76b11dc21393b4a133149431b90988d5b0a8432286aca0870be482153d3a7a632a2a13d27905694e3e9c791faa84b109ca11d3b524ed50862558622a48718a4921541f839a4bce9798fbca83b01ac0ae541b890a3ef29fec63727f902060228080a8330734a0bc2a1055d4dae26882ef26d54c4e9898676a82b0bac8f7541388f2120c66651d7a3ae19daa08c483281f03a49db497da81e50444b584c312f9504626284cb18d9503e26384c1099225c25f5c04500f925765f584cb12b950361809078a80f1f343e787430f3a501c159540b84fe092aa04c483276d145e1fb8516a76f498c9db53b186024ec2a03c60b08994df68e8937ca80b411432754038e8a0aea9f6c0e924c64fb2a00c1bf055d4ffe21b813d095d4ff62d18650a7f71d043a1879d0cee180c22653f98bb64ce2975c62b233533fe26f92eb23f5336666c8cfea7ef137c90f53f59f1a3e141cd8f80a7e74024170818902814fc67fc854ca5e70a8497953efa13e0ac41508b2ca7db4ea432953eb80d23eec22c845b06924fa607a802aa7670a7c9d953e78b5e2b8a9f2c63f09ca2d329f1d1f90a0d4f860528312998f137c66351978c6a465a9efc2f123dd4f7617d938ca7b70c049c652f7a5ee15a299ec63926790c460c48310a7b3038c15853d785420aca9eac62d0d321a329e9c47d1935336623a8cd8a7a3182c15753cf8c820c0434953cd8bf6193a9e5d02f2275493e337862b249d4f2617e90a3204244ea9e3c44d278b1e743e653c3a13e411485141bb837606c42b15389a712205a9e0c479090a31329dfd0310d254ef623c8b08a7770d5c2b053b982960c729dbc65326ef1fcc39d879926ed4ed692f8448a7674bcc32a53b18e7a49da9c0c66b27014ebe3f98654a6071f6c3f387f320364c0c32853ab8b7614a49d553ad81d2267a98bc5bb262d47568ea844ca75719242ca4f2f8e720aba751cf2b1d46140c7974c3988fa121c61c53a98b3a1fca9d0c0e9274140962149195204a111a9d3c4e5199d4e9617c9308a74747443f953a183320c7e93b920d063d4e7e2d79308a73b406c3d8539b803a076a9ccc29304a547be31691eea72f4674817909ca72b2044329539385fa2f029c8c7a508dd4cce23a80e903324ccc8fd5301a6023ef29c7c79f0e8649da9c6d0af1f794e2e0ea8566a7131fd48515387934603a465f5385a0360ac29c1c6250c522c029c0c7db0fe6428a9bfc66b0fb64df63f992a4a6f71fcc32741578332055a627c481090611d46275379860647da69dc1b103b534e669c84ff0a0a34ea9bbc4490c160ac29bac66b0c6a466a854d0a90ca94dce31a863b157d34e669c85031ad54dc6240848315c94cf623e919a8007096c001520b8c82482a8bec0ad22f941a60be9068902719bc40953398b464ce2037c0b300dd36b60568daca16702bc859428f816e0a3a20fc3fb083d400e0c190028a3f0fcc28f480f8cd6203a98cc5e3267900c60189318a57b05fc95e5135816244d28c5c02f2315128621584a0893b12e424e420d84c20832406c0b51019202e059880a900f0fac403480584c62012400c05310011d36312874ca6c3133c9b0534587c64d1299fc18b267d4cae0c5932aa63f00bc98f529385864a4a9b7c3010fc54db60c89076a3f713048fd5239817a48e23f7c04f0fdd47062f091c0800b062c002517f831645fa3c4c5e111e221dc464805b00c2176402f85e310b6073411b872b0f120f741af88b4a6d704e49b4c4af0c420b9a9b3c05d00be46729b2c27701514d8e0e68236a6c304e49a4535f8d0e19ec22c86190cc94d7631f8690a6b7169c0e485dd23f94d6613681f4a6af009400c81daa6ab06bc0f953538786451295bc52b0bc2158a1c5c33b07153a160d592b69b63012407f496f89761324263896e9b47368c6d88e84a6a3134c22d534f818614629a6c0bf0535037e1b1836113e9))) (q (q (ReplayFast.packedGroup 6 0x14ac31786490c460354015553782c6178c29585d506aa15842b1804d03a6512426883492a5e100c03485f7014600ac09b9536a8930d24865c40307850d562f190cb02c614ac2f185d508061574a2493170b06057c31785e305ea1a7c346852b0baa13441e1802703a60d5494654498a56178c2ea84030bee0264a24553789f212ba9ced39d213954d632f8f5482c7178c0b190caaa6712f49f254ff886e12baa49c485160551b632890a328d94da60788168a1970bd4128824b00ee43da0b1c15f0bc60bd426a93d50a56175420180690bce06fc0e981d502c615841a483c32a5e54cc9b486332196524aa45c2fb1e35432e26a948b219600ac09b80f502d1522e5c78d1928963092865d4ff29163c6c17d90caa9172da45b98b31005611e41518137291553fe6048b4329fe2ffaa49cb2315a6524c55e552f80d254baa99c2f50bc609fc12780772893075402b52898c4a11e4944536989aa18bca24416380d2058c1e093692a5f10dc015536987821354295862f26d2160ca24c62301aa0ab29b4c4d500d200ac32580d50c45058e201852b0c5e0f0c0138355055a188c2c1864a82bf0bd429585e3043217440af8163027213449b4936d05c94e26579840f15c54b16215849ea2b34e2497a4c818e361bf20b1c5e30a5608642ea85d108060f0c0af801d05ea015c04c8077269a093a0afc52b0bc608642e885d500d254cc3179531043214ac2f185d50ba2100ca91952f0c420bd403483b70bce45641e18349060e0b94091813101520a44127816302be4f7c22f8c8119ee512424f87b3103634645ba94750d21456696282190a56178c2ea85d10806548ca97862105ea01a41db862f07860d242b0830705ca04c40548291049e058c0af845f04320bd42f19523060e0b9409880a90bea52d42d0864f0fe61ebc09195310bce40948ac849f232a10ac64c849d19454566a5a864f0fe61ebc67594e92966414a183c30722b154cea9182f5027213449b48ff105c94b16962862f1f8254c62f184d5200954be03482f520120b8409883070151548e17a80770526093a962c4730a56178c10c85d10baa100c17a862f09ae1a34a9182f520120b8409c8327049e0f0c0af84a725892fe6584847f15c52f765ee847f17f154b65718477161154ae21484bb23794c2e98582aeaa5313945845487839a521aa93c1390965549604c80970625548e31091acaa4312f4a78551f8b5e16c44fe551da09a1462a8dc4bb16f1546626c936eaa2f09bc1895515994e12f4638551386020c6aa88c5b113e1105685b8414a7a31d0c9e851bda37a200a5bac63f0c822dd2862c63f09ca10ac8628690a3bf1a6424891deaa1f0d7c2d9928eaa1b1d043ce8fa8a89310a4a24550b89ae116a99ec62526793c6678c854ca68f187421894968a6714cc9a35509897610a4a83c4e5237f1fcc3f887af1f8e46fc24d53958c6a4e52195c32b0a99465e34a9197102d54162d88a32aa070a8432087deaa0302dc209432b8f960caa8d9c63b236553fe23c92f2a9fb131c57654fba4be1132a7cd1bd0e7153de1b18361186953d61b18361186153ce17c94f18c7e10ac27290c5206550be0e6942ea9db135ca7654ef89b6338aa76d2930c325392a17d42f148d53ae2fe87e0a9d333e48648ce2a9cf4dbc818d031282d539607c848f08b5538e1808abc8e5b073497682370e5a1f3aa70c28513f9537e90682b0a9bb078c2bd525d89ae04e492e54db86c22b5a5f1c40f17c553669e28552a9af158402681d6a9ab194c7e486928837029420d43db8a060f6aa69cfc725094dd63129374a9a31b5c3b851bda046126a808c481237a4042a67c40f17c9533624084751899532ea448a7082db011c0b654c9a95e12caa63d4ab23d30b9c8f482e2a98b0a1c1408092a987130c2608ae8a9831f6c40a8690a97f1f6c40a8696a917522c93f52ff8c724bfc80854bd86ba4042a5dc4c7190952e62618c70a96f048c0b45439854240b22b2c5290ac946a631c91a8a6e30a8415e4129819204a2812d439204904a609486e10029468e1ae9334a02b4054329519b803600a41b75025a04a130c25c8c6aa04b31b425e8ca49f8717f49214c3d9856130c61e4e91a3461d0c15786050bfe466a669c4291d21316e150863b05752c5662d8bfa96030a1418d4ae599a62b9458a84811601334e6699371090e2b62669cadf090a2be262dc48717b9313e2139242988b01947c74c3998b6313c61c8c44995f12ec8124ca1a9560b8262dcca11f86316a650cc99195e11fc61e4c5b98b611dc6694c45994211ec62254b58c6a51b2a59c4df09ba332aa58c47d15b552be20084f8a95b27242da8ae2a15318948544f8f85c60b9403394aa9d6b019403382e49d633ac47c785051d693ac628084ff1d613ace7598f8d0a063e42a55c2a9055600aaa54c0b902dd3a7674e83191da52cee31d8639167540b6315902ca3471ff48d14b6f8c7218ec5b754a781de418c0cf548d89ae5232a52c1bf27ad528e23e848718a152862078a708ccf16ec333549f81f205ba9ecc4250c164f62a4ec29f055d526e30c84510cc14b969728692a933071c157535d89ca4d72a4bc59b0b2e52562038390a9274f3c18092e4a7b34f6422f5491837e4212a47cff503ad52362479480a917038c0b45489838e505a975c63b25d55106336944099ff) (ReplayFast.packedGroup 6 0x15a6fccd891bf205347034df39be605347004df59c0605346fa471187e61c426d3cd811aee360c1f981a50e230cec1ce87109b2f369c0a58d969cf7053c73d4e099c1236340a68dfa939758ac4e54e8782a6053c74349cbac4e28c24ddca2b139607344dd4b19838e072458c562bac5658b45144a37946e2aec0e38a54946f072c0e48a36ac5b168c517562b8b5616c46865629807e523ab13cd110b4e3452b12c5b31a21457e8af8520ac47033408456218b62244a87dc52b0bc243ea10dc5f50436174287dd56f21f5587e179816a837306e4110561d880212a4253561b8802129ab0cc1b70b0e07c2275c4eb018a585e24a8140ac2b19342e15613856e042a8afc51b07f6457ab08c097014a1072b07c69d2c17134cb0550eb803243aab06c2a505990776026802b06d20772b05c48d0a4143ae0138370973300a40138b98820f05d48758106ac131a74269848d2c0f4134290476d9df20adc7a146c78eda1b1ab02c03f03b6075cb01c5e50ac1580617a85e32a7144b634c85209d6702d48964eb19d623acaaffc5290b76158aafec1b704e607ba858c0bf2161077e8c883890027003400981deabbb09c486d8fe0a2a30e848a84fd59faa17b2354c5e12bb917c61fa85f0857f013c02882be885b1b7c354842d2abd521613d81f48a2f13b428b84ac9e3352142fd8f18a90b521432853b781d213249db46b78d6e4c42afdc62b23651506213862b0cd646cc2a092f2abf30f8c20941dd809a0772afbc67b262d465e23e9196a48b491481955f588020f0a3dbc4eb02561ba43db55f3978e0c0c5be48198faa2062af8c3c1095957be31284cb270157b60269562abd7409c24d55b788f256dc8db503b8c8240ea73ec6411cfa1f8a01cc33d007200521b3c3c506cd4b3e1f892ceabd30f9423392ceabcf03240b9812aabcb035c995511d83064472af1d31f0db61fbaaf0c0c10a223fa2aefc0bd07ee01f400e83c2abbb14ac2e85349899e4d22aedceff056e3d22aecd25f23f5575e31c927cabab14c48d355d38c7e39f434a55d182721884171540989825022ae4c5e72b91573e26187daab9b1744104919cab970bbc17155c9876e173a8d6c4d72359432609390c8ab8f03a493b55c5819e031c22455c385460b32ae0c2a5057556fe213846e9ff33fe499d55bd8992113aaddd3cf2a7a404aadcc2a505f60aeaadbc7f32b6b1e647d4519f85da467aad9d1a7043251aa8d3c5e3234d01be017806e851f0974147552789a2549aa72c4d729c9147634e851ca6330bb498c4031815e00c28f9c69923e5462e056918aa9ff1344a7f55578bca555aac2c66b2b09479e26791e6a66f18ac99b473184b21cc281cc625207141c602890708d5f013c357503782e640da182c17706091a9e02e86a6a5fb013c97e47118aee1c4496455b182ea557a81fc03f207d4a2e313928aab5f141c8fc9032ab5b0a4c14880a8ab5712f43f355a98eb60922ad3c0e9213d52f626394bcab4b012c1b75351891a4d42857d0af0ca1568e246851aa9bf537caaa450983321314284481190224a92ad0c4dd0fc54e6603b9398a0231304808559f8c32186c0704c4585de027404f83131889567605c807e8a5b14b41b48560800702bc001544189765102acdc2f323095666214844c987b30f426084c718614cf6261933cab2f10bc2198fcaaaaf14bc0e98562881713c42054c29aaae30a2acac02b026a3e3aac9c3010d69564626f8fb6ab1f03e4246851b02ca001422d53bf85fa4efc84e5573824655ca5efc4d90a352f765ee8479090a2f7aac6c2a32ae1562e07c929aab13089418d55878cde2b22ac2c66d0cde2f12ac1c3690862117aac0c5ff206555fe112913aaafb1a3c76c557b80ca019c17355798cfe05baabbc2fd1601558e0349562aaeb064417155738412472a524c30105fa2922ab8c2fd0599278e4f184c713c953fe09b94fea907038ca41556f84d609c42e8556d8132088220dc097083555262959548aad73c946e4822b1db155262b195492ad301342b05135806644d2ab3c61f0366535aab2c1891f95392e0128e4aaac70d24015537f8c4a4dfaab0c10900121f0aaafc0c7021155762468460a8f3135ca3c41638a56058aaadc2f90e7b1cf415753838c564e0a097c12f02d1472632091c8aab311b491a555797b20bec5c9555585fa0c72aa9c3c1238155467a48f730d1e3dda81dd41720764722aa0c133095d495e31a9257236d2d16aa08b44964b0bf4592554f8bbe08e24e8c9df13da0bec4f949cf93c2273c4e8554d850a08c2100c1c70401552e0e3909c81b7036c31155498a5617548668562aa8f011c84a416382c617424f0c30106062782a6ac27b03e14cc631a94d4974718d4998450b8986142a5a2cba306062d12285c40f0a1542f617e9033217a0b3a60cc13302d103c6078816497cf135c7dd802b01ea116a58ac11b02c9120658a8be71802120460c4b15962a12142418be0aa8b3d2479683191d59550e17e82ca97330ab41a64b3997320c0c59c554186020bf4599469785fa0b2c85e8696aa7f31a42078c94aa7b1d2440b553989aa4f525bac63516e954de84e82fd279554be93590a2a06340c49e7435583c6404a0b1c5e30a560d542b181d30ac201342ea834902c601a417a862f28921344a97868d0d3e54e4a9b553b97220bec5eb553989a2)) (q (ReplayFast.packedGroup 6 0x488400e93411b1e5aac6bb805104ce35f408f81151b1235bc28283a702ea3f8ab55c58d24260e62b54c0bf01515a9eaf284a9230a0bbc0a352b380be09843665219869e3f6a8a8c34d24311e463c896a71af5434e17791848f234acc8bd9221017e347c05a805307c6018428291510f161e443e1870304aa434c0d056a7a5665864029806107c602d43e1878b1a3602d4b428d88ad4b45c49a2561984aa095c12c825d1af235dcb0c8d8ead470e8468f56a1822e3622b4fc1752d3b043c6b7569bad2e4842b4ccd791aea35ec12482252d315a5e04d9696ad3307fc4da569780520e42b4ac3910136015a20bc0b7082d5a4e2b581f2a85b50b402b5501a0aa35d2391c2630e454c3602f930ca56705d40b996931add487e0fc92159aea13847ead1111b0d1386133857707e602dc6be811f1b1235ccb4284e10f25347e6c48d1b823e35f228fc0b302f2147a3eec1f9044a1faa3ecc3fb0eef030420e45b9816635ca2dbc1791ae5147e2b781fd04b2147c00581eb25661c4a28fc25900a249ca147cff31b09065612e80b707ca014c1d19695032a0a3c0fe81ff1aee35d482b8d731afe05dc2db9215001a1b4c3ae851e8b6f09742db4195832a07f40ff8d771aea415c6b983191afd06562b683a304ba0f940ca83890b6f1ddc3dc851e832b09742b683a307ca06547ea838c89c31ee42f6419584ba15b41f281950fba17b20cac00d04ba02dcb4a828b0ada0e8c1f280531a36347c3ec85b70b72177428f875d0efe1b4c3c59501082e130c0ca84e108fa487ab4ac25d0e5e1dfc28f5693a41e35c2b48c1151af95a3e2bb833b07e60e3a2bfc5830afd37be17a807702dd30a6580920d2931308e2ee85db14fd2d066118dee965f2d045e982fb171929ae5c48c1f05f62f3a531ca5b167e0c0c5ce4a5b86020bf45964a4b96820c0417e8b2e949329245258a5b060629aa524ca4914b20bec5314b45968a30a2b46cfbd17112e6e59e8303173540261769008ad1701f4124554189a25502b44d2211c5d5a1eb438e390796361ab43c3d3078a3612085c17508ce042ab42c3e50a0a0e8420b5683803a0e62b40c0c70d5d59fe02580feabf30f14afc4413a16e104ab3ec73525fa00441c3526d89221982804d00903120b82252c18b094a050a601c1bf26312cae17e8301165513de27b926d01512c961808b2493df2db45dc82fb180527064e089ab13dd59ee2ef8236acf3176c53656778bb61f6ab3ad1f5266958fe1d48fa0ac37476c1b652898946586a880c01b2201408631c928885d301a4033806505ca0ba43458621096537e6074963e9b473ef48108fb891bf368c6fc48c58c6a412a460c8df118a12e446048df897a130c46f4e039c064dbab39c06300ce19ec33f8250ace30bacabd51538bc6454a813d027093d537e30d861f0b290f7e03683dea2ab45542e94df58546537a6cecd9d1be9151e6ba85471b0159be04a801700ad59b627c84cd096559ae1818b4cacd305340cf56678ee60e22877c2eb05c9200640090ef2579599614d8248acc74bec15953a98b62072c9d490a2acc30bb411e826f05ce0624054565f8cea58de2d89636acbb00ac09e8f8eacb714ac01382190556469c8a29009080604f41e1538b8bca0dac9c5565984320bb498c965784a202ec03e5655898a1f6ab29c3d32bc5590e11e908ea9b7536c57752f1a5e218242a7545f8bb63c620d6c1a5035a0aba898c63b1be2505a699c9c7162207245204d31809a44c41b94ced99da517c54d4d278c120aba4c4d64308e61a0c33c8d27088634c469b8d5b1abe04548268d330a4235a4ad881750a0a1b7c3808eb30292262269bc62f0c5a170a698c4730d0619e431686311a6e41342908c389a4f349c6984d438c5e00fc0ed81b103b21a14340875b2226093a69ec76f0f5134c631686311871349e23986830cf213f42908d271a62444469a4d31818241d43ad80571a8634840168115015a054ca538d309a4f13f4b21862f0c5a00d469e875b0b86356c6938115015a054ca538d329a7b18bc31685c31a7958ee2ee963a8f8b1f142a55651834a593e12c81eaac9b0604aaf564b8a4a4962b24c6830cf2591e0c8851aac8b18ec857508d80824232b21ca190c5a33843178c998b62335a4c4c63113122c140748c98ac8314c42e854dd839654ba853c64529b908068538200a8170bec7dc831b0412502ab1fc4c9205958f631882f522dd44de1519136ac77073478c5535aa6a3e6a8e8d1d126f558e610a9008a247006c891563783963c62b1ac5e50ac558ce181863b0b56570492990a2a6fb0d7426385db0b5e4df2b18c40908024622abac18b2ae957060f195c098fb13542688c7cac5f00a4010801b05de3282a43c6350bba521ab16c631099e1a32a53c0c702ea529ab15c4cd09aa0502b13c6870d16093aacec03b2b3950860258458a03b3ea4213901c9cf70c0c15282ca9b2f50841734c23984639ec6cb4709845602bc38454eb8e660a2a6cac4d708bd308e0a98d96973f054c0a58d949683308c5cf830316814e4e32281e32b714b8e1fc8396a07b3ee417d903c9cff39fc7728f3103f23c0a73fce7f03fe07ec7784e7f9d9e07f4762469189ba3f1c81194eb0d21381e1af933a9c074b8c94e4dab98124e4c6714d9b9b36053c0a58daa9b37366c0a98e7e9beb37d46c14e01803a) (q (ReplayFast.packedGroup 6 0x165639a820d80be0184b578d78825b16e4b488d6f030644546c1846d012215dc90f8013a322004c1c740e1a22a360cb488d6f012201744028d7b0b7203846c583f12ab103860708d7f003e20146bd820d001e1c2c6c78123222a360c0138019025a0fac6c285cd0ed504b60708d7f003e20146bd820d001e16e440080a92d2235bc0bd805d009e024406286cb0dd20c54163812d092a43fa070c8051af603846bb96911ade0adc2ca48058e16363c0708d772d2235bc0bd805d222a360c04880c5003e003c13883bd100202a40618d8707ca35f4aac86af1b160adcb368d7e90031c2c6c796911ade05ec02e91151b06013c04883e1080610241fe86d31b0a362c6c38779067e11b4b5183868ed70c54a5593428b2b08342dc916b222a360c00f800f07c20f9405480c11b0d08362dc870b1b1e03846bb96911ade05ec88a8d830122031400780a704fa09dc6bf8d79056e0b24106916b025a0fc424a85948e1703846bb96911ade05ec02e91151b060fcc7f18801014e44546c180e11aee15dcb488d6f02f60314007826b04de35e46bf81ab2d560b2415b876b08ce20148018d8b1b121c2c99186e91b0e4cb40964801a22a360c0708d770aee5a446b780c5003e003c8ab80ab264616e42c080a91b0e35ec15b83fb07ee35fc6be8d8b1b0a0c8c8858800a2af44546c183f301c235dcb488d6f02f601748ab8fe39fc635ea8abd6911ade03846bb90031afa0adc6bf800f22ad400e88a92151b05160688a8d832d2235bc062801f001e02ac99180a91b0e0fec1fb8d8b20063612070c0e1058300940f940e1804a41b46bf80e11b1a16042c382c0a42b0fcc8b5d6911ade01740bd80c501221aba160d1151b06363c1f996911ade05ec02e804f012203140138025066a35ec2dc81ef2bfa1b2c0538d790dd20b2409684950581165627d8d8a81c35a4488a81230b42038413d86c881c3567ca6f85950c3a03828abc3230625445601380192d29405e04d83909d0b03047008d8707ce362a390d6911ade007c0079157018635fc87182b71aed1bbe3878e84866b09b4364420d8dde0cd439086eb0e1a06ac15b820d03d20a1488a4fe38b7215dc96a92148e231c446bd41ed801e07f40f64fdb892a13ea1dec01f001e02ac99180a907fa361a048c255004a07bc6bb825f1af209946bf8fe305ba3f6c1338d8f001e02446c5916b086e13ea048cd7704be35e41338d8f0b9a36141328d7f1fc60b746b882c7012203140138497257a1bc43c183bd067e52546c14fe39aee09646bd800f003e09547ed82651afe02a412f8d79004a405c149830a9fb735dc1328d7f04aa003c18a82671b1e100c6c284071b060cfc2048d8b04be35e41328d7f0122031416382dd1ae2125c95e86f10f060ef23ddc1751ae51dae133846d0aee4aea351c407001e09c4b5480171fc913ae232805100c205e41f385052646003c12c86a30da648d439a81490f7613ac6b8436784b202cc0d281eb0e16417c3b583671b160f9c95c8061051d0d9e20391471fe644fc1c885851b0a360419c83671b191c46061800f2cde424c6c78057003a45ec6c091111aea5a7c6bb81a50e223f6c6c147119ae61f646c581790e225a446b7846d1fc51c4638892c91b121c4c08b87791ade11b4b47569f818650b2849c2712125486e0fc91111ae94176131820e9fe34bf41c34e01a27a00747008d8d1fbe22ae00e8fe51af658646b980b3069e361403083471b02009c0078d872d0e0f8c68d8d890a0a0e9c20888ab0f165a7c3e14e01a27a0d3c1a38d811c025a1c6c383a91869380689e80c11c011b96007825504ba07b6b548d7a82e307ec0fe8d75222635ea085d05f1d09003e00796111b0e025c6be811f1b1245e41d38d80801f58446c3800f07c636140858ff31b05003eb088d8702e235cc0078d7f031a06240c88d6f2436362c68d8d8908ca0424b5886e4801f58446c3932320ba5ad46b98ff11aee01440b8826501261c0c0078d6f031e362c28181a1012e028c18b8319053635ea007cff11aee0144b088d8726465ad40b882650d9a1c3415b81ed001e1abab5ac10b1b0602940308d85069e0e42b58c79510194c8e05a8d72a0bb15ac0858d83014a0e5a085c10b1ade045c82e514f8736453a82ed6111b0e042c6b78d73031e362c2818d890a320e842318c4a8217347c6b996111b0e02d482e8ff11aee042c99196b0ad67047c6c456b1856e35fab57c5cd1b094c8e0b8818d031206446b7921b2646362a7f8c0a303de006c04b8056836f06dc6bc80290042098c6c796af1fe2362c2368d830b264b02b57c257017e35ea91dc18d021d4176b4287950dc91bf61f1833d07750e2e15b905d0e261de4233838a84e715ac1398d7900be09b46bd827b1b1e013c12a923b0f861ee437e85ef014e028c3478d8b09f213f46b98319034144ae0c0804f056e0024366908b0e1a003c0f640098012002c89556ad84f213846bb56ab84aa09b41378d771afe06ac15b92bb83da1c3c95d40db821e036406d41f183e200a404d8398acdb0c8c9b6561388da5a728b5c1910b9a59b427d4fe3a09a3604060805720ea3f8c6ba8d8303f25a3c6be8d7b0eea45ac80096131afd3f8e01f8d7503f235ec05f8d7303f6363400e8fe31fb6361a7f1cfe3051d55863c7878b0dbe55827f1c3e300c202d48bc80571b02) (ReplayFast.packedGroup 6 0x88c16083671ae90b0601f90cc841b05c46c786a31af602146c685931aee07f412c856b032a16e46b996911ade05d4742930c832b05c46c786a31af6101c0428d8d2cde35cc00780a904aa09ec13b827d1aee35e46bf81fd035606542b581eb03e31c34399880a832b35cc0b88d8f04fa35fc0bb82771af2017c3518d7b010a363413d8d7703fa014412a85b925c6361c405872f0f860f8c6c2834f258105c60428d8d02e215b46c1856f1aee15ac0ca809903e106560428d8d02e215ac2b68d830ade35dc02b92132d0505c60428d8d02e206546c3904d1a3636241068d77058235d40fd8da6858306547ea420d841a07dc6bc80851b1a4d649aa8d7b049235d40ff8225136d08360b88d8307e602146c681951b0e41346c0839f06760e243b980530bce35cc004800f0b3208340878d6f214a57f482b81751af635e46bf85b9256508362f3808502e216640ca8d87209a1594afe820c84db0974366420d810a36340ca8d87209a151c6ba81711b060fcc6c0839f06760e243b89081018235e4b4c81a704da0a64111905c832b347c0ca88f302e2360c0428d8d07464c8c1f980532cde35ccb42878f0f2a1dcc1c4838d067e118c2338d851b1635bc10684010dca1b4a0cac1711b0602142f38599010a36340ca8d7b051f02fca164171810a3634147809b07f20ffc6c38d85058235ec0b8911322f2360491085650a8e0ea46194171851e02146c682c11af60c8c0b892131aed0c8e51783ff1b0a0fe46c3809b010a363488991790a8e48842b28a0685830a3c1ff8d8500c235cc2028d8b02f20fe46c3850326460f8404d825d0582210c359917924410b0604d80851b1a07fc83a8d74851f02146c6966f00120a3c1608d7b03fa07fc6bb8d75007e06bc015834706a65812160c28f010a3634b37800f017e438c0b88d76851f59bc007828f1aee0b046bd80bf21c50b061478d772d360c8cb3786e51ae60b048368d7e85830fd4347880b0bde1dfc397428facde1b946b98e011b1605e41608d7f077a35ec2dc828f10150ef67008d8b058235fc347966f0dca003c05f90e51af241fc389875d0be10b061fa80851b1a59bc6b9800f0a3e35ec13796a8851f0144b3780090e661cbc3868e9303d64b2c6c281a31aea0d3c01f802a821b09641f283a30ae2105c3c787730e1a4522042c085051e363c0868d8311564d02086c2c11af65864b488d6f010a361c6b993231a3e0f940ba83a108ce0434006967c851f0b046bd9619010a361c9918d732d2235bc0ba804f07d20a3c6c18d1b1b125a142339560821b0e84086428f864635f41c78d77051e0b046bd80851b0e5a446b78d7309d65aca1c7c58d066b484c1cb42c1acde0cd46c782c11af90cd60428d871ae6003c35182731b061e446c242c1acde45ec6c096911ade047c6c482c108ce11946c183239c02362a160c0851b0e36241d38d730a0a0fa499196911ade05d462585191c02360c3c8833b1fe2361420086e4810b1c4404280c124550216b0c85b90b4202146c796911ade35cc3ec8d8b07ea05d46c18fdf08da006c02092fd1b025a3c19d8d772d260e3a139c40304e25aa2106cd73001e05e40b98d8b1ae21004b538910825b35cc28296a0821b05d42338ff082170f941cd90d881c335cc1f284091b165a8c2818416818b360c6bb825900a64c8c1f08009001e13846c78403081236146c58061067e5a8c2db86cd0ee6584c1c340918a56159a042c0c11b1a35f40428d7b01223f7c08f9179003a362408a8d81268235bc6c1839d08ce27e2048c3fd001e024490d8d76812309ec2c392b0810b030c1fe841c8027030c8494009804e44546c180e11ae200241f083f107d6362c6c284a9078500266b980850026363c10680091b1604b416096911ade024406281750e69004e0048d8b010a04b416096911ade0244062801f001e004c6bd8d7302ea5aa42008d8500c21cd2009d1151b0609cc6bb85770012362c042812d05825a446b78091243e1eec0094085858209cc6bb91151b065a446b780910646021419a8d8f0aee44ac6bf826f04ea35ec6bc921f2d5a41fc6c387130ef248dcb478d8509ea3602042c0a7058209cc6bb80091b1644546c196911ade031404293230b72361c6bd872104e209ac0868d8f1af21b8c2bb810a866b0b041398d772d2235bc04880c504fa09dc6bf8d7903020adc8784323858209cc6bb80091b1603846b896911ade024406284a91b0a018419183351b1e09f46bf818121b90cd60708d710012362c2548d85092a0b041398d77222a360c2bb90e68647029c16080091b165a446b780c5010a4c8c2dc8d871af61c8408686dd0f020c8a160d6911ade35f488a8d8308ce5aca139c6c9058209b46bd85b92d2235bc13c8d7f030209ca191c0e11ae244546c184950952201c6c2412d803e003c055932301520fec6c34009804a00246bb906d1afe00246bb83351af616e4b488d6f030600940f9827303dd0026b488d6f00120adc1918d7e801304b46bd91151b060ef46c785770b2a5a446b7818308da024406285810012422a191c12d1af644546c183bd1b1e15dc2ca8d7d06464d322cad1151b065a446b780c504d609bc6bc8d7f056e1bbc88e43bd825a35ecb488d6f030644546c1846d0122031413883bd0b2904b6b488d6f030644546c1846d012203142dc812d1b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x46b418182a508e64e546ff927d030600d4063911e844f2f24106843b170234240a48619054a0c0c11391ad08e646dc6ff93950fe6041408184e50e761d4458695d72b86427409580352635089e1068619044e0b4e23991ac844f083430c84d71a122e048db87f30ea20a2a106cb811a1218cc30d861919a2089c26881ed041a2ecc152830306460b4c3f19309102a205c39d87490576283c57c81fb21390b4e18182a50c66186426c8465095e0af409187470ea20b4a191c303236e4e543f984d90ea212bc09182d3ab862be2106c6190c3634245c08cd1044e07b423c91b70fe23f1c10682d30fc5083668486190c362e0411381ed09b20834169c3031791083611384d10c3212bc0918d0919a2186c5c0820d03da0c8c192861705a62eac26385e1277656da169c4792662179c8db87f30ea20a9416982090d510c8e2688ca9178e57cca0991b7272a1fcc26c8751095e048cae18b10844f33441068d090c36089c6548ce7282613948db93952be60bbc1b34227864a33445c08d090c92185c11385e50ac615840df835706462be461c92f2864711e4adb92f32875089e1918cd11702342430d83e7236e1fcc39d8417084e0e3454b84e50976482c1138a5e871b34245c0832307ce46dc3f9873b082e3344a448427236e1fcc3d78b0d2876139424c838d1745105e540948915f10f9e1918cd117023424335862508f231b454090250bbe2be41decff729110c8e668832319a234248db87f30fe21ebc7e38a0f1436109c25d84e509324bd41c6c3b70717179c8e0432599a22e04684838d07160c9450d86190c3607b42688325071a34242d090a30fe61d445c0828b13d10c9630c861b1a122e04668838d07160c940f684d10b42428c3f9875105162f220f6c2ef03d90e2e24a84f107150e363248c388717168485187f10f42162c324863309260e2a192c3251a12168485187f30e762e0454b948916190c9668485a121461fc43d0861b0c32162c6688b810c9218cc17a832503da13c461c849319d60e2e21584e5272a11c415b8f1486cf32a4a848ce6864b34242d090a30fe21d147e387f30f3233441068b810c6618645e482a5060609cc92b930908da1364272832519ce13442578b110246204a192c2f50b12192430785e509263e147af830d064a1a342688c7d194a52f4629420d8c6608343f986510b620d9c50b43898166416a1b3c6330ca60c8e23c8a0e84e70af423287e2841b2e04684866b02921894319875104e632b410682a506060c8c23c8427236e495c9ca93310fd21fc4082810309ca149c3a282bb04ce0d4e73d87e5041e1bb40954323970234241068303054a32b43a881490c320c8c66284d10fca048c257835309b239f21a9c80f019a419a191c66b0c4a0d4a106cd0904e632b43cc866b0c4a0c8c1068cc506a712ecb3b8c76841b1e641918d090c3611e421391b7041a2a5c52f84e50976089e17791be841b11e43cc82271a12186c17a820d17550c8e30d86190646089c53c82f503da2eaa191ca8d17760bd40f6427384e62e0439d941915d90a2e3f283030246470c9ca42738f3209cc2d88a17044e283a139c7992c762c141138af884db0c04580422788f207c2106d5d50432179c17082f9266107c62138363098e111a0f6d1bb2a4e55d4a5741eb8b5e154a0efc19109f106de2f182190ba90686177863122dd065633686292a5505c6059826c825b0bcc199410d87ce02c41e3849702561bc437087830d860ee400380708217042c78e82291dad042e11582271d99038633e957881b706240b240c58bee100c2ea4085813207ba007c2b703d100360d79150801306842b5800d001208346bd4009801a06842b581951b0605c46c780851b1a59bc004800f018a361c1fe904d0152360413d827704fa0e7c6bb8d791afe346c0fe8d8907165a72062c00d034215ac0ca8d8302e2363c0428d8d2cde003c1f283a3018a09ec054840301c236143c7833f2ccd00360428d8d013202fc6bd810d1aee00340ff9500801b06840b88d8f021a35dc2c8858f001e347400680db1add00360868d77010a363405f8d7b0182361c0ca8d8307460f9405581a10ad6014c6b9800902ea04b420b878f0f261e2c3b986b10712042c1c6880b001a0cfc6c08d7f0f86361402081b72ac504b60608d87013635cc00784fd0a0613e46c5410d832a360c0428d8d0182361c1d183e5017e35ec055809b013206842b5966f1ae607b412c812d021906860ca8d83010a3634b378d7303d635dc2b881a10132026c05580bf018207b46bd8d87021a09641f283a3025b04b474081de834306546c180851b1a07ac6bb857102e2363cb378d73001e03140d08d7a818b35dc0ca81711b1e59bc00781f101520ff40628d8683e302146c681fd032a360c2b881711b1e35cc13b827d1af235fc0f8907e841b06546c181711b1e02146c6966f1ae6003c0d0c01304e209cc14d8d870152361418b932307ca0e8c204833f1b160e240bc85030eea1c0c0d041eb82e252146c74195832a05c49168d8e832b02146c681711b1e1a8c6bd81950182361c2dc966f001215ac2c98d7704b207f410687330e6e1c343ca81eb034606946ba803f00560d1c1a78d811b0a0ea4afc420d841a35e40b88d8f0d4635ec0428d8d0b2635dc0fe82590ad606540608d870b7235ccb48828b1ade) (ReplayFast.packedGroup 6 0x25044a18958a17f14940e590be9a0350f4680516189ba136c6285157a4d6193a8a8c2eb05c13f267de8fc9279d393e0bc81831c9d02160428056a29f50bc4e691498392072c523512ba98e0c3288fc16502de1344ab2511d852e3caa88acd770561442e343867b0a4143c610c86a8894b00148f584a508b5399e23184651ccd438e2ee85db14f9437617a89a2a1b3085c0de50bf8b4e153a3c5c78b063942ae92f9266a1273f8c80f9392859b1d443d782cd0c161f82817d277205e3f8a3a7c2fb0e9e3f8a79dc057017e030479d508ba5023efa743c63b261d36ce312930297532c945d447bf8b5e176c3df4da59d0e36cc0a58da4a0f718dc2d58650a0733b8479681f91dfd40de2d793151b611b8e8a290cb0d51042631d82fb054a493415887390e861cec3a290870ffa1d8462d960d20720c7418d8259206e0334059810920f61b8a840c7390a363f1ca8c50038f6a1ecc3ac881b20050c3e345867f07f20c3a83fd0d70491419e0df92f8a0c72ebc2ed8bcca0bb17d48c45053824e53e484f4fcf8992049c214896282f705ec3804963abd658324a0c9431281041e063810682f71b7c0bd49439f9e250c4b15035a01e59fa4a1c3031285409617e866b10062d3484385ff2ae1400eac095709fef130c26589989fe302b40394fe385f658327ead3e716413f3e17e82fb12a13ede3f2814b0a151426284936e9f572edc4ab80e9158d29ae0748a6a9e3b18ec5b0426184ca09847774f1582965552766d25f05653a4617e93949beb267458b8cb5281e3442535c1991be9298e5318a6a8e1f5834165817b0e1e41fa742c38709653a0606e81449c0310ac272846e9bff0c0c34a4dc786061f8a6dfcb750c8e2e4a6dbc0f301f600aa68ec1731a3927e62ed89f8801f09940074db18982510a6d3c63f2855363e2d894dc8a2f133428b4d8d85e64e626b7c66b1add05f626491aa800705f400146fd878a1bf2546c4d31519167e308859e9b17030c21049118d3a24426c4c69d23e114d61f2914e843714d410d4d8788c64b3a6c2c14b2bcd005e01180169b0717848b04147830e051a05ec0bd1c913606269955c9aff19aca064d7d8c5246a2306c6290c191cc60ff87309af70bbcaca4d798c563a426bbc62927f535d626493ec9ae71324999430581660c126b8c4d52b1d35be31595028e5b17743964cd38bba4d8a622c4d727d5005e00b8c449833134460c4c578976334a629c4c9282131266248c5709be314a69ec5cf0baa101c9b24d1f83b2076c0d896269a3b02b4b34417b82f6588a68dc04f03021b42674c04706920dc2193c0af260d0c8619083270d19167e30b861f0b3d33268888f6a84f309e40fa4ca589860d8c24191d08f7f18943f391a10f9217ec95346e1890e1c443de87bf0f8e1fd49e692a689332024a2087b30dc2126263ed3a30ca931b626f95ae987f1d2415d4be989be2bb2284d1f90a112eee40190872c192ece32295c09757137cb3547ad8c924eac96b910525f118068d0864f0c021eb2586c303054a574a576c1991c052a36245845a95031a7426a82f324060d9a52fc48d2359286e26a852093f7038ca5b49f9898e50fa4fbc625270127a624291a2936f18bc7d5491189a6568a455c48526f9203e07495bc901733e409389a488430ff4210470983f21c22403c17902ee204211cc06d09963f3c11c4805838e072458b48018c4e18a461f47d98bbe59523ddc5d50b9e1eae13b85f68e3b017c38e47a99c9636c23c9c21f03791e46a1391fc85933bbc1648ef48f1f18a48dc478ba06a0aea3c1c63b0eff189485540918bc202423bcc1cb0a991dd633782a50fd11b1e3e990a686cb00cc1b286c700e1153631587ed0cee1f2c3a1854c8ee317740e687c70e761536693854c8ed7148c2fd92850ba11cde93591b68e6711f4988472f88ea07c2394c4d702de059417795968e4353dc621835f18e11c4e2638b4c8e23130ca37470d82ea067a385c2a326151bc62c39484870f04fc0a2818b0959037e06f8387140d12265708ad706c62b621c3c9f701be0d744fd40df81be27da047c69d255d022624487a90f561dbc3808387011e02240cf46ef87e2140423183871a7a1222376c2fb06062fa2372c3f707851b861e283c91f6d1b267599063222d1a8e0b5804302d1152e3f386010a951a3e17682192cb6057c9f945f18bc64f7a069c0d3028117be02190be8b3f45b41ca459b8b3e166c2f385a120a516e6a2485d48b6f16942d68a288b2b13bcaa045938396089415a458f8bc6086417682508b1b18ac7ec458186c64cea2a3c6011fa5149e17a8168844b49e42a7410b8216371c6db82251b7d147e63f85db19dd13ae66484df19d1138667594b319f1105e68184dd1a2d0f9e3458330871b53542e843678d3a0bcc1984343899203a496c844e864708c439482ae844f17942b3420d8bce1aa2081c32317020a8466886190c36089c177820d0876342433581490c4a18cc16991b70fe61fc439d87af0e8a1e8415f8367085613948d98471272a11bc08182f906860abc15882e3035200d407781230daa128403086a086cf186430d822703da33aa192c42b2a0d0c8e106861905a6334468486190c36089c0f68b0d09ca10ac17791b728e646fa113c20d170234243198619044e2eec19182d3236e1fcc39d909d16090c8e21d8149160a)) (q (ReplayFast.packedGroup 6 0x32742d58a0c996332c423e8ca2a6830664285491b9236177c4b2533b97d6093a999c6a727294cb61b591b0a617187cab38562a5a3176cae752bf899a1a32926c4cb18dd3406179949e99cf340467351a9824200f47ef51898926048288fc2f325a125ee25e897aa183011c0b750538c62188a7eac631085e188a7d9d5b510293b36506847d141d314627c818b0965312e12591a9049d30ee2da8c3a988f006403c911e987716bc5164c33a842116a5cac6350972137480a42398bbe08e25a7c4bf20a52cd684e920d21812b8627683bf09592b7617e933095af19ac8254ab3884e03a4766844894df0bb4ad948139f5e204a4e9c4dd26c229ba409cb53166a1fcc39d8c5f15c60a8415781cb13f9204615094909003038c6ca42cd8606568426e8127059a20523f5cbdf16991dd66288c468e1f0f042e746a7989213742728c4a84bf097c633453d86063f1c84387e309b214f4b06454189ba3eca29ec12326910b2e26e8e0284bf3ebc12f853d174e2d4c6348303166a4c243f984d90ea2583409193490a81097e7d7853d0c4a097c5d382cb13a631a41818b3526121fd426c8ae31026048c9a48c5518663e1c61a42cb85e6135c6308b4f15c20c0c40989fb2785097e29e84d702921bb462f8b350fe61fc43a88745174e2d4c31d82a52c1a0b2c15e82bb0246097c387927126120fd45f296450d6a02cc353470f8c762b9c987963b01c6149c539454192d2049c62a412d8d3a04b229ecc67188614f45d38c6918be2d4c15283030eea3f5491289690b621504074927708f2493439c8745210e1c3a3bacba70a7a31a45a982a50c6a25a457180e9261d150e34e83368a7b310c5d38c6918be2acc29e85431faa489498585418b620c0c15286350ca6495c3f987f10ea21d142a0870f8e1e316a2a1c4d118d2200498583030c6a4a944fc88110fe61fc426c87510e8a1f9473d8123095e10943ba852515ae363ca0f87eb18b514f65d38c6915660a9462f863510024b3c2a18c55085212ec985853c8a872e9c6348ab3054a18d42a18add186627da56ec4bb08824c3c56e4ab398be2e9c4e9cc691566363c4e9454396a618ec2a1864e950349d45408d8896ab36a43f94b358ca2428c31d8b548a871fd43f98801259e30cc3ed854318763e1c615453f8a7e317a592c5f30bea02a2376cb25166a2c943768b94975317cc95f83ff23112c965d482fb164a2d52991c62724b105660ac849ea60725a42658c349ea73eec22d496792ce132c2628c3092cf259c261896498674c0c6178c329b9f04c4ad64dcba646373c1e383c51b95373e7a983d31b9d4c8e6e88f6507963d5292ed46924b948e60c481689ae3135c6b88a5f01f2123490185210a36011c0029238a417597c3bc407b817601ea38cc1c926b60a143e7871924154c6e84491a6985f176c61a45438976131c617453f8bba59e229ec53f0a7a150c3064ca5a48617f4a3847cd898e0d8c65285fb0bfa1f3499d49f993f24dea797c1cb0a4a0a843568f2ea62b1244896530d84121742985c47918994c1e0358164a607176c62f521585da485297ec21928d606da97ac5c705c94b6617795d12a4d4b3e3358c6898a311e462852cb85de4b6a964c96d2be200aa106c20904194b06a6589fca57b178c3464fd78cda3f5a0c0c46d03011e3e213878ea5771a7419852b3837e4bca958c4d927494a067af8eff0aee3dda93ec5db1f0d49ae34e82f3066d499e074938ea39b178c2e84f93899e47327c5c49507853c2e2f2963c8ae33e4c78585711f15497e17d95891f7148e60b4923902c93e1e33695aa9cd73e1c7354e8785423a1a929c2f50bca54e2652c5db19491ade23c86b7243f132490f453f8a7e490a7fcc5db0a4a3fe291bc2fb063948d6aed8e62a4431924332521f88f23ea2734cf871cd1486e310896d02db087c173404b809605b290ac219238a0b9430f819120ee469a7e2c42f1f89484e31182df037109de2e785d504ee06e28eacba7081e2eba6bbcd770562181430591d4a417169c7da520389ae11828fcc52f035e158a8f8c2fb2b82494c83d4d33807a015a676cced1a65053e8f8814f029a38128f8c009029636ba244c48915f60d745774003829a000a6e0cfaf1ab502de8f88dd1016e37028f8c0af01623caa8f5cdd702a63aba0f7d695003607ba7d7cfaf202f547c62f85b514513ebe6339625146107be0f780a707213e7e0208057068e405a605c39f2c7d30067cf8fa707363eba5eecbdd181611dc6004d9f80b601846cf51d1955e0a1461350b785da0b82208c285155901ce1f183c7082242dc03951bb8c9a46ea8e1c30317413e464cc94b313493e1e7c3846d08ca3e127c3cf8708ce3e424b6c43712d925de26a852692db10d401547efa1761fba146c319051925ae4b5897712da25bc6be51bf88f2120c50b51bb983a54446125105835e00fc88295fd0d52076a8dcc03f03b546ce295905d0f7546ae0db8403234d46a602281da980709fc601490f8986243a8d1d5a719692f66335866f17b1464667e8cd709be344a8c7c3831b39255e17882f521ba25844d28957279224f20d5c1ab04be083a8bbc51322df026c04b84f8a2db178c29c82170ba145ae176821921053fde31584c901d24c4a4accff712ea131464241818a6a463c8bb400f83020adc9a5800e9287026405392089283) (q (ReplayFast.packedGroup 6 0x3468c080d1031e12ba0c2d3f5030a3dfc1d08f7c830b0e741d38f82821b42242e2806720ad03360c28e5b1d1603340864f9d8272134421a83c109653c1e05393e0983753a4684456d8ade15b47834bcbaa2a34425c1cbcb18360bec5c14f998bf6412a2e5c099013617da2e2d0890b96171404f8ffc9f2b56740b74c3f8c821a4c61f8816981719aca6044eb89d653f2600cc011f2a54647ce83a11f3130066058c0098df31bc2ed85dd14e9302e6058f9b07463e5aa8cc3a7073a3e8aa8ac5db19253236b2b824a98e731cc6468cb698df2a0c2ef8c6e991b0d741b08c8c98e70d7c1b08c72a7ff13349ff55118cde2f5aa84c4fb0a31434618090d0a7e3189c9f850c79e860e8c7a34cf1a18e33c2742c3c11d093ff629b90571ffa17daa83c4f12a0d5326a6484aeaa0f13847b9550386c632faa80d0e31546177c64544eb89d633d426d8cdea9fb13ac68254f99cc23d1c15b8efca9bf01b4aa74e2d894e1eea500d6872d1238b24ffca23081e28224fac4590d0e159a483c9f513fe241caf78a00a9bb132c94554d59fe648b48e054cbabfa1bc435452218d364882a63c4d32009530e7b78f5907a6375a8b0c0912ac64512856c01d0729031606285d0a14b3fcc2c291c0a0db415c7f080c50a6e3ff282bc5d10ba601a48444e63a15a41b41994c49a14a415c19741819cc63dcc6e98f5f1ed606047ab46a78d4e31248b08c5ca76f0fec28d481990321a4a270d3b709c11f463e88796a97716ec94b54b3881e324a270ccd11a12139427053b7a96653bc27050ed832243b40ef534ba69654525d6cbad09962552901c0f924053efe4ce812719dd25c625f84bd12e12fee5f7836317f53c56ac68f15213d2d662ed89f68847121c28584231f7d252624293b6928b2d644a284bd129125465b684c912a12d8ea8d8b628a9719443f987f50f8e152a92ac06700c64952a5cc75b04a54996303844ca47312144fc5237833248da57bc4c30efd25ae33a896a95b735ec91c802a918349944604ad995b2121423f8af695b32b6c23c8ad8985b30b4243847f18ed30b6616847d186152be64f847f18852a2e54594891429527e3ad917b04a5525634f963c85ff24f425f8b0e820b0bfc08282bca923132c3c1506b8952062c8355473a8e64ab633f82ef1ae1480e26a82f502de01e452f848d255a480aa39c4d501f21234901836b2952015aa37c2091cf551ae0e59416a8d30a145495449a9122a1aa21c0fd01ea46c291cc135247244aa4d5c9ab1382072451c543f8246149a383c5df098e0d7465241d18e0e0742a1ec4c30f0550ee1ca835108b150ae246942aa3e3193412f47cd89061f3231bc63723e136fe31c8dbe9c0318fc70046e18b5e1b822a3c5f90a8d286e34e8a1aa62b135498a52fd85da4bf26cfc05d1b3d09ce31f8272885b033c216470984b21c222dcc5b90ba1152e313854aa48b19ac922526d8d3249b2a1bc0632cc11ede0bf87b68f5b16ec3d645478ce2151a174c2e92cb950be2f196588d5b18ac356403980c200e2937c66f24dd43ee2f0954882c7178c0b14eb5a50643ea650ceb51941328e7ac8f6307363dba193c05b064d1dd63ba847f090a328aa16c9eb0b622f329a5c4bb2695333e6678a32a8571a748268a1aa84f04e48f450f5832243d29f6ca090b563242766cecd1371326664c8a1893274fb44c9542199ba16ac50c4c6b8d3a14824b7cfa9131d25ae4b7896b099612fc635497b970e168c5c5493392f624d4263893292f713242658ae892d719cc4b7897b12d5507e6be8b08a8272d74265894ca823244c2d5899e96732ce44ed540f970e16c44ed540d944611f450c53d3996a11e466b53a79626120c57f524d8c7218ec5b84b398b562e2a4f7cbb713de0bf459c4f4585422cc2673c18920ed32c66638ce6821b3d1c7a28f4b1d1604346e44c75a13a505c5964b5b9962120ca1b4b2f949616ac4e74a4b94962cba4b9c97316b52d96a0993d289d713ac26e93a696b749344bf4aa194fe130c5504af9a98653f457c4a0596c2131c5b6497997ee0bec5d8495d92ba2d6c2638b6492bb130c2608b569297252c26284cb16b5256e4ad8987098e25e24adc4c9099631d2487c95d0992131c4ad4909921e2814262890892e71324263897292972514261894aa1a343445ab84cb128d434626484c71289242e48584c921a1445615080e906c6445299dd33b04954fee26480e924c1204e3268812a7e711f462653ed897e33ba9f5d3eb12ea12f44ca53eb899612fc63f480b90162f5a5acc4cb097e2d624c9c993097a25ca9f3c6350d254f3697989daa2171a248859547230932969dd8ca4a793131c5af53c38e721d148094b6396c612f45ab53bb8c06111a9d2c9cf0d253a162668e84993711fc2428c9a87133ef43fe87671f920fd49ed951302f20e229d1c2f5136d4e667d582b4a727284c2d58cba808b0114024816ea70314a496b8347292d2b765638b2315ba2b4a35dc4c30d76369a9becbf50bbe29a280cc4d50d3a40629bdc96d09594d962f29004a6c74d8ca5c8caca6c71304a5d535b9f76283a9a5c4c718fd46fe8108af29217280c265890aa1a3131c4844ecd8b562aa2667c5ab1a2d32ae04c90d0942f46fc7664a0f9b6e4d421c6c1f70719283650b8a0d08fa283a50bc48308f2333c2d58a16941f32ac2d58a0e941b) (ReplayFast.packedGroup 6 0x298413bce7b101656ca121c277090e52c20a8cc2d0bbe4602068c2190b7100b6016809102a20b64ad180d10c9a11ccac48c390eea4c2426c951c81a300b4239809102a24a0c1b4824323a6034410b8db6848700b4048815105b24adc32682c5012256241b4852b27160c3494185c12b5a3d0c066935b09e210647a58f4707421a9a066c21722da45142f983c2805b00b4326815101220b6418683572506568c70780cd058a193c3f98799055a3d24249804104850ab648789ef1f5236aa121d00f23360dbc4b68e84828b36ac37683831495033670795a30c9a193c3fc877b0fe61d4495b94cb058a00b4267842f0122054416c80cd061a0d5c8bd917901a2025c10494c902460514167845113d505163768b83076a103c72d8c9481a31d6c8bd8248819b054404883690a564e2c94180cd004a4d6a066c64d02a24adc2e090a51c1e532c162802d099e10bc04883690a564e2c16c830d0bc24a0c015821722da43646468583053e19fc24691d30a36038c06884d924fe48d42cd8abe805b02440a882d92b0a1934186822306ae4adc29595a30c5e383c066919b201e0ab40a294fd069a162c2c182c523821adc4b5834909ea57d48ee95631e96372477a8f471d163d3c8d0802d02fe01441ea826712a5033604883690dc602441b4852b02a24e2c32682d9061a085c06684a309e20b147a48f731b562e0c26d84df18222dec5e240cd8122054416c95a30c9a12d4104845508ae0da4295938b2506085c0158fbb0bc24adc317869f083226dc12185c5058a03348e083c301b3026c8bc40cd89e20c342e6857f1d0203645a0894101991716186864d072638b405281430b8a36644ab44b582a2085c295938b01220da4251d28326b50bde345825285b350bc023858e84ef2c1423f8ade84534b3c4b390a882a3024495b822902a2403c81a919b253209dc32682c50bc214ac94195a30c5e45e4020809912da558c8b0870f0b06484c25a84b31682128c4d24151a56e532c13b82970c9a0b14048852b25060da448391792a4a11440a8847323a636dc3c9958882a308a4048864d22f2025c13b84cf085e0dac2f081510d3e5324b1682f705b256d4354490781220dac1b49299052e1934162852b2506568ca9589071db2289423f89b10f264d6a4d8c30d2b1255ac4d84ed98c9a568ca958907058a054420c890913fe355c85444519db23bd40fc8f2484ef08a495b82972996193416280912506568cade91790082026c25391c1228a542434f845120723f0495b91c10b061784048852b0c5e56d417b827708a61a32adac09106d24adc29592830c5e52ac3c98fbb0afd11468bc80990082124c2c1862f06d211442bf94ab0371542604891790136025c82695b508e65422aded52b14664fac4fb55b581220d5cad186550fe61fd43cc8a4902a3568c32686550fe61d4439d82c5012214ac941836906d612349ad81510f270aa43c94a1f94163e1c50f53bb838e44c2512c64d1212241c4fb848714490d0e22793351f5626541a18b0e94931894524958f18e23e1c6534a49a66a29224a2c94524ee0bfa8c0ca9f090e29c26acc5df190a25d46298af2901f290c4078924949331fc62a8707153108be9dd87da84534adc32685c082a30c3404892992b4635647708dd31e9229244a09181045208bc0368af521522d845d8927702a24672ad9d19d05a20a9455e50d9a9964362ad6c5851fba47024f9c07700f22c9438744a389b2128c1c5915893db1ff43b387f30ea2277c4f6940b13e51e4e95b94cb0f250d36325834cab571a7495f50e3890a4cd25d6c5db0bba293a4c9d0a30fe218d433589932a021dfa4c9c993175a25cc29e9412936b438c4da528b8c6a19ac851877f0fe626d494585db1359568e2d092b6a30329244a08e5b0bbe4602acfc4cd095d26d64da85df140d56266d5847f0dd92986ac48a608823104451854fd8bc214aca7e559780ce018c04a809f2cc910462088c24ab2b40240a0558f98e2177c54355898bbe2ebaaacd5591451560eab28b86ab0308241db9144aaf3295c2ef8b5eaae307e415d4cd983924fc265bccd9196d559e2ed8c709ff30d8c7fc55658bb62d7aab0c1990e9d55662ed8a08aa9f134cac155498bc207cca6591f8aa5726e42ef8a0893cb193c8d087f30cde180c3cc844713c9549e7dd9350aa3716846c15503a7ea2ab29e3c219278d53f61a6856683bf077caa243118c2e1864a7e8310a1ab189c86a4df3aa06324a6cdcd9b1be60022a8cc217191917be2f78520aa2b17442e9853707854fd62ef8c92808750bc021858e887333f42ed8c84869b0d3421c515d98464fd2188c31122ba12ba387d05700ce4224387802aa95f4f04a5754fd84fa09d42e854e98bf64fc22bdc5250af5530620487baa88b2d9c2638b5c9737176c33b4b8397062cac5cd53f5991e177c5534a658bb6177453253e18c4e592a9e3c2e70312034a9a3c81d245d463e17e8301166116061b193c70b014346263944492b71654054431385c20c4c0c4c2e103120b9a35bc94113de36ac35b8b44921f256c868890e87270ddc1c985ce96f70bec5bd5181abde396a82ec45b0c324d1a4c2c4771309412e2ee8a9e821b14e4086430f861e0e5a300c5f90c013ff6298905d2452175272dce5b06060c045cb4e5b964e0bf459b45c592821bb46d5918f1495)))) (q (q (ReplayFast.packedGroup 6 0xbbc09c8f9d00963e3c90d85952255035610a8af315fe131c65240cd805a0ab4a3982430c76568c16986510fe61cec3a887af291203348c082e8819b4adc32680910b8214acad6841906d60da494185e109ae18bc17a815f1e1603342dc869f1f762f9c01582090426363422b80d5025e02a429386230afe102c0918103076e306c8ce849d17850ba654f8a7d153252845ca8aae85a700b4156842f05a6193401682ad28e64adc94185e1048618ecad1864f0dda1fec3e082e91e16170434f8d8d01f20bd426b911f0a4e306409b89f3164a45b2174ca710d6e2a7a156c2ad059f00b417a85e5293e0242156c091055a403c8cd804122f255b48b042ad8c9a00b4110809106ae090cad18fc1055a18ec32786ed0fe61e64543933515310ab617784d11f3a04e4ad28168844314ac95b80912506178431784d52032088423985c1201e466c020904d0eb645e4ab1802b22c2026429091c1069619fc2c1921302d509dea39802c848718ec01695a30c9a178413b82cf28e61944a4a802d28e6085412182ac859f193413b863b2b460ba457f86510fe61e6457282e915f202441ab85e1005a111c30182cf05d22be4ad1821521510ba6326802d15b2135404885e104420b3e17a949e84430b1495b94cb01220a5c807919b2072010408d91791f2a458404c82ef044109de2f0802d0c5e406412195a30c7600b42f0862f2032194413b82ad96261fec3e087f90ef61fcc3c292b70c9a17042b5809106ae568c5798b2315c6130c2078711075e2e541eb84df21cd09dead1863b0bc219443f88fc70c5e4064589821502be2c8c56382299bfe2c2210aca430bbe2bca0a8c0e924c64ddc327407b81d253ecae3402d805a01ec0a88b53129e25245b44151957a00b631d809100f60d5cad186510fe61fec39d87510f321f04016897d02a20b6410a8fc107aa3eac1148fa92b8e263a114cc711886260c6608fb71959085603d802d12fa568c31d86510ff21dec3f987990f0a193495b85c10ad602441ab8ae516262b8c4e4893d15e62bfc211840f243e113c99a8153075e439c1ec415180f600b44be95a30c7619443f987990e7602441ab81511f8208541678ca5289105463268ae50b3500b6ad1863b0ca21fcc3a8809100f61784295802d0c5e054411482f105b256ac2dc820907aa09dc7d5422982a2568c31d86510fe61cec03d821529122a1cae38924842b284cae3891282a318ec2f0807b005a18bc0a882f12b562b6404882d900f624ccad1863b0ca21fcc3cc835706862bfa0a8c07b2b4619443f98ad90f322b8c5798a430e0e2bfa03dc4b502a22d2cad1863b0ca21fcc0a8807b0bca00b4178864d25ee0dac64684b5055a06e624393f282a305445af81512b4619543f9807b0bca00b432692f7096a06e410a862512b236a416c8bae842b568c32a87f30cea1fc47e387510bca0bc432692f706d63234033820906d2325473d8baf2956085463d8695064a0be41748c7e8373054425a8c8482a3568c32a87f30ea201ec2f2802d05e2193497b836b191a06e40a884b506522e04104894f16a608642118b31054608a484542ad8ea20ab2194d5a30caa1fcc3a8807b0bca00b4178864d25ee0dac646820906ae12d4156832904322e9c73d8c68865319543fc877b081e0ed2156c20904322f2473d8d0883732af403d95a30c7619443f98751005a0bc42f2852b01224e2c16c8c8d158e082473d8b2282a305444fe848713b601ec4e481510bca12d401681b90526568c31d86510ff61f043f9873b24ee282420c862f122627f44ff850b0122054c7248de508aa37420dcd5a30c7619444e4807b02a2179401682f1049608243f9873b24ee06e4504422982960b420dcc7fb0f821fcc3a8891313fa142c98c814b2b6627aa0a8c4b5144501ee25a807b2b4605442438b53090e259c96786250c761e0c328891b0fe629c43ec8c2c82a312d42c5807b2b46090c5c084730c7619443f9873b29121a9c405407b855a295cad184b5037208a431d864f0fe61cec156858b0b8a054403d84190e1e256453e892525d649dc207842302a6348a0dcd5a30c76193c3f9873b0b8a49dc07185d90ff61f043f9873b0b1617140a884b5005a18bc32686e321c214ac04892b72ade474c1b585c1094e45142e785832b6a06e422983292a0d0ab6ad185c50b161bb425a957905591bb631d94052911171625a859a88ab115419442ad8caa411437641518b1612d4ad185c502a21dd4156880b27762d2a405c80b090e4b3c4b387831499202e48f8a5314f2132c31d93050f06038c33691d3152d0ab620c86550fe61cec3768959153e29c453e90a9081e359a0a8c4b502a2162c32692b70b8202441b594cb0b8a568c32a903900ae04643f9809b23a61d4425391c1228a56d410482ac8eeb090c2cd45c5896a10642c595a308e619543f987fb0e761f042e286e30dda1c3c4ac8a7114fa103c23990a9023e355a387c4b5153d1bb60e39489129635e2371c473096a1a9cabc948914e21ade53e87111526137c55746a7aaf2522454f45c588e6166e31295a30caa1fcc2cd89390f0a08a40488357162624f45218af3081e0f7a2cdc671162624f452187d915e5162ead184b52a5624244fb8a32896b00b4b04809087ab4c3c98282a316610d3632887f30e7625143bf42cfab1e356440742adaaf2) (ReplayFast.packedGroup 6 0x5564a3595648b8b18d4335802d19061e4c3bf802d08720b640218f93198e4c242e291588f27320c31a866b0efe10e44ce8c5319691c3e26589128dc71a7411480cd05e200b43c986e309a62444b07848d09b24c2417c850b06611b8e3ec870f0dc6202e6c78bae8fb3428c3f9873b12e627dc83191a313391b8eaac86e28f271e4c06642e985d24c123c9d42f0076163a387c5db0dc758dc48589f68c2b18ec5b6422984522c8a223c099088d151eaba84f8896b559473d9062888f43a41994229805a19349038af3019a178c30a8447096a151c31884d72c7a59cc371832104521bb610c92fd21de29bc2018dce8dc74c64114d0a30fe23f1c5898ac704522af230ac0cd088e12d4a9886110c2a178c6c6927504ea0a4418a823d0ba2179c3a686a7957a0c0c563423d85221354178823d2b3605ac8c98367023a31ac8838d88862b178c10c91a720122c940624275aa62178c26a82f124d604b498c824b04ea464c18a91a52c9112d625a8af312722d622e2c2f90bce29ba2cdcaf30a8f2c4c3e68afe896b12d422ac63108a912d64998b5915e511562f194c6888f00b458b44238a8e53a43bf440b95e20d8c57e40cd805a405c066434daa0a344a066c34d005a18942058423136a1a9c33590a30fe6033433589b3135a50f44d44423805a0d34205842322ba4524223963b1645111e2a38aa10a9a291a211c02d069a102c223948715e618d420590a30fe61cec21187c7290e19aca878af715bd111e016834d0816428c3f9873b084619ac223920b1475111e016834d0816428c3f9873b084618d43358af719da3c64520440b88161714353440b8e1e428c3f9873b0816166c53d440ba1461fcc39d86350cd6102c2ef8af719da2c44a0b8b7c88172a6c26186e2869b102c01684470d4e1e4cb0789b5209a0d32223c455142a26f45168a0b13be27341b1844724f24bb222ac9b50cd6428c3f98455096a521c4e444b5935a269c4d784c7289d11565038a11098e4a2a205c45510164524376802d091a102c40787d90a8e12d43b894dd127d12d63f984b4901f123420591490a8e45744948a59292229fa405c455005a1c3e58d8b8927762a9a376c455005a344c55786ed251e1c3c1b187d9ac762bd2387d63b16051bb63e587f9096b1944b1d937288ab1bb43c984b521461fcc39d87c7005a1154211928f06ae0d3626986350cd612348f3846101c60d3222ac455132512d63c990a30fe61cec016870f084612d222ac48d12224ac422a470f94f654043878793891a102a387d5ef12411bb601690a30fe61f1c376870f290e4a3c3bacaff06c62bca387d0a30fe61cec2cd85df13ee166c263944529122bea376d0a30fe61cec37684230e1d1c461b185528e1f58dc4fb8a3d098e28ea376ca8314f6131c371d50113ed1adeb2f8932819b521c06689c68d4f26f4516963b139917165108a0709864a2a2dcc9f72c6e24e22cdcaef29122d722c5c4870e21142e826811908c112d6b1b89f7122e132c51d445589a61a74175915f0665102e2058a80888f26f451694191399108e2ee8bad0bb651ac51d440bab3a0464acd43d9823e328a1ebc06500d212c21eac2f325b50ebe24292fe869743fc9a7422f898e12141ae822e8687558c9bd4073816201ca194c0f721810c969db852085d3038c94d422f8c4a08bc3f9864f0bf23f0a117c799045d0b4e30e94431b2909dea51827718b90b4626b80fd02dd0b3e26b8d0085171894462427788fe3352110c3bf072108362ef8aae819b573c4e1402dab4603340168b5f17022e445a98b4b0986103ca2684df16e504be26189f6805b09dc066802d12ba02441ab8b69172256dc5b9402d8c5e568c01680cd0bc2406410680cd025e2d8c01695a30c9a057c110952b13ee277a097c62f2b4600b406685e120324a0c048812f041b2d0c5b48abd16be383c59883d5098e194433780e30efe1fccabc875112ee048cac68b9081ab193434f40cd805a0354ad1863b0ca2057c066828a81b3288c2618a0881ab03642f080d5019a00b4ad1864d0d3e083416881a1059d0b46ad182d2841b568c32680d501b200b434f85e1019a18bc96582ce81b30364ad1863b0ca21fd406686252a56083206cd5a3005a035406680d9059f18ec328828b8fe61d4416840d985e61344048928302723e7402594ab243607b206ac0d50bca18bc01682f509aa033431d95a302be401432882cf0fe23f1c29580910bca27b49d285e70b9e0364253420d943a3e1c50440d5805a18bc2f09019059e035406695a305162724150863b0ca21fc43a28fc70fe61d443fa86252a56287c4f0820d04e6279a145d5a3005a18bc2f09019059e1354066828b05a718ec32887f50c4a54ac50f934b13ed0b3ead180cd0c7600b431785e10ca21fcc3a89283012204bc16840d5859e0352168ca33041a27aa156c2a505a10356016947301a90a2e048836b06d24a0c177828b15b6115c5f3428b8a561e4a121c215161e3e1c57940d581aa02441ab95a30c76193c3f987990fea292206ac02d28e61784016862f2b4618ec32787f30e764a0c048812f01aa0d5c3a880cd2a5627944f1820d1516131c505420da4e2083473d40d58c5e00b42f09283012204bcad1863b0c9e1fcc3a884d501aa10bc563828b1645035604883572b4618ec32787f30f320352097d01909aa)) (q (ReplayFast.packedGroup 6 0x184c0ed81b10436548c2ea82750dc906d606681bf0caa1fcc39d81b506563c622cac02927350cae29d8792848b548c18341b5819a06fc32681b50caa1fcc3e3853b0d5a039c2e2832b0aa6178c2918357048a135c07c82cf08c23e4c12084191026170c1ec8fdd0ba9108e26f8b08848b166c0dac1b50a76033407381bf0d5a19543f9859d01c6566c12280e7019a14ec35686550fe61d440da82f3037e108c78c41b5819a14ec07382f309aa01140ed81b1036a00a493a81bf0d5a17149b9865121321fcc3e385e32a6211548b685530baa548c309840b08062c942ca83c28dc7427c4fd95c2884714ec2ec95650b8a44c40df93190846092a21cc4391af51adeb1d8a5c8d5b076406646058bba33622d8c12718ad168e7c485771e1114f629286ac896b08641894439843e3282073c53b01cd108e10484b487bf0864aea85f506250bfe1b090e283f709fc11c41d1a2625592092c63b102202ea073c1250b62039c5044125824a02ec0df9131017606fcab28f18824b2bcc073c0e703a2049426585db017606fc312940f069a19ac8eb41d1a40a04920cdc2a31e89049607384cb0bb602ec0df842281cf039c09285b11229049649e80bb037e517a073d62101cd04261db92a081cf02ec0df85db21461fcc3e3855306be3c6449840bb805a02ec64580bb005a04240cd8125032e00b405d80e7267a33f2092c1fb033600b405d8125249a042464180e703a219ac17f83df08fa33f21efd3110ff61f04630934119f9074631287e71afa4cf4a38901b195251745be4125819a00b405d81091906039c4af8c07159e304c99e847d0e66314c336866f270a1fcc5fe8c0d173a038c3c280431f26299c1ab8be307bd04260168125069a04220cbc66d19dd042617f802d0176039c26581d10f0619b467780e705fe132c0fd810901c64a6c0cb41fb805a02ec58b412585fe132c01680bb024a039c312866b26ea200c58b8cd703a20a8418085f883a300b405d8b868357529c15e419b817600b466b4197817600b40e840e7824a177c01681fb0a7a065c01680bb249a168c0cd86050ca606ac35b86e301ce1ccc21c46e396e21ccc5be46b7960e1ccc58846058fe61ff439d87510ece2e1c4a59277179a0bec9dc8fe28bf33f1c3a2827281cf039c66641ab978e11f45de419ba49a24ec4cb92cd129a262c4aa873327ba368c97982fb0fe21ff40cd87450ece56e418d87310355168e01680bb249a19443f887fd0e8a1d9c2d18b87087248dc83145a3a49a24ec4cb92cd129a255489893dd1b460becadc819b034e1ad40fc8fcc8a7b07ec0168125032e00b405d8d13005a02ec33a8a5b170e252c8318cd70a7a3efca788cee8a7b4a6c29e80e30e724fba0fdc02d017619d40e8c64d27a637d2092c0cd005a02ec60e4109817600b474394130c09039e08480e703320a8431d82fb2ac249243c5873d024a557c0d281fb03a21b7217fc0bb005a2672174c363089908a624691e6832f010ca804193a33e410c98c412f85f209fc35a40bb832602ecb2f812f15e502ee174812f032616c406682ff0c7619443f987fd0e761d9ca3585a30452163c98c80bb04fe43dc0cb831a845316c451d89450451168e016862512961b8a17fcab52aca58da174c12f0326033459b863b0b622b2c6f8946a825f04bc26585db03260ba4b1b85b10d6e0bfc495893f21460c043f887fd0a7a1d9c4968b010086245a097c5db032616c42a58363084627dcb1b85db0b6204bc8a4804316050ba60c980cd05d2597c265892e85d3176c0c9963705d218ec0c985db0b620334211854b0efe07241b1866f14722b340218ac085d3176c0c980cd2c6e2ac2145c2092a85064e50480cd005a176c14585a30e1e46ec48989db14662114421819285170a2c2fc890b1212132c25e8905121a18ec17445f98bb627dc2a5835f13be4b3c3c1428b8516132c481428b8bb6152c1af89f715cd065e17c8a6e832718943358d7f06023f640c9819705161ffc12e83f524e5152e312854b0bf617e492c49538996176c88a412f8c4a2b249b9893f025e1942300c4870c011efe33587e68c03176c3df835f0c01252e2e28b16875f0d841d749458bba176c51d46059b6617e4302930e896b12d411e49078bc2241a4a0c4b912e11f1631387c4926718fc5d5442d809e10b2494c4d502d1056625f815892430bd4623491f89922aca48dc62b1e5d243e1eb92c8920f029c8d948c5890640da407c63f18d9202e05d94368ddb078c68146e39b522b0a2e2c5db15e5054624281508b7358ec4dc42298392108a097c4cb16a90336066802d202d033609780cd045208f4b1b8a32847b176c64a412f819a00b468940cd819a08a401685b9120e08f4097880b141108f611480cd0b7208f45e48d8f144516e60168c8b0b7208f485187fb0f8200b440745b9847a00b467e40cd8b7203342f193190b1e363403180790dda0c1c8d5861f211204d48e24275a4ea1354570895a847b03342dc95310c22178c6c684d50d3a09d411e85d50ba2179c201915909b248222dcc229005a1b8c2e288c50b72241e2ed880b2ab1231685187fb0f82320c4fb8c8b0872203e8c8858b18bd010e10c942f05b2010c00c801d1f261f6430f95952389171637190a30fe61cec11480cd005a17143c985b88fb306dc8d583c28b7327dc2dc89088f27) (q (ReplayFast.packedGroup 6 0x54cc62a423398d2313431f810118be30d42ed81fb18861c4c26c91f283f70d9c4b48c350202317c6348b5306022f94571823314e207341818ba705d61a6c17c8627259e0b0c0fd832e86cf31a45a98303174e0c045f282eb05f213a48f7836718aa4b6409c92f486cf0d9c2158c4c86cf31a45a9830117ca0d9ca768c4286cf040462f8c6916a60c045f28c3505f24b3c29f8c5905860d9a29fd4cd21a113a60808c5f046614fc96784b709a2135c26a8c5518861c8462c8429299a490a119cc6916a60c045f289fd0202317c571946b0e86189c96785f1096e30bc33b410195c631342748c6916a608cc5d3830314b20c346aa8be5054a0404248856518b2318c26f85bb134e539c33d9066820308cc5d38a5917ca0c346348b5306060a942748f490bf21ce43af92772aaa038c0908101241e2c3473e8e8b18b213640a591f312d129666348b5304662e9c18182a509d21a6c57189a7189a18ac631856523c2185c4fe8a790e8e1ceca0b954b037e29c42bac5e505e229722b2cc690c8211cc24784911886316421384df0d2a2a5c92288170aea4e42119cb5309d208cc2b286490b76269c33d88b594b24be22b2cc6904fe22d45f2830115c618ac3208c630aca2a2c52d82ed29c229c2545cc690d322a2c62c4a5b989a1364634862d09be139462c8c55092247cc26692bf260617643f5456598d20c041508564916b2b8c15084e918d21a6c175832f0a86269c62682f918b2318c26f85658aca2a5a119cb5315c62acc17588b514e2296c54d81bf282e1cfc29585e10ba2059c10482330bbe30d254dcb5315c622d453884e915661a6c4d38c6313fa071c0f18ecf26b23b1252dc4e90d36269c2f385cb14b645e40484a5b989a2d4c2748c69037e505c39c8fc71b4e31648898542916b13a45a98ab30d36269c63182eb05b231244fe88b503c6296c7788fe10a5646aa4d3c649134d296e5a984e914b62a6c78242d982be0b640484ab395c631a43208be506024b9418d85e70ec21cec87892c09537078c6314a978c820aeca9e87e2916b179c87848b3838e512a274c4e9189915960f189fc89d315946318c6916a6190457182a1116a22cc16189fd17ca078c1aa83010f161d1c35c874918521cec3a8881d0ec629c4917936f28f60c6c2f385eb0bd213a414490f122363c545d3456596a64b3c32485bb152e19842398a9b25f215942ec8357189a123c2488c43187a313a54dca9b0bca413c550c5290b761924a4b9055014e09ec1c893aa953719242dd8a598a524c5c3d6834714b2525a54bcae318d219ec34d86992bfe2f9462c81bf29ce2a2e26f8c4c9507078c100d489050a080253cc30317652976a4f8226853b0a747e84a5b8bca14a432493ab0b76289498b859714b3415405390b494a754948ad4993932630724d9ca99050a2872006c4310c3218742dd9497086618843188661136619ec00695fe949b1d9c3a187591e29000e7968f491e3e374c75680031d191c260ea81d3005503763118ff501ba57b21f5c303101d07a6029806107d61b320d2c1a503f21c2412c81e89383069438481f92c9d1cc639889c1159e071c5334a498d161a1c520c25104a609ac9a64a398cfe19ec14b90b921ca0942512c5bb2c69287e60e899d033233f250dca8328662bea4efc9df1962336a27dd57509f528568e2861f036d2846304828b0ed51c4e3148712941745144839228940f18ac0e3931293ff18a4a1449fb83f245ec79449f38c564c4a4f6c0f9255a46124f3c0f92ab927962d385250af9278e2c2922c93c3323c5ae830117e1277e6588cf093a32a1c1428bfe939f399c73549c7939e27424e1ca19137b51a460440c3a2c6030c8ba49b5814e436a491c1e3124516de4da85b70b6634324dac5b7145d26ce22e84610c3219f433049b187fa17da4d7c5e112bd26b633e92408d9f102436749ab9c4a38841cd8e22934f16ec331499394520a14551497d850a08e24bbc5f30d51053e0a78e83029e491c6fb436988b20da46db49738c3a4e2c7dd497189a612349ad8fbb06d211624b5c5e12031259e1ab81bf0121257e29580c492bb11ec2ef840f0ffd256e217863128b2523a1c6c59f20a21582169d32d05a506be0d7838c92b318a43158afe92af18a43158afa92ab55bc836493f852e3ebc2e18ed69263189c968492f903a1a522d8c2fd09ba16c409390028fbf0a8c31f84c50cd6049c21590c52192179c3d887b50fbe1d6429195cc925b08646254927951203a4493440b8bba102a48bc4df0c7e47fc5a64915850a290a486c90d20de26e2486c1c9039a2722485c5dd1371242633d8689066d241626b80fd00963652481cd070986324a408c627098e3fe23ffc66b2b211e4e7d98da68f07103c80843e78cfa0f9a399cd072966319a205c66b039a189c20547318a7626aa387c2170bf50b4603c82d08dcb01041b946ab8e761d443714613a982173a2fdc4d129fe243a0dad51f0369166e29d881288171f9c95493f0865704d49b44275843e03120e8c6ab066106d606681bf036a09d419581d11fa618d478e432b8bb6383c7e942758bf6182484241b5836a11cc06681bf01ce17149b986510fe61f1c2a9835704ea135ca404275819a06fc2e293730ca21fcc3e385531fa6148c84c81b508e614ec35680e70816166c2f1859505e6135450d9531008a) (ReplayFast.packedGroup 6 0x2be206bc3651b7200ec1078f010952051c06b818b00d2567486f931a841f022477e8eff09fe083c74f8179016a067c382879501de2032107c365041636e2044c3651b720224105c14921ad02261f984ab1a9a0cfc1b28db904160224aa090d681130cfc1b28db920e6435c1f98d4d067e0d946dc820b1e023bfc03494ff1d3e05e404482550076567401582230426068c8b68eef041e320457b40898a02104c709833906920d3c77b8ef908860e74231808887e7353419f83651b72082c78083f71dfe104c70984a71fba0f0c77b8ef906723a7c221839d0ddd082e254818b0416577c013801d0a6e05847e5807f0bc6469c28a909086cb3bfc2098e13067e01ac0178e9f015a054c1b280111e020fcc74484a9031613d48398ef708861b2c72a94a709fa4cfa365c4a92bca051c177918519550fce74f83651e02104c709815300223bfc577818f05921b641f942c98e020b221b2c4131c263bfc056817902a61404008819f15e21c0477b87731b0e2b920e1c349263a3f72077c3a101db3fcc77c4011959a0042038c40f03f5004677e8ef7226a1af43b4801107363be47f986fd1df5004677e8ef7226a1af43b483d30826384c017806b002210ec0388ef915b23fcc6268efb268a30c44b284db02ca1b2c7804011a26a1b0436c80b1005e0d9400880ee80e30f941e9839b00e100560ba84131c26031c0278153015a00bc030833f1a96353cad883a30dba1b7c80084fd0d7e1b5c380931f01de03b41e5843b1dee01041b78fe906723c040e1801495fb56c472a46eb87ee1c6a1f9c4131c26052c0648eff222e2bc477b42c9867e41cc1fb84131c261bac88683f31de2439413782c887e7104c70980c902e61bac0958495067e41cc57b8f0507e62be67ee8ef887e705cc02e805307e605c257bc27104fa3bc45718ef495e30d24020932095df104c239812095cb486477c4ae3816643ca570cd8729a2445a56fc0c726492b6e231846d15b63bfa56cc33f22f22b6474f8ff315b63bdc77e8efb078a0f8c05a84fd0826384c0ba8dad1b72435c0a4870d265e1c1256ccef71dfa3bfc1d384131c26110c7f98efb078a30aa0bdc17b1a392b3619f917893c70fe438dc33f08391b2e202933f03165a9477d441585424f0c93b4413867e34ca1ddc3a103f501c6058841300e10d961e98364867f0cfc0fd4371892a129a19fc0c11dfa026c19f8eff074e0e8477b90b51df10cfe0608efd01360cfc1b88f0307520eea1b8c33f13c60cfc04d8f0506e20eee85a8ef68747054c83295b086e30dc478080c11dfa0fa405580b91b723a7c1e98ad90a0610521b8c0c11dfa0fa419f80ab227e3fcc77b8efb00c20f1405f80b9022e3a7c7788db91caa2b6412e804f02ea41f219fc0c11dfa02ac77c80bf0172014c1f2839b07463bc46dc8e9f1dee3c0c02d8acd0d7e0cfc782825d0d950cfe05f8ef100a6030477e83e51d3e02e46dc8acd0d7a1da438d86bf00820dc456f8efb067e0eea56fc0bf1de23a7c05c8db900b602ac2e68eef04ae1b2e365817515b7045c72a437181823bf41e38efb069217341b88eef0aba485c7624acd80822b641e38efb06922b341b784571c252b6698f811b1c252b361b8806f0aba3b12565c6bd0ed20eea564d1f922051c3e697868c835304e410c81a8849b178c17a8253049a01e43874ac1837e568a559c1d9052e3b5a552c6490cc12a6e23b912e95174e1c590449bab4e1ce48119087232a56048ce4345aade4cea0d4d21526d504a6150866d0c564cdc33b8803205a3f5c1a2874320460abc24d81a9006a04a253cc6291aed29c67cc932294bb3f8499d4a5ba8de1aa252cc74328d50ace15994070e821544522c79d24c928ae2ef862b0fcd25ae317896a93fb59d4ad049cf8cd6514a4ddc55d06d925a64e78e6880e73dbc9138f6900e6375a1e7c5c31b810f3626f93e31b4d082e25495f483871b0c1e683cf07da0184056918b012606740e1820b298a3f424abc62712ad249e24a84f08f6f125c3db414d829a375a106c20d192922de4938a448e43184c256471393761c4c58c947714891c4e5158b191549199e0c8921c8acb1a6494842338c92199a0fdc1fb18ce1594a5781fb18ce204c119896928e61c4a2b2c5650b4207ec6338813256e06fc5a992f315c51c4e2b28c5903f62b8c2d08c6710264adc0df8b5327e64bca2b2cc6903f6319c4098ae303f6319c85187f30e7615940df941716a515960fd802d18cd08ce1198ae289d3074c0ea8970846707ec6338149017606fc274823303f6319c0a480bb037e4c0c61a8625116e4b3c2d08b5310261784a0b852d2036159462c87e725e6177c2398a712aae1c246db965b23a62e9c62a82cd18d115960fd8c67029202ec0df8233260630d40fd8c6716a6505c80d88130b42360c1b58625116e4b3c3f385df14e2555c4b8453fa796427a274d13116a508ce5a98c4301d207ec63394af260107ee634823318b207ec0808c5f259e313434a8815126230d2119c49116a631342748c690c8208cc34c81fb0202317c3138c352606176c3f544e983f6040462f862718d2133461a8c550bb654ca1b3c2c309222a02119cc4d04662e9c5a982a50202317c61a85db0d3207ec3138c69259e35c46218721098e109c40185f9248508ce0808c5f186a176c0fd862718d23134119848b24ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c4f889db09aa0b1434c960123e6124426c94e7037e243451496070121070e1a589c90386284c26a942b13cd0d2e34e8847122613cc16191df092228644ed86190c36185c5198517142614d434584cd135a4aec50e834b05f209bc2728fcf05320c544f54535892244b428d8fdf235200647ff451789a61436b078c331fbd13ce51880bb03f6286423f89c9037e4f320e1ca19084e070c48980e90992276cae387410f3a112425ac47703f5070e0e183671461070e50c81c3096a408450441c38a1a13cc0e1850d89aa134c2668913142628742148a090cea276c03d84ff86ba07ea279c4f31451070e0e1952a89e717640da890b27be28c2274d43913b512d63358a32845b09fc0df822d263226e2231c2c308c512ae17e8a10894f18eca258301037e129a254c1bf0059129ead186b4894b0aa46254151a6c60544656449b824e409c8e5447185da12d2231c69b0661108e05383c28827061c16c43f7a3a228ca1f9ce250cbe38f21f6c73b28d50f4634d8b828797346417e8c24877b0bc495e43aba2da17ea1b2c5bb15490d26ab79108867f10bc8e3433988da0e8a183c35d18990b26ab48562829b3a3c0a68eae851b18f49724269aafa3b8a131c4cb0bbe1f9a130d04f219a4d4a11fc23f2199095e093849a849f0c2496e4243946e26fc4d481cd13ad08a68a78a2d154e071c58d420f920233b40cc873084170c1c8a841f18a624c320f4cb252ba9067e1759058831f18fc26f842708ea19ac31493f70f1e1ffc4048c0b169a05dc05a87a707d209a4b40847082ff2af40f189c882e7063c5918ac702e60c0c55e4173957a2c8c0bf818f158e05cc57f93c1236e4cc43f985e70ea2296a0c7c18f161e05fc295819f036e46ac8d385e71646129ca8d952922b1070e3179364831f05cc0bf862f0bc2063c0cf82f12b564e9c5898b2315fe2bcc2639375161218d426395b709be0f4480a419f96120854591866b02e646fc57f418f964619ac0b98aff15e6131c0c78215283d063e591817f005a21e40c38ac7031e2b4c0b98aff09b24ef4748418f96122c8c569887902fe00b40c38ac705fa074c0ea896d0c6a05cc57f8479232e194c56e8b130fe6179cacf87512ae61aa20c3c52b036e074c0ea965b078200aa0bfc17315fe2c5c584847926221fcc3cc81f115e505ce0fd815516262bcca5684870caa1fec3e0858b08462c8a0aacbf9164605545878173005a5164269863102fe061c047855f0451061e0aa8b0f02e600b4a2c817f0d3a2af421784d3158e0c0c246958b253631ac48884a50a2e24f42f7841d20b2376a0bfcabd10f22b4c7e483010bc214ac2f393950ba2554c26c8209036200ac6d193ff158d05ce0aa8b0f162e562c073415595e619b425e8b230c6a05544a5947082ab2c8c8db87f5005a1254312887909d2090a095c915139103b60f1801081af48ec09040c980f2093a046c62b0779021e142806386024b9201dc9c5039228fa00ac1550fcd004e7d78013002a2a8c5148b17038e44c45c340159f5e004c4868015148600e68988a56802b004c7d78015121a076401c8ad3122a24fa01cc0131f5e58ea00ac5b91391004e14b841103b21c4c1628ece80233a7c0088015002604ac0bc803b1df6104c70989e31df203b40f486df022e2b6c57e40159dfe104c709803b1df604ac8268ef7002a3a249078172802b03240a58497222e45346c24013867e004c00a922b1df1005656d812a8027005472a80d71de209548268ef70826384c00980c91d1201940c390fd1df231341ce818e8027005472a80d71de2444c762808d010e413477b812b02f200ec77d84131c260cfc0098eef04c2098c0d38ef51e0a00e48878d8b0e06019403184fd173e067a009c0151caa035c7788255209a3bdc09584131c26019c0098f0504d23bd40c690fd1df205fc570818f822e3bfa0bfc4131c2605240a996431b71004e01d8efb02560fb42098e130026362c0c384fd1d12052c3db40d7867e096c12b825d1dea3bbc7828067221d005601d8efb002a035a0b9c4130241051e1e5877c82573c0400883fb0e3503be1d581fa8023035c2098e1302a60042076c0ad01af1d6c6dc408998a213c201dc03b1b723a7c2098e1302a61bac008403b9d3e1bac77e80b50076100406b403b81da03bc0448d4d21ae567417a803b0a26143495e403bab3a088c86b814900761bac77e83e500a603bc74f80b50826384c99f8e890a4e0174064817309a213cc0c88ef520d23bbc2e692311e0a3bc4134828c81df3a7c3758efd016a035e78081790a06035c105819e81af03b406b8ef70e021dcc7808adb0a69035e2098e1301ae36e4375801102a63a7a06bc047067e015a044c41306ca36e401d80ef0112070c77b4089828e0524077834f07fe022474480d71e0205fc2098e1301923bfc88b86d50dce3e2c095414786ca36e401d833f00f903be1b28db900760cfc03e80d71e023bfc77c84630826384c0448e89019205245708ef715e23bf40778c4c81af0d946dc803b01ae3bdc1b28db9067e01f40a48e9f0826384c77f80891d12032488b86d902e61b2477e82c9031e2bba06bc08906ca36e4209833f247a4a242938e4881130d946dc833f041e3c04044814923064caa044c0891dfa3bfc1078f01080212a42538ef70826384c06b8e55018e445c36a876f2bd2) (ReplayFast.packedGroup 6 0x9a24b2c69b0cca488430d919f17a124fe28b806d12221a6c332861b2442337c54885f1127e1f8c27591e709a2327463c8953131924fe17c8303233e2efa47ad2211a191ea68f384f08a2f01b49108d030d363fac91085bd0aba145c4888cdd155228bc0fd847b038e3b8228bc2f10d362452036c06d02031a6c33286190a2d01b69108cbb15021a6c910806d05e223d464888472576150c29a81910a1e0a448bd96a921ae10046e5406d82022a0448880d70d363fac2d086650c2e488466e899f1552109c8478c9100da00243d48d0d039a24fa3d4c5e1206a1ea42b341019222035c91081011922070e2ef8aa88203176431682f12b5632442ed8cdd17163434679810108ee070a4b1ccdf171a32f44d08c65084e132423b94228fff358c3ff493f86c653641744911a4422c72423c69b0cca185c9108feb2862146c28c868b122a444442340d7a442244406b8b1c81e326840748cbc81af038c06b891124424eb4910891119761a6c332861901c6542c4889221133e24449108d1701c61a6c332861908ba24449108a8d23a613ac278845b0d0e542c07886171922340c67982cd17a238b48d58aa9211e375248ad17b066d244e0f18126865f09e49ac832e922303c4910890b824e078c00887df84f24d6419640f1957a1f7c07880e9129d03c60788b688fbf038c06b40f18d36199430c80e308b61a1c8e98a8d08ba542c55e8b910c2e186c9108b8109e218ac5b9894f111a2d7c2708b791c5a1f7c053809b1662392418a8dd514ad035e179869b0cca186c23183370242035c137920f031a006407892312685035e34d80d7066116962d281fa9183071c547487983f6121ca3081fa908f159c2de4843850a2a7a406c2a129ce0c0497381f9152d20263a18d268f8342745e443458a5647344af85cb06891ede17a8687288d1e9e67a842b19bd1e56150906124ed1e3e17a92bc8f0718ec3bed01b0fea505c56086508edf1494a3581cb0b4e49ea3b4c4c90e3703a42c9c1cb056a164c52287408e0f14b45f3457589721374a5f44e98bb6130c3bc447d8f8e072c9784465890a31f218fc4d52745049e50c822d1372272406c8913024e288c262862b146607ec4ae8a08851728c40dc89da845b08b450c41b99392049c511812901c606e4980422d946618fc0938a2309be0364489815705e22724262812901c618ac1458a310d360b0c19882f9169a08b4aac428b8c7e02ec23e9464845b14ac178869b05860cdc889857482af055ca95822d02ae049c51180d9122627c40cc89c9098a04a407182ed05164f1c14f89db05620c7c3a0827f0df250748b5428b88265562116c0d9139227c40938a231226066409480e313d6427c39d8761063a0bec4ed4157824e288c4e480d91226131409480e302ae493c4f5415793920364489812901c6049c51189f103321314a3e815d00d6055c091822d13720bb410c91c50b1e0b9414f81bf2ab508b606c891300da282206cca3305165564514866b024e0364504812901c62724315902d1012182c3ce82e904590a2e519866b024e036409480e313920a2ca9584e885170a2c0af89ea8517049c06c812901c6272433782a308ca27c484f902d0e725564a95908714660a2c0b144659392049c09480e314460bcc07c8a13281228c423182f9143247dc519422d81f2284a094c129045a119438394ed14611c1e09489db13921c1c95980cc825328640938a23045a1c6c23289f10ede287425c866d1392276c1508149058e18ac42288430c8e10ac26d876902521f6c3a381048edf0bbc26b92de8ed308b4232871b0cea27c44ed82ef09ae28cc18094b729e1119609384651462272451189db017606fc0dc92f288cb244c3b489c9024e288c262871b045a18ac50c848f2526474c30c861b0c2e28cc2708a1d08b610ac50484650d0e142cae48fd68ed3276c4898127144608b44f8848f23a6287450c84db15da28ca38dc22d0e3628c43b4947f14391da60938a23045a1c6c5188a1909b612543b48a09091e07ec20c840f09e23eb23b4c1fb024e288c23d8a188e3727ac383812701b219bc4e489db25d64bcc25495588e0f049ca064465aab21a3ca95422d942628640fd8127144628cc3738a08838742ac93b4127946627240e189f113b6119450e8a1909ca0d2c48984bf024e27ac180862b29ce4f9411692e68e0b18ec9b84413a506104a1e8c69907a1021e32080868dfb05dc571420bace2082a064c2f501911bae3788ac88dcf0d743c142d185ea0b42195c2ef06550ba626382e88db312ec8b246d78a52289236ac4bb2b311b2e26b89e68d9305cc59046bb91824d8a2dcc4850e0d0f661ec8c008b170464928450b8cd61aea1ebc11f0a150d0e1eb834280f7132403d40d18bc603422c0c4c70b0113ce180939e821b14c408641058c8e0412093c34b1226119450e84bf13b6070c4f8812705f62864215896309ca28ca232c9c9146613344ed834b1226070c4f884f31426571c074873908ca3f1c518936f0ac71a642488bde89e728cc26689db038627c494d848d01c649dc232873914623f1c34c8bdf26dd11964ed82a1260249dc39c8fc70e8a11949b7434b943213541a5855f146207ec29b8a1313b6506c27987f28abf1a6429a45378eb627b2279c799297a28221a5ca3306962722232c64106020af42328a188697)) (q (ReplayFast.packedGroup 6 0x239c37388be83d701b424793630f120b0c239869b00ba018412f81eb11960c1c65741eb85861a6c036848f03d61ed43ac936707aa0bac9b1805d07da23548ff94f087db136c21582c30d3601b424781eb0f6a1d649b383d505d61ec43d2879b26c611cc02e8061195e0d5c1f688f30c8622e4a79846287db4c5c0fd8db1297a231a12fc1eb0f621e943cd886f10ca21b421584db1b622a6c12f887487ab07ac3d887a50f36225444b88910852136c6d88a9b1136097e4d388f283d701740309195180a232a081c05d00b623e4316869b00da040c589848f11b222c49b18cad0f120f5441688c302fa40a4a5e410383d61a6c316825f020650541ea83ed1066209441586e710450fb626884cf1051097e175869b098a1e24b16825f0c560fb446a88bb0586232c456891712ba176c429841311a10fb6262806d08e6017402d80e902fa1bdc3cd844f23f60c1e18388bc84bf21ec436886910de1b9c43241eb8d3618b4475889d10ee4d9c1518753203607ac46984cf0be2216ca4c884483d7130402e805b10ee1e249b383d50eae20c437c817c82071e2426188c881ab14ec32681b501ce0fb406a854f05ea4a1c168947921d6448c240825f0b5e040c2618600820714ec32681b50a9e0fb407382f5250e0b44a3c912321d6120412f85af01aa176c1ab93390bc62dbc5e486510fe61ff43e387510ece07ac0df8103182a502c5bf410381aa14ec32681b50a9e0fb431880e705ea4a1c1689479224643ac240825f0b5e2dbc32887f30f8e4a9c29181032519153e4888a9f01aa24441f6853b0a9e1b84409454f89b2039c29d854f23e2274c539454f898616bc30040d59222035453e4481890233a4af6858e890308642f192fd142a339c2e940d587da18c407384d70f1e06d406a42d1886610bc218853905a200aa1f6d36307da32b42408c31075e31da240c3ed195a53d49b1853b0bb6204c232c5af08c90fb61f687cd07da120c24080e7036a244429d854f186e47c45368b49060206a4999454f87da120c240936301ce06d448885af118a0d8432a8607085231f43f987fd0bb21f1c3a887670a9e06fc5af8c7f14fa06a417a940b175d166e5618a3b03522baa1f6c59b18562d5c2438fbd0fe62d5c57483ed1405166e2cd85af26c61802240d363036a12045ff81b50f9a2f6c1d78bec8f9b14ec3e685af102512060da864d09024d8c5f78bfb195a2f842ed85af18f917ee3268012849b45b417a84d1049a01142fd43af8b5e0eba0f6c2ef085e3e7409c81ed120a52aa488c1b50c9a088c29d8012921715dc4e0406780ce01a404f80a122a923d694185e50e12546401548c19a06078c5c047c1a19e094a29cc0290bc614e43e0484780ce05023e0c21702811ea601594ab2c711e9ea2b81da8f230abc36441418ba2432c2ea404d80320134a2c8d95028118164868aa28b3b1f04589458b9e523d0c18c8ea88b0311840208f528ab72dd46df8ce480db0b0c03645558aaa414a2a1d5fd26b2092a275c1c703962a8a1f3c1cb0b4e1e42166c1cb038e29ea0bfc17f16390ace2ad85bc84d3131c0e585db06c60aca0cfc5310b0a3f742e7403b820200ec58341018396230207dc253007e347a06bc32f01d901b62a180fb00da035c34d922104d20bac0808b1729aa55240cf81fb02fe0e0c2c58e14820309a407d810115e603ec5918b130cd601b4292869b0cca3fac2d086170c364884261812709d61814521410180da14942a180fb01ae1a6c7f585a102021602134c54301f61a6c1348abd158e067c58b82cd108e14d41f390f513590b36591866b162637fc40a893115e5067e34d819f012109a607d869b1fd61e9c166859d162e2c4c2ae82688b3b150c07d80d7157a167459142cd81f61a6c7f594ed02022af4591893d158e2c5c58982cd0aba479c58747a78a8603ec31387a729da040455e8b23127a2b1c58984c50b8a24ca3d3c06d0a4a150c07d80d70d363fac2d0858195fe109c2c08af28b3b2b1c9bc8afe8a872c2407dc06d2442242c4ed8b7301f62da42a182f305d60bc44a7819b14ae071c25a891e8a87223434d86650c2e186c2ce88472576150c05f90f504de0c5414c459d81f62da434d8b7317221e9c06b86650c3216749008b8081f71e9c34d86650c3203ea3d3c69b033d145e8d38b30833f45ec48a9179033e0cb2205cfa11f6215dc78942698d36199430b855f135a1a1c889856681f7117413480fb1fc909a64d6845880db48840368d032442035c0368d1704d2337426f847b1c4e3dcc8b78d3284d31a6c91080d71222145c1348d170cca185c30c8b51189a102c17c830325d22e92205c69523ee2054620873b294a27d2134c69b0cca186403685170b3a244406b92211fd609a411181d908162e346878229054217746a2902c881719ac11185a108162e14513808d038632222cec4b708b24d8a134c12724422e2c036891101ae1a6c33286330c2e186c91088f5039616749eb88150e72421c1348d05153a13ac5e483032276082494291cc89d746ac8d39119233d09a648888f50d36072c06b93d70e821e742ce88150a2e01b4332861b0c32488449f91fb04d22aac65e82f129ca11748f389a109d61e9c67a93c7169e2f4a134c91111ea072c06b859d102a4f5c3a0879d127e47ec28b806d24421a546d38dff05f225940ec8a850f52) (ReplayFast.packedGroup 6 0x22740e487af0e761c9402e806100b6017c068804b01ea06fc15a82af01c6182c7c980fd093a08dc24f88be81fb017403088510936215a07ac04b01a200040e487f50f5e1cec392862500b6017c01680bb09ae4f6407a84f519a6214493e885681eb0bbc02c8f9302723e7407e80f5295605b4015404b81a2056400081c90fea1c9418b862500b2016c02f813d005a02ec26b82ef11e2334c42885db1f0e215c09c8f9d26c2012ca559575284d04f639d8725037e505c43f849d1095034639d81c902b2000418b805901a206a405d81bf28b20abc14f91c5233e04f4673931a81a3056400081c90ffa1d9c39d8523037e064c05d8621053e187c15880d11001148e39d82310fea1ebc15794170c1613d446480010c4a176c7c3888489eb017403088c709362382118c2d9037e0abc14f84130d1d07260e482311175127e33a849e84630724118806100ba1ebc8ca87510dea056418b805b117e21a49b3817d112606a4412428b917e06a411ac89326ce21a2118c4f5046a21440df872502b20004326805b00be08c4142828a89eb23c4392815900b6017c4288cd3253e20d211ac02d0001072600081c9046a13d401688f089eb1cec39281bf093a12a64249417109508d6030805d0f5e12a48ca8751097e06fc11a44bf82b20c5c000802d017623840d48322846b1d4439d86f5097e505c9b382351112057c43e44bf8f5e1d440ac805900be21d442f80bd1f72061c43044a98e760004468802d037e128643694171101127602d805f2cf507263f88fc70f0a1d4439281590002016c02f85db0696039c44088d51f724f3c44a85e708c6214c11b81c91071118e0ac83170bc6086453781a908c5126e25e849e82b300040ac83ed824e383c32883db8b6a07ea156c0010c7618e44414159914e0564156434b80c2016c2ed91ce864721d49b3889a855b00040da88f082b31fcc39d8158846b017402d881f02fa22020acc8771116056400040bd80ba018405e41ed8ea2017402f81ed10be0ab443041ed8ea24d9c39d800110fa05662549416820708641a240bd90da465443840018206229c000815910b50006000810302ad000600081c710ed0006142834b11f2000402e805b00be08c4393872b20361be48cc832302fa07b415a88871102038c11a929b01790c8e142805b00be08c40b3876510be09b443d4307838e049a0f6c2a100b6017c14281c70645056e9b3816082b30c1c000805d00c2016c0f688e71066056446a91950f6a1bec1ed415991f205640f688ed0d320004419830711ce12fc02e806100b62374215849f0f6a1bec0ad80e3017907b60ac88eb03da23e41a5805d00c2016c02f83ed097e128427a849d2396126c3ab84250df2056c0718a8d11a5127647c86990c5a127495e84d3119513d61f6805d00c2016c8ca87b50df605f443b44a180ba018425087b31036139421584bf00be126c9b794f1218a0be42f38a6f10f91276176889688c73c1ca8a41598696040c183805d00c2016c23188e7115206640ac842b11b9118e02e806103da46643799023093a0fb64718307860e23f21edc17d10f50c1e08188a7060e19ac02e805f069613148cc86f30df6421c8e588c907aa227420988f087ab189c5cd434b800220c2183c5e311f218b4000810300ba016c183882111461a6426691af111e218c9b387570df205f445091e501c6227c265815a860f178c33588f900020c1c1768413061e230c47485db105a132c313805d00c2016c3f686770f0e1bec1ee815b06ae0d8c0718f9319590c3e26693d4860f227402e805f23961d5c37c887711f2000402e805b106223ac0be88d323ca222c071902e846b1a6447541ed8206229a05ec4d32c1612346c09351017a13d428d917f1b3d000647c81030002229c11a81ed11da21644438b1306020a84614883e83db08d445381ed061e215c4428871060e0a84614883c861f222c47e830100ba018424e90a12b410c1e442830111cd07b61838235114e01640f6936311d6216c18788fd10ee2324335862b0bbe1fb2187c06100b61e1c47e888b10ee232418086410c56177c5a683db1afd0c1e02e805f060e23f4453889d217a18fc46d430791d623f426f88da848b0e6c0fd4235846a017403088eb114e23f4471849d09ba1ecc40d936f111508d647588fd114e017402f81a90469043608681b6846b22748e582fd11b61d6449741ab80ee01e40d48131026a086498c81e90a7204344aa4001ac02040c000887682c33f8c42f400189220584a9c878900020914a9c81ab0bc223c402d805f0a76334c393925d203608d4a0c887e846b016c02f8cd30e4e1f2425e88af2a1e20f20d5c5e110a2497425e8856800312440b095390f121a6427e81490106000402e8d7123e61364187830726ce0a8c3a9875520361d243d28167046a220445088cb0c8e0bec3a781ab24ed08d62ec805f00b608d4669834b11e607ec54d88da86970d944c94307912a131c44941618d32016c02f82ef1ae247cc26c830f060e2254448889708ee058432483650cc2226c2d083610e590c3e02e805f109e2154426884b0c8e42f442e416185de224444b805d00b623cc18783831bc6058474a430780ba017c9cb81c70695040e08188f904bf1244036424591a6131c46441eb8bc60864122410391d6040c47c81eb00da123c46688af11ae))) (q (q (ReplayFast.packedGroup 6 0xc7426483010e8e1d8440a9013020a0c6c9b793cf04ce02cc27383088ae31f6c33b8815052911ae31385dd28a10d06269816081af15ac06b410385da057c081433985da040a065c1e3289640c4254880d20760ce420a8283051217a40658254819f072c31e84a903c60a8418083412076512c19c878b0bd617a4067829086830c04150863d0a4a189c9179031102a205c40e81cf038a151439d87e90e921f4c3b3857924ee032c8e4831d068211ac0ba80008adb189c33b87430fb620543a3863d0a4a4cdc9e79277060247249b79079139e032c2f585e908d20a422b4d389162515467f98d3d0a62167a2a7c2fd0dc5150e526934682a32c4c0a8899687131784295864d005a17041c4416d855205b219ec485067914e608f80068a474bccabc8d7889eb13543c744bf884e335a254c91b0ce21dba250c66d2379127e3ad91132c4d12766f880628937031c14840638c9a018a066d3570199118e676859c887319543f9873b00c7018c0b9442d9b6e474a1f0c96919ba0f842b843ff891e476a1fcc4df101909560c1825487e31794295821923b6451214ad3cf26de0fd418082a10ece1d0c35c831b063a505c80980b302f20a521f1d489241a430a078c0f112c50f862b685a284b70bbc21c40f5839a03d2049c17704b61bf438180928773444c8bd856887130b2486643858fe61cec1c0d09d27310dde27289c286970d2c5da436983b202ea1a5c6b715890cf62438cac8673203481d846912350006000912886470004b40418f8002063a18ac00107110c26000911a860b000468d4171800205c2174c00108590ab600086a4852b000496a429180024ca2145c00120e109c600086b284db000495c426980021aba12ac0010e69093e0008304846f0004350423580021b4a049c001012508c600086cc83db000436841d18002416a0e4cf550aba3b7a0c9d1d51791063658991371791061e1b181cb0bb609a4304860b0aa24f14174417da6aa150a0b0c97306d2116a0add1c3184d05661db86d8829b123c03640fd934e19ecaff40f58bba1532069c5dd039a49eca0b40d18eb603ea05ed5c701d24ed2041c9b3181d01ce8988b7880ab03a43ca403386ee4702003c75b1bae02f404b809b0156030405f8f6f1e62034402a80730236044407a8eaf1cca3dd42828dd7006605240a680d31fe612547b483e3078e001c3c68fec800f1e0435f83b9000e3fc2019c17522fa00cc85a8f5880e702f402a80d11d5e02fc79880c10eb6375c71480fd23d6462c36187030dfa3d340398e65024205d404183172a4901ce6eb8e2923161b0c3818f6f022e3dd42828eb302f23de489f8ff31eb20e9c03940d19ec602f40608f6f01a20eec7ba40d1800202f402a80c11ede0f940298eaf017e3cc4055875b1bae045c08d8e651c5205d40688f7901fa020c8c5831706321af47a687c326da09747bd40fd9e62375c07ac22304563c848668ee481a305d42818338817b00043ad8dd700ae41d48bc803d1dca3d6471480d11ef202f47b183f101ea1b0438080fd1eea045c7328e4f1d5e47ac063846d015a01bc8c5819d0e6a3cc4111831704aa0a5207ec33b08860e743778eae817b015c01e8e2922f200743ad91eb017a0e42068c057003a034489e8f6281a345e47ac80d11ede03f409ec39d03f503f6af08f7481eb1dcc36f8d871eea045c56f8e6481a345e41228f58817b0f847ac8dd707fe0fe47b48f6f29860cf4565913481171f048dc401f85e21a6c94a92970c2e007c19b829320ea58d42db81fa803f4a5430b861b0d360bc4045833706620a4c148818d2476074400f8314811701b411183171cca3abc0ba80838eb6046c6eb9227264e38a2031c19b0f210186aec82b480bf0bcc1848131049e05a40b5923321dd01764b38a7880b718a48a540598cd625f2025c381070a3132005d49315cd00060058837000206e4005c8fd0002056402587f3111641ec4798531001620543b093cf04da179c8d3885a8017227443b805f02b2222c7dc87532036000481e804b0fe618ec32887472b7207f4041800b011601649fe94192241016602f800102b2222c7dc87530f06012c3f9863b0ca240f43a395b903fa2102025c05b037e03d402c858f263204f40258001017601e4156865308e6056418b81a90a7209fc176821908c6179c13883130c3e06dc622888100c6235202cc75102b2017402c816110c1016602d81bf027a03d402587510e76000402c9367112a21f431d8fbd24ee194423980e32b460c8c07382d12a15016e03080f50e7600040ac831705da016c42f887f04620abc444829f28be0f7c4bd405b8e76016c25080f50bc6012c000863b282e19442d080bd01ce21d429584130a5a1f6205ec0f50f5e0342030c7510e76056402e815b01f9016e09e80f50f0a1bd40ac831700b2017402d8061017a06a40c38193069621d40be882e8327017402d886902fa209205ec7850ea207b4191834b04690186030805d0f5e465421d873b017a505c442413d80c201743d7919501ea1e143a88159062e000405d84bf06960a2a07ac0f5027a216c43b81cd11e104f607a872500b6017c09e82370bba23c207ac725000200b40df80f4827b1cec25440fd90c2505c43e40f582b2016c02f885b2a9a049a068c159062e017403081a910d221bc43884bd2589012e43b875126ce) (ReplayFast.packedGroup 6 0x6e60a88515083d02f62f086eb03dd020e33f85e1061e19f429585e101063fbc1ff86490bc20cfc5d480890959020e95b90750a5617841648d83256e026404d85cb12be1eecaa981b106de0f0494185e10a560ffc2164073810601cc0dc8b79017a049a14ec46d1eb902f663f81fb06ba10ec03982c3017a0db414e8c7f03f610647aa840f19d502f6039869b017a0bcc4d3832f0022078c679429d80e60d9c05e4083981e020c587428f8d2a47d439741298cd618ac15c408396f233e405e8073010604a42788301091e0c5c14782ef061a33ac20c8eb0851f02f403980f9291a135ca54917882535394310848f09ae1a649568d7123e60c9427d408396f233e4041828f194e332c270938f101a038c094428f99d6020e0398317017a47ccb0084d901064b9a116c2a106021cf2115cc29024d04be0e382850c560a747ec40d9837e4c64097828e80e703640398cf7181e055c5bc822b010633e42538b0e845733dc31d8073181e14ac2f080bd02be00b45878bc3037e0a843c1863705f6522c3a9913b045633e206cc07319ee055c677851f2c6e2c3a039ccf7036a33bc1168a99017a33dc58781fb01b2071c2da8072850714ac2f081412452108c505422d99ee02f401681d503a606fc2f28cf911ca2c3c0af896b178633aca9787370b4208b20f8d0a30fe61d4493881f11cf508b623984830e0e329a0cdc5db0cd6435440483d481970b1488e40bd850633dc5bc8cf90cd62c3c15080bd132a37e465382a709221a64320834d0c560c0426993eb0fd502f606580bd0106303c67c8b0f16f22a64459812681970a0c15380cb0d3233da065c28319ee147c0a882a70922032c1a685d9235e134c1b28b79194e33e45878995045a33cc074814b83c61052065c0bd181e0a0c67b814b161e33e4065822d0bb233bc5bc8bc3033633cc0e582fb0c822cd4a9b85310455032e67c822d0ce233bc5bc81cb0195052e153849106ca33e45878b79132a2f0c0cd822d19e6190417d909303c610540a5878a868312341a0434d817a303a15cc56d0ae10a9e67c8b79017a303c587812709c220320f8c5e703e102f605e8cf705072c3c05d81bf16f244c40f6c3db024d02f60368491161e02f40dc8ccb16f2499c4ca41b9829a329a05ec14d26c607ec589899116ee32b405e8cc482e3189c2ed83d51fb24c8c7fd86b90c1255c2092c12501ce3072092c171069a04940b94171874e039c0b882a707420c0415c929d016618ec32689cb132657540dc88ef285a07f414182a503d90e9e18082a70bce4f9c40a873b0c9a02ec0df9417240d0e86a8982b98ec61fd47de875f0602193464c85f90542481a153c171060218ec328874d26121fc43fe87450ece0c6c12e83f506024a740bc826d816608d62f6875d0f7208d41368051057105c61d080e7060215ac31d864d139606e44c988ef0ca21d34984963303c6178c3fc87f10bd22f3485787d51f8e1d1410c817902e20d5415c876b0dbe0a9a1d0c56b0c7619344e59592854f0a9c992857c851f08642f182ed05ca163c0d580ba834f298c32686c9179a066c1478aa30bc6069a147c64d051d07b661f878b152e0fd42f681790f7207b20d3cb87183a48940d3437381660d0e0bc81d0834f18d46868531034e08ac89d853f1b461d4c3ac87510e9220743b08c5b0e0a1a4c8238273063a096406383f5052108ae10485d10bce4efc3ee8c3e834f18d49728b35207a4b9c1fa81a70e4507beafe964082a30544826862f0c5a34dc7d783cf023207ec0f786830c5e1a1433c862d0c621a046af870f06e631ca0a8c1fb03de18bc31681510b2e34dc7d78d5f074e35a20a8c15103f607bc317862d1a6e50d44e58d61074235a20f7c62f0c5a07bc69b8faf1ad907be69b81ef02a250d4317862d023e272c6ad41ef82a218443408ff30b9d05460f786850d02350ca5c875b079e046408f81fb02a21a0c342862d0c6205bc1a1822b075234d46908d4702a626144c443a982a218bc3168712845707bc6948d2b045600221a1c1fb0c5a18c454488b71a5a11dc54a41518686054426c85e70c5e07ec1b983a9174630ea1d4c34303f60dcc1e781ef0c5e18b408f8d531ada16fc3ad8d430ad6161c6928d47138235421b9c47f13110d0e1e786830c5e1a1433c862d0d0207ec08f81191a5a12141a185c30e1d0d0e31786310b5e32d20a8c3cf0b46054408f86310c5e18b408c8d2d142e16741a193a682a30544341868501c61d6c0b74343a7522d6a0a8c5a30c620f3c341862f03f60cf4210811f1ad635940a88d391aba32b4589804106ea0dccb3f80291a5a0d0c0748f9082a318c419e862f1aca34e41d48cad06c205422d1c3cf0d0619e408f851a88430304210459fab621b6c98f45978c5e18c484643cf8c5e18b41e744eb874e07ea221ccb5087f03a44ce43fd8d9213ac093439d888610fc927428f8446004a0f7c5a3051e184430781ef1a6e525c00e8fe483df07bc317862d245a16fc6b0859f07fa3f820f7c1fb0c5e18b40f785bf139602fc8bd80571abe00741ca8d61073a35b408f8d5a83df34dc308860f0b2e50d405f8057003a07ba2d1c62f0c5a3eba2cfc1fb0c5e18c46b4839b06da357a2cecb65196d15e6109956f2105139e7a181fb13763d041cd91111e8d041618082a1084e0ac439c87410e7617e43ce87610892)) (q (ReplayFast.packedGroup 6 0x1e647e387451fc6036424281b505fe166c039803503522ec206cc63b01ce035417a924b0b5e559c0948b031772036478c4129aace16bc31d86510fe23f1c27993cf025213642f383aa82532bfc9a5812883cb039c06a82f52496178c26a85af2aca074455b8b6d1e32428c0df87f303561cec3a8854f1651074607380d52aca0bd426a85af090a0d842328655098e2d8c50287f3156a06a439d87510a9e2c9a092c5af024a06b60cb8155890a16bc5d6822f02aa4eba0cbcab716da521c528412581ce16bc31d86510fe61fc43fe87c70ea21d143b38197035a0d7c9fc8e070aa618240da812500e64b844f7834b06360aec3ee8fb8836b16bc91c41ad8b5e18ec32887fd0ece1fc47e387f30f321d443e381ad06c20bfc99c855300e64b840da8a3b24be2b0a0dac771052a29fa0d6cae90ee229d20d3c3010c7619443fe87670fe21d147e380351476219c94e831b100e02cc1408308832f16bc31d86510fe21d147e387fd184631bc4a284850069055655a8771149d04962d7835f097a152a075c0e501aa039c075958b03f603940668bff06c2121406a80eb1676039c26a85af06da193c4fc87f3166e2fdc3e387510f322fb41d784270cea112c8a180e317e64b841868b971cb61f940f88f411f02048c34491a481d707ec07285af019a01cc0238bff090a0bfc3ce87fb254a488c5a3404781ca039c07c80e501aa039c26a848d14be27b436592ad2496480c885861d19d2011caa381690baa549c28c821f000903960668c1d019a17ec06680e5024a2e1a072cb8701ca069c06681fb01d616a40cb81a91a260c040aa41a7a40621e20aac1b5272a1fc43fe89df1f8e0a540aa419781d603340d38d1281d7039470782f509ae033432887f30fe21ff47e38767032e03ac18d827f035a074458d86ab179d07463f1874d09b213942f3824d00e506b658386ab177903ae32887f11f8e06a403981ad163603ac58341ada262300c35a419781ca033417c8a630602467c58d862105520aac7438481100103ae27287e281cb03340fd80e5024a253455d894916cd03960a481d117fe229459f8acf183e121415081b526021fcc3f880e501d61cec3a887990e8a065c5318b9d18b64e54998925704ce06b40c18220832f12140da87f11f8e1fcc3cc819703ca299a110c221266a13941ad800084430d4c0f2c5b917e107460a481d110e62aec58d8afb06021214a0d938d272a4cc43f887fd02f20fd47e387672a2602cc12e830928f62c1a0e8c1d10bf500d698092f3006a0a8431d82bf0ece19ac9ed8fc906024e5492b82952a26404c1fa825d02f215cc0f280b304620ba4afd421b87ea0c220e8c2230bc60bd40e88a63193606d43f987f10ffa1cec3a88fc70e8a1d9c63a831b037e09fc125820922762cb444c8bcf0c760a5462d93952056079c18a41d19936088c0da87f30fe21ff47e387450ece065c5b388cf197218ec15091c9052a544c9e793db26de0c0480981832056079c2f481b9816607420cbc7990352065c03982190bc610a44f48c8f16ba27843b595fa836b46dcb4640cd8c9a3ebc32680cd023e06d2066c64d043603343ad9615000e04540dc421b82323ebc0dac5c3000d03360da81fb090e03340718119007a044402b91a9017e26b46358a2116fa2c4c2da8e86819b07ec3ad80cd059e0bcc8c2833c819b1d6c05d86ad019a48fc01f91130b2a178c17887c1005506e618b8de71cf23914761802f02a605d437f82230d59037623981fb01ba0cf401690750136444c882803f03da14ac2f08d830a5a06e4003811923a638b40a0826120ba08fc3ec81ef8cfa111a06ec0dd037307b4326819d858a001a06ec473256e360c826851920ea31ac26690fe811316d409340838eb618cc18b81fb010207ec09385b5000d020632681150232049c36485b51c8a3b0c73c8de70c9e00bc0a980ad02ea1fcc37f819d0e7652243f7400380e6000c2f0808103761aa495b85cb20e902062f0833f010219f429582c91b06558c390408182a2178419f852b0cfa020425692b71b0612bc06e80830c9502062f0833f1b06403c0128027250606e495b400380e6000c20992830a561784164955712da020c33e8d830102009c044913d044212b2044c003250614ac2f082c92aae25b495b8d830106104c0408027201e02240dcca0f22de41d2044c5e1250614ac16480032aae25b46c18083082602048078027017a16642fa867d095e426c04482a70d3d02269418a0e810325b433e802b2ac6243c0a89631068e07ec33f867d173207bc04481b92b56001c86389c70b6a2d12001c151010619fc33e92b70a5617841648d832506020429680bd1c96000c01590fb219a4c2c170900d04360c4cb0e869d064210640fd80070022049c2da81fd1d46341a001d2b70bc23ff404080bd28c617342fa833f0106360c7f9938100065874907909b0532115c15393510d3d0a6614c82a787720cb214cc69f23521462001c1fb0cfe4d240dc81ef05321d6c889800700060eb41d28f5c8533144c8bb869f05320cb20f7c67d06221a74876408182a207ec041867f0cfa14ac2f082c91b064adc941833f23b60dbc89289072382451425684b31ffa3e742f9818b2426464c16f8081164a16442a391770372483cad5911303de2f742c583a5000d07be7b392352a8a3dac6e983c7166d) (q (ReplayFast.packedGroup 6 0x1fcc39d80628107020c2f1800b0a56001c01c802d035e1934162801102c608ec023830d024e292c79281fd0b823d32041c083000e193401680470176413c325895b050502ee01c80bb12d64d8c0f68007296a011c09380bd01d6036410640eb808e27dca88877e817b001c6488d17038627da031c1bf008e018a05dc64d000e00b40df8297008e0c34aa48127058a00440b980bb01d63c940fe9131017903ae0238007165e44c4a978b3081770a5c18683f71e4a292c0f18b90808f002c01c82ef000e19342f0852b02be011c1c485c112be1aa4164827d194100e604080390bc6001c0058339017606fc0b98129282203aa094c007296a00e42f1800b067202ec0df8173070204a43a18d750ffa11e4a10865082ab333c8058a0d0e6d04a601c85e3000e002c19c80bb037e05cc9c9946d0fe649a45db40eb870a51b2049c0b30125022e3ad9113011500e60b98369000e52d401c80eb199d00e600394b5024e00e40e39131172203ae33581270072071c003862501d644c43be941104c64fb2075c0071672253c5af95792bdd00e600380bb037e3b3401c40d9aaf258cc53040b5814e02d206acaa9050a308205eca57050a2d0a003c0070015023e50d80e91201020e32686ad0025011e827802c800f049c32681fb010216d4047833d000e07ec040808f067a02f42f085310c9a011c6c182c9224a4b5c2498082808f023c06c8047024e07ec2da8081067a19543f9873b037e444c3ad8270808f03648278e4b011e049c0fd85b50a62011c06a86a90b06451404081fb067a19543f99363037e4a0c07582eb02aa188409440eb84a2148c10540d585820362023c0d9037e020404781fb067a4d8c12881270b6a01cc3368046811f036488980d901aa1a74047815105e20ccc24f821920b241d2047c0d90582178406c904f03f6049c2da80d5037e45144bb83c3099a023c07540d5810207ec09385b504ce121406a87f90e2e1fcc39d80d9037e14c413082070eb62744138d16b00c509862f0826084cf049c0fd85b50c9a001e16280070d910986ab7934c84a3148c10a424f92de260a126c42f086218742f1884705a1092e2f1824b0692094211fcf9300e508c61db822f895a01ca110d34900e508767e384aa841718943ed89f72b0d07c672d897883df176c38841098856369c862881502461ebc0848a1483cb19ac25c84dd0a82200c2fe90230fc1043609a8219021a06dc2e980c90a6257720e8c62b100506d621484c1093106ce34c960a835b291c4e68abf15aa1c6458f41a983f60d7464a41a7948603a4543419f833e0a144b0419f924624620cec68705ed05460a883bc832f05443c7418d82a24af20c2c1512a6106060a89018811f0544047415582a2365a0a0c1512c5104a60a8903e824b05448b4411182a24012083c1511fcd03960a8868c81bb0c341f08dab1706292c26d8f0e816b0874105400781b2002c05a855d000d02d60a88081016a19543fc877b01b206fc005864d03f6037407281171eea3d5c2ab90750736170404b8f5f0b124ad49d9862281cb03640df80e529060482072c64d010202d424940dd83f60ecc1bc8cc9022e046c06e9111135503760719188816b03648828011222606fc00581fb01ba045c08d8e0f22ae02d488880e4816b193c3fc877b0fe61cec0df83570aba0ed41d88e651d5e3cc471483e502ea02d412c94170645039606e811b022e036427e9105222602040fd80e513560f6483a875b01560444a9284e7020e3c9c794839b1e55041e0928eab1cc253e418c8106824b0044028812507360f947538e5d056e093a092cf511d52397c6e6876d2ca5039600380e5001504464d6812481bb13f406c910500220144889800b0c9a07ec7ba8f2d0aba41d488882591eae1d6c2e080ab1ed6374c75683d307363d7c2c28f7707d23254403827081134b8403940818102036401f9113037e19340fd80890eb6075c8b580dd08e610e206ec0d9007e015c3ad91130102075c8b5800b03f602249418fbb02820374893864d000e17042ae80c10446178409491e72586067c08890070302061424387f7165609da0a0c64d058a046408f82f103de116a06ec03f1f76444c00389ad0aba058408d845e810303640d8800b0a5e00a42f086a902820364005875b03f602240d9852f0c9a10bc7ea863302aa03740ce8007062e047c040415582a215fc2e0412981b200fc005864d03f6123409481d30112015c04d80c12c1e0674130855d23cd04a600580d9007e128c011c029004625c2092c1510d3a242419692af20b103ae707849c81cf2e0c0c640e5a14a535206cc02d0015035685186150ca10336a448126808f46849bf863b16da08bc5b0403586ee0fda005c04701d607ec07285af019a00d407180d901aa002c0d640d581aa13f407381490b5e428c3f887fd1f8e1d9c09281972a263a1c2798301279e097451e886b063a0fd414381790611049606a84fd01ce05242d78485115605547e484f307ea069a06cc047019a03940fd80eb006a038c2d7864d01b2428c3f987c70e76049493b86c8824b16bc0e88ab716ae0ac43048e0681b3039402380eb019a07ec00581d116d9002e0fd85af0c7619443f9873b24ee2bd4581800b13f100d60a880d501ce13542d78125044613d429380e1024601e40f2863b0ca21fcc3f887fd0ea2) (ReplayFast.packedGroup 6 0x3dc4f9823907720a0207bc66b035d017e02f85e1002d02d61038257010102c6295824a814302c410d85db000e14ac0508687002e135c1b386c9052a06bc040823b017a058c17e82a3041244ec34b87570bce1ecc0ac85ce8163135c04084d509ae0d9c10d86c9016212dc9c180a10d0e005c0e18195024619b40da80bd249e0e740719307254502c626a83670cda12dc26b93831006408c050821b01021b641e28c392881028626a812906cd01fe97781ec808b018c03f8126802f049c01c8295002e011404084bb0cda0324031807f811a1b22022c6c9008a0c1c064404581920ac402281810142135c03f8123002e04a4364866d0c5619dc9e884a0808b005c022809d897a086a022c1a10d3e005c336804501c627cc3644045802e017c03384d705de553c0228169026a14ac0f2404589ae00641b582d3008a159a02fc0c90d92018c09394890e821e7480d8743016a017c05080c9000e1774313825101620d6c33b872f0cd6098404e80d8816b017c0e140a181424d8a034c0690741028610586bb0139017e01c8013021a028426a82ef0cf6017c1de809f0a6202d430d82a91cc603dc28e86cf1fb503de26a803905de144407b82db0d4605b207bc4d50666250c8b940b5807204340d783fd03b213541de85310cf6028402f809f077203dc05a812d0a3a45cc4848faf0b860474708412d9fb641ac20490e10bae0b74096409f813e146a086c18102190796015821f20ae17540d5c4031f1503de05080f7000d05b626a961f212a147207bc2ef05c60be406485dd0c4e086ca998250814313541778139002e06ac0b680a12af60b9c2e383a106d224a407b802a81430bbc09c816d09aa06ac31082ab074201a40f5409f864a3f6a04ec2ef027200b448284d705de04e40d5816d27d205a200bc139002d01fe17786a302d602e401c807e802f0d9c0f28069012a027404f80a1002e0d140c084f683d71a8c01541e585de0d9c0d5816d0d460cac01541ab86ee0e241d0410d8072004a064c047007307940c28039026204d408691b50bc6005ca8b90770191057e0d782512a42086a086c1e5030a043401c84d502be0bbc10c82e12c5e18843d381aa821b467c0f280390272048c0c281eb0f62205c2f1810d14de0edc2f3919501b22ffc9e781fc83d7406c0f286c9053e00e40c294010357178c00b81ab0b1d00e60f281eb14be079426a852701c6057c0038039050e1b2414c821b010212f453c41eb8c42471201cc1e509aa0bbc0b581e509aa061400b807903d600e403983770f5107ae0f28185242907960f2836702720bbc10c8a15032e0b94034839b03d61a7a0f2c1af0cd6057c003862705de079410c91c505ca187c17c91a703860a1c2f3857483cb070c36484b9035e048c335815f050e079453785e7074507960af8287035e048c003862705f207921d1c69103a10326064931a868b04e41b383a28213070caea8109035d0546213844c82230d7c0884143858217040aa83bd0bca0bc40c283b90d3a11540a88d8302060d141af83bf0f5617340528409028640d471d8e47092e37ea1dfcd830a5611542f2961b23810ef60038287024e0b041dc83e70d9102c63df8172815f02c40578e1c846f08dc35e43b987720ef412f82ce877b038cacd81852b390ee607196091b010ed61d483cc876727542d38b70876300b41b0845a84e309c41bec5a5075a275a138c9d907562e120aac3ad024d04a6138812909b60552105c4b9097a082a0fdc37d03f50dfe1bf81fa86f70dec0fd435986b207ea1d7c40d03f50e961d281fa875b16b40fd43ab8b6607ea1cfc39f03f50e0e1c181fa875311ec0fd4143892a050a1d3c4951f9501ce2578072874712c403943a1896601ca1cdc3bf00e504ce0998072827704ec0394389878201ca1c2c4ed00e50de62778072827304e40394377886a01ca1b4c43700e50d9e268807286c3133c039435f899a01ca081c5e102050d7605683a286b7189c93e43538bc615e2026c64520550126024804c83d3454c0f4433f88ea0cfa05ac0990169008e00e8022869b07e4b28434b8bc6019a000c04f0001063e260818e86930bb41ef433f89821e4a19ec66f1775032e14080ca865b03a467f43218436132c103431783320f8a18ac35f03f50c46754865f1d7d0c3e60081fa81770a8c15080ba85ff2fac02141098bce042217dc2ed094903ee86b80fa826f04dc0394007800e344217bc0070ab50b7e00383ca85a3001c48142cf800e2a2a160c0071a290ae600393868563001c9fa42a7800e1cca14cc0071be50a560039502850f001c5e54283800e2f62140c007082109f600390dc84ef001c5a24271800e51d2133c00711f5098e00388f684c3001c47f4251800e338211dc0071849086e0038c928417001c6434207800e268a0fec00716d507b60038a348387001c68341af800e34620b9c007192d05560038ce48253001c68540eb800e2e4a06cc007198502f60038bd48177001c5994083800e2772040c007197d018e0038b8e808f001c5564039a9fe01ca016c42f00e5002e059825d0435001e0b9808100c6001c01c8047001600b40df952f176d001e01c80072725018e005802d037e011c5eb909d0e861ff41f640398876002c01c802d037e011c003808312d605cc0aa80628107049c04185ab00c7001c005802d28da))))) (q (q (q (ReplayFast.packedGroup 6 0x25d45798b5f062e29f2040c07117e901a6002836109ae134c03680690bba412c6118a650bb62eb453b891d09ba0ea42844069800a14ec0ec806d0b420d8433684d3096e01a48a78419052e0fdc2a685691da101a6002836109a6249c29d81d909ae01b42d0866d096e1064092854d162615a477540438b4e292a011c023007a010c89990d7000a01b45244043800a19f4343868b007a010c30d866100cf1574a4f4043800a19f4343803d06ca0d84021866123b2185c83a809b06e21eea021c0050cae155201ed1ed083211648f6845d258e00f402180050cfa1994324861b06c2249c0df806d20ea127c04b809b2a4a03cc1049617072e4b4c0738047800a01b47588dab028a0ea47af40438232117201ec4590d161a1c011803d0c2e27d47f280d0807b001422c867d08ba04643324023808200f422e4007800a1a648969611013d00160218047000a001c1268a5e800f001400380470a564e2c021826709a61794011848d068200940e9916d042e23d42ea867f03560ec428d85ef06f2092475a960a80870a9c20c8043058a010c02380670269011e03480810d92011c1038307021901a60348081854e106402180ca80d30014040802d14bd0196032806881030a5404e86c904a2020427281ae810310ac336862b03a23f1c7eb808126ba06ba040c3b70716001a03fc6270cee200c99187590439018e2ed80a2802706447ed400780c6001400380430026135c34f819680c7001400392030025017e18a84c30335001e021801300ce0c84143805f0d92081c05e80070c4e0a0c33b87e72036293403f405f808608ea022c62103123f1417340138026010e002804309a60114016848d0a190116002804308aa011c10d86c900860ee42ef84bd0cda281c041404385a2010c15381c3017a06bc128806307520faa021c04501020d2c364862b2baa179c29881b7000a017c0218321035e09440e1821b0212142c1c482872cb61c22022c29500be0c8402240b587063d72051c31527c102861b080d88103020405081430bca0b042e08155071a028a050c0810b824adc16081550b82413c1ca80b501420ee471b81191ec502d616081550b82028e20c82a71f4602861c18250810306bc33583bd13961b2400381c3024e13a410d40758146410202ed647013d0016050805d0446020410d84c70c5200140d7866b00ea03240c280bd038602d412840758d92001403a40a18102086c2638005008b06bc3358045008d0176364805d01420c8400282b9249e019c05e405d8d92004c05082070102001402e80f71fed017605082b901020c84002805c8143017c04082770d9202ec050823b0456011a050c277017a1b24002862b0142018c10d84c7249e038ca1f833c816b24cc0c7403983c630fa002c0050529005e0748150800b005c04082510d9200e40d7863f002e019c05e823b05fa0a1c295821b0d92001429f909f04121ce4a6991cc800b0014167403980ce02f411d81af038629ac07540178072176408881c3043606bc040867500c613fca6682a70d920a849fd8207002e02f4181880f04a100e63648105007202f410d8287035e020405a896b0386137408e8063060630e44fe411d86ae0f2404886d9037e4e7201cc0810852086c01c820700c61b2427f807a820b019c05e81af010204140e186c905be0a1c05a81630412047429f410589fa08ec2d880eb84fa1a7c10380a1031903661c383a081630e0c237407d89fe1b5203ac32100c60b3ca1c406785ee019ca9280390432178c176933b00ea019c78382f9007202c40248219000e189c190880b0d92187c8e682870bce081c56b80d901d6254c0b9407580ce54948ad916a80cf00e417692fd14de1724033916b06a64d32033c21914de4bf420182ed05ca178c0338075020a04ec03e801d1f15041610c8a6f25fa100c17685e303d2297203ac219216e0aac17682e500ea4bf2024c2190bc6019c17681050c3e0aac2ea812905ca012417f8075812e01d4b0b83892955012630f82a90c420bb42c7916b06a60a6c04b804903b504a610c81050c3e47348d59525223207a417f90b922d5041610c85e305da11c48cf90090132545c99d40b18162041404040b18bca0bb40338219228a596c05882c50e120e240118927025210641538f6c820b06bc21d86c90072081c15c82630476018c9d8810504a101ce09c8072810750e40414137854219043c54135861a09dc7a3412d804a0aa480681b10312585a092c73119da08a4121820f059502a67c6840b149500161dc80e309aa099c002805f017a0b7c096816f02d2049409981370bb20a541438def00f2058c2958213042e09042b380a92ac600ac1c28377045d04b611d80f705ea4ab43648047052a0204263805b24de16343ac957e824b0ee400281af0476038c26a80f702de05a40358123027202f40928d81010204b402d4125827202f409181af09aa03dc1ab8329024a297c0408629098e27fc812878709b208c41ee41258c3218840168124800b038c26a805f026a020495689ed14be1b2c2468169049a0014aa38518826b017c25e8629023a04d402383b9017a08ec07b87db035e1d84abb8156826b0ee402f80bd0476038c26a80f70a4e048c0d78677025b1d64ac686c8823b038c02f83b9017a135414a852702460b7c0af410d8c56011c10d84cb052a) (ReplayFast.packedGroup 6 0x4406a838f0169027e0938edf1612071c0518a9281070014093803b01fa3b7c13f81f9002207dcad4403b9dbe028c002801f004e1244247811702361d6c7308e251d56031c107808306da027c01d8105267e3fcc14e8f6c820b3d546e88f651b96051c16694da81473b7c013822301423cac3ad8dd1016e092408d8e251d5601bc36295fd0d62004412c871e814302843ad8dd08143088c00f8027022e046c9a690b11cc23894755826f29f24632013c005003e009c32482330cca19ec33f875b01162904002801f004e08cc32486650cf619fc0458edf0aca3dac14b8ced01463caa045c08b03b1009e00f80a1066a00440888edf020a0e5c1ca80a51e0e009c08794f8822302841cb810d813641d2082c75b1ba2041405f81a51e55041605090ad00ad03ce20385f681433d743ad8f6b074a04f47aa8dd122f23dbc7aa917b1e5602642e585bd1ee20724485801103ee26ba001c127003e00149b184731a1254fc20c8cc119c6309c5918d730352109c4d28fa90f3e1e643a187bd0a0e136c1b380a11aae3d54921836d041a4e8c32c80028143001432e8b91291251ac55793a31a25012668483a919c5001e003804880cb0eb468b4007800a122c01180068093007c082810d00ca01241b0802d020a0434032810907621164079946701410196002848f06c200b40328161000a007c1b0802d1866555c0e985bb22da085caee85cb2d15043600f800506c200b41fb8297091e0ec422c91790232413406c916f1d463422084c48f00090416002802d29c9040600f81d904520fdc14b8d4081ef001429585e10d320d948e089070c2626c428c40f580464144a1d40eb8706338a04ec09d164502c600f8ad2813b001406c8b13127202c406485691612137c1d483b52b5e179c17c86a714de085404e40d9800a134c2458699000e14d408c83b080c7132c03140d7803e3024a2d8ab88163035c05880050b7619242ec88b4816302c4002409d891e027206bc005129602c6324848f004602742b283d70366001204ec939162610642b48b0907521ffa047cc9f0102330400f8bff195a2fa45b4408199822bfc64f8b69024e007c0028bff101a13941af856280db071c52b401f800a0b0c00f40699b065402030c3832b7d007e093801f16e6001400f825f011e2e0200fc005013a007c034825f26c60184040806d08e603b466e808f284a32b204ec0610fbd023e00f8069013a1ce43a08fc70f3a47ec0478cc116d20bac26f8dc7176d0276002801f00c21a6c06b82eb065e023c0028061013a0204036847323f6109c3cb87a101b22e445c580c909be02c206cd5c701b1035e040909f24ee2cc200fc00501ae007c1788061013a1a6c19780df929e0366076899e81af0204074801f05e2023e002806100d232ec34d80d716d1007e002806900c2020434d80d9003e03a406f82eb065e2da40768cba803f007c0478061013a253caa480ec81bf0014034825f26c602740408fab2b1e49ba06cc08100d2071c0d3809d1249023e030809d133d007e002825f00c20274040806901be03ac00f808f01b20eb41388cdd133632cc9338cfa81d701842de408f800a020412f8069038e33b40808a1b011e4e3c52a408f810201a404740df80c202041d581cb0b7a0366002801f03b23b92030c005013a020403494bb252e1684093806104be4d8c656899919fa53dc38d4061800a036494b85a12976037c03484fd26c6049c040806119ae039ea7b859280c3049c040938f00c2072c5c340df800a01a427e9363024e4a5c2d094bb0102330465a866b01cd036600292970b4252ec03483b926c60274040812701be19ac06c8cb501cf072cab3854c81b3001433580d900d2049c1dc9363010201b423980e9133a072c07a94f7124a0cfc12785e70f3e1d0caea838081bf02740408069198203a44d240d980d202044c780e9193d03466cd8d9d073e032e6d28e0880e70d9c03940c98c7a18fc66e40bda9ee498205dc4df1a05027e1b680df1ea9027600282f30d360cdc889800505e61a6c19b809d05260cc4036811b0eb6015c041816f12420b743db409d800a1a6c1798331066e09bc82440838eb62c52040c083010213fc57940839612001416180832976097c20c8b1327123d548288f5d07062c72041c00504be2c4c161806906da020c9c484191ea9020e03487750911020657f8069829a0012033c1392b95010e00286490b76269c9c095f6807b137c66e4023800a19f401e8feb06c2134c49386610c9218cc30b861b0c32135c345868700da008c021856123b20e34725925b20ea077488281150b9604b406e4043852e249c33684b7024a54040ec803500860fdc69f8ed50cee105c3a1837d282e06b458d4043852e12dc0218c0919ba0ecc4e18d3f139d010e14b84b70d1610ac2728ed51a9212845a6899302460be41718043024d00d614b8ed7006a3bb201ec00500d2135c345868700da00f486b808b149100f600286870d1601a403692550102019c01e40818d0e1874219843108a61c242b34069800a16841b084d300da01a44938083182e00140368c0906c2134c26d83a9000a01b420c80811f59020e002836109a6249c26b806d013a106414b808300e2027c7d68f3d01470ea44e1409f89ba53ba04ec4d31626134c33e8005024e33f454f8b8106ca1bb41004083824e)) (q (ReplayFast.packedGroup 6 0xdfc0298092815312d41d48cac800300bc0a98177017e03040d180a92336043cb2680c700021b7c1ac87010dfa3cd2087ce771ce204f473740a982ee167c6d68e771cae533418c815e808b025c04c8143006e003405c80bf0182026c0148045023202a409a86e50722011c0e181d1020e12d40da41079f3638c47cb8f371d76377c07bc05301bb0f940a98092808f011c7c28f8d048a3e02023c0471f0604f47bf40a9808a045401b800d0182026c01483990b7a00140d9835f1f1603da023c4eb07763df2002c09903ea026c2fb8097028613e40f58eb103860514a6680a91f4a140c00240458036011c00680c10136025c0148025022e0e440878163024203fc05b84f90089011e01b800d017202fc060867b0cfe05a40b687c126c6009c023820112ae54040c9866f0cee1d0c2318071024e056453e81e508d6322a023c03702da003405f80970132050c04d85f70b7a07d402389bb024e40e411c8450808f006c0108025236219ec2b381b120ad00de00680c1013600a401b800d0182026c014839102c605cc33d830f03ba1b9201bc39923360c3a006c0c10136025c04c8025004606cc00683b109f2011c110813f023203740c281af006d03e673f812681bb00a400d8021004a025c00683b1008e026c0608023036613e4110813f295604640168459013203748d882010ab209d206ec0250042006c2de8533020d011e00680f907610036006809b005205ac7c58099023208042fb91c0808b416402381ea801b02e4060816b0042026c01181b3012e45c401483910132116c230800d0e523f140a781e9004e06840d685f70cf619fc0dd91f9008a03720f4c99900e225d20d0c02308c205ac2ac80290136116c010800d1f16006c01291b10f75053e46f8d9d0776053a0b5d12302d5037608a80dc82d7030401181b3012e19b405c80bf004a1164230861901c6046408b81a1004e19fc2b487c12a0207a40c983a7054605ac4a0902c84bf05a428d421f804a008400d9089043e174201bc02900360084a5580252112087c01b82e083e318a4315803a83d300a400d80212956026410f81e883cb07c40f28b6084af1a9c5914239847253340e14251aa7e3422126c027023200220f5c15103d625a466841d1838653dc0e84035a99a334200fc01f0069001618880048153007c054419f803e067a125c01f0495035600f80d483e3007c0f840dd803e03720a2c01f028903f607e800482b7007c0ad4249803e270a123c01f07ed090e93680048483157c002423b8a6a001211cc3d1000908de00f951684671b5c002400d801a0012118c01f147108a600f8992843b007c50f421b9542001210bc01f1565030e00f80c28427007c4da420f803e4df2105c01f1379081e00f90b8840308cc00241ff934e00120fec01f069107ee00f959683db007c78341eb803e2e0a0f4c01f0625079600f8e5a83c3494c00241dd8f5a00120e9d5350009074600f8a628393007c9a641c3803e27ba0dbc01f2bb906d600f8daa836744b400241af803e54920d6d49b000906ae00f91e88353007ca6741a7a75600120d2d317000906869af8004833747cc0024195a3b200120c4c669000906167f7800483031244002417b9fd600120b9c661000905b632d800482d31a6400241638c9200120afc01f17fd056600f8bf482af007c4b04151803e0c320a6c01f1839051e00f829a8287007c1854141803e2b4209dc01f159d04e600f8c20826b16ec002412d803e2ac2094c01f1685049600f82968247197c002411d8cc6001208bc6650009044600f8a68821b007c59e4105803e305a079c01f184d03be32c800481cb007c5d040af803e294a03ccec726b23b42025c2f502de039403c82468063139426d8d088013001401380ef1c82197c32d83f3006202bc719875b22f204547028009012e026c6f584670096008c1d8845b2c161ca421991712c2e38fc6fb850102f5012e01380ef1c8202bc7198031022a37ac70281750eb600248bd8e1d00a6021470b8259137638340fc89c100960c9a042c00522f20264020808503ea16ec88040af9f3e00c6002802701de39041f98e2f027a38cc1c78e17020a387412c875b001202bc0288657021a015c08a8e05013237ac0ba811106a20d3c71c8a010062390c2c280f280633a4c1f786bd230e00c411181411c19044600280ef1c820fcc7178057013604f41c88e32821b00140828e1d01de39041f98e2f0eb6002409e8e33071e385c00e803f1c1a459c4e04105800a007c71780ef1c820fcc09e8e331fca00744da839081df03bc0138e33074a0412077c0ef1f3e38ba077c02701de041608f8e3c816f4c5400240b5811e260a051c66b03a21d143158301009a15c2050c08f12fd027e04789468107007c604403b811e24d201bc6890189009e01d810d004e027c01b8043072e3d740088051022e046c3ad80831cc238946e880b71d563cac063802f02ea096405180a106f607ec14840a3804e045c7308eab023638943ad8dd1007600fc04f80110346075c111918d03c2049a050c2ad06fe000201bc005013e0044028803b004e123c698859503b23d541c882231eba0cec08b811b0eb600fc7308e251ba23aac0ed80c7006e462c0d18236813f441401dc03b1e56020e00f80a1052d00ee002801f013e049c01d80fd1dbe07fc0fc80831ede) (q (ReplayFast.packedGroup 6 0xd40038109195a4d8c5898473170233f40148cd0804b049c008802b083200c40038109004e01c49b1800708e631ec5af856918e200a464581ff0a5204d4012867b0592158413d9125034d00c6003810926c611cc0218419004e01c463d8b5f191615a46388029a9ee5434a35402581fa41540214011800e00ac014811b004a026406081f5004e0044018803b824e32440f18b5e806301c44608126804b1d6c0b2917900ae00741ca8031014a106c06d81310266009c7c58dcb004900c602b801b03e645e483a875b01c2059401880910b7a03e2012c1e5004900c6109812521ca1edc0254029800e04240148031006b03f48828042806302d4003802b024e0114008817f1182046c06f80e91bfa0664041938f025100a60159363006a00c409380290092057c01d808f0142209c4c089870ede19ac0674049800e11cc03082a100ea4e3c05e804880eb337403a83ad01ce336a03ac08302963372030c00708e62c4c03a80c9010a53dc22787970f3e3f1c3d0876700c2035c49b4061800e11cca3d84df00c20502042c93b02762fa45834075963e2c2c58d81e30c8a0e0c8fd87d113c900a60939363013e09c403a8b13157224ac096819919fe00a203ac0e7170d011e0cc832c808b07d40f98099242100d60938007006a03bc0228047162d0116003802b006a03bc0228047875614e2022d363000e11cc050843f008e01246898cd7029a2fa45c3403582c600ac9b1800708e604742d08031024e00d402280a10092335c9c78b8680932df4a128ccc808f262c4a6938f132d01169b180e7016900c6093802b006200d65898b09016224f455e8be9164500c6221800700564d8c23980b529ee03a4127894f14b21e7a015c181000d00a604f8127157e2e244a880e6804b3d041228f42801320143024007801200ac0148125006a001c012803107060354093403180520922012c0311e59001e0148025024a00d4971800704923ca2003c025006a4b8c7b08037000d00ae012850f0481009601a8127001200a4012907524b6413c725803f000200aa012c029024a011479690390492035419a8024808b009c02283bb09d6011c7a891470a31011e0c4816920a227ecb0580850021011677083bb09d63b748288eda805300d43ad8029001205a411d835f033a41d4888809701363f6c28c4029808e444c8bd811702f6185c11385bc801f41d401f800103b5001e0228029001e05a40c4811702c64d641098125036e16f41cb831f25022c7c00380f0808b00a402280c3004d0116022802909d60eec05f917b00ae42b47a8404582c6045c0b48048805300a401ac163022e05a40044031877604f4013904d1e4d00a668b80450062029c0f98029006a0e640758f28806b00c40f9827b22da091a018c1f500890026007875b0832009c1dd807522f23e7c04a916f000200246e68f610a0a32141e3803519a23d6c011858100620e246db4075801e106401383bb09d61d6c7a88ff31b9631ec1d48c84806b02a401a8c9e801f003c03a8163022e19fc33d82011e5a1d6c0458ee104a624341144075801e058c08b8047842602fc889875b0461003e0238f7322de01d40a3800f024e024c05c91c1015607dc81c803f1a7502e620081de8157174c2eb867b0c2e045a049c0471ee6107c013806f820a06a40ac4047808e337405d8d16808f05547ba80470de206dc2e5812720ea40e2023c4d9008e3d7c94080eb04f25542023c4d9066a0e5c0f69551008b049c0768b90806f1364272835f04bd00be68494cd198100961c18f5e804304141808b80802707b4009400f80ea478a006cff3228e08ba004cead07763aa2000c00d0182003cb4b80011d823af409e919b1d710006b4b80c1001a0114023800f001200dc017801b0132025c87c802500520084a55810d058e02ac0d1800102a6024c7c68f3b1cee42cc79181b123263ba474b909700dd024e01b80c1001a0114023800f0012054cb4b802f0036025c87c802500520084a55810d0152466c0878175018e56c41ae86dd299a450201bc02901360e44060800f017236bc02282c7001a011c0048025012e00a400d8021295604346f280a921f23644ad886dd0dd244346d080371bc204f46ee86e50aba02148d881bd0126464c6ec400f812e43e4b4b800e808f009400d80ff035e04fa007c00f018203740d7804681bb00348cd400f804a025c06080450052006c01094ab021a00dc00680bf0346037407b84eb07763adc042800e81ef003475f824523363aea06ec025001a006c02282f9012e030401480212956043409f80ff006e02e405f80f7017e02e40908245018202ac083808501b904866f18e351e72054c18c815681ef13ac1dd850501ed04360d9868b2c5606aa07bc2f9004a006c0548b13195a04fc07f80f7021a04840428e2a827f00a4010801b04b5043665680f70242386c70a8319056e0432090c17706ba03a4b268dc321761bf207bd19b1cd9037606e8ded1b2639cc07b8e5881bb013c0908ef31c3236f406e8f0c824305dc13282b70242378c71a95e3075e0c8a090c2b704ca05dc12283e5020e0c1414583231376417c1c18de9069a387a007c4eb077602a475b8ea51c9a3a8400789bb03f23a62049c0b9017e03040008dbb1bca37146c882b70632057ca66810c80030304004801b02a600040548fa11e76) (ReplayFast.packedGroup 6 0x55a01ac901042d00ce00080b480470fec7ed4001821200cc011804f22f2025400085808067008c02784608057056c0944015824e335c007c1cb20620c04002946b0396203439c822d28960fd43a2817904ba09b2006cb69031e2dca003d16d0bc60bb410c801514dd00162f3856b001a00140199138800b049c007800d000e15ac2de80590eb6013c0df8045111a2af404881c7209a01048bd917914ae4c640ce800103663d4c002400f8056179c2b58007001e0032016c28514ad003e0229075001e00fc15980990002155c09480c5041200b2015c00d000e17a42f580450ad616f4a658091209a013c02c875b006a15dc0158ec8806b382c74c8e511b6a031c056817504d100ae2b5857707060eec03c824d1d36126c729400d8056001c2f3800d0d52178429592b7041206ec164802d837e2af40eb95370a2d0036093802d0b4e0032016c007170d003600680070cd62da4012c81116bd0036016800716e62234093856b0cd6179c8b685e303e60eb401283831e220424011800d02c20ea45c38b810a6e253c031803a8057001c094400d81ea3e9a003c00d000e02c2006c0070ad60c040068029024e05fc0aa831b0ec61c54102400d800e179c0068301148645b401a8b170056049a01ac5e3060215ac29d812702fe07cc2d38f09015e0544176892c801b001c2f3800d024e0c0458b802b8d5214ac5218209234e2b1c5d9901f1cf500560578c4a801b14ec89c40078bd217ac31e866b0c560a8401585250116001c2d0800d0602014c02881e300690036015800d0952049a006c007008a00ac1508425012e057c011845b08b2038c1ab92ab217e049a003c02b002a15bc2bb806100e219d425b8075013a10942b58083000e0d5c8a187cf0e8649dc071810908b5001e215842527b2117c39c80071f8e003473a82b708d21f8a03ac4b70cea1494150862b0c7a19ac29e87e90f8a1ce43d1835724ee038c222815f047e118404184731c0101c6030808b0bce024c03082a10c7a01d43a38815057a020c0388469206501c6030802b00ea205431e82a10e8e020c292862b0cd614f46b7873924ee0abc07180710a921f9a038c66b0fc609cc272860d00e2057a042c225282d01d601580610c7a0a84335862b0a4a1fa439d927701c60274041842b00e304241d84061802a078c028808b00561494150862b0bd217ac31e866b060200d603891c9010a01d43b087e908d2018200ac08b00560a8431585e90bd619ac04f83012026014c20a81370e8e1d242d3873b0ec6505c18d8545002a00d204fc02b0b4a022c29282a10c7a179c04183830afa1f5c35c8093057502760af8097884e020a049c2f9022229bc0ad408b805650642ee81cd0e7e1f2c2d291fc8057022c0a6802b019a1cfc38b80930b42049c0f181c70405024e04585e70bc200ac3548209019a1ce48438e7b01ca087c295822329ae4ada045c30100560a84115402b854217a42f5856b0bce049c0f18093060220341aa81370e8e1d240bc873b0ea21d8ca0b831b037e0704144802b0452022c477809d1799022e2f3808a8057203418084d90056179416c8151012d027638e8e7a812f1aa429592b7012208240228393227601644b48bc0812715ac0a681110d52040c104815b01ca44ec80f804c81174c6453791a7043208dc30f900880eb0c7403a831a810b380c03a92e680c30a8404183010bd217ac31e8061010a169c2b782bb107601c2042c0830c7a17ac2f4830100c2244c029407582ea06e2038c6b90e9220743b19033063a0dcc18d40538a4a0a84180863d026e0aec54b81790e8e1d2c3a4873b0faa1d8ca35857d0636014c0dc40618a4a0a84a0c80d30e7215bca0140078226001a02cc115000d013e08c80068097047c003404982da001a022c123000d010e1b38196806f091c124863f09be00dc23a901c806f057c0148a86806b149401a81c5039e02cc01b81cd05421904021805100a60afc3a587d50b4a15f2021c0b3068600d201bc17905421904315866b07ea138c9e78815102e1cec3f4874924ee472417487010e1900d629283010542190431594e726de2a5c73e92451c0607140e681cf102a079c0ba80b30e7649dc17494ea8063072c4ce400b845a539c81d9031289605e4027800a805b04240938035235a00b43368537006204a40888105016212e4107808c806300d429b8127006200dc54f8b811626071ca258d08806f00d40938031021246b4016803714ae2a4c26d92e7155d00de01a8127006204248d6802d006e010c58484db25ce2c8a021c035024e00c401b8109235a00b425c866d038e0234a25820c806f13f40848035235a00b40928b7309b6249c1d48f3e806b049c01a809d0c56071c01b80450052010c0e383e3289606644d24045813a18ac094815701e65224262866b2036083c3f34037806e03640824037824e00d404e81c70c5600dc021c94f172201645af4037806a00a4093809d038e5224a25873f134a059ca6f8c94806b049c4928a9314ae290c088810900462abc4068be909b2097c54f4031805200c429b8a9e806304248d6802d041600a452b812b09b62034557402b805200ac54f818114ae203401b820a805700a452b880d09be082a014c285024d009e0cb9500804b0e5c04d80a50aa100460a6899d170e335c5f48d12800f0094008802b024e)))) (q (q (ReplayFast.packedGroup 6 0xca7b80b10cd6168429d894b15e6131c2f1800d00fe2b1a008c00115fe2c8c33580030b42189c29d801104ae53dc4a58af3098e29c2008c00115fe19ac00185a100222c744088af28023000457f866b29ee000c02482ed0b42063410c8531096e092c0df85c51ff500362f380052baa2c72005c00115fd001e5918257163a2af40bf8ac7000a0a9461f4003801a2af400180b10602001c00580151626090c0098163002100560068b090002003455e800301620c0457f800700160a3c579400d8002001c0058127000600340af800f16d1003600680070016000c33580151702090c0b18011004a2e2a00ac0070016049c001866b001e0414121808302c6109c48d8138801b000c003800b024e19ac006800f0106109c23a90d102b10036003800b00062dccab2818e800f00040938007037e000c006801726c6005400c821500d2083ca25903b06ae539c105846d006d0066000801726c600344ac8007037e000c33587e72036505c058812b139d005e00381d90bc2000400381d90486185c827856105920dba00ac00d024e001c0df80030042041458988431e3500360008abd000e06fc094800314ae00a459a8b3116d2049c335957916be3fdc02d84c7129e1d0c17782af053e04ba005c007037e000c0058abd02522e1c0068b8b0c7a00149df81031661002e0008007037e000c00a8149002e2c5c0a688ef191632d4a0b944b207608b4a73800b098e1d0439d80610a021e74ae24017824e001c001800d002e02c458e817f060200149178c3f102e18243e98155214d005e003800d003100560038015002e058c121800d000e06fc001814d043a08b200bc007037e0054a0b87390e8a005c0a68019824e001c0df94170e721d1400b8139009a040c01540178542049c00381bf00060c04818944b207608b4a73835507ea09741448175046900560008003000e02c458b8301001a2c740bf8005187e0a941f88ac6801b00040ea85e5034a44940ee4007800e0032008c1270b4e14ec0018271163a003c09c400d801a058c00892f90cf6012c0b94011801a058c121812700062c5c5c3814d23222032006c127001a000c95b8b17170e34341508005007100360068007256e0532003c0070756049a006c0110a76000c18095830002001c0018301002214ec138816304860034010401180060c0400a40078022001c05894e30005001e00380110026090c30b816300062c740588b17000a0a34b1a812a8027090c0b180030c662c740bf8005103215ea008c127002200ac00882f9256e001c121861b00264b4c85b8211002e00640c090d70392067412f4019800206040c58019070a0fec202961706ea0c3a00cc18102d23f6c1af87770a41005e05b819b00ce04c40114013800e013cace90d3256e001c000824302c606041b68013013603041cb830e802700041b6959d009e090c0b1818102d2015c00d8019003a07cc1ca8013061e0344b08841d2c560c92009c031006a067c7654011a56e001c09382430c2e058c00881fb00263b9c00b8f0903f23ccc1098207036e5aa413591cc802f57f4a4291cc802706040b48151035e02bc0f682ed009e004c12f805d0cce022483f40138d0e135407d40118486185c0b1804f2b3a005c008803b03da44648c2868706be17440099193003e032c018403b82a2090c30b861b02c606040b48521064a097c06091190322199c0d5906b0bad005e0928ee71e66072c1144011824a054416b82d505de032c0858924800f001c0088015a56e2e1a008c001000e2af40939363000619acab28778800f000400381490022049c9b180030cd6190495b80170602005457f8b1715e60d8c0b840158006049c40684df0029005e000812726c6000c33580b1029a00fc3bc4011824e000c5898b81020a002c0e592b719f9001e0008003000e32b45898b81020a26640748058800f001c0088001016a049c001803b002e263c1fc894e802f000c023945b16e50046000800703e24d8c001866b0ec21cec3ed92b7024e0044a359582800f000c55e80b1127a2fa45844003964600045c880030cda19c433786030ce6001c6608bd71b060d5c03d8a79134a038c0444007802e001c0794017800619c45c881270486058c689876f1a2d001e0008003020219bc338866d1722049c6608d091a262f5ca35876f0bc6086400387410e76345c37c876103fa17d4031862105f6051c4d2916f00e5000e000801726c6000c5c881271a26072c11e945480c700049b18199274203a418e815d04fe00ac035916a802f0004660824302c6000c5c8812719c6345c68984271235000e0008b910006018c2f2806502d2090c0ca8617037e0784b01808106ae505c3a0879d19c62694264801680cb049c031807500ca00040318d092aae01d40f9800319822e440938ce308ea3c5c0f18d1680eb179411981dd034a0d1c10d406380022e440938063024e2abc0e3820d192a00045c894170e86016c040407181e6345c5418aae80c74d8c106808d155d000e000818100050186059830105421d1c40a91c920264f3c9b7817504b20fd412a86950611016618092770e721cec7e387450ec24f3c9b791c906360c7400283f504ba060c136405180023302015c0510055014e002808680a3463ca9d404180022da201fc1590bb6053201dc001016a020c058812924ce) (ReplayFast.packedGroup 5 0x11f440a800f0cea12dc00a8553002e097c3e781d9024a13643a1946b055e0ad45c885ff08823a74819400f800e002400181270b421de42ed823d001e2d7a000c0510032000c0228007024e002c004800109aa097c26c880d008100060e5800100be0042006c00d008500760068026803700348404017801a065a000c0011959005600093628027000465d400b8002002c0508007170e004c25a8cd6802700044ce80a12b8e1d043ce80e9099212fc224400b800616840038009024e00cca7b8769129e003c4d24009800200340a6815f000e53dc0048003007e05642d08045024e131c0e5871b030e1c2c0f7815701c603943e784d502520bbc3a18521064a50640b7841d00ee0442004c00106da05340af94f70002057c001810500de1064a6681d2800b002c002814d0002004c00482f5000a057c093856b00061794022817d0252078c0f0806f0832006c0824009802a049c0098009000e00142b581030002078c322815f02ae056c02a4015801600140a640098252001600480070026049c00b8015000a2692004c001000e004c0938017002a001400180450bca15ac17a817d0012078c0f0841904a200bc789401ba99a3c4a004c013002a001c09380171722001600680030b4215ac31e80050012006c17a810300562cc414693bf04fe26dc0df875b0339006e00185a10012253a00cc0011969005e0a48007024e004c2b580150bca005c19c8b91000a00ac2a18b30802f00042f28149011e03a42b5864503c61e5419c802a802b005400580030b42049c0048b86802b002c6894013824e004c00b8157002a000c2d080071506005c009894e802f00040038015038e023c07482b50e7e059c38b80030b42005c1428fb529be2d7a00bc001000e005404781c701d2000c2d081290542078cb3140158222295c00380030b4215ac00480708027004c09380071722000c2d0856b00e1004e0938017002a00b4003801500da00140038017051a005400993c914ae19ac8c782ef16be55e4515812f2036527200bc129002b001c0f180030b4200540e392fb2911005600380050542078cadd811080270004002800702be049c02082a1060200e2008c00118e1002e000800b02be004409385a700122da2008c00b00a1003602480028017049c2d3800b172219ac012400b800e049c29285a70396021425481e30396169c150843d2cc5001e0038126801300140f183010015001e59180071486000c004813501622af40298b1c800f000c003800880174f3c61f88170c121b1a003c1350206001a004cb1700160034092853b03b202c40958003008a0024a968ed2801b2c8c008800115fe)) (q (ReplayFast.packedGroup 2 0x1409c8001000604d40038127000a00f440640098002000c09a80051a2d000600580010cd619b400681008003049c0058009000e00040078d13170e203405184d9033633f426e83670039003e0018127008a002400384b7002a097c26c8b87101a344a000c003024e01142d080010016001c00494f70396) (q (ReplayFast.packedGroup 1 0x2409c80131a2e2e2c40684d90336267c07495c70e82006c3ce835f00fa3242004c001000604d40028b8b0002000c09a80050012340c0008003026a) (ReplayFast.packedGroup 0 0x380050002000c0938045026a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32080 : (runProg 6 (evenMask 217) (s32080,get4 s32080 0) p32080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h100 h102 h107 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32080 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z992 u28 28),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2018 71),Z5615,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),(R Z7074 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4331 u91 91),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1184,Z5270,Z1184,Z1184⟩,⟨Z2253,(R Z5730 u102 102),Z2253,Z2253⟩,⟨(R u126 Z3204 126),(R Z7300 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R Z4904 u84 84),Z493,Z493⟩,⟨Z1560,(R Z5380 u90 90),Z1560,Z1560⟩,⟨Z2461,(R Z5842 u127 127),Z2461,Z2461⟩,⟨Z3471,(R Z7594 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1771,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1771,Z1771⟩,⟨Z2643,Z6893,Z2643,Z2643⟩,⟨Z3663,Z7772,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4071,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,(R Z5172 u84 84),Z1070,Z1070⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5644 u56 56) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2963 121),(R Z7129 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4431,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z5297 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2321,(R Z5759 u107 107),Z2321,Z2321⟩,⟨Z3317,(R Z7416 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4931,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1634,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1634,Z1634⟩,⟨(R Z2506 u80 80),Z6046,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3524,(R Z7650 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z783 u12 12),(R Z5050 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1823,(R (R Z5518 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2666,Z6927,Z2666,Z2666⟩,⟨Z3716,Z7823,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4167 u84 84),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R Z5201 u90 90),Z1108,Z1108⟩,⟨Z2149,(R Z5667 u100 100),Z2149,Z2149⟩,⟨(R u57 Z3031 57),Z7165,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4524 u102 102),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1366 u28 28),(R Z5327 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2360 62),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,(R Z7479 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z647,(R Z4952 u91 91),Z647,Z647⟩,⟨(R u1 Z1674 1),(R Z5438 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2564,Z6359,Z2564,Z2564⟩,⟨Z3569,(R Z7733 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z866,(R (R Z5075 u84 84) u90 90),Z866,Z866⟩,⟨(R u117 Z1914 117),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6982 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5232 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,(R (R Z5697 u100 100) u127 127),Z2188,Z2188⟩,⟨Z3118,(R Z7252 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z436,Z4627,Z436,Z436⟩,⟨(R Z1495 u125 125),(R (R Z5357 u90 90) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2408,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2408,Z2408⟩,⟨Z3427,(R Z7527 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z686,(R (R Z4988 u56 56) u120 120),Z686,Z686⟩,⟨Z1726,(R (R (R Z5463 u91 91) u102 102) u127 127),Z1726,Z1726⟩,⟨Z2607,Z6646,Z2607,Z2607⟩,⟨Z3615,(R Z7751 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z919,(R Z5102 u84 84),Z919,Z919⟩,⟨Z1977,(R Z5591 u100 100),Z1977,Z1977⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7017,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z7080 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4347 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1199,Z5275,Z1199,Z1199⟩,⟨(R Z2264 u12 12),(R Z5738 u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3208 126),(R Z7322 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4910 u84 84) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1582,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1582,Z1582⟩,⟨(R Z2477 u64 64),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3498,Z7603,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z745 71),(R Z5022 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R (R Z5498 u91 91) u127 127),Z1788,Z1788⟩,⟨Z2647,Z6897,Z2647,Z2647⟩,⟨Z3677,Z7780,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4083,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z5652 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4467 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5304 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z5768,Z2336,Z2336⟩,⟨Z3321,(R (R Z7446 u28 28) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z620,(R Z4936 u127 127),Z620,Z620⟩,⟨Z1643,(R Z5421 u91 91),Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6114,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z7690 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5058 u84 84) u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1830,(R (R Z5531 u100 100) u127 127),Z1830,Z1830⟩,⟨Z2674,(R Z6937 u80 80),Z2674,Z2674⟩,⟨Z3725,Z7830,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4191 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R Z5208 u91 91),Z1123,Z1123⟩,⟨Z2159,(R (R Z5672 u100 100) u107 107),Z2159,Z2159⟩,⟨(R u121 Z3046 121),Z7179,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R (R Z5339 u90 90) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2367 62),(R Z5791 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,Z7497,Z3382,Z3382⟩⟩,⟨⟨Z652,(R Z4958 u91 91),Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R (R Z5443 u91 91) u100 100) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,Z6389,Z2579,Z2579⟩,⟨Z3575,(R Z7737 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z877,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z877,Z877⟩,⟨Z1930,(R (R Z5569 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u117 Z2757 117),(R Z6992 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4271 u90 90) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2202,(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),Z2202,Z2202⟩,⟨Z3123,Z7261,Z3123,Z3123⟩⟩,⟨⟨Z459,Z4651,Z459,Z459⟩,⟨(R Z1499 u125 125),(R (R Z5363 u90 90) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2420,Z5818,Z2420,Z2420⟩,⟨Z3443,Z7557,Z3443,Z3443⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4999 u56 56) u100 100) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1746,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1746,Z1746⟩,⟨Z2612,Z6682,Z2612,Z2612⟩,⟨Z3620,(R Z7757 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z938,(R Z5108 u84 84),Z938,Z938⟩,⟨(R u7 Z1987 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z7039,Z2842,Z2842⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,(R Z5151 u84 84),Z1051,Z1051⟩,⟨Z2052,(R Z5631 u127 127),Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z7093,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4375 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5280 u107 107),Z1210,Z1210⟩,⟨(R u76 Z2287 76),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3232 u64 64),Z7366,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4915 u84 84),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R Z1603 u127 127),(R Z5397 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2485,(R (R Z5860 u56 56) u120 120),Z2485,Z2485⟩,⟨Z3505,Z7616,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z751 71),Z5029,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨Z2657,Z6912,Z2657,Z2657⟩,⟨Z3692,Z7791,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4111 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1097 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2117 121),(R (R Z5656 u100 100) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7148,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4487 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5314 u90 90) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),(R Z5773 u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3326,(R Z7456 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z628,(R (R Z4940 u90 90) u100 100),Z628,Z628⟩,⟨(R Z1655 u80 80),(R (R (R Z5428 u56 56) u91 91) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6178,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3546,(R Z7695 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5064 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1842 u4 4),(R (R Z5541 u102 102) u127 127),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2681,(R Z6942 u80 80),Z2681,Z2681⟩,⟨Z3737,Z7845,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4211 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R Z5212 u91 91),Z1127,Z1127⟩,⟨Z2164,(R (R (R Z5679 u100 100) u107 107) u127 127),Z2164,Z2164⟩,⟨(R (R Z3093 u28 28) u64 64),Z7208,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4567,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R Z5347 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2384 126),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3388,Z7517,Z3388,Z3388⟩⟩,⟨⟨Z659,(R (R Z4965 u91 91) u127 127),Z659,Z659⟩,⟨(R u65 Z1700 65),(R (R Z5449 u91 91) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6434,Z2585,Z2585⟩,⟨Z3591,(R Z7741 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z887,(R (R Z5089 u84 84) u91 91),Z887,Z887⟩,⟨Z1936,(R (R Z5578 u56 56) u120 120),Z1936,Z1936⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6996 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3784⟩⟩,⟨⟨⟨Z269,(R Z4283 u90 90),Z269,Z269⟩,⟨(R u71 Z1165 71),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2212,Z2212⟩,⟨(R u62 Z3181 62),Z7273,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4683 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1541 126),(R (R Z5368 u90 90) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5827 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3449,(R Z7578 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z705,(R Z5005 u102 102),Z705,Z705⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5475 u91 91) u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2623,Z6885,Z2623,Z2623⟩,⟨Z3644,(R Z7762 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1995 7),(R Z5602 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u53 53),Z7059,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5636,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2956 121),Z7103,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4397,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5289 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2316,(R Z5754 u107 107),Z2316,Z2316⟩,⟨(R u126 Z3302 126),(R Z7404 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4922 u91 91),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1614,(R Z5406 u90 90),Z1614,Z1614⟩,⟨(R Z2502 u80 80),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3515,Z7630,Z3515,Z3515⟩⟩,⟨⟨Z774,(R (R Z5039 u56 56) u120 120),Z774,Z774⟩,⟨(R (R Z1817 u67 67) u107 107),Z5511,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2662,Z6923,Z2662,Z2662⟩,⟨Z3708,Z7801,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4151 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),(R Z5195 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2131 u107 107),(R (R Z5663 u100 100) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),Z7158,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4511 u100 100) u127 127),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2351 62),(R Z5778 u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,(R Z7463 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z635,(R Z4945 u90 90),Z635,Z635⟩,⟨Z1659,(R Z5433 u91 91),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6334 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,Z7714,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5550 u127 127),Z1893,Z1893⟩,⟨(R Z2691 u56 56),(R Z6961 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨Z194,Z4227,Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z5221 u91 91) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2183,Z2183⟩,⟨Z3114,Z7244,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z427 65),(R Z4595 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,(R (R Z5353 u90 90) u100 100),Z1481,Z1481⟩,⟨Z2401,(R Z5805 u107 107),Z2401,Z2401⟩,⟨Z3415,(R Z7522 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z676 u30 30),(R Z4978 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1713,(R (R Z5456 u91 91) u102 102),Z1713,Z1713⟩,⟨Z2598,(R Z6555 u28 28),Z2598,Z2598⟩,⟨Z3596,(R Z7746 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5097 u84 84) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1946,(R Z5586 u127 127),Z1946,Z1946⟩,⟨Z2772,Z7004,Z2772,Z2772⟩,Z3795⟩⟩,⟨⟨⟨Z290,(R (R (R Z4304 u56 56) u90 90) u120 120),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z5261 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R (R Z5720 u102 102) u107 107),Z2245,Z2245⟩,⟨(R u126 Z3200 126),Z7288,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4723 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1553,(R Z5375 u90 90),Z1553,Z1553⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3456,(R Z7590 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5011 u102 102) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1765,Z1765⟩,⟨Z2634,Z6889,Z2634,Z2634⟩,⟨Z3651,(R Z7766 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z971,(R (R (R Z5129 u84 84) u100 100) u107 107),Z971,Z971⟩,⟨(R u71 Z2010 71),(R Z5608 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),Z7064,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z5138 u84 84) u102 102),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u71 Z2019 71),(R Z5616 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),(R Z7075 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4335 u91 91) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1187,Z5271,Z1187,Z1187⟩,⟨Z2254,(R Z5732 u102 102),Z2254,Z2254⟩,⟨(R u126 Z3205 126),(R Z7302 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z509,(R (R Z4905 u84 84) u90 90),Z509,Z509⟩,⟨Z1566,(R (R Z5381 u90 90) u127 127),Z1566,Z1566⟩,⟨Z2463,(R (R Z5844 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3472,(R Z7595 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5018 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R (R Z5493 u91 91) u127 127),Z1773,Z1773⟩,⟨Z2644,Z6894,Z2644,Z2644⟩,⟨Z3670,Z7777,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4075 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5646 u127 127),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7130 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4443,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R Z5300 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,(R (R Z5760 u107 107) u127 127),Z2323,Z2323⟩,⟨Z3318,(R (R Z7434 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z599,Z4932,Z599,Z599⟩,⟨Z1637,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1637,Z1637⟩,⟨Z2507,Z6083,Z2507,Z2507⟩,⟨Z3525,Z7678,Z3525,Z3525⟩⟩,⟨⟨Z811,(R (R Z5054 u56 56) u120 120),Z811,Z811⟩,⟨Z1824,Z5519,Z1824,Z1824⟩,⟨Z2668,Z6928,Z2668,Z2668⟩,⟨Z3718,Z7825,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1110,Z1110⟩,⟨Z2151,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z7166,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4527 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u76 Z1439 76),(R (R Z5329 u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2362 62),(R Z5788 u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,(R Z7484 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z649,(R Z4953 u91 91),Z649,Z649⟩,⟨(R u1 Z1675 1),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2572,(R Z6362 u28 28),Z2572,Z2572⟩,⟨Z3570,(R Z7734 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z869,(R (R (R Z5077 u84 84) u90 90) u102 102),Z869,Z869⟩,⟨(R Z1919 u102 102),(R (R Z5563 u56 56) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6985,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5234 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2194,Z2194⟩,⟨Z3119,(R Z7253 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z440,(R (R Z4639 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1496 u125 125),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2409,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2409,Z2409⟩,⟨Z3428,(R Z7528 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z687,(R Z4990 u127 127),Z687,Z687⟩,⟨Z1729,(R Z5465 u91 91),Z1729,Z1729⟩,⟨Z2608,Z6673,Z2608,Z2608⟩,⟨Z3616,(R Z7752 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z926,(R (R Z5104 u84 84) u102 102),Z926,Z926⟩,⟨(R u7 Z1981 7),(R Z5592 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7018,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1024,(R (R (R Z5147 u84 84) u102 102) u127 127),Z1024,Z1024⟩,⟨Z2024,(R Z5623 u107 107),Z2024,Z2024⟩,⟨(R u57 Z2947 57),Z7088,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u56 56),(R Z5276 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2280,(R (R (R Z5740 u56 56) u102 102) u120 120),Z2280,Z2280⟩,⟨(R u126 Z3209 126),(R Z7353 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4911 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1600 u91 91),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2480 u64 64),(R Z5852 u127 127),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3500,Z7604,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R Z5023 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1789,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1789,Z1789⟩,⟨Z2648,Z6898,Z2648,Z2648⟩,⟨Z3689,Z7781,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4087 u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1088,(R Z5181 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R (R Z5653 u100 100) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7145,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z334,(R (R Z4469 u100 100) u102 102),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5306 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z5769,Z2339,Z2339⟩,⟨Z3322,(R (R Z7448 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z621,(R (R Z4937 u90 90) u91 91),Z621,Z621⟩,⟨Z1650,(R Z5424 u91 91),Z1650,Z1650⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6126,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3533,(R Z7692 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z823 1),(R Z5060 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R Z5535 u102 102),Z1832,Z1832⟩,⟨Z2675,(R Z6938 u80 80),Z2675,Z2675⟩,⟨Z3727,Z7831,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4195 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z5209 u91 91),Z1124,Z1124⟩,⟨Z2160,(R (R Z5673 u100 100) u107 107),Z2160,Z2160⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7185,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4555 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1469 u30 30),(R (R Z5341 u90 90) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2368 62),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3384,Z7499,Z3384,Z3384⟩⟩,⟨⟨Z653,(R Z4959 u91 91),Z653,Z653⟩,⟨(R u65 Z1694 65),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z6409 u28 28),Z2581,Z2581⟩,⟨Z3577,(R Z7738 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z879,(R (R Z5086 u84 84) u90 90),Z879,Z879⟩,⟨Z1931,(R Z5571 u127 127),Z1931,Z1931⟩,⟨(R u117 Z2758 117),(R Z6993 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3780⟩⟩,⟨⟨⟨Z247,(R Z4273 u90 90),Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5246 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z5709 u102 102),Z2204,Z2204⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7262,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z460,(R (R Z4663 u56 56) u120 120),Z460,Z460⟩,⟨(R u126 Z1530 126),(R (R Z5365 u90 90) u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2423,(R (R Z5820 u56 56) u120 120),Z2423,Z2423⟩,⟨Z3445,Z7558,Z3445,Z3445⟩⟩,⟨⟨(R Z702 u80 80),(R Z5002 u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1758,(R Z5471 u91 91),Z1758,Z1758⟩,⟨Z2613,Z6690,Z2613,Z2613⟩,⟨Z3633,(R Z7759 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z940,(R (R (R Z5112 u56 56) u84 84) u120 120),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z5598 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2843,Z7048,Z2843,Z2843⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2053 u56 56),Z5632,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2952 121),(R Z7097 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4379 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1222,Z1222⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R (R Z5750 u56 56) u102 102) u120 120),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3233 u64 64),Z7367,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2486,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2486,Z2486⟩,⟨Z3506,Z7623,Z3506,Z3506⟩⟩,⟨⟨Z761,Z5030,Z761,Z761⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5508 u91 91) u127 127),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2658,Z6913,Z2658,Z2658⟩,⟨Z3694,Z7796,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4119 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),(R (R Z5657 u100 100) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z7153,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4501 u56 56) u100 100) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5315 u90 90) u91 91) u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2346 u125 125),Z5774,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3328,(R Z7457 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z629,(R (R Z4941 u90 90) u102 102),Z629,Z629⟩,⟨(R Z1656 u80 80),(R Z5429 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2547 121),Z6226,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z7703,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),(R Z5066 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1843 u4 4),Z5544,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2682,(R Z6944 u80 80),Z2682,Z2682⟩,⟨Z3739,Z7852,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4215,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R Z5215 u91 91),Z1128,Z1128⟩,⟨Z2167,(R Z5680 u100 100),Z2167,Z2167⟩,⟨(R (R Z3094 u28 28) u64 64),Z7210,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4579 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1473,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1473,Z1473⟩,⟨(R u126 Z2386 126),(R Z5800 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7518,Z3390,Z3390⟩⟩,⟨⟨Z663,Z4966,Z663,Z663⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2586,Z6518,Z2586,Z2586⟩,⟨Z3593,(R Z7742 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z897,(R (R (R Z5090 u84 84) u91 91) u100 100),Z897,Z897⟩,⟨Z1937,(R Z5580 u127 127),Z1937,Z1937⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6997 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3787⟩⟩,⟨⟨⟨Z270,(R Z4289 u90 90),Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R Z5257 u100 100) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z5715 u102 102),Z2242,Z2242⟩,⟨(R u62 Z3182 62),Z7274,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4699 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),(R (R Z5829 u56 56) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3451,Z7584,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z707 7),(R Z5006 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2626,(R Z6886 u80 80),Z2626,Z2626⟩,⟨Z3645,(R Z7763 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5126 u84 84) u127 127),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1996 7),(R Z5603 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2863 117),Z7060,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R Z5165 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5637 u127 127),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2957 121),Z7121,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4399,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5292,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2318,(R Z5755 u107 107),Z2318,Z2318⟩,⟨(R u126 Z3303 126),(R Z7406 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4925 u100 100),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5407 u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u80 80),Z6029,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3517,Z7631,Z3517,Z3517⟩⟩,⟨⟨Z778,Z5042,Z778,Z778⟩,⟨Z1819,Z5514,Z1819,Z1819⟩,⟨Z2663,Z6924,Z2663,Z2663⟩,⟨Z3710,Z7808,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4153 u84 84) u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,(R (R Z5197 u90 90) u102 102),Z1103,Z1103⟩,⟨Z2136,(R Z5664 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z7161,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4515 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z5321 u90 90) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),(R (R Z5780 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,(R Z7464 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z641,(R Z4946 u90 90),Z641,Z641⟩,⟨(R u1 Z1663 1),(R (R Z5434 u91 91) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6338 u80 80),Z2560,Z2560⟩,⟨Z3564,Z7723,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R Z5071 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u53 53),(R Z5552 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2694,Z6966,Z2694,Z2694⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4243 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5222,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,(R Z5691 u100 100),Z2185,Z2185⟩,⟨Z3115,(R Z7248 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1485,Z1485⟩,⟨Z2402,(R (R Z5806 u107 107) u127 127),Z2402,Z2402⟩,⟨Z3422,(R Z7523 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z677 u30 30),(R Z4980 u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1714,(R (R Z5457 u91 91) u102 102),Z1714,Z1714⟩,⟨Z2599,(R Z6562 u28 28),Z2599,Z2599⟩,⟨Z3611,(R Z7748 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1948,(R (R Z5587 u100 100) u102 102),Z1948,Z1948⟩,⟨(R u62 Z2789 62),Z7005,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3818⟩⟩,⟨⟨⟨Z294,(R (R Z4311 u90 90) u127 127),Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z5262 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2247,Z2247⟩,⟨(R u126 Z3201 126),(R (R Z7297 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4724 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1554,(R Z5376 u90 90),Z1554,Z1554⟩,⟨(R (R Z2453 u107 107) u127 127),Z5838,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3458,(R Z7591 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),Z5013,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1766,(R (R Z5487 u91 91) u127 127),Z1766,Z1766⟩,⟨Z2635,Z6890,Z2635,Z2635⟩,⟨Z3656,(R Z7768 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z974,(R (R Z5132 u84 84) u100 100),Z974,Z974⟩,⟨(R u71 Z2012 71),Z5610,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7066,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R Z5141 u84 84) u102 102),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R u71 Z2021 71),(R Z5618 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),(R Z7077 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4339 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5272,Z1193,Z1193⟩,⟨Z2256,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2256,Z2256⟩,⟨(R u126 Z3206 126),(R Z7303 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z512,(R (R Z4906 u84 84) u91 91),Z512,Z512⟩,⟨Z1574,(R (R Z5383 u90 90) u107 107),Z1574,Z1574⟩,⟨Z2472,(R Z5846 u127 127),Z2472,Z2472⟩,⟨Z3475,(R Z7596 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z725 7),Z5019,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1782,(R Z5494 u91 91),Z1782,Z1782⟩,⟨Z2645,Z6895,Z2645,Z2645⟩,⟨Z3672,Z7778,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4079 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R (R Z5177 u84 84) u127 127),Z1077,Z1077⟩,⟨Z2083,(R (R Z5650 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4445,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5301,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,Z5761,Z2325,Z2325⟩,⟨Z3319,(R Z7437 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z602,(R (R Z4934 u56 56) u120 120),Z602,Z602⟩,⟨Z1639,(R (R Z5419 u91 91) u100 100),Z1639,Z1639⟩,⟨(R u57 Z2509 57),Z6086,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z7688 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,(R Z5527 u100 100),Z1826,Z1826⟩,⟨Z2669,Z6930,Z2669,Z2669⟩,⟨Z3719,Z7827,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5206 u90 90),Z1114,Z1114⟩,⟨Z2154,(R Z5670 u100 100),Z2154,Z2154⟩,⟨(R u57 Z3033 57),Z7168,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R Z4528 u102 102),Z387,Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5330 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2364 62),(R Z5789 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3378,(R Z7491 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z650,(R (R Z4955 u91 91) u102 102),Z650,Z650⟩,⟨(R u1 Z1678 1),(R Z5441 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2573,(R Z6363 u28 28),Z2573,Z2573⟩,⟨Z3572,(R Z7735 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z873,(R (R (R Z5079 u84 84) u90 90) u107 107),Z873,Z873⟩,⟨Z1925,(R Z5565 u127 127),Z1925,Z1925⟩,⟨(R u117 Z2746 117),Z6987,(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4267 u90 90) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5236 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R (R Z5701 u100 100) u127 127),Z2196,Z2196⟩,⟨Z3120,(R Z7255 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z450,(R (R Z4640 u56 56) u120 120),Z450,Z450⟩,⟨(R Z1497 u125 125),(R (R Z5361 u90 90) u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2413,(R (R Z5816 u107 107) u127 127),Z2413,Z2413⟩,⟨Z3430,(R Z7529 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4991 u100 100) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1734,(R Z5466 u91 91),Z1734,Z1734⟩,⟨Z2610,Z6674,Z2610,Z2610⟩,⟨Z3617,(R Z7754 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z932,(R Z5105 u84 84),Z932,Z932⟩,⟨(R u7 Z1984 7),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z7027,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R (R Z5148 u84 84) u107 107),Z1044,Z1044⟩,⟨Z2031,Z5626,Z2031,Z2031⟩,⟨(R u57 Z2948 57),Z7090,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1206 u56 56),(R Z5278 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2281 76),(R Z5741 u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7358 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z519,(R Z4913 u84 84),Z519,Z519⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5390 u90 90),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2481,(R (R Z5854 u56 56) u120 120),Z2481,Z2481⟩,⟨Z3501,Z7614,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z748 71),(R Z5024 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R (R Z5502 u91 91) u127 127),Z1790,Z1790⟩,⟨Z2649,Z6899,Z2649,Z2649⟩,⟨Z3690,Z7787,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,Z4095,Z35,Z35⟩,⟨Z1089,(R (R Z5182 u84 84) u127 127),Z1089,Z1089⟩,⟨(R u57 Z2097 57),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7146,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4475 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5310 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2342 u125 125),(R (R Z5771 u56 56) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3323,(R (R Z7449 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z625,(R Z4938 u90 90),Z625,Z625⟩,⟨(R Z1653 u80 80),(R Z5425 u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2541 121),Z6154,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,(R Z7693 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5062 u84 84) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1835,(R Z5536 u102 102),Z1835,Z1835⟩,⟨Z2676,(R Z6939 u80 80),Z2676,Z2676⟩,⟨Z3733,Z7843,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4199,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R Z5210 u91 91) u100 100),Z1125,Z1125⟩,⟨Z2161,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2161,Z2161⟩,⟨Z3071,(R Z7195 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),Z4559,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R Z5342 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),(R Z5796 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z7510,Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4960 u91 91),Z654,Z654⟩,⟨(R u65 Z1695 65),(R (R Z5447 u91 91) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,(R Z6410 u28 28),Z2582,Z2582⟩,⟨Z3579,(R Z7739 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z882,(R (R (R Z5087 u84 84) u90 90) u127 127),Z882,Z882⟩,⟨Z1933,(R (R Z5574 u56 56) u120 120),Z1933,Z1933⟩,⟨(R u117 Z2761 117),(R Z6994 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3782⟩⟩,⟨⟨⟨Z267,(R Z4275 u90 90),Z267,Z267⟩,⟨(R u71 Z1161 71),(R (R Z5247 u100 100) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R Z5710 u102 102),Z2207,Z2207⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7265,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4671 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5366 u90 90) u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,Z5821,Z2429,Z2429⟩,⟨Z3446,Z7564,Z3446,Z3446⟩⟩,⟨⟨Z703,(R (R Z5003 u102 102) u107 107),Z703,Z703⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5472 u91 91) u127 127),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2619,Z6694,Z2619,Z2619⟩,⟨Z3641,(R Z7760 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z943,(R (R Z5114 u84 84) u127 127),Z943,Z943⟩,⟨(R u7 Z1992 7),(R (R Z5599 u102 102) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7049,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,(R (R Z5156 u84 84) u127 127),Z1054,Z1054⟩,⟨(R Z2054 u56 56),Z5633,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2953 121),Z7100,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4383,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5283 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),Z2295,Z2295⟩,⟨(R Z3234 u64 64),Z7379,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z4920 u84 84) u127 127),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5401 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2488,(R (R Z5866 u56 56) u120 120),Z2488,Z2488⟩,⟨Z3510,Z7627,Z3510,Z3510⟩⟩,⟨⟨Z768,(R (R Z5033 u56 56) u120 120),Z768,Z768⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5509 u100 100),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨Z2660,Z6919,Z2660,Z2660⟩,⟨Z3696,Z7798,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4127 u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R (R Z5192 u84 84) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2126 121),(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z7154,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5316 u90 90) u91 91) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R (R Z5776 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3333,(R Z7458 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z631,(R Z4942 u90 90),Z631,Z631⟩,⟨(R Z1657 u80 80),(R (R Z5431 u91 91) u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2548 121),(R Z6294 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z7707,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R Z5067 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1844 u4 4),Z5545,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2686,Z6952,Z2686,Z2686⟩,Z3741⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R Z4219 u107 107),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1129,(R Z5216 u91 91),Z1129,Z1129⟩,⟨Z2173,(R (R (R Z5684 u56 56) u100 100) u120 120),Z2173,Z2173⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7217 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4587 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1475,(R (R Z5351 u90 90) u127 127),Z1475,Z1475⟩,⟨(R u126 Z2390 126),(R (R Z5801 u107 107) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z7519,Z3412,Z3412⟩⟩,⟨⟨Z665,Z4973,Z665,Z665⟩,⟨(R u65 Z1703 65),(R (R (R Z5453 u91 91) u100 100) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,(R Z6533 u28 28),Z2589,Z2589⟩,⟨Z3594,(R Z7743 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z909,(R (R (R Z5093 u84 84) u91 91) u107 107),Z909,Z909⟩,⟨Z1940,(R (R Z5584 u56 56) u120 120),Z1940,Z1940⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6998 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨Z285,(R Z4291 u90 90),Z285,Z285⟩,⟨(R u71 Z1169 71),(R Z5258 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R (R Z5716 u102 102) u127 127),Z2243,Z2243⟩,⟨(R u62 Z3191 62),Z7276,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z473,(R (R Z4700 u56 56) u120 120),Z473,Z473⟩,⟨(R u126 Z1546 126),(R (R (R Z5372 u90 90) u102 102) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5831 u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3452,(R Z7588 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u102 102),(R (R Z5479 u91 91) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2629,Z6887,Z2629,Z2629⟩,⟨Z3647,(R Z7764 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z5127 u84 84) u100 100) u102 102),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1997 7),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2864 117),Z7061,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5640 u56 56) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2961 121),Z7123,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4411 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5293,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2319,(R Z5756 u107 107),Z2319,Z2319⟩,⟨(R u126 Z3306 126),(R Z7407 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4926 u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u80 80),Z6030,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3519,Z7641,Z3519,Z3519⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5044 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1820,Z5515,Z1820,Z1820⟩,⟨Z2664,Z6925,Z2664,Z2664⟩,⟨Z3713,Z7810,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4159 u84 84),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1105,(R Z5198 u90 90),Z1105,Z1105⟩,⟨Z2145,(R Z5665 u100 100),Z2145,Z2145⟩,⟨(R u57 Z3029 57),Z7163,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4519 u102 102) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),(R Z5782 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,(R Z7469 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z644,(R (R (R Z4949 u56 56) u90 90) u120 120),Z644,Z644⟩,⟨(R u1 Z1666 1),(R Z5436 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2561,(R Z6342 u80 80),Z2561,Z2561⟩,⟨Z3566,Z7724,Z3566,Z3566⟩⟩,⟨⟨Z859,(R (R Z5072 u84 84) u127 127),Z859,Z859⟩,⟨(R Z1897 u53 53),(R Z5553 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6967,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5225,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R (R Z5692 u100 100) u127 127),Z2186,Z2186⟩,⟨Z3116,(R Z7249 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4619 u107 107) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R (R Z5355 u90 90) u100 100),Z1487,Z1487⟩,⟨Z2404,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2404,Z2404⟩,⟨Z3424,(R Z7524 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z678 u30 30),Z4981,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1723,(R (R Z5458 u91 91) u102 102),Z1723,Z1723⟩,⟨Z2602,Z6614,Z2602,Z2602⟩,⟨Z3613,(R Z7749 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5100 u84 84) u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1949,(R Z5588 u100 100),Z1949,Z1949⟩,⟨(R u62 Z2790 62),Z7011,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3821⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4315 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R Z5725 u102 102),Z2248,Z2248⟩,⟨(R u126 Z3202 126),(R Z7298 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z484,(R (R (R Z4727 u56 56) u120 120) u127 127),Z484,Z484⟩,⟨Z1557,(R Z5377 u90 90),Z1557,Z1557⟩,⟨Z2454,(R (R Z5840 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3469,(R Z7592 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),Z5014,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1767,(R Z5488 u91 91),Z1767,Z1767⟩,⟨Z2637,(R Z6891 u28 28),Z2637,Z2637⟩,⟨Z3658,Z7769,Z3658,Z3658⟩⟩,⟨⟨Z977,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z977,Z977⟩,⟨(R u71 Z2013 71),Z5611,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5142 u84 84) u102 102),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u71 Z2022 71),(R Z5619 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z7078 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4343 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1196,(R (R Z5274 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2259,(R Z5736 u102 102),Z2259,Z2259⟩,⟨(R u126 Z3207 126),(R Z7305 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4909 u84 84) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1581,(R (R Z5384 u90 90) u107 107),Z1581,Z1581⟩,⟨(R Z2475 u64 64),(R (R Z5850 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3489,Z7598,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z742 71),(R Z5020 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1787,Z1787⟩,⟨Z2646,Z6896,Z2646,Z2646⟩,⟨Z3675,Z7779,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4081,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z5178 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2086 57),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4459 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),(R Z5302 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2334,(R (R Z5765 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3320,(R (R Z7445 u28 28) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z609,Z4935,Z609,Z609⟩,⟨Z1641,(R (R Z5420 u91 91) u102 102),Z1641,Z1641⟩,⟨(R u57 Z2516 57),Z6094,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3530,(R Z7689 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5057 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1829,Z1829⟩,⟨Z2670,(R (R Z6936 u28 28) u80 80),Z2670,Z2670⟩,⟨Z3722,Z7828,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R Z5207 u90 90) u127 127),Z1118,Z1118⟩,⟨Z2157,(R (R Z5671 u100 100) u127 127),Z2157,Z2157⟩,⟨(R u57 Z3034 57),Z7170,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4531 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1447,Z1447⟩,⟨(R u62 Z2365 62),(R Z5790 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,Z7496,Z3380,Z3380⟩⟩,⟨⟨Z651,(R Z4956 u91 91),Z651,Z651⟩,⟨(R u65 Z1689 65),(R (R Z5442 u91 91) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6386,Z2576,Z2576⟩,⟨Z3574,(R Z7736 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z875,(R (R Z5081 u84 84) u90 90),Z875,Z875⟩,⟨Z1928,Z5566,Z1928,Z1928⟩,⟨(R u117 Z2755 117),Z6990,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4269 u90 90) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5241,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2198,Z2198⟩,⟨Z3121,Z7258,Z3121,Z3121⟩⟩,⟨⟨Z457,(R Z4647 u127 127),Z457,Z457⟩,⟨(R Z1498 u125 125),(R (R (R Z5362 u90 90) u100 100) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2418,Z5817,Z2418,Z2418⟩,⟨Z3441,Z7537,Z3441,Z3441⟩⟩,⟨⟨(R Z700 u80 80),(R Z4995 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1735,(R Z5467 u91 91),Z1735,Z1735⟩,⟨Z2611,Z6675,Z2611,Z2611⟩,⟨Z3619,(R Z7755 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z935,(R (R Z5106 u84 84) u107 107),Z935,Z935⟩,⟨(R u7 Z1986 7),(R Z5596 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z7032,Z2825,Z2825⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u53 53),(R Z5150 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2041,(R (R Z5629 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u121 Z2949 121),Z7091,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4371,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),(R Z5279 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2284 76),(R (R Z5742 u102 102) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3231,(R Z7360 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z4914 u84 84),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2482,(R Z5856 u127 127),Z2482,Z2482⟩,⟨Z3503,Z7615,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1791,Z1791⟩,⟨Z2652,Z6900,Z2652,Z2652⟩,⟨Z3691,Z7788,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4099,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1095,Z1095⟩,⟨(R u121 Z2115 121),(R (R Z5655 u100 100) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7147,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4483 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2344 u125 125),Z5772,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3324,(R (R Z7451 u28 28) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z626,(R Z4939 u90 90),Z626,Z626⟩,⟨Z1654,(R Z5426 u91 91),Z1654,Z1654⟩,⟨(R u121 Z2542 121),Z6162,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7694 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),(R Z5063 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1839,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1839,Z1839⟩,⟨Z2680,(R Z6941 u80 80),Z2680,Z2680⟩,⟨Z3735,Z7844,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4203,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R (R Z5211 u91 91) u102 102),Z1126,Z1126⟩,⟨Z2162,(R (R Z5678 u100 100) u107 107),Z2162,Z2162⟩,⟨(R Z3092 u64 64),(R Z7200 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4565,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1471 u30 30),(R Z5346 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2380 126),(R Z5797 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R (R Z4963 u56 56) u91 91) u120 120),Z657,Z657⟩,⟨(R u65 Z1698 65),(R (R Z5448 u91 91) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2584,(R Z6411 u28 28),Z2584,Z2584⟩,⟨Z3589,(R Z7740 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z884,(R (R Z5088 u84 84) u91 91),Z884,Z884⟩,⟨Z1934,(R Z5576 u127 127),Z1934,Z1934⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6995 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3783⟩⟩,⟨⟨⟨Z268,(R (R Z4279 u90 90) u107 107),Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z5250 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,(R Z5711 u102 102),Z2210,Z2210⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7267,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4681 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1536 126),(R (R Z5367 u90 90) u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2431,(R (R Z5825 u56 56) u120 120),Z2431,Z2431⟩,⟨Z3447,(R Z7568 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z704 u80 80),(R Z5004 u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5474 u91 91) u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2620,Z6884,Z2620,Z2620⟩,⟨Z3642,(R Z7761 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5121 u84 84),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1993 7),(R Z5601 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u56 56),(R Z7058 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R (R Z5158 u84 84) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2055 u56 56),(R (R Z5635 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),Z7102,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4387 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5285,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2310,(R (R Z5752 u102 102) u127 127),Z2310,Z2310⟩,⟨(R Z3235 u64 64),Z7388,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z4921 u90 90),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1606,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1606,Z1606⟩,⟨Z2501,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2501,Z2501⟩,⟨Z3512,Z7628,Z3512,Z3512⟩⟩,⟨⟨Z772,Z5036,Z772,Z772⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z5510 u102 102),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨Z2661,(R Z6922 u28 28),Z2661,Z2661⟩,⟨Z3707,Z7799,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4131 u84 84) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1101 u30 30),(R (R Z5193 u90 90) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2128 121),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z7156,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R (R Z5317 u90 90) u91 91),Z1358,Z1358⟩,⟨Z2348,Z5777,Z2348,Z2348⟩,⟨Z3337,(R Z7461 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z632,(R (R Z4943 u90 90) u107 107),Z632,Z632⟩,⟨(R Z1658 u80 80),(R (R Z5432 u91 91) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6318 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3551,Z7708,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z849 65),(R Z5068 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R (R Z5548 u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2689 u56 56),Z6957,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3752⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),Z4223,(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R (R Z5686 u100 100) u127 127),Z2177,Z2177⟩,⟨Z3106,Z7243,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z424 65),(R Z4591 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R (R (R Z5352 u90 90) u100 100) u102 102),Z1476,Z1476⟩,⟨(R u126 Z2393 126),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,Z7520,Z3413,Z3413⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4976 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1712,(R (R Z5454 u91 91) u102 102),Z1712,Z1712⟩,⟨Z2590,(R Z6551 u28 28),Z2590,Z2590⟩,⟨Z3595,(R Z7744 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5096 u84 84) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1945,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1945,Z1945⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6999 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3792⟩⟩,⟨⟨⟨Z287,(R (R (R Z4303 u56 56) u90 90) u120 120),Z287,Z287⟩,⟨(R u71 Z1171 71),(R (R Z5259 u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R (R Z5718 u102 102) u107 107),Z2244,Z2244⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7283,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4721 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1547 u90 90),(R (R Z5373 u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2451 u127 127),(R (R Z5835 u56 56) u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,(R Z7589 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z713 7),(R Z5010 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5481 u91 91),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,⟨Z3649,(R Z7765 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z5128 u84 84) u100 100),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u71 Z2007 71),(R (R Z5607 u102 102) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7063,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4063 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z5171 u84 84) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5642 u127 127),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z2962 121),Z7124,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4427 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R (R Z5295 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2320,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2320,Z2320⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7413 u28 28) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z4930,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5411 u90 90) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u80 80),Z6031,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3522,(R Z7648 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5048 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1821,Z5516,Z1821,Z1821⟩,⟨Z2665,Z6926,Z2665,Z2665⟩,⟨Z3715,Z7813,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4163 u84 84),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,(R (R Z5199 u90 90) u107 107),Z1107,Z1107⟩,⟨Z2147,(R Z5666 u100 100),Z2147,Z2147⟩,⟨(R u57 Z3030 57),Z7164,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4523 u102 102),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2358 62),(R (R Z5786 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,(R Z7470 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z646,(R (R Z4951 u90 90) u127 127),Z646,Z646⟩,⟨(R u1 Z1672 1),(R Z5437 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,Z6357,Z2563,Z2563⟩,⟨Z3568,Z7727,Z3568,Z3568⟩⟩,⟨⟨Z864,(R (R (R Z5073 u84 84) u90 90) u91 91),Z864,Z864⟩,⟨(R u117 Z1911 117),(R Z5554 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6980,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4255 u90 90) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5228,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2187,Z2187⟩,⟨Z3117,(R Z7250 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z431 65),Z4624,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R (R Z5356 u90 90) u100 100),Z1490,Z1490⟩,⟨Z2407,(R (R Z5810 u107 107) u127 127),Z2407,Z2407⟩,⟨Z3425,(R Z7526 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z683,Z4985,Z683,Z683⟩,⟨Z1724,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z1724,Z1724⟩,⟨Z2605,Z6622,Z2605,Z2605⟩,⟨Z3614,(R Z7750 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5101 u84 84) u91 91) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1950,(R (R Z5589 u100 100) u107 107),Z1950,Z1950⟩,⟨(R u62 Z2792 62),Z7012,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3823⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4327 u91 91) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,(R (R Z5267 u102 102) u127 127),Z1182,Z1182⟩,⟨Z2250,(R (R (R Z5729 u56 56) u102 102) u120 120),Z2250,Z2250⟩,⟨(R u126 Z3203 126),(R Z7299 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4732 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1559,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1559,Z1559⟩,⟨Z2459,Z5841,Z2459,Z2459⟩,⟨Z3470,(R Z7593 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),Z5015,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1770,(R Z5489 u91 91),Z1770,Z1770⟩,⟨Z2640,Z6892,Z2640,Z2640⟩,⟨Z3661,Z7771,Z3661,Z3661⟩⟩,⟨⟨Z983,(R (R Z5136 u84 84) u100 100),Z983,Z983⟩,⟨(R u71 Z2016 71),(R (R Z5614 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z7073 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32080 ok32080)
