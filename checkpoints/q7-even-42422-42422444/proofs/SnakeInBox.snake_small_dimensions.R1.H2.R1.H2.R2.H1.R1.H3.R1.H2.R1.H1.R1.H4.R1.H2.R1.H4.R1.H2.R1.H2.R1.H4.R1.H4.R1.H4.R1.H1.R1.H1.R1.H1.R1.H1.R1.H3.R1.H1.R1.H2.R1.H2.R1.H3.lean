import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s17491 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 5534689831825006821388) (lf 155653) (lf 155653)) (lf 12953460911) (lf 52232909840411) (lf 3391835)) (node (node (lf 14027202705) (lf 828753600833699860) (lf 14027202705) (lf 14027202705)) (lf 35738356244535) (lf 15369789637) (lf 2031736)) (node (node (lf 8117414157133615890572) (lf 909828290939273254) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1026937276696404162) (lf 2023651) (lf 9371765739143089799212)) (node (lf 100067236438178) (lf 14027448523) (lf 3162383) (lf 7822257256844736544822))) (node (node (node (lf 1409392645) (lf 828744804203675660) (lf 1409392645) (lf 1409392645)) (lf 11437512784544503578662) (lf 794717) (lf 3244399)) (node (node (lf 117108525670547) (lf 828752501456273430) (lf 117108525670547) (lf 117108525670547)) (lf 140200686117039) (lf 131407143297191) (lf 119860995244116)) (node (node (lf 12819095707) (lf 891813893100847152) (lf 12819095707) (lf 12819095707)) (lf 4899528773) (lf 991351) (lf 9371954890327439704108)) (node (lf 837765199746654370) (lf 696403) (lf 3326235) (lf 8412670162993851039802))) (node (node (node (lf 85771571798148) (lf 891813890684928012) (lf 85771571798148) (lf 85771571798148)) (lf 9076626847213796245654) (lf 6376087631) (lf 3219847)) (node (node (lf 10404369013426501148690) (lf 828752502127362080) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691421873) (lf 7315693613) (lf 119857237147676)) (node (node (lf 123708011454609) (lf 1071975470918910040) (lf 123708011454609) (lf 123708011454609)) (lf 14027399365) (lf 206716307161204) (lf 123157785346106)) (node (lf 103915460010125) (lf 119311307415701) (lf 3391803) (lf 9371954901322555981888))) (node (node (node (lf 1187857) (lf 7010456383720266088468) (lf 1187857) (lf 1187857)) (lf 105015911276699) (lf 123709823778976) (lf 136349911810076)) (node (node (lf 88521223397525) (lf 972878685588357156) (lf 88521223397525) (lf 88521223397525)) (lf 13624713411) (lf 17114718383) (lf 8043735265026314502172)) (node (node (lf 15235080355) (lf 972891875030270032) (lf 15235080355) (lf 15235080355)) (lf 7315529741) (lf 14093884496544365527102) (lf 123159530176596)) (node (lf 7449600047) (lf 6510288969) (lf 3490121) (lf 9371954912317672259668)))) (node (node (node (node (lf 1204357) (lf 6124985642184786214924) (lf 1204357) (lf 1204357)) (lf 12953460881) (lf 121510733373595) (lf 3277151)) (node (node (lf 1812111379) (lf 8781397857995132813332) (lf 1812111379) (lf 1812111379)) (lf 34638576148527) (lf 1892455) (lf 123157516910646)) (node (node (lf 4228128799) (lf 1071957877524906022) (lf 4228128799) (lf 4228128799)) (lf 1026937276696404100) (lf 1859763) (lf 8486340038001930223660)) (node (lf 319525) (lf 16040714443) (lf 3293455) (lf 9150449851752004452406))) (node (node (node (lf 11074117765) (lf 7305604284502109274124) (lf 11074117765) (lf 11074117765)) (lf 105015777091735) (lf 761885) (lf 3342703)) (node (node (lf 116558702747794) (lf 972859989193064470) (lf 116558702747794) (lf 116558702747794)) (lf 140200551833759) (lf 1892553) (lf 123159932829786)) (node (node (lf 53330676293661) (lf 882809992917844030) (lf 53330676293661) (lf 53330676293661)) (lf 48933703852101) (lf 974951) (lf 102266795671606)) (node (lf 24741897609229) (lf 14295916739) (lf 3244321) (lf 9371927876426256826426))) (node (node (node (lf 385041) (lf 972854491634925580) (lf 385041) (lf 385041)) (lf 136352328261814) (lf 53332690018385) (lf 3441021)) (node (node (lf 120409073868947) (lf 972878685319921696) (lf 120409073868947) (lf 120409073868947)) (lf 106115557171361) (lf 1648386740299874350) (lf 136349911810076)) (node (node (lf 8265006124671624773776) (lf 7969930293024530235454) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1663051) (lf 1007707) (lf 109964048269376)) (node (lf 846771849111306380) (lf 9003002017000365523092) (lf 3326271) (lf 8265096218100487585864))) (node (node (node (lf 5435957261) (lf 7969687075554907602964) (lf 5435957261) (lf 5435957261)) (lf 855787295844221082) (lf 6913040483) (lf 109962706092076)) (node (node (lf 103914386186389) (lf 855774095462613028) (lf 103914386186389) (lf 103914386186389)) (lf 14161600707) (lf 1712305) (lf 100067101294636)) (node (lf 1351717) (lf 12249124504285802430476) (lf 17114775742) (lf 139652204838996)) (node (lf 16040468655) (lf 66526963769429) (lf 3178833) (lf 9371954915616207143002)))) (node (node (node (node (lf 1597587) (lf 7010429357724455305228) (lf 1597587) (lf 1597587)) (lf 12550856883) (lf 120960977551514) (lf 3490145)) (node (node (lf 10403111059) (lf 792714904586289172) (lf 10403111059) (lf 10403111059)) (lf 96114251522628260181950494) (lf 15504007367) (lf 139650460008506)) (node (node (lf 6375596059) (lf 7674728331454972461094) (lf 6375596059) (lf 6375596059)) (lf 113263121064130) (lf 958565) (lf 8486367059599694495788)) (node (lf 1342097980676988962) (lf 12396644407632502259728) (lf 3162391) (lf 9371900852629469298742))) (node (node (node (lf 13221798021) (lf 6125039685380314759180) (lf 13221798021) (lf 13221798021)) (lf 105015642841239) (lf 15101305045) (lf 3375481)) (node (node (lf 1252030385236402194) (lf 7305631313796454940698) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 9371810785588751483038) (lf 136354878750920) (lf 94568469331996)) (node (node (lf 10625756967207516225552) (lf 891820490707484740) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12101460473106039095364) (lf 16712130791) (lf 123157516910646)) (node (lf 11068532857727317475340) (lf 981901281160872082) (lf 3195179) (lf 8265042170506912530496))) (node (node (node (lf 1216014783430770704) (lf 7010438369321756573716) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16644571321) (lf 12986944728738600517712) (lf 3383707)) (node (node (lf 981886983818403986) (lf 7305658340891777351716) (lf 981886983818403986) (lf 981886983818403986)) (lf 869299194305118368) (lf 2089199) (lf 7822239228152575868956)) (node (node (lf 2617548835) (lf 7969903274725300846660) (lf 2617548835) (lf 2617548835)) (lf 14698504387) (lf 1711434936395595868) (lf 126456722931776)) (node (lf 3288719399) (lf 5973270551) (lf 3440961) (lf 9150593976835685220424))) (node (node (node (lf 3288604689) (lf 7010483405318030360596) (lf 3288604689) (lf 3288604689)) (lf 12953559227) (lf 15369789603) (lf 1523770)) (node (node (lf 103914654638221) (lf 828755801064947750) (lf 103914654638221) (lf 103914654638221)) (lf 1613893) (lf 974931) (lf 116559775957036)) (node (lf 94569074278532) (lf 6376005711) (lf 3383707) (lf 126458870415456)) (node (lf 12819226791) (lf 136904298930389) (lf 3342673) (lf 9372063008604333998182)))) (node (node (node (node (lf 106501) (lf 7674512144379207122956) (lf 106501) (lf 106501)) (lf 12550824083) (lf 6510321755) (lf 3457381)) (node (node (lf 14161240211) (lf 7453376399873705295892) (lf 14161240211) (lf 14161240211)) (lf 140200686117051) (lf 16040911015) (lf 119860189937736)) (node (node (lf 10805829787) (lf 8781623047872106397734) (lf 10805829787) (lf 10805829787)) (lf 126457663250626) (lf 2007253) (lf 9371846803936382615596)) (node (lf 12550774955) (lf 14027399313) (lf 3162395) (lf 9150449853951027707962))) (node (node (node (lf 9887652997286160605188) (lf 7969714092754625363980) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 135801968320663) (lf 6510338139) (lf 3473785)) (node (node (lf 100066162565266) (lf 855785094605422618) (lf 100066162565266) (lf 100066162565266)) (lf 35738356162593) (lf 15973761226) (lf 102265050841116)) (node (node (lf 123708011454623) (lf 972886383511928902) (lf 123708011454623) (lf 123708011454623)) (lf 119311039013063) (lf 16577781943) (lf 105565599039546)) (node (lf 103915460059301) (lf 102762974726248130400632852) (lf 3391789) (lf 8265123235300205346880))) (node (node (node (lf 1433759) (lf 6051225691885624573972) (lf 1433759) (lf 1433759)) (lf 11585104751532957843482) (lf 123709890896033) (lf 109961632350236)) (node (node (lf 18143888236557) (lf 7305703376888051138596) (lf 18143888236557) (lf 18143888236557)) (lf 4765294659) (lf 17114718415) (lf 9371783744745506291740)) (node (node (lf 11476967587) (lf 7969930297422576746566) (lf 11476967587) (lf 11476967587)) (lf 5033730061) (lf 69826438225983) (lf 123158724870216)) (node (lf 4228243499) (lf 1777753) (lf 3227975) (lf 8265123246295321624660))) (node (node (node (lf 11879456909) (lf 6493992585651732906004) (lf 11879456909) (lf 11879456909)) (lf 12953559197) (lf 1876069) (lf 1785946)) (node (node (lf 6936696433977169445004) (lf 7969786164642314584102) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6778691653) (lf 111830139851395718072385586) (lf 136350985551916)) (node (lf 125355869642884) (lf 7449731147) (lf 3260681) (lf 136354877866086)) (node (lf 4362477615) (lf 136354006204616) (lf 3490133) (lf 101166210785318))))) (node (node (node (node (node (lf 548869) (lf 5682263784414951669772) (lf 548869) (lf 548869)) (lf 106114751766673) (lf 104576584825608357357961290) (lf 3440987)) (node (node (lf 936845490254913676) (lf 7010510426915794632724) (lf 936845490254913676) (lf 936845490254913676)) (lf 69823350956091) (lf 15369789605) (lf 2080894)) (node (node (lf 1302559) (lf 936849888703545382) (lf 1302559) (lf 1302559)) (lf 954873085387358340) (lf 2023635) (lf 7084387488397454164012)) (node (lf 126455515504802) (lf 14027448519) (lf 3211535) (lf 9150422830154240180278))) (node (node (node (lf 4630618117) (lf 6051225687487578062860) (lf 4630618117) (lf 4630618117)) (lf 105015777091763) (lf 6510321693) (lf 3260783)) (node (node (lf 117108525670533) (lf 828753600967917590) (lf 117108525670533) (lf 117108525670533)) (lf 140200686117023) (lf 9076870067985174806694) (lf 123159530176596)) (node (node (lf 12819095703) (lf 972878686393663536) (lf 12819095703) (lf 12819095703)) (lf 48933703852103) (lf 8121147447) (lf 9371972904725949218860)) (node (lf 1417261) (lf 6107603027) (lf 3391773) (lf 9371900854828492554298))) (node (node (node (lf 94567664820356) (lf 936849886958714892) (lf 94567664820356) (lf 94567664820356)) (lf 9076653869361651826838) (lf 8523604059) (lf 3375485)) (node (node (lf 102815008792731) (lf 6494001599448057430048) (lf 102815008792731) (lf 102815008792731)) (lf 106115691389105) (lf 892973) (lf 123155772080156)) (node (node (lf 864779649745649808) (lf 7305793463174249873470) (lf 864779649745649808) (lf 864779649745649808)) (lf 14564270277) (lf 206716307144792) (lf 126456320278586)) (node (lf 846773498580123812) (lf 121510330671253) (lf 3162431) (lf 9150620994035402981440))) (node (node (node (lf 139277) (lf 7305604288900155785236) (lf 139277) (lf 139277)) (lf 105015911211163) (lf 123709555343520) (lf 139648446742556)) (node (node (lf 88521223397517) (lf 101166076379172) (lf 88521223397517) (lf 88521223397517)) (lf 14161584323) (lf 1958097) (lf 9371900838335818137628)) (node (lf 12013887651) (lf 12249124504285802479684) (lf 140204310388927) (lf 125358553464916)) (node (lf 11879702699) (lf 8120967257) (lf 3342667) (lf 8486529211176512684116)))) (node (node (node (node (lf 1335429) (lf 6272559594774731063308) (lf 1335429) (lf 1335429)) (lf 864788446912544912) (lf 120410684874907) (lf 3318163)) (node (node (lf 1812127763) (lf 6494019607249497178132) (lf 1812127763) (lf 1812127763)) (lf 69823216705591) (lf 61029808136231) (lf 139650191573046)) (node (node (lf 6375612447) (lf 7969849215037097885734) (lf 6375612447) (lf 6375612447)) (lf 5302198343) (lf 1728691) (lf 9371783753541599313964)) (node (lf 401447) (lf 16040714439) (lf 3326223) (lf 9150485880549023481910))) (node (node (node (lf 13221601413) (lf 7674539165976971395084) (lf 13221601413) (lf 13221601413)) (lf 135802505339063) (lf 15101305051) (lf 3482023)) (node (node (lf 116558232961156) (lf 6051252716781923729434) (lf 116558232961156) (lf 116558232961156)) (lf 7084410014100092207262) (lf 2040037) (lf 125359358771296)) (node (node (lf 10625612834976808796176) (lf 936853188446388286) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5436416069) (lf 7986798647) (lf 105565330604086)) (node (lf 26941055082509) (lf 14295916691) (lf 3277089) (lf 9150593969139103825978))) (node (node (node (lf 647185) (lf 5682272796012252938260) (lf 647185) (lf 647185)) (lf 136352328261814) (lf 53332690018337) (lf 3473789)) (node (node (lf 837756402579759250) (lf 7969849211738563002400) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557105825) (lf 13503584176538181550126) (lf 139648446742556)) (node (node (lf 1008911880453079184) (lf 972881979425620030) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1486237360290619458) (lf 1007675) (lf 116561118134336)) (node (lf 846773498580074636) (lf 9003002018649834291348) (lf 3350935) (lf 9371900862525073948744))) (node (node (node (lf 270353) (lf 693635712783958036) (lf 270353) (lf 270353)) (lf 855787295844155546) (lf 15504023779) (lf 136350985551916)) (node (node (lf 103914386186381) (lf 7969930278730879074340) (lf 103914386186381) (lf 103914386186381)) (lf 15235342531) (lf 15973613744) (lf 102266124582956)) (node (lf 6778363941) (lf 1695823) (lf 17114710206) (lf 123159932829786)) (node (lf 11745452199) (lf 66526426865737) (lf 3244369) (lf 9372063002007264231514)))) (node (node (node (node (lf 1597603) (lf 7231790286609372577804) (lf 1597603) (lf 1597603)) (lf 12282388643) (lf 990912328639266970) (lf 3514795)) (node (node (lf 12013723795) (lf 7305766418486741418004) (lf 12013723795) (lf 12013723795)) (lf 106115691405495) (lf 15504007335) (lf 116561118134336)) (node (node (lf 4228112407) (lf 7674737338654227218470) (lf 4228112407) (lf 4228112407)) (lf 1035941177416278210) (lf 958549) (lf 9371810775139363586092)) (node (lf 1342104577880973346) (lf 14027448521) (lf 3227927) (lf 9372062982216054931510))) (node (node (node (lf 145140366835716) (lf 7010483400919983849484) (lf 145140366835716) (lf 145140366835716)) (lf 105015642742935) (lf 15101304989) (lf 3408249)) (node (node (lf 10604437650) (lf 7674566195271317061658) (lf 10604437650) (lf 10604437650)) (lf 9371810785588483047582) (lf 16040878283) (lf 7379472334386467536924)) (node (node (lf 10625756967207516209168) (lf 936856486981271620) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 114912455614661) (lf 16712130743) (lf 125356540198966)) (node (lf 97318390292645) (lf 1744981) (lf 3244331) (lf 9150485886046581620800))) (node (node (node (lf 1302673) (lf 7305586274501646270484) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 12986944728738600452128) (lf 3441023)) (node (node (lf 981886983952621714) (lf 7969741127546529169444) (lf 981886983952621714) (lf 981886983952621714)) (lf 869299194305052832) (lf 1958095) (lf 9150404801462079504412)) (node (node (lf 2885984291) (lf 7969930296323065118788) (lf 2885984291) (lf 2885984291)) (lf 119860593516738) (lf 1810621) (lf 136352327729216)) (node (lf 4228259887) (lf 6375923735) (lf 3522881) (lf 9371954905720602493000))) (node (node (node (lf 5436088337) (lf 7305631310497920057364) (lf 5436088337) (lf 5436088337)) (lf 12685107373) (lf 1892579) (lf 1572928)) (node (node (lf 121506840682637) (lf 828759099599880230) (lf 121506840682637) (lf 121506840682637)) (lf 5704851525) (lf 1007715) (lf 123156845821996)) (node (lf 125355869642914) (lf 7449747535) (lf 3178761) (lf 136354475212896)) (node (lf 16040452263) (lf 1117015867454554312) (lf 3375445) (lf 1103463281961631756)))) (node (node (node (node (lf 172037) (lf 7969660049559096819724) (lf 172037) (lf 172037)) (lf 837769598262853778) (lf 6241869909) (lf 3506533)) (node (node (lf 1220629) (lf 891794096388620308) (lf 1220629) (lf 1220629)) (lf 106115691372719) (lf 16577781959) (lf 123158724870216)) (node (node (lf 10805829783) (lf 828759099868315690) (lf 10805829783) (lf 10805829783)) (lf 1646665) (lf 2023543) (lf 9371900847131911159852)) (node (lf 11745452195) (lf 15101206673) (lf 3195163) (lf 8043681238323460374586))) (node (node (node (lf 95118293082253) (lf 828753600296828940) (lf 95118293082253) (lf 95118293082253)) (lf 7010591510958326464662) (lf 69825498701915) (lf 3506553)) (node (node (lf 1269787) (lf 972878684917268506) (lf 1269787) (lf 1269787)) (lf 175926223028272) (lf 15973761194) (lf 105563585773596)) (node (node (lf 106113677893777) (lf 972888582535184458) (lf 106113677893777) (lf 106113677893777)) (lf 14027399367) (lf 1144050661371723958) (lf 109963645616186)) (node (lf 95119232770189) (lf 102762974726246480931749908) (lf 3457325) (lf 9150566950839874437184))) (node (node (node (lf 1695903) (lf 6125012668180596998164) (lf 1695903) (lf 1695903)) (lf 105016045559979) (lf 123709622460577) (lf 119857237147676)) (node (node (lf 15944730714125) (lf 7969786163542802956324) (lf 15944730714125) (lf 15944730714125)) (lf 5033730115) (lf 17114718383) (lf 7822284264148849655836)) (node (node (lf 12013838499) (lf 936857580453101638) (lf 12013838499) (lf 12013838499)) (lf 6241738765) (lf 14093884496544902529118) (lf 126457259802696)) (node (lf 7449468971) (lf 6510288981) (lf 3342663) (lf 9150566961834990714964))) (node (node (node (lf 14026940557) (lf 7305649324896429572116) (lf 14026940557) (lf 14026940557)) (lf 12684992669) (lf 13134604257418382426180) (lf 1835104)) (node (node (lf 8117288054694580748428) (lf 855785095410728998) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 125908377182403) (lf 2023669) (lf 139649520484396)) (node (lf 1368103) (lf 6375989319) (lf 3326217) (lf 139653412798566)) (node (lf 4362477613) (lf 136354476007624) (lf 3359063) (lf 134702523793446))))) (node (node (node (node (node (lf 286739) (lf 5903624713299868942348) (lf 286739) (lf 286739)) (lf 12953460909) (lf 104576584825608357357895706) (lf 3162463)) (node (node (lf 1204243) (lf 7305658332095684329492) (lf 1204243) (lf 1204243)) (lf 69823350956087) (lf 15369543845) (lf 102266795671606)) (node (node (lf 2214846491) (lf 972878685722574886) (lf 2214846491) (lf 2214846491)) (lf 1026930679425286276) (lf 2023603) (lf 7379535393577343860780)) (node (lf 126456052375714) (lf 16040730831) (lf 3244303) (lf 7379562420672666271798))) (node (node (node (lf 4630683653) (lf 6125012663782550487052) (lf 4630683653) (lf 4630683653)) (lf 101717107957927) (lf 761941) (lf 3285391)) (node (node (lf 85771907383428) (lf 828755799991205910) (lf 85771907383428) (lf 85771907383428)) (lf 105015911309487) (lf 1892581) (lf 125358553464916)) (node (node (lf 1318945) (lf 7969849220534656024624) (lf 1318945) (lf 1318945)) (lf 5436416071) (lf 8523800679) (lf 9371981911925203976236)) (node (lf 26941055131685) (lf 745555) (lf 3178785) (lf 8265123232001670463546))) (node (node (node (lf 94568470151309) (lf 972878683977744396) (lf 94568470151309) (lf 94568470151309)) (lf 136902151184567) (lf 105785658228184424664121374) (lf 3391869)) (node (node (lf 120407194837147) (lf 828753601639006240) (lf 120407194837147) (lf 120407194837147)) (lf 106115691323553) (lf 1957999) (lf 125354795368476)) (node (node (lf 1008894837821505680) (lf 7969876249829001691198) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14564335817) (lf 16711884985) (lf 136351925076026)) (node (lf 792728653582860428) (lf 9003002018649834406084) (lf 3277119) (lf 9371981922920320254016))) (node (node (node (lf 2214731789) (lf 7453178241490100633620) (lf 2214731789) (lf 2214731789)) (lf 102816351084699) (lf 1013430876934635680) (lf 1409068)) (node (node (lf 121506840682651) (lf 1071957877390688292) (lf 121506840682651) (lf 121506840682651)) (lf 15235326147) (lf 1958065) (lf 9150566931048665137180)) (node (lf 15235113123) (lf 12249052440094292082700) (lf 17114775790) (lf 126458065109076)) (node (lf 11879702695) (lf 8120901705) (lf 3391821) (lf 9372062998708729348180)))) (node (node (node (node (lf 1597573) (lf 6493920523659648335884) (lf 1597573) (lf 1597573)) (lf 3959873587) (lf 120960977617098) (lf 3408225)) (node (node (lf 10134659219) (lf 7010555462912068419604) (lf 10134659219) (lf 10134659219)) (lf 96111964126363120197550110) (lf 13208400242012120989734) (lf 105565599039546)) (node (node (lf 2080595991) (lf 855775194974240806) (lf 2080595991) (lf 2080595991)) (lf 6912811079) (lf 1108019663920054450) (lf 7379562415175108132908)) (node (lf 401445) (lf 1712209) (lf 3195157) (lf 9371846809433940754486))) (node (node (node (lf 11074183301) (lf 7969687071156861091852) (lf 11074183301) (lf 11074183301)) (lf 101717107859607) (lf 14832853205) (lf 3359091)) (node (node (lf 954848892909928580) (lf 6125039693076896153626) (lf 954848892909928580) (lf 954848892909928580)) (lf 9371810785588751548590) (lf 1876169) (lf 136354475212896)) (node (node (lf 10625756950164884652048) (lf 972881985465417790) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5973286981) (lf 974903) (lf 109963377180726)) (node (lf 11068532859376786292772) (lf 14698569923) (lf 3227943) (lf 9150620990736868098106))) (node (node (node (lf 647199) (lf 6051207677487115059220) (lf 647199) (lf 647199)) (lf 16644513974) (lf 53332689952801) (lf 3506557)) (node (node (lf 981871590655615122) (lf 972865486751203360) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288670369) (lf 13503584176538181550126) (lf 6863008536317934354460)) (node (node (lf 1008911880453062800) (lf 7674737355146901635140) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 13893198019) (lf 1007725) (lf 119859653066816)) (node (lf 1433647) (lf 6376071239) (lf 3375425) (lf 9150566955237920948296))) (node (node (node (lf 401425) (lf 6051252713483388846100) (lf 401425) (lf 401425)) (lf 846779546229620890) (lf 1876195) (lf 139649520484396)) (node (node (lf 121506572230797) (lf 972867685774458916) (lf 121506572230797) (lf 121506572230797)) (lf 14161633475) (lf 1007735) (lf 105564659515436)) (node (lf 125905692565667) (lf 5436465227) (lf 3318163) (lf 136354072559706)) (node (lf 12819226795) (lf 66526963769417) (lf 3260753) (lf 8486529217773582450784)))) (node (node (node (node (lf 106663500726404) (lf 7305577262904345001996) (lf 106663500726404) (lf 106663500726404)) (lf 12282388627) (lf 120410617757850) (lf 3391845)) (node (node (lf 14161207443) (lf 7453340371076686266388) (lf 14161207443) (lf 14161207443)) (lf 106115691405487) (lf 16577847527) (lf 139650862661696)) (node (node (lf 6375596055) (lf 7969930279830390702118) (lf 6375596055) (lf 6375596055)) (lf 126457260597442) (lf 2040053) (lf 7822320301741961707564)) (node (lf 11745468587) (lf 15101206735) (lf 3277079) (lf 7379562422871689527354))) (node (node (node (lf 1155085) (lf 7305631306099873546252) (lf 1155085) (lf 1155085)) (lf 135802505322663) (lf 14832803997) (lf 3424633)) (node (node (lf 12215050386) (lf 7969714100451206758426) (lf 12215050386) (lf 12215050386)) (lf 9371806279240076607646) (lf 16040878251) (lf 8486276978811053899804)) (node (node (lf 106113677910173) (lf 972885284000301124) (lf 106113677910173) (lf 106113677910173)) (lf 119310502125765) (lf 17114783975) (lf 126456051843126)) (node (lf 103915728511147) (lf 48933972254741) (lf 3309867) (lf 9371846814931498893376))) (node (node (node (lf 1433745) (lf 7453160227091591118868) (lf 1433745) (lf 1433745)) (lf 34638576050203) (lf 12986944727638820388896) (lf 3539327)) (node (node (lf 1286173) (lf 828755800930730020) (lf 1286173) (lf 1286173)) (lf 869299194036617376) (lf 1958063) (lf 9371765730346996776988)) (node (node (lf 2886000675) (lf 972885277960503364) (lf 2886000675) (lf 2886000675)) (lf 5436432453) (lf 16376365244) (lf 139650862661696)) (node (lf 7449485359) (lf 7986733079) (lf 3547567) (lf 9150620998433449492552))) (node (node (node (lf 5436219409) (lf 7674566191972782178324) (lf 5436219409) (lf 5436219409)) (lf 12685107357) (lf 1859779) (lf 1638472)) (node (node (lf 103914386137229) (lf 7305703377987562766374) (lf 103914386137229) (lf 103914386137229)) (lf 6778593349) (lf 1007699) (lf 125355869110316)) (node (lf 1026915284114751620) (lf 5302214727) (lf 3211529) (lf 139653010145376)) (node (lf 16040583343) (lf 123159866671304) (lf 3391829) (lf 101164466003980)))) (node (node (node (node (lf 303109) (lf 666609716973174796) (lf 303109) (lf 303109)) (lf 1499191) (lf 761947) (lf 3457383)) (node (node (lf 10182981046450943836164) (lf 909808494898135060) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106115691372703) (lf 16577781927) (lf 136352864600136)) (node (node (lf 12819112095) (lf 855785096081817648) (lf 12819112095) (lf 12819112095)) (lf 44535120453701) (lf 8523817079) (lf 9371927868729675431980)) (node (lf 12550791339) (lf 1008921229322158224) (lf 3244315) (lf 9371846811632964010042))) (node (node (node (lf 95118293049477) (lf 828755799320117260) (lf 95118293049477) (lf 95118293049477)) (lf 9076653869361651925158) (lf 8523620447) (lf 3539321)) (node (node (lf 10404224882845128286226) (lf 6125057710773940551712) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 175926223028256) (lf 15168258218) (lf 109961632350236)) (node (node (lf 123705863938193) (lf 972891881070067792) (lf 123705863938193) (lf 123705863938193)) (lf 14564270279) (lf 2039929) (lf 116560715481146)) (node (lf 103915460059277) (lf 119311307530437) (lf 3359031) (lf 9371927879724791709760))) (node (node (node (lf 1695919) (lf 6272586620770541846548) (lf 1695919) (lf 1695919)) (lf 103916399583387) (lf 123709823844560) (lf 123155772080156)) (node (node (lf 18143888187405) (lf 855785095276511268) (lf 18143888187405) (lf 18143888187405)) (lf 5033746499) (lf 17114718439) (lf 9371810766343270563868)) (node (node (lf 11476983971) (lf 972886377472131142) (lf 11476983971) (lf 11476983971)) (lf 5436383245) (lf 14093884496544902529086) (lf 136352864600136)) (node (lf 4228243495) (lf 5973385289) (lf 3424585) (lf 9371927890719907987540))) (node (node (node (lf 11879587985) (lf 738671709057744916) (lf 11879587985) (lf 11879587985)) (lf 864795044787617948) (lf 13134604257418382426148) (lf 1867876)) (node (node (lf 8117414157133615939732) (lf 882806693175001126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125908377215173) (lf 2007267) (lf 6863008545114027376684)) (node (lf 6912663591) (lf 7449731143) (lf 3195149) (lf 139654620758136)) (node (lf 4362477585) (lf 1117015867454554312) (lf 3490135) (lf 101166210834470))))) (node (node (node (node (node (lf 548883) (lf 6051198665889813790732) (lf 548883) (lf 548883)) (lf 11879686289) (lf 104576584816600607743361050) (lf 3244383)) (node (node (lf 1543675923) (lf 747678908312502292) (lf 1543675923) (lf 1543675923)) (lf 69823350956079) (lf 1099004218327990436) (lf 105565330604086)) (node (node (lf 2214846487) (lf 101166210596902) (lf 2214846487) (lf 2214846487)) (lf 1026937276495052932) (lf 1859795) (lf 8264979109117012951084)) (node (lf 126456052433063) (lf 13893198023) (lf 3260687) (lf 7822284278442500816950))) (node (node (node (lf 10000375941) (lf 7010456379322219577356) (lf 10000375941) (lf 10000375941)) (lf 105015777091751) (lf 6241820701) (lf 3309935)) (node (node (lf 954848892909928580) (lf 972878684648833046) (lf 954848892909928580) (lf 954848892909928580)) (lf 140200551866551) (lf 2040039) (lf 136353669906516)) (node (node (lf 53328528777233) (lf 972874282844225584) (lf 53328528777233) (lf 53328528777233)) (lf 5973286983) (lf 1040503) (lf 9372062976718496792620)) (node (lf 26941055131661) (lf 14698586323) (lf 3211553) (lf 8412697184591615311930))) (node (node (node (lf 94568470126724) (lf 7969876222341210996748) (lf 94568470126724) (lf 94568470126724)) (lf 12886417590) (lf 1843297) (lf 3416479)) (node (node (lf 120409073885339) (lf 855785095008075808) (lf 120409073885339) (lf 120409073885339)) (lf 106115557171377) (lf 1648378493358686254) (lf 126454307012636)) (node (node (lf 1008911880453079196) (lf 7969885257028256448574) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 972891882211819716) (lf 1040507) (lf 139650460008506)) (node (lf 846773498580123788) (lf 9003002018649834406036) (lf 3309887) (lf 9372062987713613070400))) (node (node (node (lf 3288473613) (lf 7674539170375017906196) (lf 3288473613) (lf 3288473613)) (lf 855787295844221098) (lf 1859683) (lf 105564659515436)) (node (node (lf 86322065875085) (lf 7969849213937586257956) (lf 86322065875085) (lf 86322065875085)) (lf 13624729795) (lf 16040730801) (lf 9150620974244193681436)) (node (lf 8338730055520019054755) (lf 12249124497688330010636) (lf 140204243271870) (lf 136353669906516)) (node (lf 12819243183) (lf 53332287332425) (lf 3457357) (lf 9150593986731289870426)))) (node (node (node (node (lf 1335443) (lf 828743704692031500) (lf 1335443) (lf 1335443)) (lf 3959840803) (lf 120960977617050) (lf 3440993)) (node (node (lf 10403094675) (lf 7305703368091958116372) (lf 10403094675) (lf 10403094675)) (lf 96114251527134608856825886) (lf 16040911075) (lf 126456320278586)) (node (node (lf 4228112411) (lf 7305793449980110340134) (lf 4228112411) (lf 4228112411)) (lf 12027736546106405347394) (lf 991349) (lf 8265006130714777223212)) (node (lf 1400875) (lf 6510223433) (lf 3227925) (lf 8412670160794827784246))) (node (node (node (lf 13221666949) (lf 6051252709085342334988) (lf 13221666949) (lf 13221666949)) (lf 135802102669479) (lf 14832853149) (lf 3252619)) (node (node (lf 116558702747780) (lf 7010483408616565243930) (lf 116558702747780) (lf 116558702747780)) (lf 9371810785588751548574) (lf 2040009) (lf 139653010145376)) (node (node (lf 87046201075363972919820304) (lf 104465953439806) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 5973352521) (lf 17114800375) (lf 116560447045686)) (node (lf 11068532859376786292748) (lf 14698569875) (lf 3309863) (lf 9372062984415078187066))) (node (node (node (lf 647215) (lf 6493929535256949604372) (lf 647215) (lf 647215)) (lf 136352328261814) (lf 53332287299617) (lf 3359103)) (node (node (lf 981886983952629915) (lf 828753601907441700) (lf 981886983952629915) (lf 981886983952629915)) (lf 869299194305118384) (lf 1958119) (lf 7084369465202851627036)) (node (node (lf 1335331) (lf 7969885260326791331908) (lf 1335331) (lf 1335331)) (lf 14698537163) (lf 893021) (lf 123158187999296)) (node (lf 3288719403) (lf 6376071191) (lf 3408193) (lf 9371927884122838220872))) (node (node (node (lf 663569) (lf 6125039689778361270292) (lf 663569) (lf 663569)) (lf 855786745484361882) (lf 15369789635) (lf 1490998)) (node (node (lf 88521223348365) (lf 8781623046772594769956) (lf 88521223348365) (lf 88521223348365)) (lf 15235375299) (lf 974947) (lf 109962706092076)) (node (lf 125905692565637) (lf 5436465223) (lf 3514795) (lf 139652607492186)) (node (lf 16040452267) (lf 123709622493385) (lf 3293521) (lf 9372063005305799114848)))) (node (node (node (node (lf 1089541) (lf 7453151215494289850380) (lf 1089541) (lf 1089541)) (lf 12550824099) (lf 1810525) (lf 3424613)) (node (node (lf 12013756563) (lf 855765299369590804) (lf 12013756563) (lf 12013756563)) (lf 106115691405471) (lf 16040911047) (lf 116561655005256)) (node (node (lf 6375858207) (lf 972868785286086694) (lf 6375858207) (lf 6375858207)) (lf 126457663258823) (lf 2007269) (lf 9150485875051465343020)) (node (lf 11611234467) (lf 15101206729) (lf 3326231) (lf 7822284280641524072506))) (node (node (node (lf 3020136461) (lf 7674566187574735667212) (lf 3020136461) (lf 3020136461)) (lf 135802505322647) (lf 1008927827197329564) (lf 3449251)) (node (node (lf 12215107735) (lf 828753601236353050) (lf 12215107735) (lf 12215107735)) (lf 1581121) (lf 16040681643) (lf 100066027552796)) (node (node (lf 123705863954589) (lf 936857586492899398) (lf 123705863954589) (lf 123705863954589)) (lf 13490512069) (lf 17114783927) (lf 139650191573046)) (node (lf 97318390292621) (lf 102762974726248130400632900) (lf 3326251) (lf 9371900858127027437632))) (node (node (node (lf 1695889) (lf 675621314274443284) (lf 1695889) (lf 1695889)) (lf 11585104751532957909018) (lf 123709890961617) (lf 1277980)) (node (node (lf 18143888236565) (lf 828759099465662500) (lf 18143888236565) (lf 18143888236565)) (lf 869298094524989600) (lf 17114718439) (lf 7084387479601361141788)) (node (node (lf 11208532131) (lf 8781623064364780814404) (lf 11208532131) (lf 11208532131)) (lf 5436432397) (lf 2089087) (lf 116561655005256)) (node (lf 3154468903) (lf 12618104422856315781190) (lf 3162439) (lf 9372062992111659581512))) (node (node (node (lf 10805715085) (lf 7969714097152671875092) (lf 10805715085) (lf 10805715085)) (lf 12953559213) (lf 1859747) (lf 1736788)) (node (node (lf 121506572181645) (lf 7674638259462424887334) (lf 121506572181645) (lf 121506572181645)) (lf 55531042054213) (lf 811091) (lf 126455380754476)) (node (lf 125355399856260) (lf 6375989323) (lf 3227913) (lf 139653278580836)) (node (lf 1450033) (lf 136354476007636) (lf 3473749) (lf 936838890701586468)))) (node (node (node (node (lf 565253) (lf 8781316788803793485836) (lf 565253) (lf 565253)) (lf 34638307581975) (lf 6510321749) (lf 3162479)) (node (node (lf 1243039678521843716) (lf 972858889681436692) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 140200686117047) (lf 15503777959) (lf 139651399532616)) (node (node (lf 10671579287) (lf 882806693846089776) (lf 10671579287) (lf 10671579287)) (lf 48933166964805) (lf 8121147495) (lf 9150593961442522431532)) (node (lf 12550758563) (lf 1728595) (lf 3277083) (lf 8043735281518988918842))) (node (node (node (lf 774704907479523460) (lf 855785093665898508) (lf 774704907479523460) (lf 774704907479523460)) (lf 9076653869361651925142) (lf 6510338079) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 6493992592248802672672) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 175926222913568) (lf 893029) (lf 116558702215196)) (node (node (lf 123708011454621) (lf 118759604600920) (lf 123708011454621) (lf 123708011454621)) (lf 119311039013061) (lf 1693419988264583256) (lf 119859250413626)) (node (lf 97318390243469) (lf 121510599237829) (lf 3359035) (lf 9150593972437638709312))) (node (node (node (lf 113261375897744) (lf 6493947549655459119124) (lf 113261375897744) (lf 113261375897744)) (lf 105015911276715) (lf 123709823844512) (lf 126454307012636)) (node (node (lf 10478164982626875818004) (lf 936849888569327652) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 13356277955) (lf 17114718415) (lf 8043681221830785957916)) (node (node (lf 12013854883) (lf 8781623065464292442182) (lf 12013854883) (lf 12013854883)) (lf 6241787917) (lf 14093884496544902398014) (lf 139651399532616)) (node (lf 7449468967) (lf 8120901717) (lf 3457353) (lf 9150593983432754987092))) (node (node (node (lf 14027071633) (lf 6494001592850987663380) (lf 14027071633) (lf 14027071633)) (lf 1564735) (lf 13134604257418382180388) (lf 1884262)) (node (node (lf 8117414155484147122316) (lf 891813892429758502) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125908377182341) (lf 2007251) (lf 7084369473998944649260)) (node (lf 10847144912193109418018) (lf 7449862223) (lf 3244301) (lf 7379535399074901999670)) (node (lf 11879702701) (lf 1794139) (lf 3359067) (lf 114361558327376))))))
set_option maxRecDepth 524288 in
private def p17491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101e1d184068c9f07b4131864e949f01dc02f4a4d801205c2525c2df066a0c42524c02b0081291e06e8038851b074c15c828c948b145c0bb4a4388e612e2520c1d30572267c2e3828c947f10cc0804a3d823e02440654a1f8072287c0964a3b890a0c141838343085a0f1a51cc08f023203840654a378056010a23ac47708e928d621a8554946714dc2b242eb85d60ba4286458783b209542c342cb85961552518c1e700fa0b141054a2f82b605da516c3710b010b1e163855494570cbc0198a298af617c41c84a2789be15924d9c591136528960ed85849447009c020426d856608441364297852e017a510c4d300bd287e2be85a6943b11b425e462b824618aa4f8c02f13e1286e19d831094330e0c1884a17866e0c4250ac4970631284e1c1839c838307042aa4a1180f603dc0204a0f895605ca4fbc013060927b628a8554935716044d9497985be0c624b2c48906311ec601480408ca30e2c4bc464d85b20c3a325c0770085191e09180b68c8b01ec02142e585ca0b8c286463f8222160231bc0f101e61552317c07f073918ae04680b2888303d42aa4243804e03bc220423b847614141214291822e0a42314c37113d90abe2a382ae8c4f1ec44b2462586de27da30fc547135510162a484048807152420143bb8a260eea1dcc5130771150628785408ab7151c2ad44078a92101a12cc54b04b1095e2a582568a87143c2a143b78a260eda2aec5470ab915862a3856088ff144423f447b8a2211ea23ec51108f9177631b85dc8c27191c32245e58c8e17922dcc6470b71168e32385a28b1f18bc2c745818c7e16022eac63f0c3d174e2ea85d28c23184c30845fd8c2617f22fcc6130bf1178630985e08c3b18ac30e45e78c56179a2efc62b0bbd1866315861889f3194427c45cb8b9618a22f8c5cb0be1182e30586268c13189430445ab8c4a16aa2a8c64d0aa1191632285508c93192c2a8462d8c92154227cc62d09f1283612a810f03b20a324dcc08b137127d61c189f48abf151c2af43c78a320f1a243c517090d0f2e28c83ca878b14641e243c98a320f22302c2e70c0911d623a80148b8b09dc0e140fb823602da07cc0fb0aa603e2220c07700810a4622184410b8a0a42505c4d10ad5171e30585c68bc7172c2f145998c7e16622d8c11b00bd161e2d8819280a3161c0284a0981021b5e1c1805e8d9b1b3414286d6940f12640c149f5867627d24ebc9d7026128160408a0383c6017a500c20700bd27fe018830493fb079402f458980a216244fdc60b0c4e132a4fcc36d05ba27de192830e93eb127c18b458b8b1601424c1c44d130516062c0805093e712940b945c58b8a01424f8c2df07820c0a4f7c20505a527b622683908b8b161c31285c48b5f01442d781308b6b182c2da49eb811a279a4f4c159038d279e08d80b28bb7172c2ed49e586860fe24f1c029037627860ac81708b07160c028498380a20e444c18580937b055c4de457f80c615fa4efc53d04a115fe01c80330aee15fa4eec1e7056126de28789b6857f07ec15f49db85060aea2e0c6470b8127660358107025602c44ebc5930b5127561c181bf85be0c4201fc079037e00fa2e8c6350ba1274e0f2818093a315044e7c5510c66191c32240b5811a02d22b7c56f0bf127360f289ac936f14742a046018c8e18022d9c5930b6518d631b8634933f162402845f58c8e17d22dfc99f0b7d157e293843d0abd193e09082b48c83194432785fe8b1b163432085748b6301444db85b093970554245817e8b5b18bc2d649c98b5215de3178576938f19442df49c580b60ad22bec6410af900fe014803e938719042d845858b0a01422ecc62f0bb127061c0805e937f26fc02845938c5e164a4dfc5870b2a02c22c8c63f0b2126be02889af0ae526f60f882270301167e312859e93770ccc18249b9821a02c22cdc6410b35175e31f85d6936f19042c149b5858a0ac24d9c5a5025916be4d785a48adb19042c641798ada16ba0b9c173001605e24d8c09101a526be31f8580935b055c0c049ab8a3a15744b6c96d0a7d26a616f831492df0034321c01302e115c62ae864f0ae2190c2a842af8a3a25ba156c2af00b20ab22b3c4d70acd269e0af81610a1915be2b7863a934b14642aa49a38a3e14fa2ffc51d0bfd2686294830d07ad267e2b885cc8b7b19442de499d88a217d4323860c8bff151c2af45f38be619442ff499b80fa082a4ccc3d70be617ee32885fa932f0b4c100c2090402017a4cac2790aa9264e0f681a0932314fc228860f8c6a18dc307498f8a260f741d083b6931b0024008830282b7056c0ac826c931705640dc81a093030b9c4c0498984e609b22e1c63f0b85261e13b8554930b015c02d81448b2b18942ca449b86261246248849b0a19185e2a886170c6e1922302c3870621114e21d8452829b18fc3024147829a014c0a349838c7e17a24c0c38706a525fe22c855492fb0b844bb497b87060ccc4bcc2df062525de1c083528b9f154415d86450c8e173a4bac27b0aa925ce0ae81a092e3143c2a0847d0c6618563238614835b152420e84c3035a16ee2a885bb0c56192a4b7c5410aba25b6318896b8ca2193a04cc099019925a628783ed0a850eae1d483ab00290e9620c854908720e94201496787c20e3c4b147b187c60f943d849658f7e0f843d9453f8a1e14fa4b1c30d0661) (ReplayFast.packedGroup 6 0x1fa25afc38f08a11ee6210841d0f7129462878a5096bb016c0664b5b8a12099a532c42d074e0f1453982e1005e0c12152c211054a099a52fc42108521b0a362c4290d89180e21683a7006200b41e445ff8876180c3298a5f0bfe02ec53245cf83f6173a5acc1f709d52d5e2608612957f2afc30d4b5585f213da136c0cd04da09aa5a9c81516a30f4c40e45fd88d2147c4b843d78c2217f42fc8527074210f41eb4551842214e412045138a2615425a7c1290cf514be2978564969b147c2a04adb85da2b6a177c013001a0bba5a5c2f916092d261388211052609a22ddc20b166906c62dd81b085df0bbc1708afc968f121c25683028db710a436d4b3587022cd25a2c3af0192103a5a1c4bf15ad0a9e15385370ad109b6066826c88fb185c23e40a187560f141e382e1014200525a0c05b056528e651c845e96471484591460d8c02183259fc00f01a50eee1dd85f90c352cf629a84a296632cc43294b3b823e02440664b2b8a8e2caa1ebc3b707ae0c7422845f38746101c2f983b6967300340bb4b3789f6155259ac38909d52cce10181ca82df05bc2434b318c6a26da597c50f0a261d9a596c11900bd2cae3098633136d037e09480de9653151c28e8a50939f273c2a14b278a3a148c39b4b2587ce0fa43ae4b2387c6294251dc0311475287e0328a1e8b0f043c2c349b380d626ca590c06b0259030608880c0959b10c45664aa583ce2a92523c021148d297e20c8a5e8c5301cc31449cb83b6272a2bfc0190afd0abe28782ae88a710642294abd88622af2063c42d018d2c560af8b14962300c45884ae581222b9253ec41f14f92ab603d8aac934f124c4d34aff83da2bfa508c027142125ce0f58972963f04fc56840c7818e2c2258ec3ef074e29e258dc16b098229fa58cc1e5030d2c5e007800902ed2c5611281849627055c0c24ad9859a050a45ac07b008920e60aa8ad8905b20b441c88b48fe310c41e345298a52148429387f0962306cc587c485161b05640ba4b0b88562c261d3840e92db14744b648d9892e0c4a468c8d1031623624d9c10d136626e2519c2b114660aaa0a1c07d0286052c1058975886625d2583c1990385269e28084fd0a0e269c0f28182960b12fc23d4ad78a3e11a456b85409607106c1d183b692db25b42ad4b018456088c286445788ae155257fc25b13152bf60b8848695f70ec4286482d81ba035c4164959877e15524a7c48112fa12e24a6c94f065e0cb44a6494f929e0cac4ac49338866155246cc18911b1236e21983fc81c7038c020433191b60cc2498c327065a24c248ac32506420c9c4a946418c8226da475c21104d113e629f84f90c61236e2f0863a916322c40c4818d122a13a447c48b191a623ac0c584e911b520d61908932905320a445880db106920a606e80d710512be628b855495ef14742ad4ac389822b0a57ac277040a0b5a579c325065624c2578c32512b923d61d083b691a323440c688f491ef063447b4aef8316062446d4aed829609e40a24aeb8366082a574c42f0aa9235e0c5818911ad0a36084828c95cf141c285816695cb047c059431387160c4a571c49f155d2b8602d805702952b7e170835280cf07540338584818310040604add822a267a56dc2ef0a192b660eb817e8b6f06442db85cb098d2ace55984c6815f03a40574a8384e22a0a56bc6330c2a11ea56ac2710aa9135e26b85350ac92b4e2618362959f12fc5674ad18866118214fc537053e15a2567c2f508f52b361d3845b081e28e45394acb823a2a3a564c46d032a12ea563c02b008d2b1647e832111fd159e29a8566907b06ac41e4ac382d611fa560c6330a7d2afe2fc83b6934b10d413c89a4957b0fbc1e24ab586f21622559c60b133d22e643680d9100d22be210862c891f123c28646498c92186423d48718a96184a419cab31171209e4138ab510e2036c4194827904e22ba415c0dd01ae20aa2a8c551076d2aee2a982d6957313442754ab78c2a184c279847c904f218406e8826956b035c06c88109073036c41c4ab3907e03644634ab183d605740c1416583ca2aba0b1c16302ca1432557c15703052ab6322827b008106f607581bd008d2aae03e82cd04152aa61bb8580954f01e40db8042954b01f4551c11d00bd2a864be840f077e115c1fe4a9f87160c5a54ec1e303662a6e0ac81a0953304740f382c5055519063208630952f0d5c54ac35510252a4e03f8077103122260e881d511112a4601680aa817b043404580bc951f07b402f458d865a0ed4019858d01392a360188014834b14e42864153839e054c0d281909517047c04880b886130e1c1844a898242098c0f682aa950f098c4c94a8580f2010a541c2930422099a540c17d11f529fe234847c94fb0e841ed83b894f710c42aa4a7988620f12057c08f019502a60578009015129de1d383c486130b9c1894301860200341844a7580560b8418145518bf21542539c42d074e0f1a27bc5f50c2a11ec27b83b694e30e9c1e44a6f85060962536c0c701fd29ae0cc898894d309d42aa4a6788da12e2532c27f04d1298e2178a628c1b18342284a63818e103a530c60f0a7d297e21d840494bb147429f4a5b83da0ac2500c3a7081907fe0ff8a0094b309cc2aa44078836101a26dc4db00bd04f609e813700bd295e0cc84ba94ab06641334a53840a13aa528c9cf0a7d)) (q (ReplayFast.packedGroup 6 0x1dc1a4842f13c612ec262855501d6103c1cf83f30bce1e6c2018451087a1d3a201c3f308060a0c32a85fa8f3724940c5890a8cab10f432a45e78f361c9c3f787e50fae130c21085e68f371e6c3b4875f05e6236a3c9c7af05021e4a38ec71d0e1206f4236848700521e0c3bf47a585060af23c4c2bb0df107ee0fd86fa8f07010c02b83528eff11b453384bd02b21c7a38ec709037a2bf21a8c35114cd1146493818b122d100e466894b0572249a1d1c6330bea1c7431d86110c0211ac5bb845108060e8c1c787ca8e3b1fa43f088a716051c2623687088e2f24fc2ac89408e1306f424381bb02d919565c882ae837b145c0de8275146a12940de851704ea24cc2368a75097a2ac44f18716837b12940de46538f061e22313c2830efd17ee21e87aa8523006c01941bd837a068c0158a85037a068c38e8291086628dc03b84608b7f1da4581876e852306f40d185170e120a422dcc283057616fc12c41af8c6616e40d74291890a06f40d18291049228dc02a81870ab5177638f8a668ab71f6446b88ce85231eb40de841105e20a4453384c50efa17ec3dd87bf0f661f0c2ad89670bba194a2fdc7730efa2da42ad86550ba60aec1418744852306f401a8b850c6616e414887bd0c4d17ce1f188ca85231eb40de81a3052225cc50e4411874e254a148c1bd034628dc21a8061043a17cc28b8a67098a1554157896d01d610445be8b6905060a1c14887a48be72e1431885fb0c6616e4242802b0be60e7c27a84f112a62d842618a508be700d44ad83a7075617cc573818f035d256e4a985f30f7b06bc0c78a1c8be71ef42f941af83f6130c0d7495184820254286493b80aa014c15848db8ed21dd43af841f131d1eb60de81a3005628dc18180550026068450e471f897a13540d041bd91b6145c0de870994ea28dc02b8adf074e10d420780eb0aa91c1e31986390b82177c53787058e0a1c244b387068427084c3d6471d8056191238bc7c907e62e5a0dec48111b6145c53384bd098a138c26984d512f20684009802b146e0c0c03b84350aaa06f421a846108221c7449d895114b21c5c1f0871e8e3b1c7421e86f28e3b1c8421c871c92a324ec4b686f892771c8438c8725071e256a3ecc18d171905b60b684ba8f5b085400a479983e6060a2b0cb690eb1156e2ad85610a4a1eb414187c288ab108422a47898f320a2c3c44455871e11523e2c43d0fb11f063e289968f7b1f0421c87bc91b700ac46d827b0a2e11b453384bb126629d40cb843507f60282062c0c5081d236e13d851715d21d3625684ab0e99211e1ce805300fe034c54880f88e9b145c13d8a350e991f4e422893b06ae24f23cdc5f90c761dd44b4875e8e9b133c0b684b7032e065414b827b0a2e138c27281830aaa105c21988db1732072c24287d30f9213143b6861f0f360a0c3a6479b92da1e6c4a88b8a8fa7211c3e2cb8f0fa61f12423cb93108d2e6621981bb0f922e5e1288b31920a062447048db8a2e09ec46d85548edb1dcc3b6843b16612e5639e82f30e752e4e3b482f30ebd265e5c985430fae1fac3f289970fdd2e4e319863b0bea18445bb8b030f962d7c3f04b778fd22ddc2284b9185061d023cdc4430f352e3e3eb87e507ce1fba3e9c3eb07d21f4a348c2810d211f6622187d88d5310f422186a896eb0f6c5ba4b8d91ae23ca3cbc02f01551e1e3cb828b0f0d1e0e14282830f051eee3dd843b0f7d2e2e221879e97132e243b74af781a603e24a9c42f081905b613d816d09ca070a0b6c4a502da2bdc13d851709aa060c25584ad09ca155421a895296632cc45c58a590eba1d9c4cb876c97171d7c3b789970ed12cc63b9896d0ee9254e1f987c904a22cc23edc53b0a191f3621d87db12a61f324adc30d12b5161e0aa858692a70e3c4a9474d8e9e1d243a6874b0876265a5c4c46b0eea1d7c3b48b69132d2df65be896d08861d325c3c25116dd2e162908540852f0a5c5c1c4ab0d012cc6491818b1209254e17983e712a52bde28b8974852f09ec28b8933052d29665988af6852f11b40cc84bb098a09ec28b84d1095a139452c81c7086a03b4135827f0a7a1f2430f8682852b0a5414b4b8184f600ec10181c68d270f7c3494b7d87ca1d22353cb7d0d4d2dfe1f2875e8cd30f94334471587be0f9438a4b7d87ba1a722b8c05500a60aca293c5270ae12dee17a8ac29647143c5914b7985ea2b5a2f0c5e10c352dde1c787ce85d70bac18c495185e6211e4a9895106ae211a5bac3e10d2d2dce1ee869a96e3016c1ce499d8a1e2ca24cbc2f3071e0f9c4ce8b028c8700c432183028c970bcc4c745f788422caa061c275018511ae212846a8187030c07289968bcf0f9c179838f076e0d8c2f385f681fb03f432580fe964b002c009830293430bcc20d446b884210743ec41a58a2e11ac0d248a785e61f4a3e2c7e107da1f2a15dc1fb057517ce3da89a10f89106e20d85f28f931f2459283e30d4d1f263e483df114d1f263ef83e50f91229e1ee87d08d13229c482892d043e1a225b7c0b304752bf6009800d08de2bf25b6c3fb07892dae1f0867496d310f45b3c4390edd2d9628789ce84d3085c134494980f228da465c3e50d3508664658949089a252a10bc21704320052569c189121518361c78ad2874b10e430683a4884710f41f1896c81bf108c06f4b6389822b5a5b0c421083a) (ReplayFast.packedGroup 6 0x1182208c5f70822179c212873c8bef1044212874a8823130c594440594ba18cc2fa86f1084a23d21d2c4250de10866252821886c710641d24219843211b41b18405090d0d8e2fb821901e60bc435085ff0efa18343ba8363069210421b1c5430c66179428784c30842273c1b1854b071e1e72306c7270e421c9438c85430c72177c4b345ff81e617dc35082f116c218043be850f0a8618d430685fe8c0315242a587a88bff18e42ef87210e4a259c38c43a985f60ea41e445f7894a17da2fdc4cf097517de2fb80b901e61a842afc7530ee61d1414187890b9a25ac2af45f78bee11b42438219080b03cc2ff8275080917de05c80f304321a842fd860114ba18f42e985e70e82143c26185f68c030bc405c80f3043217ec52e86330c6a143c2a38601069210443dc860d898618b2300c74f0bca1d24210860c8bf711b430084870d4210162fd815b82b62a74202460194ba18e42ef82f10c02121457c82750e0a190c1d387068e0b297431c85df14ce1314382861e8e0f09d452e86390bbe0bc4300846d0c861c1413a8a5d0c3e131425d840f031e02ec383470585061c12321c0e505d91806386871112ce1c3a2f3c283057516fe179875c8797179c4a243a3923620f446a428f967e068210cc6fd01e6086423680b901d60e8c321826b0c02138c1f98251051d0e8e37e80f30432129423680b90b7e0f2c005826b07461e6432246fd81e61a8628b8a6887970f2c5a34699850a0a0c37e46898506095a322c2510ab518061d18159097517fe0798af88bcf25542ac89568187017406145dd93c212ea2e4c1e303d212ea10cc5170aaa11b413a82190b7e0bbc2728b470976002c20dc1e303410e8e27584bb073a01540d0424f849e24b20dec05316e103ce21984350f9206f4219842f04d603cc21a8a6709c60e8c07583f30fa5101e48e883f035623721d1c0b904a106f605c842f01ca056c0f1820b00ae27840068353026b139453340e588da121c2728a6709760b840f183530187015c10540b98a2e09e449982790a2e28d413c85170aaa09e407580c3027604d405c8205038e08140ca83a28173039405c842f037a10163bf826b01e506f607282190171039614b82790186039405c8135027610bc075815b037a06741d1c05f04d7134c59a8a66837b0ff416682c504d6278401884e90f920a3a061c42f04f203ac28b80c3040a2bd40e382d308da09341158223053a14340de84d309c6020c54741bd94a6299c1c081bc851f211449e835d1269086654e81f788da139425d41ad8242034a061c0b901da2a4405c80ed018610bc13c80eb01f2034c09082d3153a056a076c00f1499030e13c80c3040a2bd416982930499030e3e483fd082e11b4129842f017205a413c82b701d62cbc0ad818f13c200c401680f90176098c13282d3018607dc27484e506d612e41a480ed043206b42f342198fc21fa4453841a835b150c10c83a30c66045c300828f035a17244ab40ed87fa101407687cd12c221241ae8954880b297431986010bba1dac20387c50809177652e86350c7617fc34c83d70d4106b620381ad0e3517263e782f30fb903b63ef87e701da106a05cc2790a2e02e42aa440385c20052176c2e105af2cd41a940b9885e03ac13c80f1080603ac13c80f1085e0b5c09d80e50b9204d45a4846d02b6121c0ce898d017228843e48b8908da12940ad8ab1090e0ff4533897d09d60b1434483fd0e2e0bb22e4c24d1692100a1e5c2e1090d0b5e21780eb04f203c41e582d105ae1724201c4030b7f16fc53345c9885e11b40ad848704c6139425c80f905de00bc5a343cb81d609e4078842f0796100c2df827901e210bc2018a668b7f11b438f851b8016004c5a3440385de11b40ad8b4706a6002c02e81a0879710bc20b80eb04f203c425282b708da121c178815b156209345a4829301760b4c27484e514ce0d24177835306d61f241fe82530a360f2c1fe82190f82045c14784028a37146c56988e68a37146c4768189122d146e2ac840391de062448c43cb8fc2106c3f4428f83c20a3c26485cb0b910bb621e88e9031224320adc46d097612f426980f385de0d4a078c205039503b63ef82f30fa103ae07582790a2e03c456a80f301da2bd416b894902b5097e12f87da81db03ac078851715aa03b45a4824c85c7093457a40f181d609e428b8a3501d609e428b80f105da105c217843301e60704178802b14ea0c0c4c6801308de0b8c2ee803b040a070c1698a6704fe13142698a8f053a1f2410d850d0a36100c1e585f50b7d100e157876c838311b424340f181d609e428b81c105da10bc07980f1040a2bd41698483160209321e5c633080503c6014817108e203c2176c27915f1070607582790a2e155421789e30a0e12ec50e84d3037b0bb41a940f193c600a40b880130f0612f2075c3cb01d610d40de851703820f240788507090d070607a893281e300a428b83cb01e203ac21a81c10c8a118232ac43516d90f2e28b80eb079628d22fdc3a716d90f2e0758435037a03d41fd83ca8887110c21e87e68bcf1f5c3f289a10fd503ae07581bd052e056e28b827508da121c014817102b603b42aa40f181e224ca075c0eb0a2e24cc078843308a30fe422f44038a7e1df21cfc1f1030503ae38e8709037a129428b846d090e1dfc3e4802900860154557893b00f2))) (q (q (ReplayFast.packedGroup 6 0xb74200834a8117191c15b80650752111c28c8431024a1204082812f0b4a05342d3857d0b360c6c01a80f300320c9c01c845f16160fc44be808b0462130c082885710aa0dec1ad408b89860c9c08280bd011626cc2a580bf0a5a0bcc3304647875214642188481056e01941d48447020a04bc2d3857d0b4a049401a80f30862146422f8b0b07b20fc44be8647112e227400c8375007216040d184928c8f0adc0328105025e16941bd858112fa0adc0328105025e16940a685a70afa006401c81a30986124c44a835b88020d6c372899d0889124e09281d303ba076424982c705a621fc323888a892704942494481863627540328125056e111c431801910d6042c1bd812f0b4e16942be85810072068c240823110c21d9c0ee81d905a2216c42e864784e225ca1d4c1250ee61d343a2831b0eda27541d480d901ba10c428c83bd0efa218c435823109030f4c42542318246191c0598229046608c411b80090022254424083048eff042c08388568efb035406e85af95ca0c6c4ea877f02421df420682e10b5e28ec3c183d3111e063443d47839122063443e477f82421df420682e10b5e28ec427818d10991df656a80ce8ee710c422f476d824a10c43a845b982c6264a2d7c2c10aa90ea63a681250752124e27482d4875310c428c82c70862049422f8519088e1d343a283f1077a0f042dc80dd056e2b9418d89d507820ef41f884470a320ea424985af112e224c1e98850892709342588225045e124c28645af8eda1dfc2d7837b0316221a2d7c1d3021201942d743a995ca0c6c4ea8431088e14641d482ff0902138c12682130a1a08bc3b981090eda0c2c3be877f909e0f4c448477d80ca22242d74773911a062c441476d911e062c44245b981b203740328035024a21ac2dc882710ca042c15b81310b4a2aa43b3c1d3058e217a3a9c33313a91d1621881250e8a1d461e0845e8e9f00640194745886214643a787f107de1d123a7c12508620ef422f466b806e19aa3a6c125086211823a4c0cb0e77002439d4257841a095a3a2c987006e1bba39dc01106091c9e08389d7016105760ae81eb03011c961c382e706311c864d38165090d1c761bf84cc8e3710ac207471983e6061a2b7c56f0a85134e59a84d309711c5e26984ba8e2b0a7416a4331866214fa388c50f08522caa387c27713dd1c362878429139d1c2601884028e0f09a40488014823b04744da4705893e25e209ec01b0112035c03580bf027a00ca175cb1506320bac009822f03091bf60448105017d1be6225810b1641163600d858c8d4311b425d469389a212ea342c42d161119b60be848c8ccf11cc52b464b8842184a321c42d15a9187e2a58b2284430834110460d91fe18061e989068bff09cc52a45f794ae06645ad45e789421e622eec273160d173e0328a468b9b151c30045bf885a29da2dcc33f1541157e0848a408abb0cac00f803289b714445ab44d98a222ada238c41d0c5910462158460814f00bc4c680a6880b109432543e3805e0c0a179c41d14a10afe26c84da852f0a8c150805e84d700ec599416d897625cc251413d8b3615d2079c279027e28fa072c2830d0902e6072827b017203ae21a8af88173039413d80b915f1034e08c80d2817302e407280eb04d610bc219829708da05b409e80f30e9a0d3454e8011108e13aa14bc1c1131a1e5c14b8adf01e50a5e02d8ae115ed09ae14b80e484b31e4c3e341af831223ea0adc4710a3504f6217816d01e62a7416b40f38e9a299a072c517017203cc09e83d902b606bc0728932835f06bc353813c83f703a420941af827a07ec5bf40e5835e039210cc4d50b9213aa0fdc15b027a0f6428b81fb126608640d7c1af14e5086605c80f301ca056a0fdc15b027a03cc05c83d9136e18f42e9845f024a1c5415f869282b704f40ad877d07c61dd20adc6fd0172157c2f9813d894a09ac05c813d043203cc07281fb05e2056c3be41fb874e145c12c893282b709ac07580b901e60864072813d0a2e24cc13a846d0eaa056c243860313c212ec12881fb09ca247a0adc5430c72177c319850f05f60c5433684c30ef61d7c3a3854b02b6184a135c13d0432145c499827517261df41358b2f0e8e152c26189cf084a1da2135c71b0e4a1c6421289a30c6617d44c7413d85e6086428b893301e602e407283a7027a0bc412cc3c9035f03a4585413d85e602e4079821901ca145c4998275027a11b437c87790e8a1d4c29282830f1217344b5855d098a12ec585818f017616e209ec2f3017203cc10c80e508da06bc243813d0c0617720d7c2f305f602e410c8517126609d407580f301ca11b41358405027a12ec0c781af050609620d7c51d0a7e18e42ef850f0e861cec26181af16520d7c4b1413d89c6134c09e4405862a147429f86390bbe143c3a8874909862ca40adc963061a0d7c0ad42598a3a14fc31985c10c3e131425d8b0b031e02ec12c426b8a3a14fc31e85d30c72177c33386f70dde1bac3d2812508c20e344b1415b84a22102072c517126609d4236815b090e0394321826b14ce138c09e42f38432145c49982750172101417985bf0ecd0bce4db863d0ba6104417985e717290bce3a582f30e91104637882f30ddd10165978275080a2cbc2a386f90ea61d9c3a28283098610942e7440584ea26dc31e85d30822101209ec4d5027a) (ReplayFast.packedGroup 6 0x1564024871c84070df41bc87cc823b040c17540c18992030205bc103016d03060078180809301240e6800f03020124060881f03c2209a060c049039a003c5034049903a20240eb880b03be207c25b881703ba204408e82631006094c0e8880d00922a94402804f010a004420080c10b3a16842bb85e30696000c16e881511b20c6c0bc411d901207444068103039a01240ee881100be075c40581df103e004400787f31326080c1558a5b042a158c26e881d012a1e0c3f48800809320243dd881903ae202c0e8880d03ba20440ef881f0092073404281030fe620743de87d9056a0474158821d042a201415b82c3096a11344a882370e4e20023ecc1df103e0e2440b838b102a0b7440e81d710160774408804f010a094c1318803080203042d087c18bc60d2a3dec1df09be207a3ddc1df103e040c1c287c08ac7158c25a850c8f53159428084b88f23045c37f822910211c4e1b8806f108d175e0098725062a175c40b45e782161f2a2ebc337152d172e19d8a188b2f0dcc1be881914122052003c11300de165c2ed85730aee175c2c880b1000e172c40f85e7102a0dbc31287c309121c4a2edc06f0fe6157440982e500660c6c1928815093e0c522cbc11300de000c000801d0162201c2cb859302ca176c2448625102a128440f85cb86e607842c2431f8b962042187c10301650b66414801f05b20df418f8489061e176c2bd8791101a01b40194791863e007c0bc880502061fcc0f28ad882f301ac019414382f2045c0858811100a1ea40f381030fe6050a0bcc1db06fa1eec037899f02f2040c1e988010fb220243c880b68f77040c1e9880101660bae05b8215012a1eec0d28b17100d048e2ae8812820720b440c810302461ef2081c103103e0bac3e8c80903161f42081c82d103201bc091881505d62024081805b03be16142bb855d1026213616f8a1690971ebc4064847935e1572091c82d10320bac404810316a22004091811b1022207440281dd00e60c943e5483186f620c440a483d83162032418c37f06ee207c40b82e711b120be0c58808905b0bac414c80903161fc2413c7ad1021209624f81828fe313a440642eb80b21fc45578187100e1eec17588008fe3040c2448499093e207c40a837d05d62004091811b1022207440281e10ab201ac2c447e987a620523f3c3390c091f96036806f101a1f86274881885d7016c3f9880f16a2205424f82ea8fbf2d4440047dd83a60784406881f01020e144fe444f889e20123ecc1e502ca061c3dd88068fa701f42d847d189ca20323e7c5591039171e15c85810b4a267c2e3821d045a0a34506880104a6200c4df87a5010a1f12119c1070212200411988108f9b205c39288148f970dc44c147c784a61f1606a80ca8f8707642c247c183a2075c4068a0510151efe549836f0f7b0db41b98815102e207c24b87248f770624407822d10111ee61728a8c8f6f024405947af89ca207a3d4c2c3101d18861bd881c8b6f01d41c8443f80ea17542f4837d064a10fc1c844c9845a203a21fc4c9087e2072123c1db0b6d054625b881f103a0dfc0f1820b03661ea4403880902a2077c26386210b5a05fc10e8247101d1eb6113880e8f57016c1a947a99562129c128880e8e17182c26345cb822e2072264c1d500ea0dbc2c585cb098e1324244848b10121c2c40e47139562202a385c559102207c4381caaf0e03063440346ff820602da34cc25b04f6264a247c495091d1a5619b88d88d23289c02f468b8d161bfc381828b0e251a2e34c870105021c2a329c0e50d221a52072c0e50d15096632982588f4b01ac095468784e61a1a062c42f01891e8e1ae8355102d146e00981610a360c1a2f3c38b0bce12840098318889f0dbc227832307211e6e27484608f2700c41834791843a272a3c4c06f14551e0e1c583188eff2ac40b281c88d0f2624090826681cb0394343477d812e032a313c2850c4d1dce3c887a305021eda1dcc3a107be0ee2099c82d02651db60d481a710f10da601b83688ecf22e442c4751905e22ac06d886c8e9b036c418412f905204ba3a2c0d9025909a600980110435032600a80c904d105be17f816e8bbb066413985dd03921cce03c80408dcb2ac44d384ba8d5f147c33f46a983322a0a323c4690c9118de037855c8bf71aa45b386ae839700ec0e542418a3209ec51a423d847a09040918951016516be14c82ce89ef13dc560458f801627da110c17d0441124e28b863689031464216855487ab10ac21980cc875300bc1e2435b91ea0e844cc433188e617ea185c4cf14850bce06e80d71049053622e807f08bd04be097881481e703cc4044133903621a406c8876825f21cc06c886281e7216c06c886e813f1ccc0b586e8811700740194035886204943a880348073058c0d040358766111c15b8065006a00841d481330b52163c04f4035824a10c423083a9006a03cc09280390862117c1f786588073049401a80f3075210c4223851901162b943b983d907e20ef43bf814d0032019415b812f0b4e16942be803903462b94032830b0b5e160417983d30926225a179c49310a10536572831b13aa0e341788853113619841ea833081170c6c4ea812500ca00d407983a9056e10c422385190902041409785a70b4a15f40a6808b003200e4261845f1616226c1ec83f112fa22641bb835a8463)) (q (ReplayFast.packedGroup 6 0x18402a85810b0a16942ec859300920474093880d102606344038ae3155e20542448214809301b44008113000e0184024810310322a4c0408805101a26e415c855f10061f1c3d2412780921fcc08e880d101e0894117870102ae1ee2084c21d00da20044088113000e018402b818b101a020440c80058b0216144df85730b5a0004002855d006605fc4098325091225e440a40c186361812026c81500970cec3024017892e2a7a003c007105e001c02581f316b2012c0f9881f000e005c0c68807101e0cec1a28341102a206c40982d90181005e00b89f51029005e0268007002e2c4c3804017809a012c0f5880b03e220440038017100a0634403880f0182151422d83fa809b012c0f583308097001c0258815031a201c40789ad045a1f7a025c04b1032040c36b404b800e013440a836f0096122424c881f03aa0634403880f087e26f426587cf1021012e3818007901a001c3f88819009620240f2804d893e049a025c7f110322034081814300960dcc40f81e900bd012e40687af101a012c084880b03ae1fc440c806f156604244058155101e2034025804d063e079c16184e50416207c0d182468287042440581d7101e1fc440c806f101a001c025836b0716207440f8ab30f2204544004109901e062440387f1103201bc40680070206280c0a18b1107160b341618813103a207c40288110656077c08487ca800f13a4003810313fa202440a820109ca207c40c8189100e089c0a1c1e315d5001e40a804b06d608a42a9800702ca1394274881f103208c4404877f095212940a48817103a050c0a8880a82930c94037810313f217642f5839106aa111c4098301077e10d440d8149089d08c60c488070366089a0b2c205000f012c272881f09d22064192806f01860dac118880902ca201c40782cd05862014408800702120574405808b0aee1f0a118c32506d6077c40782cd05862014408881d0c5215644fd85ee82cb27cc0b24229902a1fcc1188229018508c63f984e509d2207c40c8555036a089e113880a84530b1c407404b8fc2139440f804b1012122c40a848904520c2440b83551352204a114c33b066e204c24487250f462062025c7e109122ac4405810309ca207c0f2805f00962054113c1431039012e0f28127009508561b7831d0c99049e2eb8824802f203c00b880d03ca040c1168007100220645048b52802f0764119806b043a040c0c6880f100e171c0ab8127002e0854019401786d6012400b801f1026100c382881706ea2052093c2b90ae6049c2e182530519085618d88311039049e02481030ae615e42e185ab141a1e943e2880282472c640408819023b203c003c21d045a089c11782251002001c40840c1905e206c589822d07a2200205bc2df0d2901b618780498092205405b87de80970e0c40c4049816e200410a80b71002012c08e8809101e087c40880c100da122410e80490206048c0c5880d14120b0c40c82b300de155c24b8589103d048e0f3883c823b127c03640c180da030440c8373092e207a060c01106d6286a036c01106320e0c40c806f016e20041b5881d022a01242c0857300220f3c18a881b066a048a025c04b103a02dc400836b022a0e0c40c806f010a01244df404b80220c4409385950af2012c40480c1101a0cec40c806d0aba1c1440940c1801e040c06081e50239012e09385950af2062c114880d00960302114c33b066e048c40c4127816e20040938215822a2072093c0b71002021405840c1816e20040248011024e07940f381e3101220444058113018216140378a1b1031049e05b880100920214081805f00c201f44028107137d04762cb881f0942060a060c5ad12ca20e205bc0c1016e207c0f9880903d220f205bc11d012a024c02487f3016e203409382150452124440a422986fa160c03787e0842b030405b880d03ca2024048880303ce20440f1880b04aa024c1378215102a122c3474215818201740088318824f024440180c1016e20340f3881103c6202c12a81e51012055402489c3032502de0c58809101e08b405b411d8122049c401410f89121c92060c11d021e204406088090122200c04a8093009200443f98215102a126c19b833b102620640c5880d154a2014082871310390856081811d00be018408788110182202404888030092085440f848b03160df44068aa5100a0414407899f04520b0c30585710aae133210ac0c10fa1080e3e0858a824f044440e411d8fca043c408811d101e08a437f411d86d603044048091100601244cf858b0c16178c08e881f024e0e1c40a848b098d049e048880300920dac2c585e3023a205c1b580490b16178c533812708022072093c36b002200241a582dd05b620544098337060904761b5838b0712205440e8231102d043e08e809501261fcc247811d024e02444018049021e03044048011042a162c2f1881d046e205c200834b05ba080a11bc803096e161c4054215903a0dec101c7831029049e081806100de017c1c28818823b0244401810f0182202402480850206207c08e806100de017c40c8383102a20742458559024e188c38e412780de206440e8381102e1004025859f0c1202fc22280d5088e049c4c28804823b207c08e80911006012408780c11012080c4cf860b0022207410a848b102a1c9418a85cb102e0cdc54a8818842b) (q (ReplayFast.packedGroup 6 0x12b41fd456f831624722a6c16b0cc90fa65a7865686e710ac30542d987d20b6212dc4b304b501d603a8372824f13b4093451b82ae146a090c50502410916217856e8207091408141818a220602093c54d024d001608580048a37002c28d41218a16048438d45db884a1d922e2c429084a17120efc1df0bcd0bce13b85db07ad03ce07982f30e9a22b2167c421084a1d820fac24d059d04ee02a805300ae04ec15a81f48c4710a421286e28c43109436d460b8272118208bc37f022d15a621284290d7d13c621284290da104860908568876f13c427a83b68c130ad416945f78d42287426f8352820300a401681008bdf10cc4ca45e385961182091cab1024504a609484548bc3130c37745db8f62071a2ecc537055215a22ebc6ab07d21a922e8c4bf0c9505d6009800d02e9172e3f68a7d0fc5171e29587490d09171620e86e083e709dc0f944c98a320e9c286439987260e6402f41c3838613240e343c7872a017a1d4c3a9078d11964cd84648833147420c843b1321170e1a7840c8b5f09cc2fb45ad88521aca2d0c429083a1b7a247c4bf04a90a2e2b8875e84af0a2c4e3825701761a12003c13f000d0a06438863283a70a043c2828103a61e52140c48f0502189c3c645938b26290a0d4c431074e29cc51c871a81ff208445081a91149034e06980fe8b3b085c2864209841216722b3c5670961167615f856a8b2f050402f404580f201122cac4d114ae14042b245938c0a128a27dc279085e134427d458d89a2282c2b285030a0214dc2078a890d2513ee2aa84fb0ac9162e26885650966282c28185370d262a2438d44f18a2613c452842d9884a0be416c84ef09e22afc582426f84de2b022c4c30b096105b6239816c8ae315c42c3c4d10a5d15c626b84b0808f011c5638029038109d613a8ae8896710ac2838501081a12cc2b2425b885613442b586930aca096c59b456f84ea29b22b1c46d0d25157e14c8a0a81a7034c080455d864224422a2c43107f114ce4ba80428a5b10ac2aa452b885a29c226ec51712fd11c62a4847085b312fc16c442787be15bc21384dc8a530f043cb44f9850a2a0227bc3a109f1139e218845c89bb0f7c47a42658a1a099401c41ef897212f40f78038899b13343b340018002036c06c88748003000406b8836899b1d4406e80d710450ec6215843107610eb61d783ad00290dce1b983908997013c1c48a56899300a40bb44b5873613aa23bc3fb14c9113e23b8197097509861398199038d048609082610ef9110e22784430db112860b586fa893f1db400041ad81f2040421781ac893b17cc34e449b83321a8216bc331061606d416b449989a2159224bc5490a961cfa247c6270f39123614182bc88eb2874350838906a50af615e85d1136d02b6008800d0159113e366844388861b7414586ce88870a0c14086d483bb07740ec88f0882702ec20741e383c6104a21fc4430fd50196082806484df12fc13742b387ba0aca09ec1050279072600f81c884d709e4135441f80c61d3a1ebc2050b890f4606b86fc871714f42944387885a28021bcc11f13610d2e03d8a48814310d405040f184ee03c218fc2310d4d0c7603b8a4886330ccc50940e380ee038a032c0650e890c5605280a9005e16fa187c27504f6106a175c02b05c20c1208bc1170ab21622173c915129907c65798936830f07c40c342db85be26ea16cc42105f20fa427b42b98bc2259a110c52b044107ce10281f301e10ace20f83d6856302e4258428d8a5a0c34336426f884a2d5212ac50f1655091e2b584e705a508fe2888469097e185c567423788d22b3a119c51914f507ee53983a714ca07ea084c277021108c61f283df0d2d08b65ba8b730d4508a622d862e844f067c0b340ab805e0f044c680aa844b148c10fc50f13a1085613885ae83eb080400341f382e627a40bb41eb88ea12f20f4c42116bd079e083812c83cb126438c41e3881a03420ebc2f90ead074e140828b0f69074619d8a1283930cb437c89c902f106c6044858c830318b4279847a82ff09dc240408f811e03320b2c38915bd057e22187ee82ab05540c681891185055645f818b117905460cc827303910526267866682871354510412789e625c2091c79909750476186848c8213081416741038a662b9411f40e5898600dc21481b080db0f7c1d082f9084a0eda027c1990979013613a8519146901260fa8aa2803b0394329828505161a32003c27905a500160398a2c800700ac20140018002000c40481d103be212a001c001009e040c001881103a61f744068819023a0072000c00700021efc0008005000e020c02488170c420132024c377103900160008621102a001c02b8055020602042cb8819103e0db440b82e71429000600280011012000e3d6806d000e01540c3849f0fbe2052000c06d1002001c030805703162034040807d1032201408385810b0a15cc2ec855d0092204c0018001137e05f4312884d10290126003806100ae15740198813065e0c9440d8a4b102900160368801000e018402b881102260424406808110320124404821f00090126084880d0092204400ec9cd100e0074003812300da20040408819022601844e9815d02be202c24e87c30aee176a084c049031a062c084880702ae2022084c00700aa062c0c08808809320440848809043a01b44008113000e) (ReplayFast.packedGroup 6 0xe62568039003a14f41eb820502ba09342ad40458a2e25640e040398072036401c80450de61bbc1c786e90196007428b84a508da07040f286a5049e1bdc27483bf02fa0b1c32540458072032c0228a5f003a130c33a838f16ca145c0e0824f09d20efc16387fe808b297c022801d0e621b0c3ac8523006e130c29f82550c721dd4252861d16321dc40be828d10761314161856a819700e406580d984360074252851701b2143c5a686330c6a19d41f6824a819719d401c821b003a145c28785430c6618d4125838f049e143c28b801d0072086c2a186330c6a092c52f838f0c26032c0c487f68497297c43884710e82190c3b5421b8072092c261821a849f0794458418983ca032c0c488f68497150c31c85df094a00e40e082f109861bbc37989670ded086e37783ed0de5032e0de851708da070426980cf077e138c1ce868515aa1a8402a80cb001e068201cc431003a00e413b8af8807300e400e8517086207be165879a812f04e43134039803a011c29e824d094a0704218851715aa05bc01c845d09c6033c56686a1074e14ec04b41af8282050a01cc1c102de10c428b8ad505fe0bec23686e10cbe14ec0f7803909c6116c04b86a0807308641b98039099a1ab20b7c46d09a6134425a8297141503663ad83ed0ee1025e0b185b908360b5200ec3ab038203640a882ad05e214f400e824903ca109c0d7401d83ca14f412483ab003a070406c815105fa0f9415681ae803b14f406c843f075607040a882ad05e22c9c00e853f0c6617d4127862111ea1a5200ec3ab003a14f423684a50a76132429e81e50492070417d846d01b205bc00e821b089e005404b8684843713942ad401d8756070406c81510b9a14f421f82ad05e211b428b8b27003a2c944c6821b09ea1acc24a824914ce109c2e2897d14ea20fc495836114a100760e082fb08ea070406c83ab02a21194156853d0496007449644658a7a10fc1fd80d90a7a092c11981e507e706d42ad43ab895a0fcc232853d09c20eaa1f9c53d087e0fca0a8c5dd0056054221fc1c1068609240f28b3087e7135c23283ab0a7a162c12483f303190eae06c81c1087e066406c81c1087e065426883ab05c2299a232c465085a1632232c0d908da05bc2ee81c105f617dc0ca83ab89a21a9c53340d9894a11b425681e50a7a092406c83d9075612743e4842b0ab613a42e4846489c3162c3e4449d8382085c0f2853d0492156a1d5c0d9075612b42f9448189a212721d5c1c105fe0bec06c846d0a7a145c240858b075512061ec81c1019e139a06cc53d04920364256825d87f2063210bc4e5093903660e082fb05fe097406c8217088709f424043ab874e08cc13e853b0b3909760e082ff05f611b428b80d903df142c282821703de0d4c02e805700b600e435640d98a7a03640e082ff08da145c12e86dd07561f6a12ec53d01b20704124846d0a2e1b8422140d983822b1c23684ad0d4a079429e82490d26134424e858b090209f412e83fb01b1137e0e0846d164a263436a84e109be06843264443855a07045638845125a1a2c01b84428dc30ef43ed46df895a02e236ec1e5044d1ace29d86b28db711b4592812303ee1b661fc862c893b299c06784eb01862b7a0c6c8e103120634482892309ca1b92067c4e3129d016606880cf001e01640d0849c8daf0fac581424f87f20c7c12741f7883607da0d7c1af11b912ee008800f0cc612ec4bb821903411b563508a670342017456f43e587ca074a27ac46d09e91b4627182e68d0f13ac1cb84b08cbf141c24383bd13c9164e26885350952122e2398592828f13442758399096103660a38905119221144a0893911760364245865e89671a1c0664121874e12cc09046cf85420a8c1cc8a5282c306140ae81610d250d3e268846d0d42299c367834f00aa0864256839c8d9f2a6c0ad81a089eb1acc243449d893a198a279c05b019d0eee27983ba887f17dc1708a1c877715242a584f5087e0eec3cf46cd8a5629cc1a183fa89bf003400584e109be06841a984bc8d83177401381508d670b9457d465b8cb60d4a356c14309751aae51e86848c4712fc311468f89a21a3c24c84eb0a02106c349468f893225dc34746a786a619b62b5805b146511f6277847c8c47130c391416788da059c32643bb85f20eec5a540c5818a017a213c4430d2a109c12c46218c4619b431046a58612194425c465d8d4a0cb432e46a592860c9c4a2469d81ba198234bc05d16811a563b9878705060a143c0468f8a02198a346c42b168919b614284f08a6314c41fd447d8a2211f2331c71f0971197619089468cb7137c2b5443f8a92152c3d3415f82be10e421f40a78782029a20cc65d0cc2196c20c86628ccf06b416944cd8282020a0b6c4cf02d9091e14b824681e713340c480f28cb310a426d449d8e2e0d4a0f2c15d03ca1a821f0c49d0be60f82329c431130d115649884548c9b07042018a1c8c9723fc19289028c5b2bbc47c818d11a5189e0a082be8c1f2484190891e8abb15741958325121d15762ae8912826301ac09841f183e22bcc41a43e187c21ab222ac4551269143602e89c488ab0c8449c441d883a19e2209c429082509be1f684550c1e25a20c0c5410c6618d430a818083ff0f7c13741cb83fe072c02f4413883a1b0206fc41301bd048629a81210a1918961f286588c17))))) (q (q (q (ReplayFast.packedGroup 6 0x1e34180390106032412080070cf60b6433b400787ae081413b8059000e07b414e81cb072a2c7a064c0c914be123a064c0b10ad2123a058c5190ca5020e00a867c80b304fc29e82e28073005404180390c46128402c8775084201b6093847d043d016601c808300b2032400a80830072128409386fb0c46143c36584290c2e29fc5bd877b09521d7a02cc7690df60be4561861b0bf201b201cc059010600e405889a5136e18cc2a380d88163016428c8431132a02c2064c279046502c60418059007226dc31986150a8e19645618b7b05e2032435e4039936e18d42a3850f097e00e445786f28073146421889950071016604180b100b1044e17c8764816326dc3198615098205ac0588b1b0a8e136c25485da81070054041877681ff18140b64083802a1bd407f89a5010503fe00a86f50a3a151c26186c5043d020e00a808281b3297c26d40d38ed20b643ba40b18c2a02c423f40c987de16fc20984da807312fc01c40b196f6075a041c4c304aa10943b14059897e0e9412a403984aa10a4358403784f207d200ec2d10272080200ac4a5095a007401a8059003a005401ac5370931005606481c105fa00d400a85f2806b03240e082fd006a14f400a82510265005600a80c9038214f401a8251046610c401b86a10106138c01c403795620fca00ac015008e00d406481c107160bf4058853d04a21894334803708521fd410f40b183820bf42618668802b00d406481c1002a277c2218217014a25cc2ad40a588da036200ac0d3002a00d423681c1042e0bb425e8ab10ab5005606481c105fe034c129804705f60074109846d043a132408e8015001e053c113819f014a08e411a86a101fe13941d18407093e07640c98113010e02c200ac0c903820bfc29e80d30282154c17d8014823b14f400e80c901a605042a9814308da070417d82ff04260e2c29f86390c3a0bf437d8547133a16b400a8227033e05ec35084c5023a1c3435a4015968a0052058c5b30161050e23680c901a614f40a08143001e048c2a98b45038200d410b855a82870074064846d03820bec17f8213071614fc31c861d05fa0054113819f02f61a8426285e1023a093a0a0c1c105fa08cc099c3fb0319036625e81650d41034e01a89de819300d429e84ad04a20fe418f818c81071a8427281c480b314f405c4045886a002405180d280730c7423040358106070401a82fd0be6129404181c105fa00d429e83fb006a007429e81c101060bf414f846d05f60bfc06486a50072036410284e509722b7c02d87330dca011402c84bb0266033c49f8939127a0c942b041338e660b341fd80a5026617ec33a8af10831011627286a103820bec17f829f056e087428b827105262b545a4819f0e0e01141e180cd0476021416685fb113e233442488a901ba276206cc1c108da032417684bd1562020c0e082fd006a14f41fd862c8193070404182fb003a0bfc10983a7034a032421685170a7a00e457c80d905820b1c27286e50d5608ea06cc53d0382020c17d801d05fe084c1d381a505fa00e4236803507f61b34052800f024618b2041c083006a092a041c4ad0105032613882931506067c0644083803a14f40418039031d020e25281c10a7a00d41fe8b2508da145c09180d901062b5206cc1f70c59020e01a853d01b210dc00e846d03822c9409183fd1692102453384e50c5900d60e0801d006a020c28b865305fa17bc334829f028210a43124141898609545bf4083830a00d60c481c1003a00d428b85ef0ca6011c218846d0282033c10c85e309a6020c09c8596828310c456a81ef09a6020c09c8acd0282050c27540838e2a0b5414d805f0736020a01ac01d053e07040c48517086215541648035019e118201ac01d08da06240e082ff05f6084c252838b0a7e18cc2f285170862155416482c70ca62b54264822f02aa003c3318349006a11820aac01d08da06240e082ff05f6084c264822f074e12941c5853f0c66179428b84310aaa0b2416385ef15aa078c0b38349096e13ac01ac38d03ca153c1788155006a0d9a0f2c38b0a7e18cc2f282f106ca00d40aa41898a2e17bc00e8189031f11b40e0851701e20c740158af50e1e2d1c111822b05c906260ad84ad003a070429e818904e2070425684a50db506264c6851708da155429680cf031207dc176866283132d241ea811907f2118a0b7c18f0d41036628b81c100721b7c2408275069d007629e80d90492070400e86df02de10d4120858d090105be29e84ad094a08c412e40d9803a14f401cc9a504f211b40e085170dbe12b457484d1019e12e452982ef01b2137a00ec03902de00743974185895a08c200ec4a5007205bc0ad8185003a14f40e08189158e1d9435f86f102fa00dc126883a82df12940f287350a3e1adc01c84f102b600740e084ad05e2062439686e907d6130c29f899d0c661cdc2f2816f06d20e3c39841e58a4607942a086330bea00e42b4801d038212b41788189131e1782127c4c30ded079601c85690a460794125853f0c6617d40e082f1076d092e29e84ad0f91079601c85690a46056c00e84ad02de07941f5824784aa1d7a10dc395048d079629f86330bea2674202875e831309dc102815101e20f5c0ca8a4906960c740298ab90c1105be23684d10ac605bc25c820508360bbc12d80d98532196a065c521043d) (ReplayFast.packedGroup 6 0x92407981f10f161f5c3d984f90fa903ce2568a0b095602e43d884850a2e13a42718381073a09843508ac91316096426e8457125224bc4638833039224b2041ca0b095612b405c8083040a09dc38784b7166a13ac26e862e81a312ac00a8680818b015c02e82710b75013e25584ad0172129428b80c508da070456f82e1014a017402d804f013214ec13240c5890602840278011019a034402987b1014709cc24d819909ca071a027c353009e13ca050c96f01da2d741a9404d895a0f82022c0f30d9100e61ba85848027013400984a9048214e401c4013806a11cc267830b0662146423c853d095205740508249022601141e080a30026066c0b186050cea14c40f8839b072a03144bb40a38146133c198815d0226092423c8177022e1952022c4cf09520cc40ae8113006a14f423c8249061610d41e4873b0b1e0bac17087090806047456f805d008a0664061855a808b0cc402282d70341047618584cf06620574089843507921cec2c787090a7a09240ae8477022f08cc187855a8227140c24540a1886a29944c084a30a060ea41e2858f014103e60b984ad00530564507811313261a6401480b909062be42688299097210bc4b7897706a6030c55c402982b2044c4c98a87141e2c34006802d0052091407c811712ee162208bc117146213aa08bc4cf0961044e507811309a2133c1584113941e05cc2b580b880030004192812e8207210419288428177140c05d410191fe0dec48340ff94b627740e34001800222cc000882b10cd03c6558839f04cd037e390851b030503660ab812281a714442e840cb853e057c44f40c984220a4c0818b488177141c285823c813f0bd415c8236807b08442ff403b87ce1494186843d06b500e607f830a806f004c59c4035806a14f423c8039013e081401b82a10546135c0a34039806a11e401c8241013d00e623c80350176081429e8007006e09fc01d8039019212c401e84c5055e034a01ecb1704f20814529844f072605dc0e18295007a00b45658666819304ec0cc8b8080772c5c13c8205086604fc4ba810109fe13f452281f309a6004c2278197007613540f580c906a502ee23c809f82e6001a04dc2f70dad016609c81ae80730cc418584cf02e606640ca81b3166a294c254862f037a1c3c0a882b4806b00d421484bf003a05a40364035806a1b2c35b8523097e00e400e8169024e016452f821e80b3146400e81690bfa01b43638121082500e60ff86be806b00740b484bf136e18cc30a847f05ea0bc42ab84d900721af408e8a5e803b005433e801d00b20a9c02c801d042200d42b48429097e1b2c52f8413136e0e9c319861501362b5c23d80f108ce14e4264409b85e20bd455e86bc806b001c00a8039097e0954365875502660bc417a828b01961524276876f0a8210b41d3852b0c662af404d85a301be1dd200ec0350346027c02c80150176036400e856881b3027c01a81a3017612fc00a813305e20be42b880d902861ae406584ed022503660a1873c817712fc06c80390286105c21484130d960e9c4db8283091a18cc31e8641055e17042e9837f0216276c20781fd03f202ec2c1868914de270c1078190803b297c20985d9046606a41f7801c8227150424b8633085a0e9c29585a3157a026c06f8740806b0164003827d006a12fc01c851902261b2c250842900d9044e25f8255082e155201cc4bf0ad2095401c813281b31ae43888746813f001c25f86bb0e7210a40a14059800e027c02c8a5f0b16104a02cc09f085205042b484130d6e1b2c4db82850c6218f412b85d30d720aec02c86b0813f12fc09982f505f201b40b58255000e005429e82490516027c11280d90a9612a40b087fd02fa044c08b86f681b312fc06c84a100b21da204fc015013e1cbc02c87290287152c0654141800e050421486ba82830504291814282a30cc40ae8592828712fc003806d0266087c0b582f90a961bb43a580590e710506003872a8267143c0c084ef09da192208ec3ef0b7e104a08bc0590e8503662878747164e1b2c06c854081e310a436340af83c2045a04bc0730bcd020e10282f2803b1a1405785c6800f001c14f8015000e007429e8083040a09ac01b82a305420afc34886cf0a6a12c2041c00709a2020c00a8007003a14f427d89a508d6282c13f82a305420a6426b8187028e12c41618a9909d20c6c078809b077604cc290809702d60472099c8e51182233c46f88e300e6077a04bc5210bae14fc31986310bea16f404b40f18546080414c84fb04f21ea42b2834d0a021a3c34984bb00162a9c0d640978772172c3c782210f41020e003801d027e09e458f839b04350076003829f000e00741eb80f1002a134429e808302ba294c03d81d1012e12c4367856a812f11cc59e40838106025c1714083840a294c25a8395072e0a5c2b3401d800e0a7c00e800714be020c2af84bf026605ac03641338dd2148c09940d988520a0200ec521000e020c25f801d002a03640a08132823b1ba437586f70de20834234811c8283134429e856904661a1c1608a0a8267087c036854b02d61baa00ec53d003a001a08ec50f07be13da00ec27105320a7c08e820900b6093400e411d849a085206cc59312e60cc2064c4330b86031202cc1990bba05443608009001a14ac0278509096629aa027c04f09960d4a01cc2f90ed1)) (q (ReplayFast.packedGroup 6 0xf3c4514097809a046c04b81448193240c06480b6819701341ae8a231075032606488fd00f60d7441d80f501ee27b41fb40c98686020204bc0ef012d02de03d80a8812f0d7441d4081810201ec116890481030fd403dc0811206025c482807b065e02dc34d40c5879e241a05bc0811206025c05b890480f7025c48280811206031447e85bf00f60d544c08900818b025c482833700f502ee1b884490f1102de2248906812f020448183c111fa020e026835d1076090c51188c501aa039c45b810500e618dc2bc85ab025a11344834081809a0204041809714260e741c28907070e02dc56285610a5e0fea05bc90711fe0f344824097868a241419d807a810701341c0839d01060d1448240938bf6241a041c08107b216fc4c0807b80f623fa040c04d063223fc1e0807d920a01ee1e689068053068c0d381ab11e200a446740798ea623fa03ac1a3034e06ac47880f9119d018605d849080bb279c451405786e2241a02ac08d0a5223f418d80c480a7024c4f3404d809a014c02a805700ba240c483844d118a293c41d807d08922414030890106ba23f4170855b090a0d0c4ff406180ba240c22688c500a6015402b8a4f107601741ab8902809b01744818907010223fc026883b00ea2314030806786ae2402030c06700fa23cc02e890306e2018402b805306ba12dc47e88f115be073c03c89c30b6a160c56e811111461edc45b4079834e073c170819102a6053c4678709075e0f4c51d807793d6228a03ac05d120601ec04b810b00ce131402e890306e2015c3fc87fd00ea181c1ab835f06c20d7448088fd15be12dc1ff81dd0a4e111203ac07b00e9019e484806711e601f4462807b00ba240c31485eb00eb15dc20f406780ba240c1b8807b00c2075403a85e90b0218fc08a8082809b241c033890100ba240c483835511fa01dc462807911e60174481807b016e013447840b7805601e42ad81bb161d019e02e890306e201ec030839100ee231402e890300ce0012040c081016e2404064883b00cf01e403340c98192241a033c8f303aa073c033890881930174481837100f60184514807b083d02de02e8903016e23cc03c8357107502de0ea890900ba240c05b80a186aa23f2040c05d1206241c1b88081107601e403b88f30142231402e8903000b00142f440a180f601742db890281030174481890700ae0204451835d11fa0f3c525890481030174481890706e2018402b8055010223143e988f3014218fc57288b6814301ec02e89030bd201d41ae8909016e23f2040c05d1206241c002807b00c215cc3a7407b80ba240c02b831b00f62414194832311fa06fc47f407b80f6015c0408a4b11f9020602e832b120501ee325805d80ba138c4844067896e23c202ec90700fe2314085807b10760dfc04088f30142241402e88fd00ce15dc1a2841f018b2b1430280a386b22402050c05d11fa020447981d500f620ec00c807f118a018419681790ae6241c1bf810b0b01026613188f080bb020447981d500f620ec00c807f118a01843a988ff06fa0174482832702f215cc047858080bb1d4c47f837d010223cc0ea807b107601fc4628061067e02642c1857d0ab600c4242830502ea068c2e788810782017204cc07f118a023e0828107010722dc57288a2809b073c04b403780d626aa00bc08308ba00dc219804d003a139c02e8037002d020e01b8674809b00dc273804d0cea005c02ec4850601005e00b86d0809b013401b8675006e005c273830105cd013625584e702b612943cc803709ca1d7402686510c5a0c9c468404d806e1d74243846f11b20b9a01bc45d086600dc00e84af0d0100de27384ad006e12a43c98783068d00b61ed867a800f1aa401681730192001c340402d853e2a0c0cf82110d522d241498271019211b436f805d061612e407884ad09ca0b4c08c8059005a0134305862c805b25bc0b880ed005a00c418980cd0a560ff4368867480bb09c457c8b4908121aa41778a83033e0a4c3d5821101320694078800e808f0e9c53981a90d1a298c18a4045895a19d2008c25103e1003e0008a0b095612b405c82ef06a611b402e805700b61ab400780a100222a6a007c00105de25dc1a9800f0712016c02b805d141612ac25680b9008e145c00a81c1008a0314008808f019a2634119815f09d6082c1638aab077e0f8406588490d3a2332022c2ef06a6015c0e08015000225dc007846d00b61ab41c4805d141612ac25680b9008e145c14781a102b613ac10582c715560f0c022400f80ae11b402d86ad00ba282c25584ad017208ec59d80110342003c5b74011818a23aa000ca0b095612b405c84a5061203442428001002225bc4bb824d010607c43774083861207c42d084c3048d0046255824d01a2121450584ab095a02e42528309021200443d880a3009e020c0e98ac50316183a027c4e503661a82008c1090956282c25680b9094a145c02a805300ae0d4c008804f04d214ec56d404f84e60664136400181a2121450584a5095a0c24255800100ae0d4c1778207049a042402784e30b5e0964041c56f11f5013e25584ad01e500060688483090a282c02784ab095a02e425283090f62020c4b7897706a6017402d83890d5a278401680f309d62aac3ae80010aba1b4c0be86e681e707c43ae408381a212b42428a0b009e129418484ab0106) (ReplayFast.packedGroup 6 0x240c037890906d61224002890111460454014802711e607540578ab5137e23ec2ab855b043a1434327848500622bfc517402980de242447881db0e162b72013c909120e01bc244801f118a009c05788fa804f016c1628a31036a06dc26b80ff0aa21a5a010c01f118a0084002890113ce01a404a88b7120e105420086788047124c18340218c1a228a00fc04d120e042c00f8903004201cc226883b005223f452480d5025a16a4017801f1206008441d802911fa0134524802b008609ec011800512020b7c01380eb060900be00f864b0aee007c481807300320a444404023803e240c002890101420c6c00f80211076241c481844d02160064440804d004600fa014c0051202007c012c3551205007e483810b000a240400c8881005e23f40128029003e010418d8339007223fa020c02f11fa0014480804106b220ea020c02f008223fc56280290032220401788fd004a241c0858005120200e603580390aee00ca020c04d0ff628640068037942601045568932803f00a40028901005e23f448383770216007c482402989d2138c014402f920e012c01780051202241c1bb810b00a222dc08f805507fe0de402b8439006d015e02681cd00be0e1448481e103b6026447d40558ea623fc02888b700aa001448082dd00d6241c1bb810b0405015608f804d039a017c1c2890903aa0192028c06b0032220401780051202241c1bb810b08020f442cf859900a2169409581f900c9012e45183d300f100fe00d817913922c82017c0191102035406e834b1075008e06a8a48803f0cb403589af003d001601188c5005e240c039804b11fa241c085844d007e04b406a832b000900fe02588fd0b5215dc31b402f8046231401f87e7005d008e01f8057007e240c011804b11fa18dc2bb806f00c620ec30088a313ce01a408d8009116e01541b7804d0b0a073402f8389121228940ea88f1154e23ca02ec01911020214043805c80c7012c031803f00d2228c48383d30047008c47f404b809620ec033802080d302444f34067807e01dc1c0833f00e9012e01f8343005601340208a3705c20904181403f920e24141a4803f1206012c1e688fe807f01bc48289010032220400d803f0176240a01fc9050032220400d804d070200fc1ce831b006615cc2ea83cf11460d041c089050032220447e83b5079a23fc4c08a7300ce231422586a280cf01342d881cd09aa24241bf810f098d00fe48283cd00f623fa010c03f120a240c00c8881004202ec483403f92060d7447e8067083e15ec1ab85f1120201dc47f890700d20dbc1c8862907a6231445189e7012200fa03bc3350c09019e481864b0182019a03ac02f04522312031c019110222dc06d806311fa0d740d88903120a015e1c08345045101560888906807f006444088b701b6111c1c7857f0346046c00c804d01f602cc57681450296002407e829f085e024a017c02f11fe0064440804d00d600fc2bc85ab00aa035406e883b116a241c1e988a3023e28f454589c1033209cc15240558702013402a8345073901562238080807f01ac00c8881003600cc56282e112fa102c51d8096805f006444088b70112035c082801b00d600fc2d485a70aee166c01980bf005e2b1201fc06b0032220445b810501ae0f641c0838d069201340968447073a0c6c1b1813c805f0ffc4be402786ae0c0c015883a80470cf430240198046006447e80270196240a013c02f11fe0e0c01f8311005e23fc00c8027004601d41748a79015900fe1cb8074803f007c0bc4019803223fc017c02700f9006600c87531205006601f883b0032009c4828075088e015c3c44027805e009c02a89f111f9015601f883b00aa028a032c4e911e5015601780270c0900fe0268023144500be013802f1206020c47e83c1010623f4011804d14920f8c41d82e100cd00be0138023005e029c47e402f80ea116c4628907021601ac080802711fe111c190801f006615e42bb83d30b56228c098808d016a02cc31585d911f61614143869e804f01d401183ef0151008e3fd8075004620ec02680270a65008e03a803f15a200bc45b80e9007e231401188fd00ea10cc032890507820cfc02a406581aa1d4c47f8327083e15e42d586f9120d00be01f88c5004623f40178075088e01942d48577083e0c6c56880ab120a0c9c47f897b094a0b6a01fc02311fa035403a80e1026e04fc45b80770116116c01f89068117018c481808f01160dbc1b688ff12020cdc302408f920615cc1ab841f12020c6c302864a811704342c885990b0226e405e81cd0512087412982ab11f5015657c8300805324240ea88f28047018c03a808b120a0154451802301aa111c1ae890308b6231408381e7143e16a42bb841f063613a401488f280ab022c482807501aa111c483835d1206116c462810b025a16a42bb8055083d022e06288a3011622dc03a8447065a107c2bc85ab00ca27ac462408b81aa038446281c9120d0206047812c80f70e5c3024075816e035403d80810636022c41d84e911e601d42bf408b816e022c03d409789d2156a045ca110ff6110203dc90700f6022c451808d012e1e5c47e408b819200fe1e78904800b18a408580730bd617b400285770b56107c0458131107607e4467803f11e5025e06489051206241c04b88c5039203540654097920e03244828903012e))) (q (q (ReplayFast.packedGroup 5 0x340008603085612ac256845080030024001800d0c06145c296846d006212ac0078001095a129426983170016138c22d86a115fe011418f80190d0500362368003001200c42558001094a003425684d3062e0d4c53384e3002e0164008401788da000c006800109a60d4c53384e3095612b4231854508c100460088674801f0024001800d08da000426985170ac61344533835314162bfc296400b88da00242558001095a1294269831709d6016400b86748013000c255800b000212b4252846d090e048c17f831f0db1000e02284ab095a00242a280090956000425684a508da134c18b800f09a2138c36f846100b20fe400b8015090e0c741de8023081a12dc12881c50006040a011c46d090e12940528ab10c89005e2428010801f145c2aa86a1001e06e44f0400f88da000425684d30956129418b80150ef21a84558830d11a10026236800109a6002400b800f029a2b2c02486a0802f116400b84ea801f0024000846d09a6145c2aa814d08ba138c350800f165a008c1a8840f0d0a0eb40ac8b468047138c53380230d41003e252845d09c61a845588a67001212b4564800f15921a840ce8351159a0c0c01240098012117a012c46d13c2121a011c46d019e0d4c24381b905dd0026000842b0012009453382ed08da12ac00084ad094a134c18b825108a900262a984ab00022aec1698009004600962718016804711b426986a1096a2a3a004c29d0499000e3358660800312b409a846d0a2e000410282ef0956129427286e500061a8400580090836001c1388ad50a5a0ec4007829904bd000e09a820505de11b428b84e900062d1c21885e2800304d423685c9000213a427286a10006121c1708303086208cc0da899b08c1000e27286a1009e2782000c135000211b42e484e909ca295c4cd80c30822008a000c00b026a11b42e48517000613940fb86a1036a0004296866d0045000e2368487009e07da000c4a509560024005813508da172428b800305fe037c27281f70d4206d4296802300b603fc5c38000804711b41a98adf05de013c24340218a9a19f2002c24d02fa001200fc27f050a0a0c337803d0ce1006e255867c803319741e5832112ba15644af4005803e231401388fd004200941998903000a24041ab883b063a0b7c015831b0032220400d806f006615d42b680d501c622dc044809d0766008a013c0250042001448083550676240a012c029120600840128311001a009c47e8005120201343fd8359006e20ea014c0051202009c0504025804e23f4010800512020e0c012402780420b7c18888d91352007c46287fb00ba009c029806101f5009e01089070ea6) (ReplayFast.packedGroup 4 0x145433a82f5001219dc21883f10aaa191c214841d03f6195a004c2f500061a0c2a384bf07420f742128512800f14f4003800d0d06002414f8034801314f4003800d0d06199426084790022008403640078016002434180070b1619ec0088595097e187c338400b8cf215240048683083a12fc26b86af043d0026003853d001619c4339801f0a8e00244db8641057a18cc31e837f0216174c4ed81d500e212fc06987111355001e01a829f0d06001c00b8678800f00d4003829f0d0619c42a58013006a11e414f8683136e18ec30886330bea294c00c827f053a0a6c3208399087619d433d809b016219da00cca53071a113c10282770e1e049403f8453038619ec0ca8139078d005e0bf8677084a123a009c9b70c661314157827f0e1e0164069867a8007000c00b8675095e005c33a84bf0a221a040098b430c6a0be423886770cf20fbc0234017846e186431c858700272d343404011884210742c5867a801f08fc33f400d8cca1a0428e84c10a8e26dc10f800d0c6619fc32c84250cae004c33b400d8d0226dc319851d0cca13042a3821f16c60bc434080d3084a2de420e867b0cee2c7433a400b8d0212fc0a4867f168617f417c81690cee0074063841d097e09543404007800e00d2004c6810ce6007c1574003894e19fa000c0030012)) (q (ReplayFast.packedGroup 3 0x134406c8a0b01f206540cc8a3305520016002866e8013002c341800f00220024006400f8016004c341400b801e002c33d80010cfa001c0048680801719d4341800b0cfa2dac00b84ab0171005e33a800b0cfa2e0c33a800b0cfa143c29e851d002a05a45308657001619f42a380190cca039400b816e803304a40f48673087605fc33c40178d02001c33e80010cf6131421140138d02001c33e801180020036006800f895e1a0400384ad0cf9003633b802d059e19ec33a82b30c76003452e8680801b129c33f803b05ee006a005c42108f2151c007867d000e129c3404009895e129c33f867d00061a0c2a384bf0a22) (q (ReplayFast.packedGroup 1 0x19ec25384af0cfe027c33a40018012129433f84ab0d020054000829f16260012000c0010cf612ac34084ad0cea09bc241867307d20024252867f0ac6) (ReplayFast.packedGroup 0 0x10cfa002400386810006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17491 : (runProg 6 (evenMask 217) (s17491,get4 s17491 0) p17491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h64 h76 h84 h90 h102 h107 h111 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3985 u12 12) u26 26) u76 76) u90 90)
  have u67 := (R (R (R (R Z3986 u12 12) u26 26) u76 76) u90 90)
  have u5 := (R (R (R (R Z3987 u12 12) u26 26) u76 76) u90 90)
  have u69 := (R (R (R (R Z3988 u12 12) u26 26) u76 76) u90 90)
  have u20 := (R (R (R (R (R Z4752 u12 12) u26 26) u76 76) u84 84) u90 90)
  have u38 := (R (R (R (R (R Z4788 u12 12) u26 26) u76 76) u90 90) u102 102)
  have u43 := (R (R (R (R (R Z4790 u12 12) u26 26) u76 76) u90 90) u107 107)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17491 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6884,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 Z1217 120),Z2310,Z3735⟩,⟨⟨(R u71 Z370 71),(R Z7097 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1554,(R u116 Z2589 116),(R (R (R (R Z4797 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z704,(R Z7591 u28 28),Z704,Z704⟩,(R Z1759 u102 102),(R u121 Z2955 121),Z5221⟩,⟨(R (R Z964 u67 67) u84 84),(R u71 Z2007 71),Z3382,Z5421⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6907 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1363 u28 28),(R u62 (R u38 Z2362 38) 62),Z3821⟩,⟨⟨Z473,(R Z7205 u28 28),Z473,Z473⟩,Z1588,Z2658,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z7690 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u4 Z1822 4),(R u57 (R u43 Z3021 43) 57),Z5297⟩,⟨(R Z1070 u69 69),(R u57 (R u43 Z2086 43) 57),Z3449,Z5545⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6994 u28 28),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1391,(R u43 Z2412 43),Z3868⟩,⟨⟨(R Z625 u5 5),(R Z7401 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1634,(R u62 Z2790 62),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z804,(R Z7765 u28 28),Z804,Z804⟩,(R u116 Z1856 116),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5333 u26 26) u90 90)⟩,⟨Z1119,Z2177,Z3591,Z5637⟩⟩,⟨⟨⟨Z334,Z7059,Z334,Z334⟩,Z1485,(R (R Z2504 u111 111) u128 128),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z679,(R Z7527 u28 28),Z679,Z679⟩,(R u65 Z1692 65),(R u117 Z2866 117),Z5013⟩,⟨⟨(R u65 Z853 65),(R Z7843 u111 111),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u38 Z1940 38),(R Z3235 u64 64),(R (R Z5375 u26 26) u90 90)⟩,⟨(R u7 Z1149 7),(R u43 Z2247 43),Z3658,Z5773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6888,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1228 120),Z2330,Z3754⟩,⟨⟨(R u1 Z392 1),Z7106,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1564,Z2613,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z7596 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1764 u102 102),(R u121 Z2962 121),Z5230⟩,⟨(R u20 (R u4 Z973 4) 20),(R u71 Z2019 71),Z3388,Z5441⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6925,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1373,(R u62 (R u38 Z2368 38) 62),Z3825⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7287 u111 111),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1598,(R u120 (R u116 Z2698 116) 120),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z774,(R Z7733 u28 28),Z774,Z774⟩,Z1829,(R u57 (R u43 Z3032 43) 57),(R (R Z5313 u26 26) u90 90)⟩,⟨Z1082,(R u121 Z2117 121),Z3471,Z5565⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7031 u111 111),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1442 u84 84) u90 90),Z2459,Z3876⟩,⟨⟨Z644,(R Z7449 u28 28),Z644,Z644⟩,Z1644,(R (R Z2849 u53 53) u56 56),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z808,Z7787,Z808,Z808⟩,Z1871,(R u62 (R u57 Z3130 57) 62),(R (R Z5340 u26 26) u90 90)⟩,⟨(R Z1127 u118 118),Z2187,Z3612,Z5665⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7064,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1496 u125 125),(R u57 Z2509 57),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z684,(R Z7536 u111 111),Z684,Z684⟩,(R u65 Z1700 65),(R u120 (R u116 Z2923 116) 120),(R (R Z5193 u26 26) u90 90)⟩,⟨Z864,(R u38 Z1950 38),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z5381 u26 26) u90 90)⟩,⟨(R u71 Z1165 71),Z2254,Z3689,Z5822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6892,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1274 121),(R (R Z2345 u111 111) u125 125),Z3762⟩,⟨⟨(R u65 Z424 65),(R Z7125 u111 111),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1579,(R u116 Z2642 116),(R (R Z4825 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z7607,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1813 u67 67) u107 107),(R u62 (R u57 Z2970 57) 62),Z5242⟩,⟨(R (R Z1046 u5 5) u53 53),(R Z2055 u56 56),Z3422,Z5472⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6933,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1379,(R u126 Z2386 126),Z3858⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z7300,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,Z1603,(R u116 (R Z2716 u84 84) 116),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R Z783 u12 12),(R Z7741 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1839 u52 52),(R u121 Z3046 121),(R (R Z5320 u26 26) u90 90)⟩,⟨(R Z1101 u30 30),(R Z2131 u107 107),Z3519,Z5591⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7044,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z2475 u64 64),Z3881⟩,⟨⟨(R Z650 u69 69),Z7494,(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1655 u128 128),(R u120 (R u117 Z2853 117) 120),Z4956⟩,⟨⟨(R u1 Z814 1),Z7804,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1914 117),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5347 u26 26) u90 90)⟩,⟨(R u7 Z1135 7),(R u43 Z2198 43),Z3616,Z5691⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7073,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u126 Z1530 126),(R u121 Z2542 121),(R (R (R (R Z4785 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z692,(R Z7568 u28 28),Z692,Z692⟩,Z1712,(R u57 Z2940 57),(R (R Z5198 u26 26) u90 90)⟩,⟨(R (R Z911 u84 84) u90 90),(R u7 Z1986 7),Z3341,(R (R Z5398 u26 26) u90 90)⟩,⟨(R u71 Z1172 71),Z2280,Z3696,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6896,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u121 Z1280 121),(R u62 Z2351 62),Z3780⟩,⟨⟨(R u65 Z431 65),Z7152,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1583,(R u116 Z2646 116),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),Z7629,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1817 u67 67) u107 107),(R u126 (R u121 Z2997 121) 126),Z5257⟩,⟨(R u117 Z1058 117),(R u120 Z2075 120),Z3441,Z5519⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6942,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1387,(R u43 Z2402 43),Z3862⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z7353 u28 28),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1614,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z794,(R Z7750 u28 28),Z794,Z794⟩,Z1849,(R u121 Z3059 121),(R (R Z5327 u26 26) u90 90)⟩,⟨Z1107,Z2159,Z3528,Z5625⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7054,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1471 u30 30),Z2495,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z654,Z7515,Z654,Z654⟩,(R u1 Z1663 1),(R u120 Z2859 120),Z4978⟩,⟨⟨(R u65 Z843 65),Z7823,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u38 Z1931 38),Z3231,(R (R Z5356 u26 26) u90 90)⟩,⟨(R u7 Z1143 7),Z2242,Z3645,Z5761⟩⟩,⟨⟨⟨(R u71 Z363 71),Z7084,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1542 126),Z2560,(R (R (R (R Z4791 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z699,Z7584,Z699,Z699⟩,(R u38 Z1729 38),(R u57 Z2948 57),(R (R Z5206 u26 26) u90 90)⟩,⟨(R (R Z916 u84 84) u90 90),(R u7 Z1993 7),Z3355,(R (R Z5410 u26 26) u90 90)⟩,⟨(R u20 Z1187 20),(R (R Z2292 u76 76) u107 107),Z3713,(R Z6409 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6885,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1222,Z2316,Z3737⟩,⟨⟨(R Z386 u68 68),Z7098,(R Z386 u68 68),(R Z386 u68 68)⟩,Z1557,(R u116 Z2590 116),(R (R (R (R Z4798 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z705,(R Z7592 u28 28),Z705,Z705⟩,(R Z1760 u102 102),(R u121 Z2956 121),Z5222⟩,⟨(R (R Z966 u67 67) u84 84),(R u71 Z2010 71),Z3384,Z5429⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6918,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1368,(R u62 Z2364 62),Z3822⟩,⟨⟨Z484,(R Z7217 u28 28),Z484,Z484⟩,Z1589,Z2665,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z7693 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1823,(R u57 Z3022 57),Z5302⟩,⟨Z1076,(R u57 Z2089 57),Z3452,Z5550⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6996 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1392,(R u43 Z2413 43),Z3873⟩,⟨⟨Z628,Z7412,Z628,Z628⟩,Z1637,(R u62 (R u38 Z2792 38) 62),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z805 u76 76),Z7769,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u116 Z1858 116),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5335 u26 26) u90 90)⟩,⟨(R Z1124 u118 118),Z2180,Z3606,Z5645⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z7061,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,Z1487,(R (R Z2505 u111 111) u128 128),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z680,(R (R Z7528 u28 28) u111 111),Z680,Z680⟩,(R u65 Z1694 65),(R u120 (R u116 Z2910 116) 120),Z5020⟩,⟨(R u65 Z854 65),(R u38 Z1945 38),Z3255,(R (R Z5376 u26 26) u90 90)⟩,⟨(R u71 Z1158 71),(R u43 Z2248 43),Z3670,Z5774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6889,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1229 u84 84),Z2339,Z3756⟩,⟨⟨(R u1 Z398 1),Z7107,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1566,Z2632,(R (R Z4812 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z7601,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u43 Z1770 43),(R u121 Z2963 121),Z5234⟩,⟨(R u20 (R u4 Z976 4) 20),(R u71 Z2022 71),Z3390,Z5452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6927,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1374,(R u126 Z2377 126),Z3830⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z7293,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1600,(R u120 (R u116 Z2703 116) 120),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z7736 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u4 Z1831 4),(R u57 Z3033 57),(R (R Z5314 u26 26) u90 90)⟩,⟨Z1088,(R u121 Z2119 121),Z3472,Z5570⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7037,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1443 u76 76) u90 90),Z2461,Z3877⟩,⟨⟨(R Z646 u69 69),Z7457,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1646,(R Z2850 u56 56),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R Z809 u76 76),(R Z7791 u111 111),(R Z809 u76 76),(R Z809 u76 76)⟩,(R (R Z1897 u5 5) u53 53),(R u62 (R u57 Z3131 57) 62),(R (R Z5342 u26 26) u90 90)⟩,⟨(R Z1128 u118 118),Z2188,Z3613,Z5671⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),(R Z7065 u111 111),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,(R Z1497 u125 125),(R u121 Z2535 121),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z686,Z7557,Z686,Z686⟩,(R u65 Z1701 65),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z5194 u26 26) u90 90)⟩,⟨(R u20 Z877 20),Z1977,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z5390 u26 26) u90 90)⟩,⟨(R u71 Z1167 71),Z2256,Z3691,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6893,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1276 121),(R Z2346 u125 125),Z3763⟩,⟨⟨(R u65 Z427 65),Z7138,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1580,(R u116 Z2643 116),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z7613,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1814 u67 67),(R u62 (R u57 Z2971 57) 62),Z5246⟩,⟨(R (R Z1049 u5 5) u53 53),(R u120 Z2062 120),Z3425,Z5508⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z6937,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,Z1384,(R u126 Z2390 126),Z3859⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7302,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1604,(R u117 Z2757 117),Z4925⟩,⟨⟨(R Z784 u12 12),(R Z7743 u28 28),(R Z784 u12 12),(R Z784 u12 12)⟩,Z1845,(R u121 Z3048 121),(R (R Z5321 u26 26) u90 90)⟩,⟨Z1103,Z2136,Z3521,Z5596⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7046,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1447,(R Z2478 u64 64),Z3883⟩,⟨⟨(R Z651 u69 69),Z7497,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1656 u128 128),(R u120 (R u117 Z2854 117) 120),Z4964⟩,⟨⟨(R u1 Z817 1),Z7808,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1919 u69 69) u102 102),(R u126 Z3209 126),(R (R Z5350 u26 26) u90 90)⟩,⟨(R u7 Z1137 7),(R u43 Z2207 43),Z3619,Z5692⟩⟩,⟨⟨⟨(R u7 Z343 7),Z7075,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u126 Z1535 126),(R u121 (R u117 Z2544 117) 121),(R (R (R (R Z4786 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z693,(R Z7578 u28 28),Z693,Z693⟩,(R u38 Z1723 38),(R u57 Z2942 57),(R (R Z5201 u26 26) u90 90)⟩,⟨(R (R Z912 u84 84) u90 90),(R u7 Z1987 7),Z3351,(R (R Z5401 u26 26) u90 90)⟩,⟨(R u71 Z1174 71),(R Z2289 u107 107),Z3707,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6897,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R Z1282 u90 90),(R u62 Z2354 62),Z3782⟩,⟨⟨Z440,(R Z7155 u111 111),Z440,Z440⟩,Z1584,(R u116 Z2647 116),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z7633 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1818,Z3018,Z5276⟩,⟨(R u117 Z1062 117),(R u120 Z2076 120),Z3443,Z5524⟩⟩,⟨⟨⟨Z287,(R Z6961 u28 28),Z287,Z287⟩,Z1388,Z2404,Z3863⟩,⟨⟨Z599,(R Z7358 u28 28),Z599,Z599⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z798,(R Z7755 u28 28),Z798,Z798⟩,(R u116 Z1850 116),(R Z3069 u107 107),(R (R Z5328 u26 26) u90 90)⟩,⟨Z1108,Z2161,Z3531,Z5630⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7055,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1475,Z2498,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z657,Z7518,Z657,Z657⟩,(R u1 Z1666 1),(R u120 Z2860 120),Z4981⟩,⟨⟨(R u65 Z845 65),(R Z7824 u111 111),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u38 Z1933 38),(R Z3232 u64 64),(R (R Z5358 u26 26) u90 90)⟩,⟨(R u7 Z1145 7),(R u43 Z2243 43),Z3651,Z5766⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7088,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 Z1546 126),(R Z2581 u52 52),(R (R (R (R Z4792 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z700,(R Z7588 u28 28),Z700,Z700⟩,Z1746,(R u121 Z2949 121),(R (R Z5207 u26 26) u90 90)⟩,⟨Z917,(R u7 Z1995 7),Z3359,(R (R Z5411 u26 26) u90 90)⟩,⟨(R u20 Z1193 20),(R (R Z2293 u76 76) u107 107),Z3716,(R Z6410 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6886,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u120 Z1223 120),Z2319,Z3750⟩,⟨⟨Z387,Z7100,Z387,Z387⟩,Z1560,(R u116 Z2602 116),(R (R Z4799 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z7593 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1761 u102 102),(R u121 Z2957 121),Z5223⟩,⟨(R (R Z967 u67 67) u84 84),(R u71 Z2013 71),Z3385,Z5431⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6919,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1369,(R u62 (R u38 Z2365 38) 62),Z3823⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7228 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1590,(R u120 (R u116 Z2693 116) 120),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z758,Z7701,Z758,Z758⟩,(R u4 Z1825 4),(R u57 Z3029 57),Z5306⟩,⟨Z1077,(R u57 (R u43 Z2095 43) 57),Z3469,Z5559⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z6997 u28 28),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1427,Z2425,Z3874⟩,⟨⟨Z629,(R Z7413 u28 28),Z629,Z629⟩,Z1640,Z2825,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z806 u76 76),Z7772,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u116 Z1861 116),(R u116 Z3117 116),(R (R Z5338 u26 26) u90 90)⟩,⟨(R Z1125 u118 118),Z2183,Z3610,Z5646⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7062,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1490,(R Z2506 u128 128),(R (R (R (R Z4768 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z682,(R Z7530 u28 28),Z682,Z682⟩,(R u65 Z1695 65),(R u120 (R u116 Z2911 116) 120),Z5034⟩,⟨(R u65 Z856 65),(R u38 Z1946 38),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z5377 u26 26) u90 90)⟩,⟨(R u71 Z1161 71),(R u43 Z2250 43),Z3672,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6890,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1248 57),(R (R Z2342 u111 111) u125 125),Z3759⟩,⟨⟨(R u65 Z415 65),Z7119,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1574,(R Z2638 u52 52),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z7602 u111 111),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u43 Z1773 43),(R (R u121 Z2964 121) u125 125),Z5235⟩,⟨(R u20 (R u4 Z982 4) 20),Z2030,Z3413,Z5453⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6928,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1375,(R u126 Z2380 126),Z3833⟩,⟨⟨(R Z491 u90 90),Z7294,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1601,(R u120 (R u116 Z2704 116) 120),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R Z7737 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u4 Z1833 4),(R u57 (R u43 Z3034 43) 57),(R (R Z5315 u26 26) u90 90)⟩,⟨(R Z1098 u30 30),(R u121 Z2126 121),Z3501,Z5579⟩⟩,⟨⟨⟨(R u7 Z315 7),Z7039,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),Z2463,Z3878⟩,⟨⟨(R Z647 u69 69),(R Z7483 u111 111),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1649,(R Z2851 u53 53),Z4952⟩,⟨⟨(R Z810 u76 76),Z7798,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u117 Z1909 117),(R u62 Z3181 62),(R (R Z5344 u26 26) u90 90)⟩,⟨Z1129,(R u43 Z2194 43),Z3614,Z5685⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),Z7068,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,(R Z1498 u125 125),(R u121 (R u117 Z2538 117) 121),(R (R Z4783 u12 12) u76 76)⟩,⟨⟨Z687,(R Z7561 u111 111),Z687,Z687⟩,(R u65 Z1703 65),(R u57 Z2938 57),(R (R Z5195 u26 26) u90 90)⟩,⟨Z897,(R u7 Z1981 7),Z3326,(R (R Z5395 u26 26) u90 90)⟩,⟨(R u71 Z1169 71),Z2259,Z3692,Z5838⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6894,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u121 Z1277 121),(R (R Z2347 u111 111) u125 125),Z3776⟩,⟨⟨(R u65 Z428 65),Z7139,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1581,(R u116 Z2644 116),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),Z7623,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1815 u67 67) u107 107),(R u126 (R u121 Z2992 121) 126),Z5248⟩,⟨(R u117 Z1053 117),(R u120 Z2064 120),Z3427,Z5509⟩⟩,⟨⟨⟨Z247,Z6939,Z247,Z247⟩,Z1385,(R u126 Z2393 126),Z3860⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z7303,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1605,(R u117 Z2758 117),Z4932⟩,⟨⟨Z787,(R Z7744 u28 28),Z787,Z787⟩,Z1846,(R u121 Z3055 121),(R (R Z5322 u26 26) u90 90)⟩,⟨Z1104,Z2151,Z3524,Z5597⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7047,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1461,(R Z2480 u64 64),Z3886⟩,⟨⟨Z652,(R Z7502 u28 28),Z652,Z652⟩,(R Z1657 u128 128),(R u120 (R u117 Z2855 117) 120),Z4965⟩,⟨⟨(R u1 Z823 1),(R Z7812 u111 111),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u38 Z1925 38),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z5351 u26 26) u90 90)⟩,⟨(R u7 Z1139 7),(R u43 Z2208 43),Z3620,Z5700⟩⟩,⟨⟨⟨(R u7 Z344 7),Z7077,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 Z1536 126),(R u121 (R u117 Z2550 117) 121),(R (R (R (R Z4787 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z695,Z7581,Z695,Z695⟩,(R u38 Z1724 38),(R u57 Z2943 57),(R (R Z5202 u26 26) u90 90)⟩,⟨(R Z913 u84 84),(R u7 Z1990 7),Z3352,(R (R Z5402 u26 26) u90 90)⟩,⟨(R u71 Z1175 71),(R (R Z2290 u76 76) u107 107),Z3708,(R Z6063 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6898 u111 111),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1341,(R u62 (R u38 Z2356 38) 62),Z3789⟩,⟨⟨(R Z462 u12 12),(R Z7160 u111 111),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1585,(R u116 Z2648 116),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z7688 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1819,(R u57 Z3019 57),Z5291⟩,⟨(R u117 Z1064 117),(R Z2078 u102 102),Z3445,Z5531⟩⟩,⟨⟨⟨Z290,(R Z6972 u28 28),Z290,Z290⟩,Z1389,(R u43 Z2407 43),Z3864⟩,⟨⟨(R Z620 u5 5),Z7398,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z799,(R Z7759 u28 28),Z799,Z799⟩,(R u116 Z1852 116),Z3071,(R (R Z5330 u26 26) u90 90)⟩,⟨Z1110,Z2164,Z3572,Z5631⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7056,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1481,(R (R Z2501 u111 111) u128 128),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z663,(R Z7522 u28 28),Z663,Z663⟩,(R u1 Z1672 1),(R u117 Z2862 117),Z4990⟩,⟨⟨(R u65 Z849 65),(R Z7827 u111 111),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u38 Z1937 38),(R Z3233 u64 64),(R (R Z5361 u26 26) u90 90)⟩,⟨(R u7 Z1146 7),(R u43 Z2244 43),Z3654,Z5767⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z7092 u111 111),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1547 u90 90),(R Z2582 u52 52),(R (R (R (R Z4793 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z701,(R Z7589 u28 28),Z701,Z701⟩,Z1752,(R u121 Z2951 121),Z5208⟩,⟨(R u20 Z926 20),(R u7 Z1996 7),Z3373,(R (R Z5417 u26 26) u90 90)⟩,⟨(R u20 Z1199 20),(R Z2294 u76 76),Z3722,(R Z6411 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6887,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u120 Z1224 120),Z2320,Z3753⟩,⟨⟨(R u1 Z389 1),(R Z7104 u111 111),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1562,(R Z2611 u118 118),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z7594 u28 28) u111 111),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1763 u102 102),(R u121 Z2961 121),Z5228⟩,⟨(R (R Z968 u67 67) u84 84),(R u71 Z2016 71),Z3386,Z5433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6923,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1372,(R u62 Z2367 62),Z3824⟩,⟨⟨(R Z488 u76 76),(R Z7253 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1592,(R u120 (R u116 Z2697 116) 120),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z773,(R Z7727 u111 111),Z773,Z773⟩,(R u4 Z1827 4),(R u57 (R u43 Z3030 43) 57),Z5312⟩,⟨Z1079,(R u121 Z2115 121),Z3470,Z5560⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7012,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z2454,Z3875⟩,⟨⟨Z635,(R Z7444 u28 28),Z635,Z635⟩,Z1643,(R (R Z2848 u53 53) u56 56),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R Z807 u76 76),Z7778,(R Z807 u76 76),(R Z807 u76 76)⟩,(R Z1866 u68 68),(R u62 (R u57 Z3125 57) 62),(R (R Z5339 u26 26) u90 90)⟩,⟨(R Z1126 u118 118),Z2185,Z3611,Z5652⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7063,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1495 u125 125),Z2507,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z683,Z7535,Z683,Z683⟩,(R u65 Z1698 65),(R u120 Z2914 120),Z5049⟩,⟨Z859,(R u38 Z1947 38),(R (R Z3259 u125 125) u128 128),(R (R Z5380 u26 26) u90 90)⟩,⟨(R u71 Z1163 71),Z2253,Z3675,Z5821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6891 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1253 57),(R (R Z2344 u111 111) u125 125),Z3760⟩,⟨⟨(R u65 Z418 65),Z7121,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1577,(R u116 Z2640 116),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z7605,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1788 u3 3),(R u62 (R u57 Z2966 57) 62),Z5240⟩,⟨Z1023,(R u38 Z2041 38),Z3415,Z5467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6932,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1376,(R u126 Z2384 126),Z3854⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z7298,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1602,(R u120 (R u116 Z2709 116) 120),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨Z782,(R (R Z7738 u28 28) u111 111),Z782,Z782⟩,(R u4 Z1836 4),(R u121 Z3045 121),(R (R Z5317 u26 26) u90 90)⟩,⟨(R Z1100 u30 30),(R u121 Z2128 121),Z3505,Z5586⟩⟩,⟨⟨⟨(R u7 Z316 7),Z7042,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1445 u76 76) u84 84),Z2472,Z3880⟩,⟨⟨(R Z649 u69 69),(R Z7491 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1654 u128 128),(R u120 (R u117 Z2852 117) 120),Z4953⟩,⟨⟨Z811,Z7799,Z811,Z811⟩,(R u117 Z1911 117),(R u62 Z3191 62),(R (R Z5345 u26 26) u90 90)⟩,⟨(R u7 Z1132 7),(R u43 Z2196 43),Z3615,Z5686⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),Z7069,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,(R Z1499 u125 125),(R u121 Z2541 121),(R (R (R (R Z4784 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z689,Z7563,Z689,Z689⟩,(R u65 Z1704 65),(R u57 Z2939 57),(R (R Z5196 u26 26) u90 90)⟩,⟨Z909,(R u7 Z1984 7),Z3337,(R (R Z5396 u26 26) u90 90)⟩,⟨(R u71 Z1171 71),Z2279,Z3694,Z5852⟩⟩⟩,⟨⟨⟨⟨Z35,Z6895,Z35,Z35⟩,(R u121 Z1279 121),Z2348,Z3778⟩,⟨⟨(R u65 Z430 65),(R Z7142 u111 111),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1582,(R u116 Z2645 116),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z7627 u111 111),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1816 u67 67) u107 107),(R u126 (R u121 Z2996 121) 126),Z5256⟩,⟨(R u117 Z1056 117),(R u120 Z2073 120),Z3430,Z5511⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6941,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1386,(R Z2396 u102 102),Z3861⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z7322 u28 28),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1606,(R u117 Z2761 117),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z788,(R Z7749 u28 28),Z788,Z788⟩,(R u116 Z1847 116),(R u121 Z3057 121),(R (R Z5326 u26 26) u90 90)⟩,⟨Z1105,Z2157,Z3525,Z5616⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7050 u111 111),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1470 u30 30),Z2491,(R (R (R (R Z4735 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z653,(R Z7512 u28 28),Z653,Z653⟩,(R Z1658 u128 128),(R u120 Z2856 120),Z4966⟩,⟨⟨(R u65 Z840 65),Z7814,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u38 Z1928 38),Z3211,(R (R Z5353 u26 26) u90 90)⟩,⟨(R u7 Z1141 7),(R u43 Z2210 43),Z3642,Z5707⟩⟩,⟨⟨⟨(R u71 Z362 71),Z7078,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 Z1541 126),(R u121 (R u117 Z2551 117) 121),(R (R (R (R Z4789 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z696,Z7583,Z696,Z696⟩,Z1726,(R u57 Z2945 57),(R (R Z5203 u26 26) u90 90)⟩,⟨(R (R Z914 u84 84) u90 90),(R u7 Z1992 7),Z3353,(R (R Z5407 u26 26) u90 90)⟩,⟨Z1182,(R (R Z2291 u76 76) u107 107),Z3712,Z6383⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6900,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1358,(R u62 Z2360 62),Z3818⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z7167 u111 111),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,Z1586,(R u116 Z2649 116),(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z7689 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1820,(R u57 Z3020 57),Z5296⟩,⟨(R u117 Z1067 117),Z2083,Z3446,Z5543⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6992 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1390,(R u43 Z2408 43),Z3866⟩,⟨⟨(R Z621 u5 5),Z7400,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u62 (R u38 Z2789 38) 62),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z800,(R (R Z7763 u28 28) u111 111),Z800,Z800⟩,Z1855,(R (R Z3092 u52 52) u64 64),(R (R Z5332 u26 26) u90 90)⟩,⟨Z1114,Z2173,Z3589,Z5636⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7057,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1484,(R (R Z2503 u111 111) u128 128),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z675 u30 30),(R Z7526 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u65 Z1689 65),(R u117 Z2865 117),Z4994⟩,⟨⟨(R u65 Z851 65),Z7829,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u38 Z1939 38),(R Z3234 u64 64),(R (R Z5362 u26 26) u90 90)⟩,⟨(R u7 Z1148 7),(R u43 Z2245 43),Z3656,Z5772⟩⟩,⟨⟨⟨(R u71 Z369 71),Z7096,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1553,(R Z2586 u52 52),(R (R (R (R Z4794 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z703,(R Z7590 u28 28),Z703,Z703⟩,Z1758,(R u121 Z2952 121),Z5209⟩,⟨(R Z943 u3 3),(R u7 Z1997 7),Z3375,Z5419⟩,⟨(R u120 Z1212 120),Z2295,Z3733,(R Z6551 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17491 ok17491)
