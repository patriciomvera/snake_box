import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s13596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 828752501322055700) (lf 57349) (lf 57349)) (lf 34638307581975) (lf 1144045712428351662) (lf 360472)) (node (lf 647199) (lf 15235326147) (lf 3244303) (lf 12214288438)) (node (lf 981871590588432522) (lf 1745107) (lf 3490133) (lf 14630551642)) (node (lf 1351842) (lf 9371954918371161129118) (lf 327691) (lf 936839991085629478))) (node (node (node (lf 1335435) (lf 828753601639006240) (lf 1335435) (lf 1335435)) (lf 9076653869361651925142) (lf 135255098540210) (lf 105563585773596)) (node (lf 7600842271574581133446) (lf 12027736542807803314182) (lf 3326241) (lf 136347495530554)) (node (lf 2214846487) (lf 1728663) (lf 3285391) (lf 855760904141651980)) (node (lf 90067113590792198824411146) (lf 13134550210374361710628) (lf 9328951354) (lf 111063023550538))) (node (node (node (lf 13221798021) (lf 882806693175001126) (lf 13221798021) (lf 13221798021)) (lf 69823350956087) (lf 2039929) (lf 1035927976698888232)) (node (lf 14027202705) (lf 5436465227) (lf 3473717) (lf 116553870311496)) (node (lf 35736342732825) (lf 52232909840411) (lf 3391869) (lf 1071938084302340116)) (node (lf 7449468967) (lf 135805726941351) (lf 136348770959432) (lf 5534689831825006821388))) (node (node (lf 221195) (lf 106115691389105) (lf 140204243271902) (lf 819240)) (node (lf 954848892909928580) (lf 16040714439) (lf 3211591) (lf 14227767372)) (node (lf 1008911880453062800) (lf 6241820749) (lf 1105944) (lf 1044923083607834656)) (node (lf 12886352046) (lf 16644907238) (lf 1117015861950873696) (lf 6051225687487578062860)))) (node (node (node (node (lf 286739) (lf 891813891221798932) (lf 286739) (lf 286739)) (lf 105015777091763) (lf 974899) (lf 622616)) (node (lf 1302673) (lf 1613893) (lf 3227927) (lf 12214403126)) (node (lf 15944730714125) (lf 1728707) (lf 3244383) (lf 15435874404)) (node (lf 88858040197222780681601030) (lf 1585320401457348640) (lf 126453166161964) (lf 792727002032767018))) (node (node (node (lf 7158066364012550996100) (lf 828753601907441700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 136902151184567) (lf 8121147447) (lf 116558702215196)) (node (lf 5435957261) (lf 44535120453701) (lf 3260711) (lf 123152013983802)) (node (lf 4228112411) (lf 2023623) (lf 3359091) (lf 693635715602530324)) (node (lf 26941055131661) (lf 61029942616135) (lf 139647305891898) (lf 130854232850542))) (node (node (node (lf 581639) (lf 999900283486847014) (lf 581639) (lf 581639)) (lf 140200686117047) (lf 25233924200) (lf 12885426216)) (node (lf 12013707411) (lf 5302214727) (lf 3522871) (lf 1008922871206674504)) (node (lf 87046200935750735069642768) (lf 122060489244874) (lf 3506557) (lf 891795198718820374)) (node (lf 16040468655) (lf 9076843046387410583718) (lf 126453166161996) (lf 6124985642184786214924))) (node (node (lf 1269899) (lf 106115624272032) (lf 3318163) (lf 17046683688)) (node (lf 10256524826167014998022) (lf 53331750395977) (lf 3342663) (lf 15033172044)) (node (lf 2886000675) (lf 69825498701915) (lf 954848892238331932) (lf 101166076723236)) (node (lf 1466419) (lf 1958091) (lf 136348770959460) (lf 828753600296828940)))) (node (node (node (node (lf 1138821) (lf 936849887629803542) (lf 1138821) (lf 1138821)) (lf 105015777091735) (lf 811059) (lf 1144037459110920216)) (node (lf 1433739) (lf 55531042086981) (lf 3490073) (lf 1035927976699265078)) (node (lf 88521223397517) (lf 12544200348022960848916) (lf 3408225) (lf 139654620758136)) (node (lf 1035923583015338118) (lf 15101206689) (lf 100064886849590) (lf 101166882029616))) (node (node (node (lf 9463472261) (lf 936849888569327652) (lf 9463472261) (lf 9463472261)) (lf 16644571321) (lf 2040055) (lf 136349911810076)) (node (lf 9731940489) (lf 99739700883462732043010058) (lf 3375405) (lf 17046683706)) (node (lf 6375858207) (lf 14966907031) (lf 3408249) (lf 792714907404861460)) (node (lf 1433647) (lf 131407277777123) (lf 116557292929096) (lf 936856483760046148))) (node (node (node (lf 1630343) (lf 936849889374634032) (lf 1630343) (lf 1630343)) (lf 864796144030826654) (lf 1007707) (lf 6711509032)) (node (lf 12013756563) (lf 7449862223) (lf 3211583) (lf 123152013983816)) (node (lf 106113677893777) (lf 999919527894007962) (lf 123154362793995) (lf 747682209665957914)) (node (lf 12819226791) (lf 57731273498697) (lf 1008922874092453972) (lf 7010429357724455305228))) (node (node (lf 42334217805837) (lf 4765294659) (lf 3547567) (lf 14227767340)) (node (lf 153933775577108) (lf 12396644407632502259728) (lf 3211601) (lf 16643981388)) (node (lf 15235063971) (lf 12913288357382577569822) (lf 9328492584) (lf 1044925282631090212)) (node (lf 12282388643) (lf 1957999) (lf 1144040758518464614) (lf 909828289194442764)))) (node (node (node (node (lf 1204359) (lf 6125057710773940551712) (lf 1204359) (lf 1204359)) (lf 100617327796375) (lf 2023603) (lf 85764860084252)) (node (lf 1695879) (lf 116561454579844) (lf 3522845) (lf 105557948629050)) (node (lf 87971467575436) (lf 14295802005) (lf 3424613) (lf 738667313829806092)) (node (lf 26940786663461) (lf 57731139264581) (lf 12214951990) (lf 1044931879700856880))) (node (node (node (lf 10000375941) (lf 8560226089090658467876) (lf 10000375941) (lf 10000375941)) (lf 11585104749883086422042) (lf 17114783927) (lf 360488)) (node (lf 11879456905) (lf 44535388921925) (lf 3326257) (lf 116561118134336)) (node (lf 12819095707) (lf 2040033) (lf 3539321) (lf 891794099207192596)) (node (lf 7449485359) (lf 135805324288199) (lf 123154631229512) (lf 999907978054975558))) (node (node (node (lf 9195012228) (lf 936857586492899398) (lf 9195012228) (lf 9195012228)) (lf 35738356162593) (lf 69826438225983) (lf 1008926169741606952)) (node (lf 5704458261) (lf 13893198023) (lf 3440961) (lf 139646433263688)) (node (lf 1008894837821505680) (lf 6241869853) (lf 9060286488) (lf 882793497022201888)) (node (lf 35737416605737) (lf 66527500738633) (lf 123154631262304) (lf 7674512144379207122956))) (node (node (lf 81000834017453136398098442) (lf 6644359235) (lf 3244301) (lf 136347495727148)) (node (lf 85232590957989897410068490) (lf 123159329751184) (lf 3342673) (lf 126458065109076)) (node (lf 3020234789) (lf 140202833862863) (lf 4832165899) (lf 855775197792813094)) (node (lf 169328146415636) (lf 17114718415) (lf 6711214104) (lf 6125012668180596998164))))) (node (node (node (node (node (lf 155659) (lf 828753600833699860) (lf 155659) (lf 155659)) (lf 65424633159703) (lf 1007735) (lf 475160)) (node (lf 81605370723245044590002182) (lf 13624729795) (lf 3260687) (lf 864791188845625398)) (node (lf 1286173) (lf 14698586323) (lf 3539285) (lf 136354072559706)) (node (lf 11074289796) (lf 1843297) (lf 1138728) (lf 999890385868931110))) (node (node (node (lf 1597579) (lf 8560036935707285307424) (lf 1597579) (lf 1597579)) (lf 9076626847213796245654) (lf 2023543) (lf 10469572636)) (node (lf 1187857) (lf 12027736546106405347334) (lf 3162407) (lf 116554944118842)) (node (lf 4228128799) (lf 1827015) (lf 3309935) (lf 891789701160681484)) (node (lf 10994466657705893576714) (lf 1603336999258325028) (lf 126453166161978) (lf 114361558433872))) (node (node (node (lf 1105927) (lf 891813892429758502) (lf 1105927) (lf 1105927)) (lf 69823216705591) (lf 206716307161192) (lf 12214255656)) (node (lf 1543675923) (lf 5436465223) (lf 3506485) (lf 123151745384520)) (node (lf 53328528777241) (lf 104576584825608357357961290) (lf 3416479) (lf 747680010642702358)) (node (lf 11879702699) (lf 131407143297191) (lf 116557561364556) (lf 5682263784414951669772))) (node (node (lf 352267) (lf 106115691389089) (lf 140204243271870) (lf 136347495727144)) (node (lf 116558702747794) (lf 16040845519) (lf 3227975) (lf 14630469708)) (node (lf 1335331) (lf 6241820701) (lf 85771235459100) (lf 747687707224096804)) (node (lf 11879694480) (lf 1908966) (lf 126453166162020) (lf 828747003226963980)))) (node (node (node (node (lf 548883) (lf 936849887495585812) (lf 548883) (lf 548883)) (lf 101717107957927) (lf 1007715) (lf 136347495530520)) (node (lf 1433745) (lf 46734412161093) (lf 3277079) (lf 1144014369366540342)) (node (lf 18143888187405) (lf 1728659) (lf 3277151) (lf 16643981412)) (node (lf 88859811084653856798556166) (lf 1585320401323032608) (lf 360459) (lf 855777396816068650))) (node (node (node (lf 1409392645) (lf 8560054952304818077732) (lf 1409392645) (lf 1409392645)) (lf 12886417590) (lf 7986798647) (lf 1008892085149630492)) (node (lf 3288604689) (lf 57729259987013) (lf 3309863) (lf 15033172026)) (node (lf 6375596059) (lf 1630359) (lf 3391859) (lf 720657313366802452)) (node (lf 24741897609229) (lf 61029942616103) (lf 105562176553024) (lf 891817188951375934))) (node (node (node (lf 1122439) (lf 1044936279760633894) (lf 1122439) (lf 1122439)) (lf 140200686117039) (lf 16712016057) (lf 589864)) (node (lf 14161191059) (lf 7449731147) (lf 3359035) (lf 14227767368)) (node (lf 87046201075363972919820304) (lf 122060489244826) (lf 3539325) (lf 936831194992607254)) (node (lf 11745452199) (lf 9076870067985174806694) (lf 1105996) (lf 6272559594774731063308))) (node (node (lf 1400971) (lf 106115624206496) (lf 3350935) (lf 5100748844)) (node (lf 10256632915856606773254) (lf 101553310987325458780586000) (lf 3162443) (lf 1144037459110920268)) (node (lf 11208532131) (lf 12913153249393756454942) (lf 981870490002604060) (lf 855774098281185316)) (node (lf 450611) (lf 16040878283) (lf 139647305891940) (lf 8560054939110678544396)))) (node (node (node (node (lf 1204357) (lf 6051252716781923729434) (lf 1204357) (lf 1204357)) (lf 135802102669479) (lf 679987) (lf 819224)) (node (lf 1695883) (lf 14228693186) (lf 3195163) (lf 12214632502)) (node (lf 88521223348365) (lf 1531274456545656852) (lf 3490145) (lf 81372988268564)) (node (lf 1035927981061849222) (lf 123709957996704) (lf 954863185889493046) (lf 855780695350951984))) (node (node (node (lf 10000343173) (lf 1044936279626416164) (lf 10000343173) (lf 10000343173)) (lf 34638576050203) (lf 16712130743) (lf 5100634152)) (node (lf 10805715085) (lf 12175202411205714526218) (lf 3178801) (lf 12885491776)) (node (lf 10805829783) (lf 1108007568218308758) (lf 3424633) (lf 101165002981396)) (node (lf 3288719403) (lf 128108608643271) (lf 116557561364552) (lf 1044942874817134660))) (node (node (node (lf 79174032212100) (lf 1044936280431722544) (lf 79174032212100) (lf 79174032212100)) (lf 1144019871287591070) (lf 1007675) (lf 136347495530536)) (node (lf 1220629) (lf 14027448519) (lf 3244351) (lf 15033172040)) (node (lf 123708011454621) (lf 6510321755) (lf 85771235328024) (lf 101165405634586)) (node (lf 16040452263) (lf 57731273498665) (lf 1144030862913814612) (lf 7231790286609372577804))) (node (node (lf 80999653353768227677749252) (lf 5033730115) (lf 3383707) (lf 14630469676)) (node (lf 1269787) (lf 15034097870) (lf 3244369) (lf 119860995244116)) (node (lf 11476983971) (lf 15101321435) (lf 9328607272) (lf 765703205245239334)) (node (lf 12282388627) (lf 69826438291503) (lf 16644137080) (lf 936849886958714892)))) (node (node (node (node (lf 1335431) (lf 6493992592248802672672) (lf 1335431) (lf 1335431)) (lf 105015642742935) (lf 1859795) (lf 85768618180636)) (node (lf 1433759) (lf 14228693124) (lf 3178785) (lf 589882)) (node (lf 86321998758028) (lf 117112082825364) (lf 3457381) (lf 747674513084563468)) (node (lf 57727112241189) (lf 57731139018789) (lf 9328721978) (lf 104465953783870))) (node (node (node (lf 11074117765) (lf 828755801064947750) (lf 11074117765) (lf 11074117765)) (lf 1564735) (lf 2023655) (lf 136347495268392)) (node (lf 14026940553) (lf 44535388921869) (lf 3375413) (lf 123158187999296)) (node (lf 12819095703) (lf 16711950549) (lf 3187075) (lf 936830095480979476)) (node (lf 3154468903) (lf 128108608413863) (lf 9060515912) (lf 1044943974328762438))) (node (node (node (lf 9664798854) (lf 999913478834339920) (lf 9664798854) (lf 9664798854)) (lf 175926223028272) (lf 14093884496544902529086) (lf 14630469672)) (node (lf 5704491029) (lf 14966972619) (lf 3506497) (lf 15435874376)) (node (lf 1008911880453079196) (lf 6510321749) (lf 9328721944) (lf 891800696276959264)) (node (lf 11215841098488869093392) (lf 66527500738601) (lf 1035951068658057312) (lf 8191020978444014092300))) (node (node (lf 702640716170477700) (lf 13356277955) (lf 3326221) (lf 16643981356)) (node (lf 711654513434574986) (lf 15034097808) (lf 3375445) (lf 136353669906516)) (node (lf 6778331173) (lf 17114587355) (lf 116557292929064) (lf 882796795557085222)) (node (lf 20669825044) (lf 17114718383) (lf 327704) (lf 828747003763834900))))) (node (node (node (node (node (lf 286731) (lf 828759098391920660) (lf 286731) (lf 286731)) (lf 11437512784544503578662) (lf 974947) (lf 12885426200)) (node (lf 1187979) (lf 15235342531) (lf 3293455) (lf 105565330604086)) (node (lf 18143888236565) (lf 14295916691) (lf 3359067) (lf 15033204832)) (node (lf 1351812) (lf 53332689952801) (lf 136348770959400) (lf 1044926382142717990))) (node (node (node (lf 1597587) (lf 8560081971703559094304) (lf 1597587) (lf 1597587)) (lf 9076653869361651826838) (lf 8523817079) (lf 85768618475548)) (node (lf 2214731789) (lf 12027736546106338197510) (lf 3211559) (lf 14227767354)) (node (lf 6375612447) (lf 2023647) (lf 3342703) (lf 936825697434468364)) (node (lf 95668988559498) (lf 1603338648727093284) (lf 475147) (lf 122058139828318))) (node (node (node (lf 188423) (lf 909828290939273254) (lf 188423) (lf 188423)) (lf 96111964126363120197550110) (lf 206716307161192) (lf 6711361576)) (node (lf 1812127763) (lf 6376005711) (lf 3522869) (lf 6711509064)) (node (lf 53330676293661) (lf 122610245066955) (lf 3441021) (lf 101165137199126)) (node (lf 11879702695) (lf 9076870068535266394310) (lf 119856096297036) (lf 5903624713299868942348))) (node (node (lf 614411) (lf 106115288670369) (lf 140204243140798) (lf 15435874344)) (node (lf 116558232961156) (lf 1712209) (lf 3260743) (lf 1117012562409111628)) (node (lf 2617548835) (lf 6241755165) (lf 819740903416971292) (lf 765702105733611556)) (node (lf 105564995960976) (lf 16644907238) (lf 819211) (lf 6051252709085342334988)))) (node (node (node (node (lf 548899) (lf 828747003898052630) (lf 548899) (lf 548899)) (lf 101717107957911) (lf 1007699) (lf 14227767320)) (node (lf 1695889) (lf 55530505183301) (lf 3326231) (lf 12214435894)) (node (lf 10478164982626875818004) (lf 1531274456545771588) (lf 3318163) (lf 17046683748)) (node (lf 88859811120685952352403462) (lf 15101321425) (lf 1138732) (lf 882798994580340778))) (node (node (node (lf 2483134469) (lf 828759099465662500) (lf 2483134469) (lf 2483134469)) (lf 136352328261814) (lf 17114800375) (lf 123155772080156)) (node (lf 5436088337) (lf 57729796874311) (lf 3326247) (lf 819258)) (node (lf 4228112407) (lf 2023575) (lf 3252619) (lf 738671711876317204)) (node (lf 26941055082509) (lf 57731273252903) (lf 105562445217856) (lf 891820487486259268))) (node (node (node (lf 1237127) (lf 1071957877524906022) (lf 1237127) (lf 1237127)) (lf 140200686117023) (lf 136905708339384) (lf 119852807847976)) (node (lf 10403111059) (lf 6375989319) (lf 3391803) (lf 119853479051336)) (node (lf 106113677910173) (lf 122060489179290) (lf 3359103) (lf 1044917586049695766)) (node (lf 12819226795) (lf 1908841) (lf 1138764) (lf 6493920523659648335884))) (node (node (lf 1663115) (lf 106115221553312) (lf 3449251) (lf 589868)) (node (lf 819742003734659206) (lf 12396576851988690042896) (lf 3195211) (lf 819276)) (node (lf 11476967587) (lf 105785658228184424664121374) (lf 1008892087766876188) (lf 891802895300214820)) (node (lf 483379) (lf 16040681643) (lf 15436177510) (lf 8560081960708442816524)))) (node (node (node (node (lf 1335429) (lf 828750302701420570) (lf 1335429) (lf 1335429)) (lf 105015642841255) (lf 13651140118577370775602) (lf 16643981336)) (node (lf 1302663) (lf 116561454579844) (lf 3244315) (lf 126456051843126)) (node (lf 720662262378037388) (lf 14295916741) (lf 3514795) (lf 127555697860712)) (node (lf 1035927981531652230) (lf 6913040483) (lf 981884783653765174) (lf 891809492369981488))) (node (node (node (lf 11074084997) (lf 8560172045895129923620) (lf 11074084997) (lf 11074084997)) (lf 11585104751532957909034) (lf 17114783975) (lf 116553870049320)) (node (lf 11879456909) (lf 12175256455500754599946) (lf 3244337) (lf 1144019866924679232)) (node (lf 12819112095) (lf 1843413) (lf 3449251) (lf 855765302188163092)) (node (lf 3288719399) (lf 131407277777095) (lf 119856096297032) (lf 1071964472581406788))) (node (node (node (lf 79174032212100) (lf 909834889216999492) (lf 79174032212100) (lf 79174032212100)) (lf 1144019320927797406) (lf 25502367836) (lf 116554944118824)) (node (lf 1946361877) (lf 14966989007) (lf 3350935) (lf 1144037459110920264)) (node (lf 123708011454609) (lf 6241869909) (lf 100064886702104) (lf 891797397742075930)) (node (lf 16040583343) (lf 66527500755017) (lf 1008926172627337306) (lf 7305577262904345001996))) (node (node (lf 81000833945388945089052676) (lf 5033746499) (lf 3178765) (lf 123152013983788)) (node (lf 50031738724379) (lf 123159329751184) (lf 3260753) (lf 123159530176596)) (node (lf 12013854883) (lf 140202833862875) (lf 105562444922920) (lf 792724803009511462)) (node (lf 20669939748) (lf 1648378493358686254) (lf 10469212184) (lf 5682272796012252938260)))) (node (node (node (node (lf 1597575) (lf 8560027928508030550048) (lf 1597575) (lf 1597575)) (lf 7010591510958326464662) (lf 1859763) (lf 1116978477548240924)) (node (lf 1695903) (lf 12027628456416746422278) (lf 3244321) (lf 139646433034298)) (node (lf 87971467526284) (lf 1827027) (lf 3506533) (lf 765688911594078220)) (node (lf 57727649128487) (lf 1603338648727339076) (lf 119856096297018) (lf 107764488667204))) (node (node (node (lf 11074183301) (lf 828759099599880230) (lf 11074183301) (lf 11074183301)) (lf 35738356244535) (lf 16577781943) (lf 100059450884136)) (node (lf 11879587985) (lf 44535388872717) (lf 3391797) (lf 12885721152)) (node (lf 14966841503) (lf 16644833492) (lf 3219847) (lf 999880490264281108)) (node (lf 4228243499) (lf 131407143526599) (lf 126453166161992) (lf 1044949471886901328))) (node (node (node (lf 9664798852) (lf 8560226106682844512324) (lf 9664798852) (lf 9664798852)) (lf 175926223028256) (lf 14093884496544902398014) (lf 123152013983784)) (node (lf 117108525670547) (lf 16040714443) (lf 3547567) (lf 16643981384)) (node (lf 8265006124671624773776) (lf 6510321741) (lf 116557561364504) (lf 936836692550746144)) (node (lf 11215908654132681310224) (lf 57731139051561) (lf 15033491552) (lf 8559955859918876213260))) (node (node (lf 702640716170477700) (lf 13624713411) (lf 3162383) (lf 17046683692)) (node (lf 8043492070650799079562) (lf 1728595) (lf 3391829) (lf 139652204838996)) (node (lf 6778363941) (lf 17114587343) (lf 126453166161960) (lf 891803994811842598)) (node (lf 1499191) (lf 140203773452495) (lf 105557411594264) (lf 6051252713483388846100))))) (node (node (node (node (node (lf 548875) (lf 882806691967041556) (lf 548875) (lf 548875)) (lf 11437512784544503578646) (lf 974931) (lf 589848)) (node (lf 1187975) (lf 14161633475) (lf 3326223) (lf 100062269603894)) (node (lf 18143888236557) (lf 1794259) (lf 3162463) (lf 136354475212896)) (node (lf 56628540153895) (lf 1585320401457348688) (lf 139647305891880) (lf 1071947979906990118))) (node (node (node (lf 1597603) (lf 936849888300892192) (lf 1597603) (lf 1597603)) (lf 9076653868811560468630) (lf 8121147495) (lf 1116978477548535836)) (node (lf 3288473613) (lf 1035941177349128326) (lf 3227943) (lf 14630469690)) (node (lf 2080595991) (lf 1826967) (lf 3482023) (lf 675621317093015572)) (node (lf 26941055131685) (lf 1892455) (lf 1138746) (lf 127555697967208))) (node (node (node (lf 319495) (lf 936849888703545382) (lf 319495) (lf 319495)) (lf 96114251522628260181950494) (lf 25233924214) (lf 475176)) (node (lf 10403094675) (lf 7449747535) (lf 3359031) (lf 622664)) (node (lf 53330676293657) (lf 122610245001371) (lf 3473789) (lf 882787999464062998)) (node (lf 12819243183) (lf 9076870068535266394278) (lf 123154631229516) (lf 6051198665889813790732))) (node (node (lf 1155211) (lf 106115624272048) (lf 3252619) (lf 16643981352)) (node (lf 116558702747780) (lf 53331750412361) (lf 3293511) (lf 123152013983820)) (node (lf 2885984291) (lf 1826911) (lf 85771235573788) (lf 792723703497883684)) (node (lf 12886352016) (lf 2031849) (lf 1138788) (lf 8560027917512914272268)))) (node (node (node (node (lf 1106053) (lf 828753600967917590) (lf 1106053) (lf 1106053)) (lf 105015777091751) (lf 811091) (lf 15033171992)) (node (lf 1302667) (lf 55531042054213) (lf 3408153) (lf 116560447045686)) (node (lf 10478164982626875768844) (lf 1531274456545771540) (lf 3342687) (lf 136354877866086)) (node (lf 819750800901554310) (lf 15101321377) (lf 100064886734902) (lf 891806193835098154))) (node (node (node (lf 4630618117) (lf 8560081973902582349860) (lf 4630618117) (lf 4630618117)) (lf 16644513974) (lf 16712130791) (lf 10469802012)) (node (lf 5436219409) (lf 57729796874309) (lf 3195179) (lf 16643981370)) (node (lf 6375596055) (lf 14161600663) (lf 3375481) (lf 747678911131074580)) (node (lf 1351104630041640972) (lf 61029808136231) (lf 1035933476740448320) (lf 909834885995774020))) (node (node (node (lf 1368199) (lf 8560081977201117233194) (lf 1368199) (lf 1368199)) (lf 140200551833759) (lf 1040507) (lf 123151745384488)) (node (lf 12013723795) (lf 7449731143) (lf 3522875) (lf 14630469704)) (node (lf 123708011454623) (lf 120410617757850) (lf 3383707) (lf 738675010411200538)) (node (lf 16040452267) (lf 66527500755045) (lf 981901276328181844) (lf 828743704692031500))) (node (node (lf 42334217707533) (lf 1597507) (lf 3514795) (lf 139646433034284)) (node (lf 18143619768341) (lf 12396644407632502292496) (lf 3178833) (lf 15435874380)) (node (lf 12013838499) (lf 12913288357932668928030) (lf 10470121500) (lf 936838891574001700)) (node (lf 3959873587) (lf 130857051963562) (lf 1117019160754192486) (lf 882806691430170636)))) (node (node (node (node (lf 1597573) (lf 828753601236353050) (lf 1597573) (lf 1597573)) (lf 105015642841239) (lf 2023651) (lf 17046683672)) (node (lf 1433735) (lf 13222035588) (lf 3440925) (lf 136351656640566)) (node (lf 87971467575444) (lf 14295916693) (lf 3391845) (lf 666609719791747084)) (node (lf 8486322024707295297670) (lf 1892579) (lf 1008906381418037302) (lf 936845488643768368))) (node (node (node (lf 13221568645) (lf 8560181053094384680996) (lf 13221568645) (lf 13221568645)) (lf 11585104751532957909018) (lf 2089207) (lf 123151745122344)) (node (lf 10805715081) (lf 981897982089117834) (lf 3309873) (lf 105559827775552)) (node (lf 14966595743) (lf 2040021) (lf 3506553) (lf 882786899952435220)) (node (lf 4228259887) (lf 131407277777063) (lf 123154362794056) (lf 936857583271673926))) (node (node (node (lf 79174032212100) (lf 936856486981271620) (lf 79174032212100) (lf 79174032212100)) (lf 1581121) (lf 2089087) (lf 14227767336)) (node (lf 46731190542357) (lf 16040730831) (lf 3408193) (lf 819272)) (node (lf 864779649745649808) (lf 6241869901) (lf 9328607256) (lf 101165808287776)) (node (lf 35737416622125) (lf 66527500754985) (lf 14630871130) (lf 7453151215494289850380))) (node (node (lf 81000834017446539126980612) (lf 5570617411) (lf 3195149) (lf 819244)) (node (lf 85231410240267290920763402) (lf 14027440272) (lf 3293521) (lf 14227898452)) (node (lf 15235080355) (lf 17114603743) (lf 9060286504) (lf 101166210940966)) (node (lf 20669939732) (lf 17114718439) (lf 2953117720) (lf 6051225691885624573972)))) (node (node (node (node (lf 1204363) (lf 6494001599448057430048) (lf 1204363) (lf 1204363)) (lf 9076653869361651925158) (lf 1728691) (lf 85768618213404)) (node (lf 1695919) (lf 98531217785703672605851654) (lf 3277089) (lf 6711509050)) (node (lf 2214846491) (lf 1728711) (lf 3539301) (lf 792710509358350348)) (node (lf 57727649128485) (lf 1603338648727339044) (lf 123154631229498) (lf 108864000294982))) (node (node (node (lf 13221666949) (lf 855785095410728998) (lf 13221666949) (lf 13221666949)) (lf 69823350956091) (lf 2023607) (lf 100060390408232)) (node (lf 14027071633) (lf 1695823) (lf 3424565) (lf 136352327729216)) (node (lf 1318945) (lf 1794139) (lf 3375485) (lf 1044916486538067988)) (node (lf 4228243495) (lf 131407143526567) (lf 1105992) (lf 1071971069651173456))) (node (node (lf 106507) (lf 175926222913568) (lf 140203773386943) (lf 15033172008)) (node (lf 85771907383428) (lf 14966972615) (lf 3162439) (lf 17046683720)) (node (lf 1008911880453079184) (lf 6510321693) (lf 119856096296984) (lf 999887087334047776)) (node (lf 105564995960976) (lf 66527500509225) (lf 15033524320) (lf 8781316788803793485836))) (node (node (lf 79174300680324) (lf 14161584323) (lf 3211535) (lf 100060390441014)) (node (lf 981871590655615114) (lf 6107603027) (lf 3424597) (lf 123159932829786)) (node (lf 11074289796) (lf 17114587295) (lf 327687) (lf 909818393321357350)) (node (lf 30239992635415) (lf 140203773452463) (lf 6711246872) (lf 828750302298767380))))))
set_option maxRecDepth 524288 in
private def p13596 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7c04780ec91a7024404281e29183230418648d1839605cc0c848cf82d60642466c0bd026e02821eac3d5079e1b5a22ec45d0a5d232e15d82b90fa52296452885e91930b8423048c786460a1423083bd054d00f601e80e4918b144c2a241cd80d607340504889808a222204fc0410051014e04f808d00a6064214dc2d90535230e19a829483cf02d403f41e183ce022c0f040e785f61362071c0e70026038a14dc283054d0a4e149801705352306280854486d30da41a98388917f10fc11048a7884a111a299c533061e101c223425d914e097211cc1ed047122f645284469137073444d48bb808e139c27184ab090200140c548b980ca0b2c23e40b380ce02cc05042478466091a099c03d030503360668132916b02e402e4373860e0dcc1a4454783c6027c17b42d585aa151a07bc063037a03da457c0b900b522b6162847c912f10dc1bb8464911709c414e488784fe0a62440c18b001a0a7a431c3970791153e15e80748a9b039401282948a97004c02c4549804e060a12dc4d704b50f961d383e4854312b427482a08a8f0e3417c4543831207f444b82508a8309c414f453b886e1182140c127018a03a213fc28104fe1082268c43706ee1182019c03300b103ae25483b901d512be22583e4844b12bc268421d843a106411245358256222a0c2c0470309132e21484ca876701441d944a7808e129a0d0c0630341149e16288ac8a4b06dc457452385a222d2290c1bf117111ce227847280af014402b41a38376068a28cc4530a99116e227845a868711441a14189808e062203bc05f00ed03e603080f885430124150429f80920a7a039c05f00e50ace03282b2853b012414e42a580920a92151c04905450636023818c8317011c0c540eb808a03aa158c065056101d602f807480f3017c03c42b580ca0ad211ac453046908e62298238846f114c11b45158a6a1462275c5430a8111f629d847c89bb14ec27544cf89ba133a262c4dd0989126626e84988a27145428945018a2a140228dc5270a3510562a7841489ab1354292450f89aa143a27cc4d509f1143628685228a171484285449f8a42127a22ac54b08a915162a484548a83150422a453d8a8e1152294c54508a9105629484148a5b011c29e41a580d6069215bc06d056d01fe033807e831f013c0c74197809e065a0c9c04f032506460278190832b013c0ca450780d6218a153c051054d03b602680ec80b7012c02d40fd80d203f207dc06901f5134e01b850680fb019c03e4133809a04cc076438f826e0e3c0ac40bf817e0be2241c307069d09160df8047025209142418880894f06fc09482331102091c241c4a70a5a134a041c08309061484285836a90e300d443840318062012c443405380360054029405d806e017229ec1bb110113b629e84ec838701ac0e180a089bf137c29d84ef05e1071602781c5014122e60948061018a080423348b787060dba243c487010522d622c837091670c6419e48b18112026c0f1486b870a21aa23ec47d010506160c2818a845b112c116452b8a8614ac20a424584660912457c25903b922b61c282f0911b027c17c44e989aa13a2130c26103c911fe446808282ff05b40bf40f78466020c23f80f690d7020c178886b08f9068611981a0915708fc12d44cd8a861332454c0bd03c911ee27c84d508f5229e29984d888d711ac27c4445888a229622a85310a861502451c425088914ce29a8532890b121404144fd8a8613f2450c0ef03ed227e0f681f6913b07b40fa489b827209522a6c1ef048608da03dc0b300f511762a7854d08b9132e0f682370996153c297844491070b5c050413b809a04ec4414899806a016244bc25703b9225629684a681d301140744467808a119a432c54f099511de29e847683b721fc0ed44b7882a1154432852888e711cc22e41a380c6011c0b484b70346224e25284af8a7a12ba448c15304d9223e02384b6911b11f429d847488d7020c23584868903120404144e38a5a138a25bc1690315122601a886e88d314b4244446781061204233848901d5044e23484b680f7019c089807a9117011444544938a76137a23fc4930a7a11fa07fc06901fd222e062888981061204233848901d1221e05880528917122c29084a8910b083c12a4563820e158a255c4690955220e10880ec830b12ac0418469090906060c08015030922060b4818890ff020c259853b08f901ee01c807a8a7f0224045825480ab00dc02a44738a9a11cc29f8454899302e40f1410180d2040222dc42508b511c623884c890fb05d40bb842088bb109422e487b8a6212f62a184bc88db14cc23684d904b521e60a3825c898f153c263445d889e117225fc4bf04ba11b426c487783ee05c622a8171097d13fe29a84fe892310b4231446f88de1242282c54f0a09125e24b82fb8a6a12fa0d2c1cd03490bce179808d05f50166025805890d30a0c43444a383b6128c29d84b290eb014421d82a68773148424543b3854e0ecc1dc842090e7024c04c802882e314d42a2416f82de05c42104507816e21ba0b0c53b0a0d056e0b0808902b521c602580b900ad21be025805690db02f413281e490d714ec277486980da0b6415b486780960b4c1534055809602ec02a48658a9e14fa431c17303492186222839f0a62145e2a1851688b7111422d852f0a9e153242fc429088d) (q (ReplayFast.packedGroup 6 0xf9c3de45c3868e04022ddc095010e057a2dcc1210f8116de131815e8b630ba42e5455f84ea0ac22acc5310aa712f40fa454582f6227200dc5530abe112c00d83370a8a012c00e800f05520a643ce401b812a006c043815f0abe112c02585590ead157e00d85530ac20cdc2af45ab80a2012c2d8455f812a021c0af80510096006400780e50abe16ac2da80ef0b631cfc15687388abf006400780e5012a021c0af85590b6203642af45b580a20134025874d055a1d222d5c05100961d84156875a8af710b4226401b8ac2154c028804b0036112c19b857b0aee169c154879e8b4f012c3ce459780a2012c39c82a90e6d15ae025856a8af7006400780e5009616c406c87328aef007400782988acb10cc114844c8037154c0258019001e15dc2ca8597055a006c19b80e50aca15ea00dc04d0b2e012c156874d05521ecc0278785003a003c00d818305321dc418c81990e7e1e6407782650ec1165e028804f0096003c00d877d0f76165c2cec19b0b33060c3b645978096014400c800f066e03942bd80d90e711656218844c8aef006400783370b62039406c85770096003c00d85bb030605ec396459381b20c4a2c7c4c103e915ae2b58733009a012c2c6c0ef0e8915ae025875681d703ac0c645558032003c07245538a66154c22585550ad515be0cc87988ab316dc2ac81470b5515ae2bb80510096007400787b70f7a0aac3d88567866e0a622b2c0d90e7d1556007801b030615522afc04b0e55155602585550ede013c025819b0f01155602587bc8aa7012c3d1454580a2012c3cf45338132021c17c450582ca13ee0e0818a89ab00dc02c44d190e60a9a267c2e1054d12661cb83ee890709f415b44238872118a201c87d031d0fae022812f09090dce26a83f48687109c203840306860ddc19a86f90db60dcc377437787ee13421b9c28b11810d0e2138429066a12642418423060e0ddc268837307d60fdc1a143eb89a2225c211821707d6108224cc49906ae0d5437044998de60d84371448389a20fdc34a4473809e064401080a088a310d42304387887e10821bac41103f10d8e203840911cd0d3621c824908c90d0e183834905360cca08dc42f0899035e2d3811b0672035c2f9411b81ae17cc06f8093010a019c011801106c60cdc24182f5052a046c2e885b90baa171c1aa82ff05160c343f784fb0a0a0d0c15d88568237037c1b18375066e008c00882950126021417a848308a60e1c228811b069a1712228c5b5069b0bfc1a643878b66173c2e182e906a623141c3434d86b6019c034834d0a8a04fc280811501a60c3a1bac3370ade037c0478085003e0044241815901c2237c3fd436381be10c4226836706c611841fb83e286c7037c048808f010a09540f18266869f0244010818e869b23141c4411b85d20a2c42b40d78b32235406f80d702360d342b7856701220084034835901ea07bc229880d08aa133c11b8201031e205a1a6c58d01ae046c2b78453069a17441b185d908aa13141a7434d8b1a035c06f811b0ade01b4033806908a2170c03883650fc603d42e78375069a11cc2e944518b1a035c08d856f0b9a0d8c22984550932037c048808f00ce01a403887e301ea175c1ba825504d204fc2af810e823714cc2ef40d781ae154c08d8450869f05f444e411b869e114c08d856b06a6229208dc06700d2046c069858f10bd11462a9845106b60d4c24185ce8aa70e0c2a9856481af037c06b859d0b260d3c2ca80f502060e0c047808500d2165c2aa459d86be114622988a481af0d7c22988a508a2035c2aa459782b2050c40a458f8a6212f444f453983ee131429c84468983146c260456d83d603540fb455783d607da299c06700d214ca2a9c4530b2e154c44f8451098a155c2c9455f89760d3c06a855e8ad31ff408387c688b7090c22d417182e2227206fc0df045d159e1a785d68abb14c425e889c86eb01b40348375069914ce0a9811888a30d6c2a285290a0214ca06fc0df11c2054c2ae88e102a6019c0348567069e046c06981eb03ee13142eb845108aa0d5c1a985c68acf019c00f801100d2159a2aec067003e0044034858f0b2e07b42a981f7098a15742b3c0e5023515762298557869e23a42ca455380ce01a4069811a81bf0cdc06f434f80da01a41a740df8976037c2c785550aca164c0f681f706c6130c2378501061e01b417f859506e623b42cb44bb8976035406d855c8977154c06c856881bf01b406f84bb06c60d541ad856b06e615b206fc01f0022037c04780850ad2155c19c81588aaf1574042801110de1cac0a183390ba112ee00f801101be0244010818f010a21bc46a808f0976159c0f781f709861404397872704021cd4187825505fe23742b544bb897607ac0fb84c308de14042ab806d06e616742cfc2ff061d155e2ab88ed0b3d12ee00f801101be0244010818f010a21bc46a808f00d2120c25d833902b21fd407a87288feb23ac2ea44bb83de01a42af81f701ea12ec3fa87f910ca080411b48ed828603c2475c1430e5523a61a9845491cf0c3c472c1f711c7131428148e180ce01a408c434f86060d3a1d8c3b10841237e07a85d688e311c422148dd80da01a4183837b06a1236e1ed858291b311c410347fb80ce01a440a87e302161fea238c4710a71235e0f6887688e70d9c1218472890701b4034848291ab) (ReplayFast.packedGroup 6 0xbaa00ec41d0039163e1be846089ff0a4414786c686af193c1ab865887170364294887709fe0e2a2c5c289074515de0e98402840707ac101400f801e16fa184c309084115ae17486ca8407036447282028ac31bd41b086e88ab30d74370455786ce11922aac6c106ba1b222a9c6eb05161b522a8c1eb085208122a7c15104d514ce0bc84b08a4f228c292c8610a6210442a944098812163a291c17d02f618da290c17d02f618ea28fc1790cb9141e283835d06be1892283c6e706ca18aa236c46d088512de28684e6861f03641874399873212da186c28f06190bd606c82f489f7239418944cf82f618d224ec17d093a217a265c42d08c112c60f581f486c7147428f84c50a0212c40fc42f586c60bd2258c413062112760f58558891b10bc1e54087889e021a211c43708410096012801701c90e4e0f581f8871f114c46b438d913e21ec45142f5888e14c425e84fd05e90e2e209830e83ff13ac294853105f607fc2214381900a200c0cc88008677140c2628556862f113c275853111450bde216846485eb0c3c20981f685cf0ca446340f7825203da172c453099500660558018856302bc0ee4247837a091a03bc02d00ed02a6054854e834306f40d04279815a149a130c0ab0a4904c60988522822305d408840958582025203dc02b00f5015e05c80568473072c28341af8bca017c031858b02fa06bc25888650b4a0184031823882b305ac0c741578492108a0a4c43708c50446105819281d310741e440a585c604f422f83808133184c30482910c19025e181834a812b09cc15c82b080a30ed4267404d816e016a021c04302f205ec30f40438c3205f430d401d88760f1200dc3af09f500660858050801f0bdc026800f00961d2c00e804f0b69003e007804300961584077801b00320e441c683930ebd006600c80430ac203bc0078261003a0f9c025844b012e0b942cf809505561d6200dc0d300360a5419e409580961ef42cf8760810f23141c5407d868e03f2027c44b07cd0076007804b0086034c00e856b0032169c154859f0f450076025804f0f460064154879d001f00740078296809f012c0268745009e1ddc00c807d0f3a09c4043848d0b3e1d5c090853307060e342e587a4810f167c0258043009a1d140618757024203a203ec099010e007400782f480e7048406180e880a306b4039401980a2012c021879f00321d6c04a85c50706012c028804d0e92048406180ef01d211a424e8087001e02b40a48103021601f4391409580960144026874900861e7c00c875b0242030c07780e908d2127429987b7015a16c40a4810302161c8c043800f00f901ee08580a500e90066028804b009a1d24061807b003214cc3db40198b76012c028804d0e92098c3d5812d009e1df41328795036a080400c80af012a119c290805f0eaa0444391409585ce177203dc39100f600640a982308033013c028804b0efa01343a48095010e00641c7815702b21ee4132826307221e543d587b7015e0b14290827880f7112c19d857704c1010e04c808700860be403d429586020c6a03dc29500a2012c03d83158f3e1e7415487a280f70a5403d826180a2012c0f4c0970f5a1edc15787ba812f15543d982a90f7901ee0f48367009a0a542a8804300a2112c18a4043852a07a404b8051009a012c021838304c216ac2e683170f5a1d6c3a48739072204bc3db807b058a1c8c02f80a9057a21b43ca81b508d50c5e02583170eb20e442aa833907ce1eca18bc04b0b2e0e4439582ab062e1d821c9c3670725165e13882a9059a0e0c04c80970096010c2a885970eba04bc03d872510da1e5c2e784e90a1e0a941b783a7075e115c2e345cf80be06d405384868b9b16ac14a805100961e7c3ce875705520e443d145cb809601443cf82cd0132025c274850f054a0dbc1d383af08ae10043d445c585ee1eda2d5c1e906ce04fc1c94597809a012c3a382a90e95155615685ca8aa3012c2cb873a87270bdc1c94261809e012c130872e80ef06b403b431786ce12bc028804d08760ccc18b8554862b0cf418b8333087612ba14ac3150096007400782950632026404385ab0e760bd646182f4862b003c00e855108960a5418a81e906ce01440268333087e08ba235c46b05dd16de0b281888b3f0e4429945518096154418c87328aa3012c2aa873288bb110c43d81f6882b05a40c243e58376223a17bc099010e0bda1d8c45d114509e607d875484ef09443d5420386aa167a0f4c1e90406098619a8554840717142ee41ff881207da0f4c1e900a2012c39c41e983d20ce400d41e980961cf42e2804b063a0c940f48335071a1cec2bb859683d3012c39985e10a661cec2d582c3055a07fc10183e50aa207a42ed4203812a021c02580ad015e1cac398826502bd07fe026804b0e4e0254043812d02421cd42db872a83d3012c39982610e26013c397804d0e4e010c0ff82030e8207a41d842618096013c3978097010e06fc0da873504c21cc2101c48109c60a94005827904ee119c101841483ff0ebc0e0848109c60a94005827904ee119c10181ff082b110c20a852e8b8b012c1c185b10b8a14cc39d43b989ca138c1dc8481000603a22e2c3830b62026404380510096171417c87b68b970aac3d845c58132021c17c85c48adf15bc3c245c788021efa2e2c04b0b62006c45987b10556))) (q (ReplayFast.packedGroup 6 0x1f6a0c2c3ab033a06d40c28005031606961b984ac830b06d40c2816302d206943e541a18f820cc43ed419786621f020c1c1b907520ab416184b70545057627182a281f30c9c3ed40e5875e09c416782a481c30ca418f842081bf005c15340d18572173a005c8890772002c14e406f8f4e1ddc0cd87688047034407d40218ade008c01080230ecd01a612085aa804715bc0cf819b0ee900860ce8762803f179c46d85f300de008c00f8011004213440cb808501c2004404780df02be019c0348115003e0cdc07240e1866e037c042809103ca037c0cb8011003e038425d8085011e0574010818300220214437806700d21ca439580f90ac61c5a06fc3cd0aca037c08d4197867217ca0b3c249112d01b6036806b093104a62b487f682131f9440981090ff9049e27185cc81f3019c035859901f21c640d3871e81f306a40d5876681ef024404780d704a103a620c80e8818b1f1c1cd87d280df01bc042801110dd01be062806f04ee077c07b85e507520eb422b81fd0122019c008806b004201a41e6857b0322060c3b187730ea21c6c3c38167035603e43bc8129044a068207cc4570422117c3a183710f0503de048801100d6008403483cd0bc617bc2d185650b5e06442be818302f622743a787650ec612f4119819d04b5031603782770122023c1e680c50bde17c42d1856504a616bc11f8091002200840c8857d03061de40cd876a818b01bc13b81df079a0eb406283d30b0a024404780210aca094c0c885870ae615d43bc40c58122023c01085e90bd616842b282530b5a08fc0c8877880df09dc0ef80f900de0eb42f781270122024c200406f8122024c20080910042065c036877f0592019c38d80690ea201ac3b98049011e1e1c1d485890b920954062807100de03dc3bc40f9812200840cb80f905321e1c1d485ec85330eb42f78127875a01b4011801100d60cdc2de829905561e343d787b503760b2413a852481f303e41d6834f0bc503e60488021032e03e409385ee869f16f41ee857c824f008c00883370b7a0a64155877a818b01a43a8808f003e0314076874281f30244010819701f223543a140f9812200840cb845706e21e0c22f806b0ee601a43a887790466049c06280f9004600441a783d1055617a42b3877a869f17042c883370ab6080c2d940f980da1dfc13a82c900d21d44011801101f20d3c24a437180d21d44093806d0efe09d4164802300220d041b88509069f138c14e82ab052e1dea13bc091011e0f141a78277087a095213bc3cd078a218c1a78277079a11342f9434f878a0d3c2f9442f89c60a7a1a7c3cd0b3610bc1a788628b370f342b2861f0b5215d42d0857307ba166a2bac0110042060c0358069047e16b42ce85748b530044010818300d601a42f585a90b0e16760bd859c8c3f0044010818300d6019c390878b0ed606ac2b8876b012202140cf81e50f2516763a782330ec90f161e683c48b331c743b281ad0f110f1621a83970789077e2ce81df0be509de048808f1109077e1e6842f089a004401083cd04ee15940c1876d00ce1c8c035878f0356077c2b8819f0f2909de1d380df012200840c7877d00221664035878f033609dc44983e484ef01ac3c7816900d21d5403387230122023c0d581a104ed16762ce85e707a6160a2f2c5e907a616122cec57d0122004401081910b3a1df22a4c3db0bc9148e1bd853a8a3f01042a482988823148c28f867483eb10440fa425d885209722ebc0af0bad0f1e1f383c68a4f05ec293440582fa10121e2c3f707891866013818e8bcb05ec20245e187ee055a2e3c2e30b8d0ac621b837f08c9061e0c382b08adf15bc3b845df870a052a267c425099d128e12181ef0469029e0d680a7094517762ee883310a6066442545dd8bba067c0cd883c8bbb20b40ce88288bb7171423243d7802e21ba1e7c3cf0bb6199a1e7c3d70cc20f3c33243d787ae0f6c38445db8e160f4c387421387ba1c2a0b7c1950322084c43e413382de04ca0b9c173076e06422ecc1ef046d175e0dc887f048d175607787ce8ba702ec02d45d1806a060a0e5c1730396063a006c8bb053e001c00681848a4b0ea415284b7896e0fd2204c1d30329101629284050811149629284428b9f0b0417642b785b60ada1a4c37b0691173616482750539155e11d8556856307bc102401980560062123c1b9056104a6094824680e703bc0394077814e01da29ac0610a690ee602283b887ff10d41ff84628b97125c44f425d84ba110a2e3c1c911991716126824b014112fe0f6823f097d16fe1e084208aab054c08e43058aaa0d6c1b086c286070c0c1828100807b047408c80c700790c2621f83088b1b1d5c2c687328b4b04d42d2815e83bf021404881de870f0c1c1c340a9805e02a22ddc139020116d614382b6897f12fc0fa45b1884a236445341f1887a07c421045ab847e19fa2aec55d0ed1169e0bc889c8b4b022c04482528b3f0ab43cf41f183e2167a196c32d064210821a4c307069115762ae87908b3f07cc014456183a606422aec1990eed0c2e21f830b03e61082065c03f01c9032606480cb08411566046809d02bd149e2ae88a2887715841ad8558878f10ec1e344cf82fa149a1ecc3d907b6192a23dc17d099d0bbe23d82ee881310241cf458b82fa14a428ac51505f607ec0fa80d30822162c18d459788f6) (q (ReplayFast.packedGroup 6 0x15c3e682e100061f7400f804d0f8a012c15980a10362074c0e781d50f921f2c3e8819d02d200241d3818b008f225425a8260801301343e2801b0fbe07543e88123039e1f2c03180570f9a000c3ee81d30f92067402381b105e200243ec8261096a12cc44a847d0a5a0b1410081a08037000c3ee801b07521f541d587c9074e014c045840080a7000c3ee801b074e0ea43ea83ab0f920146437805301bd002605d8008803703ac00d87d500060faa00dc0030fba006c04682d305b21f643eb80510f9a21c402e87d31196031415786c480a3006c16c87d700ca01343e282df0fb6049416987d9070a0b0415f808d037201442bf846b00c301744654051811a000c13987dc8037000c3ee801b00a21f340ce819f0f921f1c0b585d080a3006c00187dd003e0acc05c81c506e21f2200dc0030fba007c159801b0f9201443e680b90389014600d87c902ea01343e282510fa2048c12c85d30fb20b1c3ec85810afe175a00dc0030fba007c1b9804d0f8a006c3ed812500c21f4404087cd05e20144130408180361f6c03087d108b201343e2812505a2000c3ee801f06e6012c15980b903861f2c1f2823309520b0428587d9116e0be2030c2d100061f7400f804d0f8a0acc0cb87cd038e096a00dc0030fba007c1b9804d0f8a006c0408123027a1f4200dc0030fba007c1b9804d0f8a006c3e682f100a209843e881e50309014602380030fba007c02583d3096a12cc44a88b9031614143eb81630f8e0a0c01a80288037000c3ee801f00960acc05c81c304b61f2c0e383e50fa212a4285801b040204c43e0401b87ca129427680b90036095c0f0401b87a60acc12287c302020cfc1a387d70596090415a400b809a1f141e982610fa204ec3e74005836a0b0c15683ad04ee13cc27188951101000e00187df000a1f54028801700b1001600187df115e1f340b985d30fb20b0402687c501f21f040908045058600142ea84d511321f4c3e382a9001612042718247034a03943e4400b80c615e43e581990f920edc4684005809a1f1407c87c10ba61f6416088af0f9a05cc1618121000a05dc0054005915e1f340b980f90f82174c3ec82c3009a1f1409082c1000e05dc1cd4003915e1f3400187d50ba61f640c187c9039a006a001c5d30fb20b1c1f888af0f9a05cc160804d0f8a03e43e081210f9e03ec3e4811100c6019403087cb0fae1f0c14d83a7000600143e8832303fa0f5a088c1df0ba61f6416082c701f21f0402288af0f9a05cc02687c50242121c287838508d604440e087d68223174c3ec84d5119503ee1dd827f022205d41428309032503e6075804d0f8a0f4c15980f9024a047c3ed87c306621f5409385c30fad03e607c832b058a03ec3e688b50fa6052c16087d5055209c426f829c82570b740e4825a81f70f4c15980fb0faa1f3c02d80ed00b20234197820d002e0eca07dc0fb0255052e02687c5070a03e207dc2c302e601343e282c1055209c419387db070a1f3c024804d0f8a0f4c159813b0fa20a7412c84e509c6127c240814b00c203ea0d2c2c3055215020c1c2c3115e016c02c82470f9a022c00a84e70372064428683ae80371f540c181a500361f1a0c1c1830fba08b425a84e3048f0b0c02d84d500b2022c3e98015055209c40c883a7053d08b602687c5048e098412b87d10f9e083c1164415809a1f1416182e30fb605dc1c28276819b1f543e481a50f8e03343ef801b0e2d0336066871681f703ec3e143f584f60142098c3d3056603b419881fd0fb6116409884a7067e0fd2200c17503210fd608087c2878b03041e243eb8fba22bc0c187cc87af114444d425183a209440c743d38a961c5a1e8c0bb06461f6416287da875f0e9c1fa4329856606743e6825b0e2d0b3e1df85be8533049414c41c1838221a202bc2e10566072412d801100ad08960da80ab024205940c584ab06461f6c16283eb04660ca20e0c33f06d503961d383ad095e1f7200dc7c902ca1f5400d84ad112a12ac27482cf03820ebc023804d0f8a039415287d3000e00dc1e887db0ba61f64160822509090f4602687c5024a1204051886e878b0724441439b87720a721b9c2b3036206e412d87cc86e3066c0ce87c710e21f32160c0ad05810ca603283290f950d3e154888a85670acc38b432987da1f5a178c0ab05831f1402687168567022402d4273833e12243e3418d858209cc15940eb8ba61f62004c3d710cd001609680450402000c2408467112a00240c6400380060014075421b8242048c3e0821b0fa10a66162886a84ff0eec02982a684b7012c05c80a081f7040c07d409f84fe027a11fc0af055213cc068412782ee049a112c1210449049e05680490582019445787cd02e6049c2408125024208943ed4173836206cc0da81b90f961f240b987de82ef0aa4095c4d50fa503360cc8165036a0b0c02480af011a0b8c16e87db0fae019406687c5024a120427185cd055208fa066c0650586012412d85cd09ce138c2558481031204bc09581fd0f8203343e1417582ee05d40704277815e0bc212dc2a90e2e134c3e94255859e0a8a128c20f0f9d0906139823f80ba1f4a119c0630829089619387c0839b06643e381a591321c5a0aec15d09e5065e0558125030904f609e87cb034a0f9209ec2df027a012c0e680b70f8a04840cb41e5859e0b443ea81df8646) (ReplayFast.packedGroup 6 0x1fe009807e807300e403f8118813f054408b4097843a087c19580e880d3227407388aa80c702d444840538dba04f4029809f00c61a6c34486df048601a41d8853106ce13342ec80f3012e03d2029c13d013e018c029869b01561b7c267866c8157018c36c86870486228c172838d076214dc07980d306ce144c08b8097027e054c36683690da1014e03180530dae01a4298852f097a1334263869b0d1210a40f785d9046a081c10281bb023e116c1d882d10d66097423688a1015614d208fc4050cdd03d631180f50d9d027e36e86cb0d36061c36b818b0252027c1ea83db048607bc21284470a7216c4298852f01b21334263811f0aa1027e0c38243084a228c1d885310a5e0d9c26684c70a32128c079834b05fa027c1ca80ff093a068c2a841298d36061c0c581ef0dae10940af81310d9e0bfc1aa812883171b5c34d818701fe18fa0c3c0630dbd04c636580630dbe1b3c1aa831680d3110c45184290d15014e034868300d2014c34c4069826208f4034868a80c7018c19b8185827a1b5c34d86dd089214c425e81838a8a192a0bfc37d014105de0bb82bb05721fba0bbc855057a1fc207bc24901ee05aa02ac1010231003e007805482eb003c0f84173801e176a0b5c00f0b8902ce00780b28143003c0504029801e00a20b4c37b09960fa41a4406382d2057c36583390da6018c30341698d961b5c0af8169060a1b7402e88c1080e22f20b4c15f0d8e1b741a183611179058e1bd834c82bf114c34d415d87ee11420acc8e30725052e3ab87a5070a1e8a094c3991181032e18c80ca8213109c2148640803b107420c841f079215dc00e41058252042408581050fc104f609e814587b21b5c1ef8660827b1b74109866682770d1416d85b480a3076433d402784fe0eec01380510116064204ec089013a0be209cc01b01b617d2098c0690d3904ae28884d7028e21e42ab8388821b0d6407a80d50b960432093c3e30899048e0df81bd107504863078605028a17d208fc5d9046a0a0424583e482270df446440c5872e0312088c35b061903fe1ed852681fb0b242af40fb8572063207cc2c3069d03ae13e829681cb07440ca40df8856061a068c13901fd033616b82f8814f066405340c587ee08e41f7403f863200fa052c0bd02bd015602a8464813f114c0f7852a81030b0c176406582fa145c25e81f5073d018e1ad838a80c30c0c08a405d89fe1b2c14686e080af10d41bc83fd08c1015613482670b8e118a01fc03f0a99014e11e82430d6900e608c8039022d012e06380fc806b05ec01a81fa808f145c25e8375073d00d626083a08037036406a86288017002c3f687e7034e1faa006c41d082e087a005c00b109e06ac417400b835a06a44154009815a22b2003c38506dd000e0018716800b21f40c8400380160e9c002800300ae1f32001c00500160e9c00487d500361f7c00187dd003e012c15980070fb20b5c02a80a10fa6074c0e782ab04e21f243e5819d05420f92003c00500160e9c00487d500361f7c00187dd003e012c15982c3055a011c0e980a105ba10543eb84f304ea10ba002c00b074e00243ea801b0fbe000c3ee801f00960f4c04580b901761f343ec82c3055a00143e483c1000e067c3e387cf006a05640b5820b00520b3c04f826f050e1f4c14f87d709c608fa003c00b00061f7405c87cd01761f6400487d5055a0b0c1d380070f82052c006400780061f7405c87cd01761f6400487d5055a0b0c00583a7000e00360ae8276800f002c00d87df000a1f241df80bb0fb202e43e680a3074e00243ea80030fba01343e28383070a1f6c00381b3036e1f2c3e881cb014a08541c3400782420ab41618049001a124c23e8007053d003609082ad058612cc0ee814707720a8a002c0090faa000c3ee80bb0fb20ab416180b90f9a028c046808b00160e9c00f804d0f8a0ca40da800d0009002e00487d500061f7400f804d0f8a002c3e483ad00a6022c04680a3017202ec19487cd0fb200140da82c3055a00360a585b90019014e00487d500061f7400587c9075a006c3ef801f009a1f1402582b3008e014c3e640478f92002400d87df00061f7400f804b0566067402380a105ae03343ec404780061f740ce80090faa0eb400d87df009a1f140e781d50f961f4402383e480af00243ea801b0fbe000c3ee801f009a1f1402582b300a70f140e4812b0fb202843eb82c105860ab417182750fb60a7c1c284e309e60184175400b80361f7c02687c503a610244688561119e086c3e580150f8e21bc03180090faa012400187dd014602e405d87cd0fb206cc0d3819f0586076a004c01b0fbe002c00487c902ea1582004c0030fba006c3ef80570f9a002444c87c7033e01343e2805309ee044c13087d109e6225404582f1056606d40b2854280a7002c00187dd00361f7c02b87cd001202ec3ec82f105c2014c153400b80061f7400d87df00ae1f3400480bb0fb20bc400f804b07a60e9c1e187c9036a067400584b50972225427c818b02c605943e380350052014e13d82830fa61f5c15780d08017014c3e5801b0fbe015c3e680030fba0f0c3e4819d074e002405d87d9009a1f1400587c100ba08943e3405d806a05fa029c01b0fbe015c3e680030fba0f0c3e4819d036a0e9c00482f1009a1f141f28895096a002c3e0812107a208ca004c01b0fbe)))) (q (q (ReplayFast.packedGroup 6 0x124421402f819e085c07640298eee012c01b884101621fa401780c7108e0af407c84e109da11dc014404b8646210a01bc4d50eed00a605887e9016e208403d88030146022403a80290206041c19f801f8096205a003c0c7108e028c00f884301f61fa40038841057a01f2003c777000e03ac01b8325064e088c443833700a501f604084f309c603e2014c0a3011201ec03a80fd00f9007e1918007818e211c4248007070a0212003c8490052210c07d87e9010a017c02480c7108e03ac00f8007018e211c16280eb0eee02e441e81b31076020c27984e30211001e4268095107a02f4410804901d6031c42380b504f213cc27780c902c20fcc00340c981d6138c12a40b59042017c063884701d6007a04ac05f0092031c42380eb0372007c042c82100ef02dc3bb40299092045c01488450eee02e441e81b90366043c4264029818e211c16280b509e213b423b8029008320f405c87768053031c42381b7037206cc41f884d107603ec3f482bb00ee20a40b68085108201043bb80b7005203544104085812a02a419f83410206034440b4029811a021413d8029054e21d41de80c8816b03ac063884701460bac15d87e9016a09dc41e4117808a04463f480fb81621dda041c0eb018e09dc4234045818e211c42482c501d6028c02f832b101e0114097847d010613bc19f82eb0576044203ec80300fa2112075c0c7108e0234042811701d6212c1578777108202e405880b7006e09ec191883d0fd22084153832b063e21241c28125101e011408c81b9109a0ef40ba80fa8233031c42382c500be028c235808305760cfc088c869108903ee0db883f07ee14fa075c117018e211c07583f5076a21043bb829b017202c44228177107a1fa4088847509ba03ea075c117109a0464424811d10820cac4078045025e1ddc0638847058e028c05c80b1107a1fa40dc805f08fe03aa08ec1191092031c42382c701461ddc05c80b1016e20f43f48821057a04441c282ee82330c8c08bc0c7108e1ddc42182a909aa2102075c03702220aec0758844822301dc44c8828818f02ec3bb407d8206041c40b80c700f9043e1f6883a821317341f6884481ab01ec40140ad815a0482033c35f01aa15b40a1806681ff07e41b184c3074603de280818c81eb0c5407340f38a42198c0bc867881cf061419c86d30d8e0d740af8455098a1a6c0c186d681cb0d6c06c812b01bf12f427e80de811f08a404740df83ee104c187406b80d61af200ec1d302de0b3c1db820b0039034e0da81990b6d029e0b28199014e06d40c440af80b60164044801301d902b60c3814302721aea052c7a10f4a0d043a9409b81c61ffa040c2a901010246048809b0bf9027e09a813705ed026e0ec860081230764302407f814a026c454406f8ab202fa035c66103b219da030c0610635019e24b810e80cb05f40bd85f680c71c1c1ae86f080ab0e74206851d0a020442023c0af0f45003e0c0800e8073113c294401f815a0a62007c0470072007c0ab8441039209240a280670872078c46988b1016a003c031805501220cf2031c04702c600e200fc0470072055c1fb8047028a019c01c82490a9e055c135814d08820f840d480118022007a01cc047028a019c01c844107f20fdc1fd806f047603dc032822f00c50196084806b0886117429880d3099a027c31c80f300ca08dc322406f88820fec03f81e302a208bc134403981be011c0a2806708820524125803900de08bc072844107c2018c38a81a302121112072c397034a0f1c30c82b680df14ec023406381ca0f8403784c90bb900e61268055045e018c01c406f87c201ba06fc523008d019e03380dd8a92036e202863880d707ac0f6863c80cf019c33085070d5a05ac0bc867680cf01ac322811f0c36114c03383350ca901ae023816706ee225c11d81170d5a1a4c384847101bd011e06d8047028a0462023c0db028a037426780470c6603fc3354047866a0514267804700d618da023c145114614c428b817b008e0e940698289052903760a288a30a62113c06d84cf0a92047206dc70d028a113c21288a30a6212f433b844501ba036c2d380e681bb0cd40a288a30a6212f406e83170b4e03d208ec6330c6a0d8427540dd8ca2037432a4119880a19f206ec361062d036e32e806b0ca101be072806e80ff08bc133403980fe00e2049c179105902461328119023a0374080407f8b7601fc02a403982a600e202ac15302520152047c2490872003a035c35d062d019e06d81fe80a30144333401f811e01ac0428091012611cc437801f00ce002c0108570831710e40c5822680e301c433d41ab8c3a194c038863a80a3014435f41a987f60fe4050403b8076079a0d1c1a306ad069e12583fe834b0e5c1fb80c5078d068e1a9835d0c99065e0cb8606834310dc1fc858e832f183c174860883270a4c18a40c18182151a074c0e90f4d064629e851b051e0e7420788c0831b103c188418b864e11920a0c17b096104e60a08186803704e400d860c82ff0dfc0bf41878c42051c316411382260b9a003c2c5000d05c60568170822710dc08940a7836a029a004c1250011001e092800682e304942ef416b88a605c2098c14906fa05aa094c1530aaa031c08c411f8c360d9432841178852109c34840f58d460d8434f40e98b3e1e8a073c6a906ba1a7a055c2f50bf5) (q (ReplayFast.packedGroup 6 0xac02b402180460082004c009008901060048040810300242d2407f801201fa038c0a3004101b617b802080d715ec01040678866008202ec0090d71015e00486b680ab0024129403b80121af201cc0090c0900be0048684805b00240f04019801208aa002c00509aa1e8a002c00b10ae02643d1802100621fcc02688270066135444c805b115e202c42b8831011621440598019015e0cac193847903fa10cc42c885b0642138c44a8271059a0a9406983a7000a000200dc02d0f4d005e004801b00a900260108339002e002430780390c250026010800b001208a40178503098a00ec34780d9113e1a0201dc049005e140c262853303d6005c01d80d900ae19da01dc049005e140c262800b02821bda017c017001600bc37b86f50073008402480090896002c17980a101620254149885c805f036405a4017801610ec3708609002e164c02e86ec802f008400482290d1a182400586e101b20cea004c02f0012002c07180390e6613542e9805b00b2201c405808d002e020c15388088073008401d803906721c1201ec083101100e601c800b0012006c071804902f613fc400851f100d00e60058009003600e201dc0210092046c1e68009001600bc01d803980721bda01dc00b070610ec01a86130c5e050c003403589fe00d201cc0090016038c0c0847b100100be005801b001300ec004802f0076054402d803c805f00e4017803b02a604fc005843b032e021a017c6170d6200ec0a9800b087600bc37e4039801600ec0a9843b0dea1aac0f680390c2203642a984fa807300ec0a9860f00161bd421d80d9113e0bec01c403d807a002c01d8153087604fc3d180070dea018e2b586e0807b00ec0a982f28077018c136803b001600f2031c26904da071c264826d01820084005829301ea0ce4191876902961042028c3390041010e02480510086041403180b10c5d018e41a8839010620da02ac15b015a026a029c147000f03640428006805b00841e685948043002c029806d06c20154017809080170cdc09e833700160f9c010400b866e0cd4035800b087e0c04016808100c6027c28a834d01221364038887904761192031c00b01020cd40358353016d00b6033844f066a00b4005830100c6162a05bc16b00a900861178020816b0d84015831281672044077882681630f7407340ab867e040200fc351003d02a6183801e814710c409340a1851a039a04fc37b003d025617480e68127064c073400b80161c2a010c00b00410246005861480c7002c031408180161482038c00b0d7d01b600586f080d7002c383406780161c4202ac00b0d5d014e00586fa805f03641c7402d801619ea011c4330899007e02a870300d614c425e86730092169c353401181760b52007c0bb0199002e00780228013002c0d3839702ba17841fb800900220c8c2464011818a04ec00f4009801e185400583f700da00b42f0800f0012054409f80110a46014a008c6970e0e18c4038806680130fdc0368008801702040058011079e003c010c181005d004604083e0801702041f08263029206041fd83f9010208bc1a6813701660f3c132800f002203cc0d487e7016e05440d5867b004223440054081885a020411481268103024404f83f901ae06a40aa80b70126098c22582f70646020419b8292812710b40934091885a12441318126811f06bc23340558e020cdc02a83390875015602a83390dfd0156073805507ba012202ac3370de6039c0c8828f08160152042c0d901bd020e15480e68103039c05f81e880fb0764024407b81b21bd2011c441004501e60d082a680a7014c3134077849e0ac203ac1e901cd01ce07480e680df0d242dd406b828a1122032c32d117d00260d0843702e600241fd817e8087104401481430085017e045888c80af0d840bd829101fd014e30586e5021a1a82028c05100a6207c0cf882280a7066c0cc882480a3206c40c819d103900d60bd81fb006a03dc261404b8aba012602580510091012e025866700a6195c21d80aa809717ec02584310cae014c32f80e50c92160c04780568097014c32b85fb01b219a421d844f0095015e3218657040605a432d40538672199c028c661028a036a025c87703da191a024c3370ccd01161c8806e808302442fd403781b205642c9402980ca00a2017c0f3106500b60aa814f034e015c050402b8516039a014c5ff02f217e2011c181004619dc1188028804704f406e80228053078403580930cc1008e0f08051030203cc118882c803f065421a8402801304c429d400180021dda003c48f01e1000602d81110052212403b8821018e211c1c282c501d6028c02f802305d613c427784f508ee127c003817100ea0004016800910521ddc438883d03ae01e2003c02b100601dc41080070112040c083801e8047031c42382bd00462102015c0c7108e00a4424807710420e1416280eb014600ac08580411082008c2cb80748047001c0638847011a0aec2418844800f00a4003841f067e0d2c0178103000e0224011402f810a031c423802910920b140038089070a049401b883f005e203c1b5850908d201cc40180330eed010615e8597015100de0148849018e211c07d87e9006e05c412c8040806f00a44248125018e211c1c2805f058a03ac051849b0942058427c836d05d6116415d884d108a0fb4091804508fa) (ReplayFast.packedGroup 4 0x600180008013007c0388021001200540068219072e019400a400d802a019c006832b079500260388017003e00840118009000a01fc00a821d03fa006c1dd80f5007e1ccc3c8879b008e06dc3d48745058e030c096808e80470054033822103e60874011858d0196006c1dd8056804700b4014402185e601c400b8021076a018a010c01f00e2008400a8067012d00860388017078601ca00fc023002a00840158081002e002c01b858d064e007c3994037832e0012015c071002e00fc07a831f007e03d41dd801500ce04cc025402380be027402a4017802e008c01884d500b60134019808900c1008e26a85d3006600140cb8053100e00ac01180370dd1018e005802e80af0bcc07a405380f60bcc00280d900c5000e00a81fd100a000c0538800803f052c03d4011814a007a007c011001e14ea017c2f30125005e0058016802b0124028802f00ae020c029800509aa00c4457805b1132016402680330116022400a8061031e065c03d838080a701440178052810701441794053830210443b4402f80a200bc005803788760bcc0028095032e014c370402f805e00dc005805c806f00e41ad8049007613fc0bd803680af002c02b4029830200a4020882c80af014400b402b8056025437a404b805a012a022c06d0412108a011c05d09fe))) (q (q (ReplayFast.packedGroup 3 0x27a006c001001e000c44c8059002622bc019804d006201dc0278051001a0054036831d0012004200ac001001a003c001889900b2004c4578033009a00c403b804f00a2083c008c0ab022a010a007c0010646044c070820900d90036000809f01520112004c001041e00740a4400580320002001c001009e01d2000c00b0526002c028800100ae0004001801502260c7c191800d061601b4141806f00210006000800300a2003c0028053032d000600180510012003c0028001006600f44034001800601ac44c88af006200cc013800080131ccc0128009001b000c0358079076a0c8c29d400980a200ba001c0510011) (ReplayFast.packedGroup 2 0xc02e843b0092001401d40038012051c028800b0876001c078846f09b6000a004c00b00a2012437a843b0e0a0016058803480030004002400380ba19c403e825e800300040058292800301441798001001e01dc027805100ce000c018804d006622bc02c88990026003420d841d0012062c10883330022)) (q (ReplayFast.packedGroup 1 0x12003c00300710016034860280070144005800301b2017403d8147000a1bdc005804900ba05ec25f86a4800b002c00180d900021bf2001c0510016) (ReplayFast.packedGroup 0 0x1c00080030c2e1804024804102f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13596 : (runProg 6 (evenMask 217) (s13596,get4 s13596 0) p13596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h56 h64 h76 h84 h90 h93 h100 h107 h108 h117 h118 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s13596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7085 u28 28),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1358,(R Z2876 u120 120),(R (R (R (R Z4781 u56 56) u76 76) u86 86) u120 120)⟩,⟨(R u7 Z315 7),(R u65 Z1695 65),Z3385,(R (R (R Z5428 u56 56) u93 93) u120 120)⟩,⟨(R Z651 u93 93),(R u121 (R u107 Z2112 107) 121),Z3713,(R (R (R Z5825 u56 56) u114 114) u120 120)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z2451,(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z6813 u4 4)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z7413 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1390,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4988 u56 56) u120 120)⟩,⟨(R u71 Z333 71),(R Z1789 u43 43),Z3475,(R (R Z5540 u93 93) u102 102)⟩,⟨(R u7 Z710 7),(R u108 (R u107 Z2219 107) 108),Z3823,(R Z6722 u4 4)⟩,⟨Z1044,(R Z2584 u58 58),(R (R Z4400 u93 93) u114 114),(R (R Z6842 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7589 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1560,Z3071,(R Z5097 u84 84)⟩,⟨(R u71 Z370 71),(R u7 Z1981 7),Z3568,(R (R Z5653 u100 100) u102 102)⟩,⟨Z770,Z2310,Z3874,(R Z6747 u4 4)⟩,⟨(R u7 Z1148 7),Z2657,(R Z4508 u100 100),Z6884⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1637,(R (R Z3258 u125 125) u128 128),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120)⟩,⟨(R Z488 u76 76),(R u71 Z2022 71),Z3644,(R (R (R Z5714 u56 56) u102 102) u120 120)⟩,⟨(R Z810 u76 76),(R u62 Z2365 62),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z6791 u4 4)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120),Z4666,Z6918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7130 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1368,(R u57 Z2941 57),(R (R (R (R Z4856 u56 56) u76 76) u102 102) u120 120)⟩,⟨(R u71 Z320 71),Z1712,Z3425,(R (R (R Z5451 u56 56) u100 100) u120 120)⟩,⟨Z657,(R u121 (R u107 Z2123 107) 121),Z3753,(R (R (R Z5854 u56 56) u114 114) u120 120)⟩,⟨Z938,(R (R Z2477 u44 44) u64 64),(R Z4236 u86 86),(R Z6818 u4 4)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7491 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1427,(R u57 Z3022 57),(R (R Z5018 u56 56) u120 120)⟩,⟨(R u7 Z338 7),Z1819,Z3503,(R (R Z5566 u93 93) u114 114)⟩,⟨(R u7 Z719 7),(R u108 (R u107 Z2223 107) 108),Z3833,(R Z6732 u4 4)⟩,⟨Z1079,Z2619,(R Z4420 u93 93),(R (R Z6847 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7594 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1586,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨(R u65 Z421 65),(R u7 Z1990 7),Z3579,(R Z5665 u100 100)⟩,⟨Z780,(R (R Z2342 u110 110) u125 125),Z3878,(R Z6757 u4 4)⟩,⟨(R u71 Z1165 71),Z2663,(R Z4536 u102 102),Z6888⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z1655 u94 94) u128 128),Z3326,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨(R Z515 u43 43),Z2041,Z3651,(R (R (R Z5735 u56 56) u102 102) u120 120)⟩,⟨(R u1 Z823 1),Z2404,Z4084,(R (R Z6796 u4 4) u28 28)⟩,⟨Z1235,(R u118 (R u117 Z2748 117) 118),(R Z4688 u114 114),(R Z6961 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7252 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1373,(R u57 Z2946 57),(R Z4888 u76 76)⟩,⟨(R u71 Z325 71),Z1729,Z3437,(R Z5494 u114 114)⟩,⟨Z680,(R Z2161 u58 58),Z3759,(R (R Z5872 u56 56) u120 120)⟩,⟨(R Z966 u84 84),(R u108 Z2498 108),(R Z4324 u100 100),(R (R Z6829 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7526 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 (R u107 Z3047 107) 121),(R (R Z5054 u56 56) u120 120)⟩,⟨(R u71 Z361 71),Z1893,Z3527,(R (R (R Z5585 u56 56) u93 93) u120 120)⟩,⟨(R u7 Z725 7),(R u107 Z2233 107),Z3859,(R Z6737 u4 4)⟩,⟨Z1129,Z2640,(R Z4474 u100 100),(R Z6858 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7692 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1600 u93 93),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5142 u84 84) u102 102) u114 114)⟩,⟨(R u65 Z430 65),(R u7 Z1997 7),Z3608,(R (R Z5687 u100 100) u114 114)⟩,⟨Z798,(R Z2347 u125 125),Z3947,(R Z6766 u4 4)⟩,⟨(R u71 Z1172 71),Z2669,Z4564,Z6892⟩⟩,⟨⟨Z267,(R u1 Z1663 1),Z3339,(R (R (R Z5274 u56 56) u86 86) u120 120)⟩,⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z2055 u56 56),Z3690,(R (R (R Z5750 u56 56) u102 102) u120 120)⟩,⟨(R u65 Z847 65),(R Z2427 u43 43),(R (R Z4124 u84 84) u86 86),(R Z6804 u4 4)⟩,⟨(R u121 Z1276 121),Z2825,Z4708,(R Z6995 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7398,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1381,(R u121 Z2957 121),(R (R Z4904 u84 84) u86 86)⟩,⟨(R u71 Z329 71),(R (R Z1762 u100 100) u114 114),Z3458,(R (R Z5509 u93 93) u100 100)⟩,⟨(R (R Z702 u94 94) u110 110),(R u108 Z2177 108),Z3778,(R Z6717 u4 4)⟩,⟨Z971,Z2563,(R (R Z4360 u56 56) u120 120),(R Z6837 u4 4)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7559,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1472 u30 30),(R u121 Z3057 121),(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120)⟩,⟨(R u71 Z366 71),Z1925,Z3551,(R (R Z5614 u56 56) u120 120)⟩,⟨(R u71 Z745 71),(R u108 (R u107 Z2274 107) 108),Z3864,(R Z6741 u4 4)⟩,⟨(R u7 Z1139 7),Z2647,(R Z4488 u100 100),(R Z6866 u4 4)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z7749 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,Z1614,Z3231,(R Z5165 u84 84)⟩,⟨(R u26 Z456 26),(R u71 Z2016 71),Z3616,(R (R Z5697 u100 100) u114 114)⟩,⟨(R Z806 u76 76),(R u62 Z2358 62),(R (R Z4002 u76 76) u100 100),(R Z6785 u4 4)⟩,⟨Z1193,Z2680,(R Z4652 u114 114),Z6896⟩⟩,⟨⟨Z271,(R u1 Z1675 1),Z3375,(R (R Z5301 u86 86) u114 114)⟩,⟨Z625,(R (R Z2081 u100 100) u120 120),Z3696,(R (R Z5780 u56 56) u120 120)⟩,⟨(R u26 Z875 26),Z2435,(R (R Z4143 u84 84) u100 100),(R Z6809 u4 4)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u117 Z2865 117),(R (R (R Z4762 u76 76) u84 84) u114 114),Z7055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7097 u28 28),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1361,(R u57 Z2938 57),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120)⟩,⟨(R u7 Z317 7),(R u65 Z1698 65),Z3386,(R Z5431 u100 100)⟩,⟨Z652,(R u121 Z2115 121),Z3715,(R (R Z5835 u56 56) u120 120)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z2454,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z6815 u4 4)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z7421,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1391,Z3018,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨Z334,(R Z1790 u43 43),Z3498,(R (R Z5545 u93 93) u114 114)⟩,⟨(R u7 Z713 7),(R u108 (R u107 Z2220 107) 108),Z3824,(R Z6724 u4 4)⟩,⟨(R Z1046 u53 53),(R (R Z2585 u54 54) u58 58),(R Z4404 u93 93),(R (R Z6843 u4 4) u28 28)⟩⟩,⟨⟨⟨Z88,(R Z7590 u28 28),Z88,Z88⟩,Z1566,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z5099 u56 56) u84 84) u120 120)⟩,⟨(R u1 Z389 1),(R u7 Z1984 7),Z3569,(R (R Z5656 u100 100) u102 102)⟩,⟨Z771,Z2316,Z3875,(R Z6751 u4 4)⟩,⟨(R u71 Z1158 71),Z2658,(R Z4516 u102 102),Z6885⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1638,(R (R Z3259 u125 125) u128 128),(R (R Z5181 u84 84) u114 114)⟩,⟨(R (R Z489 u76 76) u90 90),(R u71 Z2023 71),Z3645,(R (R (R Z5729 u56 56) u102 102) u120 120)⟩,⟨Z811,(R u62 Z2367 62),(R Z4056 u86 86),(R Z6793 u4 4)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R (R Z2715 u84 84) u100 100) u114 114) u120 120),(R Z4676 u114 114),(R Z6922 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7132 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1369,(R u57 Z2942 57),(R (R Z4857 u76 76) u102 102)⟩,⟨(R u71 Z321 71),Z1723,Z3427,(R Z5453 u100 100)⟩,⟨Z663,(R u121 (R u107 Z2125 107) 121),Z3754,(R (R (R Z5860 u56 56) u114 114) u120 120)⟩,⟨Z940,(R (R Z2480 u44 44) u64 64),(R (R (R Z4243 u56 56) u86 86) u120 120),(R Z6820 u4 4)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7510,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u57 Z3033 57),(R Z5036 u114 114)⟩,⟨(R u7 Z342 7),Z1821,Z3505,(R (R (R Z5569 u56 56) u93 93) u120 120)⟩,⟨(R u7 Z720 7),(R u108 (R u107 Z2224 107) 108),Z3835,(R Z6733 u4 4)⟩,⟨Z1082,Z2620,(R Z4422 u100 100),(R Z6849 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7595 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1588,(R u108 Z3117 108),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120)⟩,⟨(R u65 Z422 65),(R u7 Z1993 7),Z3589,(R (R (R Z5669 u56 56) u100 100) u120 120)⟩,⟨Z782,(R (R Z2344 u110 110) u125 125),Z3879,(R Z6759 u4 4)⟩,⟨(R u71 Z1167 71),Z2665,(R (R (R Z4542 u56 56) u102 102) u120 120),Z6889⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z1656 u94 94) u128 128),Z3328,(R (R (R Z5224 u86 86) u93 93) u102 102)⟩,⟨(R Z519 u43 43),Z2052,Z3661,(R Z5737 u102 102)⟩,⟨(R u65 Z840 65),(R Z2423 u43 43),Z4092,(R Z6797 u4 4)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u117 Z2757 117),(R Z4692 u114 114),Z6980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7293,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1376,(R u57 Z2947 57),(R (R (R (R Z4891 u56 56) u76 76) u114 114) u120 120)⟩,⟨(R u71 Z326 71),(R (R (R Z1759 u100 100) u102 102) u114 114),Z3443,(R (R (R Z5496 u56 56) u114 114) u120 120)⟩,⟨Z689,(R (R Z2162 u44 44) u58 58),Z3762,(R Z5959 u4 4)⟩,⟨(R Z967 u84 84),(R (R Z2504 u110 110) u128 128),Z4332,(R Z6830 u4 4)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7529 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1461,(R u121 Z3048 121),(R (R (R Z5062 u84 84) u86 86) u102 102)⟩,⟨(R u71 Z362 71),(R Z1894 u53 53),Z3545,(R (R (R Z5595 u56 56) u100 100) u120 120)⟩,⟨(R u71 Z736 71),(R u107 Z2241 107),Z3860,(R (R Z6738 u4 4) u28 28)⟩,⟨(R u7 Z1132 7),Z2642,(R Z4476 u100 100),(R Z6861 u4 4)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z7695 u28 28),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R Z1603 u93 93),(R u62 (R u57 Z3131 57) 62),(R (R Z5146 u84 84) u102 102)⟩,⟨Z440,(R u71 Z2010 71),Z3609,(R (R (R Z5690 u56 56) u100 100) u120 120)⟩,⟨Z800,(R u62 Z2351 62),(R Z3976 u76 76),(R (R Z6769 u4 4) u28 28)⟩,⟨(R u71 Z1174 71),Z2670,Z4588,Z6893⟩⟩,⟨⟨Z268,(R u1 Z1666 1),Z3341,(R (R (R Z5289 u56 56) u86 86) u120 120)⟩,⟨Z599,(R (R (R Z2077 u100 100) u102 102) u120 120),Z3691,(R (R Z5765 u56 56) u120 120)⟩,⟨(R u65 Z849 65),(R u107 Z2428 107),(R (R Z4136 u84 84) u93 93),(R Z6806 u4 4)⟩,⟨(R u121 Z1277 121),Z2843,(R (R Z4724 u56 56) u120 120),(R Z6996 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7400,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1384,(R u121 Z2961 121),(R (R Z4915 u84 84) u114 114)⟩,⟨(R u71 Z330 71),(R (R (R Z1764 u100 100) u102 102) u114 114),Z3469,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z2187 u110 110) u122 122),Z3780,(R Z6718 u4 4)⟩,⟨Z974,Z2576,(R (R Z4376 u93 93) u100 100),(R (R Z6839 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7568 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1553,(R u121 (R u107 Z3058 107) 121),(R (R Z5071 u84 84) u86 86)⟩,⟨(R u71 Z367 71),Z1928,Z3563,(R (R Z5635 u56 56) u120 120)⟩,⟨(R u71 Z748 71),(R u108 Z2280 108),Z3866,(R Z6743 u4 4)⟩,⟨(R u7 Z1141 7),Z2649,(R (R Z4490 u100 100) u114 114),(R Z6867 u4 4)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z7760 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3233 u64 64),(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨(R u26 Z459 26),(R u71 Z2018 71),Z3618,(R (R (R Z5699 u56 56) u100 100) u120 120)⟩,⟨(R Z807 u76 76),(R u62 Z2360 62),(R (R Z4004 u76 76) u100 100),(R Z6786 u4 4)⟩,⟨(R Z1205 u56 56),Z2681,Z4654,Z6898⟩⟩,⟨⟨(R Z294 u86 86),(R u65 Z1689 65),Z3380,(R (R (R Z5310 u56 56) u86 86) u120 120)⟩,⟨(R Z646 u93 93),(R (R (R Z2082 u100 100) u102 102) u120 120),Z3707,(R (R Z5786 u56 56) u120 120)⟩,⟨(R u26 Z879 26),(R u107 Z2439 107),(R Z4150 u84 84),(R Z6810 u4 4)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u117 Z2866 117),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7058 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7118 u28 28),(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z1363 u28 28),(R u57 Z2939 57),(R (R (R Z4835 u56 56) u76 76) u120 120)⟩,⟨(R u71 Z318 71),(R u65 Z1701 65),Z3388,(R (R Z5440 u56 56) u120 120)⟩,⟨Z653,(R u121 Z2119 121),Z3733,(R (R (R Z5840 u56 56) u114 114) u120 120)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z2463,(R Z4184 u84 84),(R Z6816 u4 4)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7442,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1392,(R u57 Z3019 57),(R (R Z5006 u102 102) u114 114)⟩,⟨(R u7 Z336 7),(R Z1791 u43 43),Z3500,(R (R (R Z5548 u56 56) u93 93) u120 120)⟩,⟨(R u7 Z714 7),(R u108 (R u107 Z2221 107) 108),Z3825,(R Z6726 u4 4)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z2586 u54 54) u58 58),(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R Z6845 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7591 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1574,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z5109 u84 84) u93 93) u114 114)⟩,⟨(R u1 Z398 1),(R u7 Z1986 7),Z3570,(R (R (R Z5657 u100 100) u102 102) u114 114)⟩,⟨Z774,Z2332,Z3876,(R (R Z6754 u4 4) u28 28)⟩,⟨(R u71 Z1161 71),Z2660,(R Z4524 u102 102),Z6886⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1649,(R (R Z3260 u125 125) u128 128),(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨(R (R Z490 u76 76) u90 90),Z2030,Z3647,(R Z5730 u102 102)⟩,⟨(R u1 Z814 1),(R u62 Z2368 62),Z4064,(R Z6794 u4 4)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z4683 u56 56) u114 114) u120 120),Z6932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7178 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1370,(R u57 Z2943 57),(R (R (R Z4865 u56 56) u76 76) u120 120)⟩,⟨(R u71 Z322 71),Z1724,Z3430,(R (R (R Z5461 u56 56) u102 102) u120 120)⟩,⟨(R Z675 u30 30),(R (R Z2157 u44 44) u58 58),Z3756,(R (R (R Z5861 u56 56) u114 114) u120 120)⟩,⟨Z943,(R u108 Z2485 108),(R (R (R Z4244 u56 56) u86 86) u120 120),(R Z6821 u4 4)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7512 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1443 u76 76) u90 90),(R u121 Z3045 121),(R (R Z5039 u56 56) u120 120)⟩,⟨(R u7 Z343 7),Z1824,Z3506,(R (R (R (R Z5574 u56 56) u93 93) u114 114) u120 120)⟩,⟨(R u7 Z722 7),(R u108 (R u107 Z2225 107) 108),Z3854,(R Z6734 u4 4)⟩,⟨Z1088,Z2623,(R Z4448 u114 114),(R Z6856 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7596 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1589,(R (R Z3119 u122 122) u128 128),(R (R Z5140 u84 84) u102 102)⟩,⟨(R u65 Z424 65),(R u7 Z1995 7),Z3591,(R (R Z5681 u100 100) u114 114)⟩,⟨Z787,(R (R Z2345 u110 110) u125 125),Z3880,(R Z6762 u4 4)⟩,⟨(R u71 Z1169 71),Z2666,(R (R (R Z4544 u56 56) u102 102) u120 120),Z6890⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z1658 u94 94) u128 128),Z3333,(R (R (R (R Z5255 u56 56) u86 86) u100 100) u120 120)⟩,⟨(R Z540 u76 76),(R Z2053 u56 56),Z3663,(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120)⟩,⟨(R u65 Z843 65),Z2425,Z4096,(R Z6799 u4 4)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u117 Z2761 117),(R (R Z4700 u56 56) u120 120),Z6990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7297 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1378,(R (R u57 Z2948 57) u58 58),(R (R (R Z4901 u56 56) u76 76) u120 120)⟩,⟨(R u71 Z327 71),(R (R Z1760 u100 100) u102 102),Z3445,(R (R Z5500 u56 56) u120 120)⟩,⟨(R Z700 u110 110),(R u108 Z2164 108),Z3763,(R Z6563 u28 28)⟩,⟨(R Z968 u84 84),(R u57 Z2509 57),Z4340,(R Z6832 u4 4)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7544,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1469 u30 30),(R u121 Z3055 121),(R (R Z5063 u84 84) u86 86)⟩,⟨(R u71 Z363 71),(R Z1897 u53 53),Z3547,(R Z5597 u100 100)⟩,⟨(R u71 Z739 71),(R u108 (R u107 Z2269 107) 108),Z3861,(R Z6739 u4 4)⟩,⟨(R u7 Z1135 7),Z2645,(R Z4484 u100 100),(R Z6862 u4 4)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z7742 u28 28),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R Z1605 u93 93),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R Z5151 u84 84) u114 114)⟩,⟨(R u26 Z452 26),(R u71 Z2012 71),Z3613,(R Z5692 u100 100)⟩,⟨Z804,(R u62 Z2354 62),(R Z3992 u76 76),(R Z6772 u4 4)⟩,⟨(R u71 Z1175 71),Z2674,Z4624,Z6894⟩⟩,⟨⟨Z269,(R u1 Z1672 1),Z3372,(R (R Z5292 u86 86) u114 114)⟩,⟨Z609,(R (R Z2078 u100 100) u102 102),Z3692,(R (R Z5771 u56 56) u120 120)⟩,⟨(R u65 Z851 65),Z2430,(R Z4140 u84 84),(R Z6807 u4 4)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z2848 u53 53) u56 56),(R (R (R Z4748 u56 56) u76 76) u120 120),Z7037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7409,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1388,(R u121 Z2962 121),(R Z4919 u84 84)⟩,⟨(R u71 Z331 71),(R Z1787 u43 43),Z3471,(R (R Z5531 u93 93) u100 100)⟩,⟨(R (R Z704 u94 94) u110 110),(R u108 (R u107 Z2216 107) 108),Z3782,(R Z6719 u4 4)⟩,⟨Z977,(R (R Z2581 u54 54) u58 58),(R Z4392 u93 93),(R (R Z6840 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7578 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1554,(R u121 Z3059 121),(R (R Z5088 u84 84) u93 93)⟩,⟨(R u71 Z368 71),Z1937,Z3564,(R (R (R Z5640 u56 56) u114 114) u120 120)⟩,⟨(R u71 Z751 71),(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3868,(R Z6745 u4 4)⟩,⟨(R u7 Z1143 7),Z2651,(R Z4496 u100 100),(R Z6876 u4 4)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z7810,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3234 u64 64),(R (R Z5172 u84 84) u114 114)⟩,⟨Z473,(R u71 Z2019 71),Z3620,(R (R (R Z5705 u56 56) u100 100) u120 120)⟩,⟨Z808,(R u62 Z2362 62),(R Z4012 u76 76),(R Z6788 u4 4)⟩,⟨(R Z1207 u56 56),Z2682,(R (R Z4662 u56 56) u120 120),Z6899⟩⟩,⟨⟨(R Z295 u102 102),(R u65 Z1692 65),Z3382,(R (R (R Z5311 u56 56) u86 86) u120 120)⟩,⟨Z647,Z2083,Z3708,(R (R Z5787 u56 56) u120 120)⟩,⟨(R u26 Z882 26),(R u107 Z2444 107),(R Z4172 u84 84),(R Z6811 u4 4)⟩,⟨Z1341,Z2868,(R (R Z4771 u76 76) u86 86),Z7068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7129 u28 28),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1364 u28 28),(R u57 Z2940 57),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120)⟩,⟨(R u71 Z319 71),(R u65 Z1703 65),Z3390,(R (R Z5448 u100 100) u114 114)⟩,⟨Z654,(R u121 (R u107 Z2121 107) 121),Z3750,(R (R Z5850 u56 56) u120 120)⟩,⟨Z926,(R (R Z2475 u44 44) u64 64),(R Z4188 u84 84),(R Z6817 u4 4)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7448 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1393,(R u57 Z3020 57),(R Z5010 u102 102)⟩,⟨(R u7 Z337 7),(R Z1814 u100 100),Z3501,(R (R (R Z5563 u56 56) u93 93) u120 120)⟩,⟨(R u7 Z716 7),(R u108 (R u107 Z2222 107) 108),Z3830,(R Z6731 u4 4)⟩,⟨Z1077,Z2613,(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R Z6846 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7592 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1579,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120)⟩,⟨(R u65 Z418 65),(R u7 Z1987 7),Z3572,(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120)⟩,⟨Z777,Z2336,Z3877,(R Z6756 u4 4)⟩,⟨(R u71 Z1163 71),Z2661,(R Z4528 u102 102),Z6887⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z1654 u94 94) u128 128),Z3322,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨(R (R Z492 u76 76) u90 90),Z2035,Z3649,(R (R Z5732 u102 102) u114 114)⟩,⟨(R u1 Z817 1),Z2401,(R Z4068 u93 93),(R Z6795 u4 4)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R (R Z2718 u84 84) u100 100) u114 114) u120 120),(R (R (R Z4684 u56 56) u114 114) u120 120),Z6957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7217 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1372,(R u57 Z2945 57),(R (R (R Z4886 u56 56) u76 76) u120 120)⟩,⟨(R u71 Z324 71),Z1726,Z3433,(R (R Z5470 u56 56) u120 120)⟩,⟨(R Z678 u30 30),(R (R Z2159 u44 44) u58 58),Z3757,(R (R Z5866 u56 56) u120 120)⟩,⟨(R Z964 u84 84),(R u108 Z2487 108),(R Z4316 u93 93),(R Z6822 u4 4)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7520,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u121 Z3046 121),(R (R (R Z5044 u56 56) u114 114) u120 120)⟩,⟨(R u7 Z344 7),Z1830,Z3519,(R (R (R Z5584 u56 56) u93 93) u120 120)⟩,⟨(R u7 Z723 7),(R u107 Z2230 107),Z3858,(R Z6735 u4 4)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2632,Z4452,(R Z6857 u4 4)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7641,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1598,(R u62 (R u57 Z3125 57) 62),(R (R Z5141 u84 84) u102 102)⟩,⟨(R u65 Z427 65),(R u7 Z1996 7),Z3596,(R (R (R Z5684 u56 56) u100 100) u120 120)⟩,⟨Z794,(R (R Z2346 u110 110) u125 125),Z3881,(R Z6765 u4 4)⟩,⟨(R u71 Z1171 71),Z2668,Z4560,(R Z6891 u28 28)⟩⟩,⟨⟨Z263,Z1659,Z3337,(R (R Z5257 u86 86) u100 100)⟩,⟨Z547,(R Z2054 u56 56),Z3689,(R (R (R Z5744 u56 56) u102 102) u120 120)⟩,⟨(R u65 Z845 65),(R Z2426 u43 43),(R (R Z4112 u56 56) u120 120),(R Z6801 u4 4)⟩,⟨(R u57 Z1248 57),(R (R u117 Z2771 117) u125 125),Z4704,(R Z6993 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7322 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1379,(R u121 Z2955 121),(R (R (R Z4902 u56 56) u76 76) u120 120)⟩,⟨(R u71 Z328 71),(R (R (R Z1761 u100 100) u102 102) u114 114),Z3454,(R (R Z5506 u56 56) u120 120)⟩,⟨(R (R Z701 u94 94) u110 110),(R u108 Z2166 108),Z3776,(R Z6713 u4 4)⟩,⟨Z969,(R u121 (R u117 Z2544 117) 121),Z4344,(R Z6834 u4 4)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7550,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1470 u30 30),(R u121 (R u107 Z3056 107) 121),(R (R Z5066 u84 84) u86 86)⟩,⟨(R u71 Z365 71),(R Z1919 u102 102),Z3550,(R (R Z5602 u102 102) u114 114)⟩,⟨(R u71 Z740 71),(R u108 (R u107 Z2271 107) 108),Z3863,(R Z6740 u4 4)⟩,⟨(R u7 Z1137 7),Z2646,(R Z4486 u100 100),(R Z6864 u4 4)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z7743 u28 28),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1606,Z3211,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨Z453,(R u71 Z2013 71),Z3615,(R (R (R (R Z5695 u56 56) u100 100) u114 114) u120 120)⟩,⟨(R Z805 u76 76),(R u62 Z2356 62),(R (R Z3996 u76 76) u93 93),(R (R Z6783 u4 4) u28 28)⟩,⟨Z1184,Z2675,(R (R Z4640 u56 56) u120 120),Z6895⟩⟩,⟨⟨Z270,(R u1 Z1674 1),Z3373,(R (R (R (R Z5300 u56 56) u86 86) u114 114) u120 120)⟩,⟨Z620,(R (R (R Z2079 u100 100) u102 102) u120 120),Z3694,(R (R (R Z5776 u56 56) u114 114) u120 120)⟩,⟨(R u65 Z853 65),(R u107 Z2433 107),(R (R Z4142 u84 84) u100 100),(R (R Z6808 u4 4) u28 28)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u117 Z2862 117),(R (R (R Z4751 u76 76) u84 84) u86 86),Z7054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7412,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1389,(R u121 Z2963 121),(R (R Z4931 u86 86) u114 114)⟩,⟨(R u71 Z332 71),Z1788,Z3472,(R (R (R Z5536 u93 93) u102 102) u114 114)⟩,⟨(R u7 Z707 7),(R u108 (R u107 Z2217 107) 108),Z3783,(R Z6720 u4 4)⟩,⟨Z983,(R (R Z2582 u54 54) u58 58),(R Z4396 u93 93),(R (R Z6841 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7588 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1557,(R u121 (R u107 Z3060 107) 121),(R (R Z5090 u84 84) u100 100)⟩,⟨(R u71 Z369 71),Z1977,Z3566,(R (R Z5650 u56 56) u120 120)⟩,⟨Z758,Z2295,Z3873,(R Z6746 u4 4)⟩,⟨(R u7 Z1146 7),Z2652,(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z6877 u4 4)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3257,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨(R (R Z487 u76 76) u90 90),(R u71 Z2021 71),Z3642,(R (R (R Z5706 u56 56) u100 100) u120 120)⟩,⟨(R Z809 u76 76),(R u62 Z2364 62),(R Z4020 u76 76),(R Z6790 u4 4)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2686,(R (R Z4664 u56 56) u120 120),Z6900⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R u65 Z1694 65),Z3384,(R (R Z5419 u93 93) u100 100)⟩,⟨(R Z649 u93 93),(R u57 Z2089 57),Z3710,(R (R Z5820 u56 56) u120 120)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R u107 Z2446 107),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z6812 u4 4)⟩,⟨Z1355,Z2869,(R (R (R Z4778 u76 76) u86 86) u114 114),(R Z7072 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13596 ok13596)
