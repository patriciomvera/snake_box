import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s15088 : Store4 := (node (node (node (node (node (lf 57349) (lf 69823350956087) (lf 2023651) (lf 12214796342)) (node (lf 1695889) (lf 44535120453641) (lf 3391803) (lf 983146)) (node (lf 1279072873855795220) (lf 14698569875) (lf 3375481) (lf 1026932873280389196)) (node (lf 837765199679471754) (lf 122610177917086) (lf 8412535036313332006936) (lf 8191237162221244547104))) (node (node (lf 1409359877) (lf 175926222913568) (lf 2023655) (lf 786496)) (node (lf 5436219409) (lf 113813212455107) (lf 3260743) (lf 954863184614424630)) (node (lf 14966841503) (lf 2023623) (lf 3359103) (lf 125352782151780)) (node (lf 7449485359) (lf 15504007331) (lf 83571340410904) (lf 855785095410728998))) (node (node (lf 13221798021) (lf 55530505183301) (lf 14093884496544902398014) (lf 119860458373196)) (node (lf 117108257235091) (lf 13758972100) (lf 3227993) (lf 1035940071326974016)) (node (lf 15235063971) (lf 104576584825608357357961242) (lf 1138808) (lf 74772696662024)) (node (lf 12282388643) (lf 16577781959) (lf 8053850152) (lf 12348751952))) (node (node (lf 1269899) (lf 125908377247941) (lf 3244303) (lf 126458467762266)) (node (lf 48930482233353) (lf 53331750412361) (lf 3424613) (lf 7822338331533634011208)) (node (lf 56627600613411) (lf 6510321749) (lf 94568200896536) (lf 8191075026037589147668)) (node (lf 11585104751532957843482) (lf 7315742765) (lf 8412634126500250615852) (lf 11585104751532957843482)))) (node (node (node (lf 548875) (lf 105015911309487) (lf 1728691) (lf 112162668904506)) (node (lf 1695919) (lf 48933166948361) (lf 3350935) (lf 837769594302578742)) (node (lf 6375612447) (lf 102762974726248130400632852) (lf 3473785) (lf 116556689047636)) (node (lf 26941055082509) (lf 53332287299617) (lf 83571339952152) (lf 999887085589217312))) (node (node (lf 2483134469) (lf 5033746499) (lf 206716307161204) (lf 983104)) (node (lf 1220755) (lf 927853687049044106) (lf 3195211) (lf 100064014630966)) (node (lf 6510092321) (lf 53332287332377) (lf 3473791) (lf 101165808181280)) (node (lf 7449600047) (lf 13134604257418382426148) (lf 524328) (lf 101166210482214))) (node (node (lf 79791760533807327459983364) (lf 97926090784102505085681668) (lf 3383707) (lf 13691076684)) (node (lf 116558434312338) (lf 13758922892) (lf 3440987) (lf 1026937269984591936)) (node (lf 12013887651) (lf 122610245066907) (lf 109957605818375) (lf 101164197281800)) (node (lf 1499191) (lf 1892553) (lf 102266124582956) (lf 999907975236288582))) (node (node (lf 5167751181) (lf 7822338331541218279556) (lf 3440925) (lf 15301640288)) (node (lf 10805780617) (lf 12396576851988690042896) (lf 3391851) (lf 954873080219074632)) (node (lf 126456052375714) (lf 761941) (lf 112160387203096) (lf 828753601236353050)) (node (lf 105015911211163) (lf 69826438324327) (lf 1026915281094344748) (lf 105015911211163)))) (node (node (node (lf 1335429) (lf 105015844192414) (lf 958549) (lf 126456320278586)) (node (lf 2214731789) (lf 110514274869385) (lf 3547567) (lf 900819987475267638)) (node (lf 10805829787) (lf 14295908500) (lf 3219847) (lf 116556286476372)) (node (lf 95119165653132) (lf 1859683) (lf 954846690329395224) (lf 101166076002340))) (node (node (lf 10000343173) (lf 15235326147) (lf 1007723) (lf 119860189937736)) (node (lf 1269907) (lf 1679437) (lf 3211601) (lf 8486421110491804434490)) (node (lf 88521290481808) (lf 66526963769417) (lf 12214255623) (lf 828752500516749320)) (node (lf 35737416622121) (lf 15369543845) (lf 868392) (lf 855775194571587622))) (node (node (lf 900803498022609028) (lf 117111478853827) (lf 3260681) (lf 14227865684)) (node (lf 1302681) (lf 7449747535) (lf 3318163) (lf 116556688949312)) (node (lf 55528357404677) (lf 122060489244826) (lf 125351037239307) (lf 855785093665898508)) (node (lf 16577454263) (lf 61030211084331) (lf 116559775957036) (lf 16577454263))) (node (node (lf 112711552835717) (lf 12027628456416746422278) (lf 3178785) (lf 1032288)) (node (lf 120409073901723) (lf 1745107) (lf 3285391) (lf 109959216709704)) (node (lf 26940786647049) (lf 69825498701915) (lf 126454038577176) (lf 855785095008075808)) (node (lf 104466155389082) (lf 974947) (lf 109963377180726) (lf 104466155389082)))) (node (node (node (lf 1597587) (lf 35738356162593) (lf 8121147447) (lf 13422362688)) (node (lf 3288473609) (lf 1663051) (lf 3342661) (lf 8412634131997808754742)) (node (lf 12819095707) (lf 1827027) (lf 3441021) (lf 126452293746784)) (node (lf 1433647) (lf 7181459491) (lf 954846692342661144) (lf 828755801064947750))) (node (node (lf 11074117765) (lf 1613893) (lf 1711434936395595868) (lf 13422641224)) (node (lf 1220629) (lf 44535388872717) (lf 3342673) (lf 954873077803057216)) (node (lf 1335331) (lf 12691792317210304249880) (lf 15435874315) (lf 7305658325498614562824)) (node (lf 3959873587) (lf 13208400242012121219110) (lf 8053588008) (lf 107764488208452))) (node (node (lf 221195) (lf 117111747322053) (lf 3244301) (lf 14228062292)) (node (lf 1253401) (lf 6375989319) (lf 3490145) (lf 8456503360)) (node (lf 125355869642914) (lf 6510321755) (lf 8456585227) (lf 7453376395475658784780)) (node (lf 1515672) (lf 109412288167125515646877738) (lf 126455380754476) (lf 1515672))) (node (node (lf 81605370723245044590002182) (lf 44535120453701) (lf 3195179) (lf 15301853284)) (node (lf 2214813717) (lf 1794259) (lf 3359091) (lf 1035940071327137868)) (node (lf 102816082665643) (lf 12913153249393756454942) (lf 7527091320773662916632) (lf 101165807829024)) (node (lf 35738356244535) (lf 811091) (lf 12214599734) (lf 35738356244535))))) (node (node (node (node (lf 90117) (lf 69823350956079) (lf 2023603) (lf 12214845494)) (node (lf 1695883) (lf 48933166964745) (lf 3522875) (lf 1032298)) (node (lf 1279072873855795212) (lf 1744981) (lf 3408249) (lf 1035940072937799756)) (node (lf 1417261) (lf 53332690018385) (lf 819738703521300504) (lf 8191246169420499304480))) (node (node (lf 2483101701) (lf 1597507) (lf 16577781943) (lf 15301640256)) (node (lf 9731940489) (lf 120410416455883) (lf 3342663) (lf 1026920777310273590)) (node (lf 6509830175) (lf 135254830104774) (lf 3383707) (lf 8456700010)) (node (lf 4228243499) (lf 1035953273856082082) (lf 11543085096) (lf 882806693175001126))) (node (node (lf 73735) (lf 55531042054213) (lf 14093884496544365527102) (lf 13690994764)) (node (lf 117108257235077) (lf 112713499443340) (lf 3277145) (lf 112158239719488)) (node (lf 11476983971) (lf 104576584825608357357895706) (lf 1032199) (lf 882806691161735176)) (node (lf 12282388627) (lf 1108012517094375590) (lf 8053932072) (lf 104459510874174))) (node (node (lf 1400971) (lf 117111747289221) (lf 3260687) (lf 14630600794)) (node (lf 10805780629) (lf 53331750395977) (lf 3457381) (lf 918844281589432392)) (node (lf 56628540153895) (lf 6510321741) (lf 100065759117336) (lf 828753600833699860)) (node (lf 11585104749883086422042) (lf 7315693645) (lf 918828889097732140) (lf 11585104749883086422042)))) (node (node (node (lf 77978150488493595035746308) (lf 105015911309471) (lf 135255098540210) (lf 119859250413626)) (node (lf 927837191354318986) (lf 48933703852041) (lf 3408193) (lf 100062001102902)) (node (lf 4228112411) (lf 102762974726246480931749908) (lf 3506553) (lf 1026937271326900308)) (node (lf 59926672416781) (lf 12986944728738600517712) (lf 7822320290746845429784) (lf 828753601907441700))) (node (node (lf 4630618117) (lf 13356277955) (lf 1693419988264583256) (lf 1032256)) (node (lf 10403094675) (lf 981897982156300426) (lf 3457357) (lf 100064014827574)) (node (lf 53330676293657) (lf 66526426865737) (lf 3506559) (lf 7453115184498247565320)) (node (lf 11745452199) (lf 107598678076771388835266596) (lf 13422362664) (lf 101166210547750))) (node (node (lf 79791760605864921497911300) (lf 97926681079912863791333380) (lf 3178761) (lf 13691191372)) (node (lf 116558232961156) (lf 5436465227) (lf 3490139) (lf 1035944469373550656)) (node (lf 15235113123) (lf 122610245001371) (lf 1026932871938015243) (lf 855758701897170952)) (node (lf 105015642841255) (lf 1876169) (lf 11543248940) (lf 105015642841255))) (node (node (lf 81000834017446539126980612) (lf 8412634141899923931268) (lf 3473693) (lf 15435874400)) (node (lf 1269787) (lf 12396644407632502259728) (lf 3441003) (lf 954873080621727816)) (node (lf 26940786663461) (lf 761933) (lf 119856968712216) (lf 855785094605422618)) (node (lf 102816351084699) (lf 69826438324303) (lf 94566053920812) (lf 102816351084699)))) (node (node (node (lf 1597573) (lf 105015844126878) (lf 2023543) (lf 12483117114)) (node (lf 3288473613) (lf 13490512009) (lf 3178821) (lf 8412616117599299239990)) (node (lf 1319071) (lf 117112082825364) (lf 3375485) (lf 116556689244244)) (node (lf 11611226252) (lf 6913040483) (lf 8412670144302153367576) (lf 891802890870849572))) (node (node (lf 11074084997) (lf 13624729795) (lf 1007707) (lf 13422559304)) (node (lf 1466515) (lf 44535388921925) (lf 3244369) (lf 8412670162993851039802)) (node (lf 10805821592) (lf 53332287234073) (lf 12214255627) (lf 7305649318299359805448)) (node (lf 35737416605737) (lf 125909249589412) (lf 983080) (lf 104459510726704))) (node (node (lf 109960827576452) (lf 117111747289283) (lf 3326217) (lf 125358553464916)) (node (lf 1499289) (lf 5302214727) (lf 3342687) (lf 119854821228608)) (node (lf 125905692565667) (lf 122060489179290) (lf 7114326027) (lf 882806691430170636)) (node (lf 9076653869361651925158) (lf 61030076604459) (lf 119858310889516) (lf 9076653869361651925158))) (node (node (lf 774698310208405636) (lf 15503794375) (lf 3244321) (lf 126459138850916)) (node (lf 120409073868947) (lf 14698586323) (lf 3309935) (lf 109959619477576)) (node (lf 1400875) (lf 53332690034719) (lf 10201415704) (lf 882806692772347936)) (node (lf 102816283967642) (lf 974931) (lf 112162400469046) (lf 102816283967642)))) (node (node (node (lf 1597603) (lf 175926223028272) (lf 8523800679) (lf 13690830912)) (node (lf 5435957257) (lf 58829979623499) (lf 3162439) (lf 918834387595395126)) (node (lf 14966579355) (lf 1728711) (lf 3473789) (lf 8053932128)) (node (lf 3288719403) (lf 15369789635) (lf 83569998037016) (lf 101166210220070))) (node (node (lf 13221601413) (lf 46734143692867) (lf 69826438225983) (lf 13422755912)) (node (lf 5704425491) (lf 59928820162573) (lf 3391829) (lf 109957605818432)) (node (lf 11208532131) (lf 103972048137830297449857048) (lf 868359) (lf 747672310840082440)) (node (lf 3691405347) (lf 13208400238163494748198) (lf 109959216431144) (lf 108863999836230))) (node (node (lf 352267) (lf 112713432342661) (lf 3326221) (lf 14228111444)) (node (lf 18143619751945) (lf 13893198023) (lf 3514795) (lf 125352379449408)) (node (lf 1026915284114751620) (lf 6241869909) (lf 10200875032) (lf 909804096448970764)) (node (lf 1531963) (lf 109412288176132714901618730) (lf 11543593004) (lf 1531963))) (node (node (lf 1187979) (lf 48933166964805) (lf 3178801) (lf 15435907174)) (node (lf 2214813709) (lf 1728707) (lf 3391859) (lf 112158239883340)) (node (lf 102815948431523) (lf 12913288357382577569822) (lf 7822239225953552613400) (lf 101165807894560)) (node (lf 35738356244527) (lf 811059) (lf 125356540198966) (lf 35738356244527))))) (node (node (node (node (lf 548869) (lf 69823216705591) (lf 1859795) (lf 12482773050)) (node (lf 1433759) (lf 48933703852101) (lf 3244351) (lf 1032312)) (node (lf 1279072873453092876) (lf 48933972254741) (lf 3424633) (lf 112158239965260)) (node (lf 26941055131661) (lf 53332690018337) (lf 83569997774872) (lf 909815091565248544))) (node (node (lf 4630585349) (lf 4765294659) (lf 2023607) (lf 15435874368)) (node (lf 10805715085) (lf 120410282221763) (lf 3457353) (lf 1035927976699232310)) (node (lf 4362346521) (lf 53332287332425) (lf 3408255) (lf 720652914045222924)) (node (lf 7449468971) (lf 1876069) (lf 94566053412904) (lf 891813892429758502))) (node (node (lf 581639) (lf 46734143692805) (lf 3195139) (lf 125358016593996)) (node (lf 83572884127876) (lf 13758972044) (lf 3359067) (lf 981901273039798336)) (node (lf 12013854883) (lf 104576584816600607743361050) (lf 1026922976333217803) (lf 891813890416492552)) (node (lf 12550824099) (lf 1892581) (lf 8456699944) (lf 999906875724660804))) (node (node (lf 1663115) (lf 125907840311429) (lf 3326223) (lf 14630715482)) (node (lf 10268876937) (lf 53331750363153) (lf 3457383) (lf 918844283200045128)) (node (lf 100067236438178) (lf 794717) (lf 10201071640) (lf 101165002588180)) (node (lf 105015911276715) (lf 7315693613) (lf 954857687458938924) (lf 105015911276715)))) (node (node (node (lf 1138821) (lf 860289795624386718) (lf 991349) (lf 12483035194)) (node (lf 1187857) (lf 12101460469257547055112) (lf 3440961) (lf 100063611715638)) (node (lf 6375596059) (lf 117112149942421) (lf 3539321) (lf 1026937271729553492)) (node (lf 95119232770189) (lf 12986944728738600517664) (lf 900803494800850968) (lf 7305658340891777351716))) (node (node (lf 4630683653) (lf 13624713411) (lf 206716307144792) (lf 112163608428616)) (node (lf 12013707411) (lf 981896882577490058) (lf 3490125) (lf 102261024358458)) (node (lf 87046201075363972919787536) (lf 48933972287513) (lf 3539327) (lf 828750301493461000)) (node (lf 12819226795) (lf 15369789637) (lf 13690830888) (lf 999900283486847014))) (node (node (lf 79791760605869320014209030) (lf 97926681115943859833552900) (lf 3211529) (lf 13691240524)) (node (lf 116558434312324) (lf 5436465223) (lf 3539291) (lf 116555346772032)) (node (lf 1351717) (lf 120410684874907) (lf 1026937269984591883) (lf 999873890375827464)) (node (lf 12819292339) (lf 15436906696) (lf 109962706092076) (lf 12819292339))) (node (node (lf 112709673787525) (lf 8412670170696942895236) (lf 3490077) (lf 868448)) (node (lf 6107127827) (lf 1728595) (lf 3457387) (lf 109959216627784)) (node (lf 22542605918217) (lf 1826911) (lf 10201333784) (lf 828752502127362080)) (node (lf 104466155454634) (lf 13503516619794991923246) (lf 102266795671606) (lf 104466155454634)))) (node (node (node (lf 1335435) (lf 105015575691422) (lf 8523817079) (lf 12483231802)) (node (lf 5435957261) (lf 13490495625) (lf 3195205) (lf 900819989085880374)) (node (lf 14966595743) (lf 117112082825364) (lf 3391869) (lf 119854821277786)) (node (lf 95119165653132) (lf 7181475939) (lf 954846691000483864) (lf 90165859450916))) (node (node (lf 13221568645) (lf 14161633475) (lf 1007675) (lf 125357748158536)) (node (lf 12013756563) (lf 44535388921869) (lf 3260753) (lf 102263037886522)) (node (lf 10805821584) (lf 66526963769369) (lf 524299) (lf 738665111585325064)) (node (lf 11215841098488869093392) (lf 1892455) (lf 1032232) (lf 891820490707484740))) (node (node (lf 109961364447364) (lf 125907840311491) (lf 3178765) (lf 126458065109076)) (node (lf 1499283) (lf 6375989323) (lf 3408225) (lf 7114326080)) (node (lf 125905692565637) (lf 120410617757850) (lf 8456503307) (lf 909828289194442764)) (node (lf 1515702) (lf 109412288176133265261609034) (lf 11543511084) (lf 1515702))) (node (node (lf 918813498284261508) (lf 1035941177416278210) (lf 3277089) (lf 15301689444)) (node (lf 837756402512576650) (lf 14295916739) (lf 3342703) (lf 954875277631717452)) (node (lf 58826892337187) (lf 69825498701903) (lf 10201530392) (lf 891813892027105312)) (node (lf 855786745484361882) (lf 974899) (lf 116560447045686) (lf 855786745484361882)))) (node (node (node (lf 873787397950750852) (lf 175926223028256) (lf 8523800631) (lf 14227767360)) (node (lf 3288604689) (lf 99739700883462732043010058) (lf 3211591) (lf 954863183003811894)) (node (lf 1564831) (lf 1827015) (lf 3506557) (lf 8456700000)) (node (lf 3288719399) (lf 15369789603) (lf 83570937561112) (lf 891803990382477350))) (node (node (lf 11074183301) (lf 55531042021443) (lf 14093884496544902529118) (lf 13422805064)) (node (lf 5704458261) (lf 100344827939107644646129676) (lf 3424597) (lf 109959216431168)) (node (lf 11476967587) (lf 1794139) (lf 868363) (lf 101164196954120)) (node (lf 11289668611578869858322) (lf 15504007367) (lf 116554675683368) (lf 108863999901766))) (node (node (lf 614411) (lf 125908377215173) (lf 3162383) (lf 14630518874)) (node (lf 48930482233365) (lf 14966972619) (lf 3375461) (lf 8053932096)) (node (lf 125355399856260) (lf 6241869901) (lf 954846689523728408) (lf 828750302298767380)) (node (lf 11585104751532957909034) (lf 7315742821) (lf 11543707692) (lf 11585104751532957909034))) (node (node (lf 1302673) (lf 40136939708425) (lf 3277107) (lf 15436021862)) (node (lf 1812111373) (lf 1728659) (lf 3424627) (lf 112158642536524)) (node (lf 6862972516324592599178) (lf 14967070927) (lf 8043600154838469885976) (lf 882793493264105504)) (node (lf 69823350956091) (lf 679987) (lf 126456051843126) (lf 69823350956091))))) (node (node (node (node (lf 548871) (lf 96111964126363120197550110) (lf 1859763) (lf 109963645616186)) (node (lf 1695903) (lf 44535120437257) (lf 3277119) (lf 837769592691966006)) (node (lf 4228128799) (lf 102762974726248130400632900) (lf 3449251) (lf 116556286394452)) (node (lf 24741897609229) (lf 53332689952801) (lf 83570937298968) (lf 999887084515360800))) (node (node (lf 1409392645) (lf 5033730115) (lf 1693419988264583256) (lf 868416)) (node (lf 10805715081) (lf 8043708269824413548682) (lf 3162443) (lf 100063611977782)) (node (lf 6509830169) (lf 66526963769429) (lf 3441023) (lf 101165808132128)) (node (lf 4228243495) (lf 13134604257418382426180) (lf 12482723880) (lf 909828290939273254))) (node (node (lf 1122313) (lf 55531042086981) (lf 3260675) (lf 126457528238156)) (node (lf 954846693886673028) (lf 112713499443340) (lf 3391835) (lf 116554675683392)) (node (lf 15235080355) (lf 122610245066955) (lf 6442975239) (lf 101164197216264)) (node (lf 12550824083) (lf 15504023753) (lf 100067101294636) (lf 999906875724726340))) (node (node (lf 1155085) (lf 125908377182341) (lf 3391773) (lf 14630764634)) (node (lf 12416393365) (lf 101553310987325458780586000) (lf 3359083) (lf 954873078608461896)) (node (lf 126455515504802) (lf 6241820749) (lf 109961363914776) (lf 999880487445594132)) (node (lf 105015911276699) (lf 7315497005) (lf 1026915280154820652) (lf 105015911276699)))) (node (node (node (lf 1204357) (lf 105015844192430) (lf 958565) (lf 125356808634426)) (node (lf 1140957193) (lf 13490512069) (lf 3522881) (lf 7822320307239519846454)) (node (lf 6375858207) (lf 14295908548) (lf 3187075) (lf 1035944470984310868)) (node (lf 11611226276) (lf 12986944727638820388896) (lf 900803496411463704) (lf 747687704002871332))) (node (node (lf 9463472261) (lf 14161584323) (lf 1040507) (lf 116561655005256)) (node (lf 14161191059) (lf 981897982089117834) (lf 3178833) (lf 102262634971194)) (node (lf 88521290481808) (lf 66526426865689) (lf 11543085063) (lf 8191075019440519381000)) (node (lf 12819226791) (lf 15369789605) (lf 15301640232) (lf 101166210727974))) (node (node (lf 83572548509828) (lf 112713432342723) (lf 3227913) (lf 119860995244116)) (node (lf 1253523) (lf 6376005711) (lf 3277151) (lf 116556286296128)) (node (lf 55528357437477) (lf 122060489244874) (lf 1026940568519524363) (lf 828753600296828940)) (node (lf 135802505322663) (lf 61030211084363) (lf 112161729380396) (lf 135802505322663))) (node (node (lf 112711552868493) (lf 1630279) (lf 3522845) (lf 983136)) (node (lf 6107389979) (lf 6107603027) (lf 3506539) (lf 109959619280968)) (node (lf 26940786663433) (lf 53332690034767) (lf 125354526933016) (lf 828753601639006240)) (node (lf 104466155454618) (lf 1007735) (lf 12214337590) (lf 104466155454618)))) (node (node (node (lf 1335443) (lf 860289795624386718) (lf 8121147495) (lf 12483280954)) (node (lf 2214731785) (lf 110514207752328) (lf 3227973) (lf 918834385984782390)) (node (lf 1302683) (lf 14967005383) (lf 3416479) (lf 126451891093600)) (node (lf 11611177100) (lf 7181492323) (lf 954846691940007960) (lf 101166076264484))) (node (node (lf 10000375941) (lf 15235375299) (lf 893021) (lf 126457259802696)) (node (lf 14161240211) (lf 42336231399437) (lf 3293521) (lf 102263038083130)) (node (lf 10805772432) (lf 66526426767385) (lf 13690830855) (lf 828753600028393480)) (node (lf 1466419) (lf 13208400242012121219142) (lf 100063611633704) (lf 909834889216999492))) (node (node (lf 106507) (lf 125908377182403) (lf 3195149) (lf 14227947604)) (node (lf 100066162573458) (lf 7449731147) (lf 3440993) (lf 8053850176)) (node (lf 94569074278532) (lf 999919527894007962) (lf 125352782102539) (lf 101164465651724)) (node (lf 12416630936) (lf 109412288176133265261609002) (lf 125355869110316) (lf 12416630936))) (node (node (lf 918828891447050372) (lf 1646665) (lf 3326241) (lf 15301804132)) (node (lf 981871590588432522) (lf 14295916691) (lf 3482023) (lf 981896877006602316)) (node (lf 90067113590792198824411146) (lf 69825498701855) (lf 10201579544) (lf 909828290536620064)) (node (lf 1564735) (lf 1007715) (lf 119858981978166) (lf 1564735)))) (node (node (node (lf 872488965) (lf 1441187619047604256) (lf 7986798647) (lf 14630469696)) (node (lf 5436088337) (lf 99740291179273090748661770) (lf 3227975) (lf 8486457137089800208438)) (node (lf 1826975) (lf 2023647) (lf 3539325) (lf 125352379498596)) (node (lf 4228259887) (lf 15504007363) (lf 83571340214296) (lf 91265371078694))) (node (node (lf 13221666949) (lf 46734412161093) (lf 14093884496544902529086) (lf 116561923440716)) (node (lf 5704425477) (lf 112713566560397) (lf 3490133) (lf 112156629106752)) (node (lf 12013838499) (lf 104576584825608357357961290) (lf 983051) (lf 891787497708060680)) (node (lf 12550856883) (lf 15504007335) (lf 116556286296104) (lf 111063023091786))) (node (node (lf 1155211) (lf 117111478853765) (lf 3211535) (lf 125358956118106)) (node (lf 48929945329673) (lf 14966972615) (lf 3391845) (lf 8456699968)) (node (lf 125355869642884) (lf 761947) (lf 83569326489624) (lf 720657309608706068)) (node (lf 11585104751532957909018) (lf 7315742797) (lf 11543756844) (lf 11585104751532957909018))) (node (node (lf 1433745) (lf 48933703852103) (lf 3359035) (lf 15436071014)) (node (lf 2214764557) (lf 14698569923) (lf 3252619) (lf 1026932872340865100)) (node (lf 783720904639398026) (lf 14967070879) (lf 819738701508034584) (lf 882793493800976416)) (node (lf 35738356211759) (lf 111830139851395718072385586) (lf 12214681654) (lf 35738356211759))))))
set_option maxRecDepth 524288 in
private def p15088 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x59a403c42f07c20fa440348378292052c20547c78816052c0f94781845620da3bfc77f07060e243c0477f8f8e0e1c3bf4893823207a407a4891827a05f227cc4f90a011f563ea842887570e541d5488f9116022c03081f28faf1f5c215488d89b21462445c063035a022a444c48b0439221e02083b102b922161cf84230815220e037819284eb0b6c13a488187260ea2295c4d90a55033605580f48193033400780c890ff06b410a4275846609d243ec37106b20e3243dc2f3062121261ee884890f312ec26f83a707f20c1a43bc2f3062921d60fe81e090e70bc4189487188fa13b41ec486f85e20c42436c261076521ae0fb81ee90d30dc41a144bf897e219e285842690cb1054213486384720e9a430c39d0736007242fc2f3069d217617c8350868b0d6c1a2448d891a087242dc50508552166276847c90af04f40bf484980ba016c42448558a0a13aa429c7d7084d21464258468909f0d9402c8057109b04a4081484b8a0a109a424c39507b10d161778344908f017c052808a908b00ec03a484381260adc0158454908300bc03a437d86fa20fe17c834e8693045c05880f4816f0d2405b483d8156044407a483b812a00ac15c806a90730bc41874837851e09d241ac2cf08b920ce08e808a90630a2c024845309720baa417c11f01ad20961ac84469047038c097481b842a204e0df81f290130bc440247fb87120b9a291c22504e1147e1da82748a3b1f940ae451b838e031228bc44f0095145608e88108a2312bc173450f8872123c10e422f846208bc2054507821a117222ac05708a91106217844089ff026c41244fd859e204a27bc42f10350846217821089eb015c41144f3885e2022278c42f0ff5012e021804a8093010c024404d808601321edc43107b50f6621883d887af10c41eb43d588620f521a1c43306850cfe219833e8757103c1d5406b80ae01aa14fc05d053d09c60228270853b017414e430b88220c2a184c411061110a62068428887b10bc21e41dd886a07721a2c43306890d06219834083c710d40f141e1886a07820efc43503bd10b6206842c860f1044183443f885e10fa221c42f08850e9e20783a68753103c1d444e18a0e13f226dc50709c1130628b851488cf145c23344a789fe130222ec50f08b9124628784a6891f124424744838922120a237c49108dd136626d84d88997136c26544bf89b612fa256c4db095911b626d846c89db13dc27644e589ee1392255c4f70955129627b84a489c713dc27144e78a46139a244c48909e9134e24484d28973122425c449989121262268c4d109e506f627881bc898713c4261447589e211d224ac511092910e628f84388a33147421c45158a2a10e223ec51b0871111e28c8438837b11f40de400b888e002a3f9c0630fe50a9e03282a680ef017c03b42a980ca0aa2156c06505590606031818082fb018c0be417f80c605fa03ac05f00e901ce02f8072816f018405b40f780c203da07ac06101e920b608980e31021133e05480370189118e1c0837985f20d52027c031009d03a601780e880f301e423184f1099e0de2019c03300a520ae231807888ab115403548298936112a413c49d0953144425442ab80ca0aaa157c065055d209614382e688e711cc0964823803e01aa230c07908c2113c025446588ca01e23efc3870fbd13ee22784b288bb117403c43ff8a2e13ec1ff4813870e0baa243c4f1090d11c603c84710259111600580791026111224bc4ff092d128e24484a288ab115403c445f88be01e23efc07905d61f7c22e4821889e11620bbc05b02ed14862068520903f06cc11044818a2e1202027c0e5009d207625c848908b5084e08e8212891b1414246481588521f5e21c85030a2e1452290c4150851131e28b84c68a0b141c28244bb8a2e12ea27cc5230a421ffa074c0a701d2013a23fc0a3102911ce239844f89fe113a23dc52308fd085e043821688af144422b41b588f606d2224c3ff08721f5c27c44418892110240dc40d08921ffa23cc51108f1115622e850f08a9205602f88149033118403c449f89fe127a40bc3e90bb1203602f880c902b00bc039480f80f2203c225449b8a1e126a409c51108bd11c64078470902302a406b47e380ca1f8a274c52502bf145c274415982b200440af447b80f211ec407c50f08b9203601b8072901701f403f821690131054401843e900f106c3e8c43f0893148422485138a2610e2108c4150fa1083e1088085041d201612c830e828b05140a3840a900714842248501084d1fde1b287f69003105c21347ff882a1fe23fec7e500391fee20e84408ff310bc22047f7824e0e3227ec4fd07fd12f628384bc898b148c26247f583de07c40e2817e8fe706ac0bf47f184c20b023f7c38b0fdb141428384d68fd704fc09e81f28fbb08cc3ee43c180ca0b6c11982ae877b09d41de83c108151fa6041801c8fcf10e427085070a311f9609f814108151f8e16e82ae826f029c089813181d204c2063c0e30152031a099c13700fa04ca3f0c08502691f7e28784ae8fbb019416d82a6843710e410d85150a2e122a3edc35d08660a6c1ef87d9867e10e426287d78a46144a3eac50309bf145c26f47d388660d7414d83448fa310a421f85010f9f148c29040b7816e03da3e6c40d066210b2215c40d083210aa3e5c2f505ee0072213c40d084d) (q (ReplayFast.packedGroup 6 0x80427b420b837e082c0f64883823a045c0f8485183c2032c07b8019038e0abc0f68089128d11a608c80f6819707840658065054a240c079895902a6063a1fdc431072a0f741d4c7e70751032e497876703c2240c07588510196194c328861d07ba10e40c9846f00ce2132065c1e1120621444978767019619a41ca83dd08fa063c271814d0751032e0f08065054a0a8c48180f301e2256c0f6892f01d6220c0c7819300fe08240658067057e246c1fd895d109a1d9c234846f0a0a10e4484891092bb18ac487875f0c51256e0e28959803a01c40c948518cda1a0c34086570c4e1054193868101d6064c03388511099230e218839507ba230a441c883011521c6178830f02d20afc09e8196909710342188871088e0fc4425495780ca252c3e58760926b05ec032894b0f9624d20b4c80900ca0c3c131822d02d2007249ac17b1269252e131894180e20b2249ac065061e0c44131822d01520072499c065061e08b400e80ab0621245e07b8087055d245605580c492271034207867691470cc43af476184c20c3a307c20112651336079817b122a0074037826305910ffe20e8201087d0a86210832283c710c41cb841707fe228a0f0c2a1122e07840f18089055e08dc116894083c706040a5813d07660afc49141e182e60a643b0841103c6244c3be860f0cbe19e40778345099a120c0f081fd0c45244e3098663126a03bc26684831226243a0f1c4111216144c26289350efa078c30780ef0cbd24d6309866301de0d12498c9310a4d080e101845489df106c1f483db09de13b40fb893489df0bbc218839708360f6c27584ef09c2132c0db894b0689255608b80b101ed254e10085fe92a30c9c429494f885e24a247fc41511fe13aa4a6c3270855252e07581ee92770e5c43842a1854224ea4a4c2ef1165251600e81c70f070bf420542a18542021c0bd817900ca25141648071003a251c0e380b103dd1cbe33186270cda1a0c31c837102521e0c397494781aa08524a2c2bf1246065c020815c9277245c157822d046e24ec4a0c3b3031a0b2249dc17b122e0abc009815d122e0f0415782351276065c032817900de2504045494386e2227a4a0c11d03de24fe2018322927b004c0ae493b922e0abc00c811701ed1fb63f6842c922f245c42e44f989f2109a1edc39707d20f6a49cc13d076524de0948327126524d6294843e9267123421549318a0a1482497c40d08221962496c3e912570f1433549298982249e281852090e310c44384855882a0fa41cb885507b52496281886483c710e423e848309da078a491c3b1032d24863298657123f103c3be491d8252040248bc9170691246e0888134923304f40ae4917922e0a9403280f302f600741648041032d245e151806500de0d2448ac17901e2022a3b0c6530cae242c20787608eff05ec00e477d88621d861ee839510e11d7e217841510a50fee1fd838307121dfc182876087f71d7c3e283850ef9078e1ec83fb072a078c30749138c2621d434149118cee0f74340490f8c4e24361ee8622921710d4218861292132194215860291f30c94193863a8ecf10bc21886828ebf0c143b383850ebd145e04d851691ef026c47b44518136114246ec3dd11f100a601488dc91770f7445d486986b221a227ec09f09f9084620682108fe70b2c3f948ed823623b21d5c3dd075513c610084f089eb023c27a48c7805e231a05bc11b016d240603a803b1201241e0088013120b05fc04482a892070d4420481f29203004c01b8877055923fe282842891fb06fc0e94881829e0f9444048fb802e003c0ae41698152003c00c886f04d904ee09d816880130024138485590aa109a065c03d019523e612383aa91ef0a2c1c482ea9083028c420415b876204f40ad48f585e60d42479c11b019923c6205822f11df0e8400e4803882a200a3f9c22705660a720a1c1430fe51e3641b818082db1e340b7816c91db0b741a5838091d7047410a48e9807601ca473c285057200ac04a82cd044a232c24e849f092a12cc124832905cd239601a829500a1238e1f183a69183105c1c988c1085123861ad82ef060d200e401843c911b22341c748df869603da3c9c157076505b60b6879291bb062403547c185021f0246dc28b0f75227e27c85208f0f0d6c44f47838f0e0a043c1479782da1e5a46cc39507ba0ea246bc27d0f71235620a843c91a70d941c648d184520a72467c79d0e8923361b0838c8f6b0d64220479d85020a1c3da478d8f1a05c43ce474182d605b43a0452d891e14b2250c16f02da1e42228c45109420a0413880050091232e112827b04e1145e17385170965232611682a6918f028c029448989120fb2462c48d0859230e23e84ed07a9230628184df074d22fe17888bd884a102a45bc3e3116d015601880549177090c45cc395074d22de12083a6916b109419148b386b20dc419f48b184020872457c03b00ed22b63cc87a707a61eba455c40d06620d9442948078822201a431c863061d22a626085030859229e20c88a5881a2052451c5030851003602f800d00c600540ae8194914310341028210913f0bbc184489b80ca018444d489d85360f6244dc2f306a9226623e84e3074d216627683d68ed721641eb47518ea21daa1a0c3710681225e032806106f1225600f8049104213d23a8c75101f61dc20d5c1ab0286) (ReplayFast.packedGroup 6 0x15a41e58801064e04a4307814b04ea17fa0a5c3e1029520062ea83270252183c13a85c6869b1d9c20885df0ce21a0c1f08327088e14141a646f586d2104431585cb0c4e18841f088508cf70be445a414b882a10440a5434d90020f1433f4275878a0be413a88b482970d844a840bf829615a43b380bf0bb61a0c1a6885d12a6189a1a6c67507ca0da420884470a0a1a041b4834d0cf60f2431c467b882211ba1a6c67b10020cbc0698572817f02fc1a6446f86561d7a21dc8170d090d363b3836908220d342f7890f0c4218a4223832710b50d361b4841105321bd41ee877d1186111c21c851902e61414247846f09b2240c075834d0876180434285dd0cde080410f443b911a10ec2fc82010ce110ee1938129119a10ac21d8602911b22dc1b4888d043e17e4215832b0c66241e2108273064522de2e3894d0ba9223627b821f03492206446862a8a5f230c22384db110214ba447c129024a15b2440c3c908220fec45d85dd029e16aa297c4f70a5e205e1f4867c8a5f19fc44085b489ef205c2ef41a58ce20fa433540bf8ece0da420880bf0c56243c31489670c4102fe0df83690822258415182a500ca0a6445b83dd0efa230c223843902e6136c247846f120607b4075834d03ee02fc337821f0bb902fe0df817303da08240fb820b034a0f741b482b1017e087c33883e9111e19ac211840b0742007403682c907d708e445c421f825221340c2821e817f07dc1b4852f0bbe175444783eb09ee213448e808d06ee02fc22a48b786d21bd620886790cee175c334841507c2254211fc41f081e20520a5c95f0296195c0a58569053208fc1e2865b0862173c32a892f0de908fe0a58569053208fc32c47e98862229211fc40d0ac210c431f865b0ca60e54461844707d2136c32a88b7079218ba0a5c569029608fa37fc2ed116908fe20882990ece19242ed83e700d21fa428c84ad057a08fc1e586388deb11f42f0c4ed120915861ee85e0829710440a585690dfe15842e78431087211bc32585dd0c52240c33780690de915862e7843108220a642b0851908fa12b427683c50796241c482875f065618da3c9c01b00261e4a483c2990c9a01a415e823f079618f22b0c5cb0b9e10c42088439098211bc2818560920b0e5c1f483d48ac3240c07585d5064e247421580bd0b8e034c2b045cf87c20f7c2e748e3872a24a42188411088e136c325824711c51bfe2b4892908621bfc4828247072a10c4208844709b6238a482c43112521bfc14c84110c9a256c22384db079222ec3164851864e1d7a37fc4110c4619142eb8069087211bc4b2884d0cd11bd6075884c8297052c37a836902970a642b48173120a052c42889208bcf1df433b45e38bce0f941f185e28bcf179c1f386fe8bc30f841ef85e090a315a44288905029605cc14c81e090a315a4482814b053205cc42884110ece1fa43be86688fd310443f44905802e006448248518ece104442887e98bb619d432483e7048e01a428c84ad0579052e483814b00361e4e11b822d0f25052e15487e9029604f41344851864e1044428426987660f2c13445698ad20d9432883690ad1257e1b486f586ca0dac37a4937807201d242ac1290a1d15a62b48657019615a442a8936927f0804287493788621874497863f0cb60f7c21c8651091e04a443381bf116217d242ec9370d0115a62b4885d0cd924a61ef83dd0c8921762b480cb0862104433786710c860f7c4944569819615a442e47d780fe02241548193002601d22b4c8550fae032c2b486290c56186c1ef8415064e10c42088852911b0fa43124569882215a421886850c960f7c21c851310ce1f3c0df83c50c0219f41f483fe8ad30c9c0948431082215a41ef84390982223428182e30856219c0df8925879617c2433c46f03e603ac4268067032515a619381290c9a105430785f3037e07cc075886708da247405e80d30ad11f5e42a80cb05321f5c3368431082219a432183dd12491f5e06587d70d020c9c208893e8faf215406582990fae257a380c3df07ba1c024afc431082219dc488864b124b146423e8247095a138c15e892507551f5e42a80cb120603ac1a687d6924b053443cc06703291f5e43c83270fae10444ae47d7864e10c42088129124a1f5c20a860f057617ca3ebc4310c9a180c1ef87d6924b220c211832290f30a64193895f0c56188c487861b048e21e4492495f864e10c4208895f082a25a24afc64d0cf219fc1ef895e92d30aec4adc6450c8e0fa446149378cda189c49b85fe90ab256c06588550cae0f140b98299125e18fc49d865490ab032c42a885d8d021a0c20a866d064e19243b384110c4e217407582bb8252214c21385030a16119c26c884d05760e3a4b3c41512a12596075885c90ab256c065817305322154425c3df082224ec1e2867d0cd60c9c4254855853219343258643064e21544b1c3c50c8d258618080f306a1257e12388c092770f7c49d493f8cea1a0c49f864892b70a64065817303c22484208895b0cda19d43418649064e24fa4adc4110efa2144193866892b306fc442495392a61a0a49fc3e30ebd2146428877d0ebe19e2441c23305b60aa2428c3df123e19120f0c677123e1a02065c1e11106078406583c110a207cc204893e903703dc40d434381d60d0a4a3c64f0ca618742fa86510cb2195c32d837107ba))) (q (ReplayFast.packedGroup 6 0x7bc0d6817e81db002c01383c108620a6405c846f047e09ac48f817301da05a417a81a5055e0224043821482d3002c05c816881db0a640058027047e10c41e080b908de09ac48f8173072a0af417b80ec857b103411f844709b6218a150c40d115109ae206823f0a26131432f86790c4619a445986ff068508fe1b2835f0cb908f620482f7034a11a40f94203881a214a0d2c40905ea0bdc48b81f4819725640654151845a0afc15781950112021c47d834c820306fc45f40b984c21e4c16482af01120204043815100e6003c1a64067807e09aa013c00b05e60d4407582990202009c0d2843d0c52192c33783df0172080c1e280670cfa1a142f0846a840718a433781290c961e4c2ee82a900d20204480891b0e4907861b286d6804f04040058027030e0a641e2823f086e0dac1b282a10df1009e01381a58202002c0c3c261020b0bcc187402780160bcc1a8840d020203ac01380b908620a6428984e70c562414081c3c50c4902e61d2843105321464289846d095a139c05c82bd109a16c41e280690bb224142ef40b98532019c307867080cf213448e80670172248c18a402787be0f8430d86430c9a009c198830f04ba18b2013c4150a6e040c21384150252140c280850b08ce1f3c26c884d123a235421f838f004e080a081c3e912c50406005823d020a0bcc1a880eb0532177422486770c52244448984310cde111c28c81e10252136c2368101020602e40c3831504720eaa082c105061610dc1b2866900160bcc187826305e60c3c11c839506a2258403282991266071445c84dd09ce0f540d2842111e1080e1678377012a080a082c23d08de002c1798351020a12ac40286190c421034198895c89571034218844709b612ac33482f307d60c3a255c40d0862146423682f306a203ac255410588de103407584310532146423684ad057a0414255c91d01720c42082c61b020a172a15ec5d50c86041603482bd020a08e405c831488930d94337423d847a002c43882f3089110ee28c846d08762472224c193057e0c3a21ec36b06ca1bea21dc0b910f50fee1b2836b0d7d08fe1b2836b0df908f644184310532244c494830b047a078431486770cde05cc21c88c30fae219c21d8403080e07140df8174847b08fc4898415061624a411e43438bf61304094820111110c2e1b2836b0c8508fe4948913110610c414c864d0d0a18ac33c867106d6247c21c81730fae219c2018407038a06fc0ba8603047e19fa05fc3710992149c43487ff01d621aa005c00b017e195a10dc1b3043505460a8817e854323fc48242758fde219211ec4311029087e1ee87d51171032e2108174817f02fc005864f0ca20d6414c865b06e2087c13a80cb0ba20f8411e4275853218fc1ef823d878a082c32a421f8016194405f864f0cb60dc432c841506b224bc21882990ca60f74220877d128e14640fb8173037e132c1a181f4841724142748134837b1f9c45c417582ca0f0a0a8c39d1271052e1928243060d04d61f4841b0879002e00581350d060da420885db0c4e1a0433683270252052a09ac00b06d202fc1e080cb05560ab40408087046e08b40a883cb076600cc09a872e82a30a6405f800b06d2032c341842f06d2104433186490cea0bbc1f18247088e144c23e84bd098a12ac185834501fa0af2076c1bf03e6082c07b400b86d202fc00580ed019605d40a8843108220a642974151817e002c0768369019605d421884110532144c26284e702a218da0bac3e10bb905461e28685120a19f2076c2ab055a0064043808906d2104414c84ef01da0e9447140ed88620a6428980ed09ce16c2076c2ad00320aac043808905320d340b985e7127609d2005c43106d2104405f81db05320a841ee83950ad2032c3be844709b622ec00580ed082a06f40a883c90c3105461b484110a3211b428984c50982122c0ba8150837b10440db84e105de0f24318417582e60da40f981ed01d607dc1a2821f0cb905462e989490ba903b61e4863c80170da41ee84310822144c27384c5118613dc323836908221df40ba83dd0862144c262844709b6016c1ca86670a8619fc1778345082e08fc22480ed07f622e40de8151047a002a2b4c29905560ab40448087003215a40b9834c8ad30da448f434d81ee15a2150c43106d2104405f82990542032c2eb8513098a139c31b83c5069a191e4828661129219aa31bc65f0cf2252433445d787c211bc2ef85cb0ba61e4c1578081010e0f1427b85d5026a04a41b8878885430a641558089010e0ab400c84ef01ee0da415682350556021c044843108220f0414c84470a26141427385b105420f141e585d7042a07c44848173065624ec31b45d7853206fc0f9817310950a8621884110a26139c33c8905054219ca2d8c64d0c8a24144b144ef81ee10441ef89290c9a19041e2864709de05cc2b4c81b03e111be1ee83e10bad02fe23780bf0ad20f2c2e887670cae196c32886590c5e0f8420a88aa88df0a642b480bf0cb6174432b86530ca2196449783e506ca230c1f486550ebe0cc431782f9120d0d36338868506c20d320a5c75f10ca0f8428685b1091e207a05fc569029602fc342846f0bb9183e482892a88df1a043b3836908220a641f0847d09da241413ac3c50cf9052e2b480bf07960da420887670dea0d34400814b0cda18cc1f0846e8297) (q (ReplayFast.packedGroup 6 0x12cc24f88ca864b1bc438d83250e211ace16787de8d5b041c0cf845c8d17026c025436381420baa11ac2dd0469014e1488052847b08f41a6c363069a0cdc19885908ad31b240fe86b286670ccc2b442058d16081435646e9859e1b3a373c08f11290ba615982e907a612c4254829e85d30acc17446cf813620c235fc1f3023207b2343c1fd04021a1a1c5c20507151aee1c0889701151ae605a80f480a700d402946b784ba20e2357c40f11851aae0fe87d08d430d9442a469f80c6018440944a38946193a1abc2f906ad126621883df06d6130200cc01905fe0d5424c834e8d1f0d94363468d8d1205ec11b4689803a03cc080443f83fa10fc2b0467586ca130232ec24701250a5e18e8296829f19dc2d9814f0bb913e641485e0891b126c2494449813613e220fc00b069d06f61ee81bc868f1064246427b805a09ea157c41f089108d611a8347055d072e479834e82cb102c1e1814502c906be0bd81f282cb06bc0e5816480ef00dc03b45d18cba21ba0bfc17f0039046e08d85d08a5f0be42974673808602640cd882a8cc30dc446a43a1864e0e8232ec03f061d195e10281b903b902be05580af06a1194e047804a8c9f041c04f84648c93008c0244647802e031231fc83702f918de0cf8470877f0efc2054631803e012224cc11b01e9116e24c845a8b1318c436c81270b1118c609481250b3d18be13f87fa8c3308b41e042e985960ba2153c2dd054d14a627285288c1f10341b588a88b1f01042c74469881e11a22f3c7010e3e178e1f1870488c3010c23042d985b2232a2f0c2d3045209c213dc22504f6176e18282488bb3142c26c82f488a30b34228409387ba22e2014c093005113e6143802500910e2e1c5852b0ff11236246842885eb04a446942c780be0194163417f838613e20a8c15102fd09ae13582f48ad315a436f4269873a09a217dc42505f510d621a86168baf018403181f28b1f01942c745d5870223b42e8c12103dd173e0fe81de8b770d841c745b183a6034c0ec45998386165e17c88bc822f045c05880d68b1f08b400e42698022006c134458b835a0602297c235054d09ae13583310a5d15a635b81f90d5515860fe821c8a6f0a94160452f8d1e1a4419386948a5b16ec2df83250b8113be212843a89d3108c0e1840a866713a419944a189de1cc4250878a89f310943c141c38382070a0f1c40d03c513be27c84ee8387070c00e436386c6162c19a86e686c70cbc193858c865b0d8c19643338d5e0814346432d85c60e3a11ec32d047a0ccc3834213835a084a293c8810c4d13e60b8816b0e6d0bf621282fd0386102a19fc52709f20cfa17ac2f50d4109f613e86bd0d9e0c9436b427d84fa0cac19386ba8a4f1bcc38983250e3913e619583270ddd13de0fe81dc89df1e6c250873c89d308040fe868889cf17040b18716857710a429082ba89bb24c446a4243848606f2266c82f0645085603f807d0429132e11c88c0887f14b421f44c98842102c1cfc39f11dd11de25c8476898b105427c44bf83ee143a1f2c3e507ba17aa256c1c702d112ae3e38168837b10c40de446b864a090c470446988fa0e5442c444982c60ee2220c5610bc510f621884110fce2372199c3330dd10bee17d840a887707cc43f81ee87d710bc218872287ab1304292844287830b7415443ab886213021d0c419097e23821aec7ef084d061e2e781870bb50d061778340865b0cb411e434d864e0cac197858c8687106420b869e865b0ca419686ec867f1c2419886ea85ef1c2419a859885eb1a9c192869484fb09f436342bb882e19fa155c2ab0c7619bc192865885570aac47c83310c5d0aae319832b0ca109f619886b884d71a741958690847b16742c783250b2d08de06581ec841710cc2188662830f0f9c324415186c60d64320410183de07c403180ca81db018403181f0819707140e3801c817307141ce840a8067050c0f8400b804e1a0401380b90c9200cc33a83e3019619b433182ad046e002c341840d0c4e10541b88359088204044a94033804e02e4324866d0196198c156822d046e0aac04083c107960ecc31c80330d060b8c1b887c50f9209f43a640b98196009c00580b90cc61a043368675122603b40a885da81db0d641f288090c720cc43af86828173032c00582610172252c1878065047a05ec3e540cb8196002c179835101d6009c34086270cda0c2c07686490cea0f8c2068767087503b6013800b0c4e1924179835101d61d9c34180ed06620c3c12e863881db105420682ba8197009c00582f306a2201415182a500ca061c33680cb057e03b42ed86830cea1a04489863907ca0d9445140ed899a064a065c1050015009e013826b055a08dc11a801b0556022407683c105321994325866f0d0a0f7c1b8820b019619f215ec2bd06ba0d6437d42bd8e2a0d8c37b426b804e002c1358151926a08f40a8830e84d703b43378027086217741f0800b0c521994342837106b20f0414c80b9122613042898525098a13c419f86ff0c01069621183a108150546130815082ff190c1ae865c81db002c01380ed055a08b411a830e81db009c076801700360abc044808702fe05ec1a6417f804e03b400d82af01020044005840d078210c414c80b9047e01cc2378447059209ac26d83ea81db002c01380ed126a01944a587cb12ae0544187416983e6) (ReplayFast.packedGroup 6 0xc3e1e786211292187a157c6c50d8e0abc33042738a12139431286cb0b51040e10180c108321bf42ca843108522294281850109021f3c315810304e62284302427387a2195c302410385f2040c13988d482070fa408142af8da20f1421f427386da009c1a74203861e16542188419121a22920fac39707d20aba060c4310616229c1ef86430862030418588a707be0cc40fa83cb0c5907d621884190852140c18588a707ba10340fa40c1818210c418584ca818310641fd842b0a1a123c21880c112be080c1ef8643025222c432640c18aca09cc1fd842b0a16136406084990c86190417a83710c9915962158503081a07d421883dd0d110fee1fd84310832080c1ef861a818321ec082889b0182030c12b801d019a08dc0bd8193842a064a24cc4190852140c20684988997061c453435f8bae071431c430f883210a42818431081a188c1ee821f098208e41af81050c3d07160e2817b03e61afc37b427384ea0c3c2b2857b061e09cc26586fd0af20f7c1b584cd0b05132e18782730b02132c20a85828afb08e40de44cb87ba10c410f88a504720d7c2be4273861e15942bd8565066a0cdc18784cb0dfa10c434887550d2e09741ef8273114a105c35244cb8aca0cd419b830f0d461a441ee875f1072132c352459188321fa21a6c3cb0add0c3e34e8565061e0d3435b84310b220d9445383cb0b251ab6458865a8d3b159419a832f0ca21594356869c8d6f0c9c2b6430f883210a428184df0ada0cc41788567061e097411c80930add1ab619a83370d6e18ca34ec335083210a428184df05e20c3c11c80930cd11a360bd81ca8a6f095429b45fb87ba17ea345c7e30015194e03f8653031d15962b281d70266223c3bd456583ae04cc2b28621024e1dea344c30b114d07d624c8644830306040fa457d820a15f2283c0a10a0d0b7604f82dc8c5f226c3924301881a0c022bfc4310ed50de6207837885d30b2c1744469886211a204ec09d0d590d06084868a81db03b434442dd859a18ba154c367068108de076868c839703b411b40cd83960aa404380cd05b90fde44b874c84e709cc21082f107ee21ca0e0c87d01f207022bdc57f064e0cd42bd43538bf20c9c2fa40f181e21a741a9840902351a7607883548aff15fc197869c8e1f1c3c1938718895b03cc256475f884209cc17883f710dd1d561b2836b0d2d1d4e0e5887a8e9b0be426441938326063a39ec1ab031d0da61b483650ca11cee1e0800a832724dc0c9472590f61c9408242dd91ea0b740e5c2f303951cc6179840a841300c418a41d383a608244194039831e00e40c9446f88de09d2397c0d501890d7620a835906e20d72392c2510c711c8e21787d08e4310bc21887208e3f070443e80f90f0d1c6e1b887b48e2f064c3f280388e2b103c44c453d86ca2292057c0af0a791c4e1b286328dc70dac1b286e28e2301fc3f042b7856e1c4415a82b30ea51c463db82b90ea90ade3ab87bf056e1ee220fc2f9083d1c2e21987d8844b089412446b9859a09c20b8c1710e7518fe20581eb0c7d13d605c894488230ad427a4301881e104438542fb85960ad4173881d00d505fe17d817e85ff0c0417f801c8a0f0b441754039807205720f3c0590a0d046608c81e70d711c36005885e86531c4c194871c8e13083c065843a8e0f0b4c41385e08dab0b1447482c087cb0f942f483e10e3d10163b0840510d906f620781bc8d9b0c9c3c34683812a1a0a26bc4d70a0a1f32365c397055d1a3e07786648d070ad41658454817b15d405e86588b9f11ec1fa85ce8ac304a42b0459586d21a3a2c9c59307ba165221fc6cb07d21b3220dc2750c2a18a4342866f0cfa106c1f48129087d1a0633481290c4515a62b4870c891312242784673879609aa0d3c3dd04e9068e0d381a30f31166e31c886e898b131436a81250b3519b61ef82748cc710841e64653880610243c646398182030c00e43b981da1fd21b0c41b0771052e1b0814a80330a9400c463180b619ca313c36510990b4e16988d08a470b342914613811e18c22eac01f0ca510f6217893e86b70b742ea434187c610f20e0c35b068106960e081a48bff029442245d9881a19922c2c2f1069e03da2b9c03d0ff914f606280c9007e041229dc34b0fc514ae46787ba898b049c0948584868f0cd43f687f684eb1a0c336862704ea0d1c29583710cc60be426281fd083e184a262c6270d020d1c26288c4868f1a0426286270cda0cd42b980d30bfe254c1a3452b8d0219b431385d910c9131631381290cd9122629582f484eb0db413a43138186097c18942758d0609d434086830c4e227c0fb895303fa109430981bf03da06ac06981d911f909d6336853b0a7a0ed41e486390d020d9419888650a1613642628803035209d41ba838d0912193a32ac27308420bc419144cd881a253a1dcc39707d20ee21f3c3e70ce90fde05484cc84870f74121437586620b841ba8274874f195405e857086f3111c1fb83a68397072c1bc41118156044407b4705806e01d237fc58902661dea234c3dd08d11bf617887608803101c20081d28df30b3c087845c8def02ac07b468b813e20d20b3c2810d1505160a28166830307bc0c043bf88420efa1b1c4fb06c51ba61c186e88d67042435946f5896613f2378c09701c20122377c4b909f9148e13c85228dd7026c23046c9859a)))) (q (q (ReplayFast.packedGroup 6 0x1ea424d852280131ea43d6800907061eaa025c183031206143c587990082056a004c7ad00961e94004874f0f5e1e6c02b80450f520b3c093808d010201f40d08507060e12cc25884af0ede113c22b86f903ce029c0b387a10ed21cdc04a801f0c261e9c05883ef01b20ac415c80d70f46074429787e50b1d002602587a500121eb20b3c7370942059c3c540098f520b3c093808d05d602943b780450f520b3c09384b3095e127c1b180090681012e02583638f3601e60d087ae80971ea43d682cf00961d3c05180a500f21cdc3b787a9024e0234119831b81c21eaa119c043096612bc22783410006012203cc1270f520234175404b8f521eb41678127011a01e43b780a70e6e1e6c021801f012a1e9c119840b03ce1da418d836300950c6e39b879b024e1ea403d84a10636184c22984b907790c6e05880d9022e109418d87ab0ae6037c3b1440b824e1ea425783bd8a0e1eba04ac737003e010c3cd80570f520b3c093808d00fe0ad404a82e70a2e060c0c284af09421e640f386f911221da40f487a080f31eb408480570f520b3c093808d077a117403c84af067a0b9c15882b508150ef609380430e6e0a4c2a441278f52020413b87ab050a09fc3d187a50456049c18d83bc88571ea4207c7ab04fe1002106c76307f61e9a093c7a90f560a143d1828b0e6e00d413f87a5045601ec0e180cb014e1dbc1c4820d024e1e82205c7dd0f4d083603e807f00f6032c0e1820c88030c743d243fb81f61da405588de87e303ec3b443ef80d60614449879887cf03fc3b143c78ede1cdc06d88110ec50eee25788f687570fcc38d43a980421b3a153c34b054d0e9e0088646874306fc0f6421f82aa054c00e4217843e085a1cfc40b0fca02d42c74399812e01321c7c0a9045e15ca19ac0410076065a060c69f01810c5e18b83bc865f0e3c19a832f0b790e3e2ae83270abd0dee18c831f0fc9082616582b309fd014602888e504110de612a826501aa00721b5c8c705850d4e0df817e869f0e5c2bf42f784aa09940e14243885e090a060c1bf018108962468224843f087c17b4343803624f2196c4330ccd0ca624885108383070436643098a06137c123c8d904e9040e123816d02061912123c0a1020605b418782750862183c06983088207069c081830b099a1932081c36b048e0f8c266840d020608e4120863d065222941f984170cfe041432a866706da1f6c13a432988660414333424787c6257c26682470207103408183f107de2262187c66d0c890c262b783350cd10a061d28280860f027c35942e9844e0ba2057c0af10f5091e123865a84e3128c13842fb88ee13f20b6c3c502d9025604a82fa82db05b4134c0a1047b034c184416d82da0284069823c82db0c3c099826902da1cf40ec80c90142109418388fd03ee1bfc3b2877b09e60e9c1f484c4860f065c02f832d07660c1c194432d8e7a10042c5818e86530ecc01d817e860f194c422416d861e05b411ec3cb047905b64af830682d705b40b58732819b1d4c43d8105045a0332187c0d301410c26178886f0ba21cba183c1870ece0a82177c3ab04e90bb61f385ac817704a405d421f864e087a157c95503dd05ae0b6873902d61cfa07bc6bf01ed0a1e36186dd05361b4a102c5eb037a17a20b3c02302cd049e093868704090a0638085e283f31af4379843d0d29049e35a86d903f21aa2092c127024a1b5a13cc59d0252161a122c0a10665090e20783a8837706ec396423b8032225c00e421f865e167a10bc3290b4107fe0ff821682e305c439b408f8dd611840478756842f1ef43e0874882e31e9414087a882df05c43a0873502de1e520b8c79f02e21e3a0ddc1bb0ef1024604884708407025c09641e38a56078c46b874683ff07fc3a3827f0e8907fe14188da83c71e7413c87428113022410b41bb850e1dca0cac40f048505860df801903850306442839f09d102ee19884d70659028613a80bb01420d942fc40bb814217e40ca81bb014210c405d80c1054222941358327078e0d0a060c0a107c2171a05dc195037602843398183032a06ec050842d0a061424285850d0976139426c848f0bde14c429985f502520bd41e580c1118a088416785f105ca067c0878465036a134c0f183070612091411d827901760f1422285fd0732058420b83ba83c70db417682ef0bee0dec1a78561004e17b20ddc19501420d4c0f14195832a1bf40ca80a103c606ec35181bd047220e20ddc33103760f74404869283c7028421885fb054106560508755014206540f185f9066224920f1c0a108620a841ef85f2832b02843aa80a1032a06ee2668602832b0f741ef86988143028413a41038852140c28284df06f1030619385ba8143080c20c8103085214043e780a10ce224b41ff40a18182040c10182af043e10dc20c84290a1a123c28584d90a0612ec23383270796213c09482f5043a0884458838f021e07fc2a1863d01420b3c23284d306f60e8417786cd005a08ec05d83c5088a19fc0dd81e280c7018c02f8194855f1bf432886fd083210a4286848f02521ab2139c8c70e6d087e37e82728407040c20c84290a1a123c10f83dd0405087e10f827386d2164210fc4190852143424788390472087c101c681116219e2081c20301821bf421884190b2a040c3158429114a140c28084c70f9e0abc18783c504e5) (q (ReplayFast.packedGroup 6 0xc42082b1057e1e8c0168305050a00d417384b3093e125c25382d904920cec3d2822301420b6c1a483210386074a01ac7a9008e027c09b876e804700143b18023000a1d8c01a8137008e012a026c00300a5012e47687ac808f1eac00287630e6e008400f86e90f5100fe27c8048807b00141f34029889213ec1044025804a1bc2004c2b1057e079c173400580521ea43d5803d0f4600fc00283890095001601e87a300520024002402b851e1e92004c03f018d0016001804f0f521dbc04f80470f5a00f43d187ab005609dc00f8737000a1d3c3098453023e12e41fd87a705960022002c09f003e000c406870505620afc3d382cb05ce12cc258844f09521bc432480050f160a7c0c688ac808f00f43d1803f0052011c025c0c70edd011e3d487ab070600ac13b8003009e1cdc27e8109013e007c25984b50466113c23a804d040606c43cd403d8f561ea400f8003008e1eb41c182cf009e1cdc2248453097200f427f4047847200ac001804f052d00f600182b105721c143a74031814218ea015c02905561eaa014c0290f561ea4001802b050a0a2c3d18737061a0394028402b8f561ea401587a500520c0c00f831d0f5a0e0c2c6833901c6129c37a876e80571eac3d4800300621eac3d4827f00520c0c00f858d0672039426184510e6d00a601487a5101209dc3d587a90606007c00187050e9e00ac3d182950e6e1144261833900630e241c1876f0f5a0454411402b8a4600ac15c82248053202413b87a90606007c0018293051e1cdc3d18105004a11243ee8705089a1e9c15b8495044e092200fc01f0ede044c06c8003025d007e18d873700061eac06e804f0ec5002615a82e68007007c3b780290e9e028c39b800301b2036c2678762800700a43a780a30e6e1e6c00187ad003e1dbc3d4812700621e64004818d09420e6437784528063010c02d819b060d0026014874f01461cdc021879b00061eb400f876f02121ea41c382cf0012101c2018409011a01fc0a4817d0c7e07943b487a100b2086431b402980621d8c00f876f005201f407d81668063007c011c0ff0edd007e040807d00fe211c3a7879b00621d8c00f8023006b03f43b4401f806a116403e807f0102211c3a780a70e6e007c01487a9011a20ec208806b0f461e9c15888c8806b00c43b1807d00fe0204423874f014e1cdc093844f0c26037c3d5403180fa01fc04088470e9e029c39b801f0052000c3d680090806102409387a900f602b40888769021a00c401a813f0ae6088c0ae8157074a0ec40c187a3057220ec22d824a806b01f403f8081108e1d3c02b80a70e6e007c3cd87a900061eb41678127094201e404740318f3601f403f8081108e1d3c0538737024e1ea401e803f09421e2c3d185d50312208441d40298006002420483510f52000c3d682cf001201f405a811901ea1e840f581bf021e1e64014874f0146029439b879b0ede18c41c3821908ea080c06c83c680531e6c00480b500fa03d40f5879900b604643d081a300061eb408787a9011a061401a8737014e1dbc1c38029043203fc096876301b200c428d40358f52000c3d682cf0012101c2018409024e02340238043003e1bac341845509421e9c15c839f0f4500a600187ad0f52049c17d40238012101c201840900fe060c0c2803480071ea401187a3000600a439b84490896126c29184008053100401187a301461d3c3d482b90a46035c24e400381b2008c3d180090f520c743d282cd016620bc3d581cd11ce1e84001874e80471ea40118028806b18fc3cc4029805200240e682148053002420384030812049c3d487a100061d3c01a876f014e1cdc3cd819f0f56012c0858769063a1e9404886130896126c35c85e104461e9c153839f056200a2048c0d901be045c3b181bf1079012e39b801f00ae0024093808d08c2128409f8886806b1e840258737006a1eac3cd8219033e041c001874f00ae002409387a900fa01ec1c4809101b203743b1831d10221e940e18045044609c2048c0570a8e0242025c10700061d3c02b8009024e0234021801f0f561bc4225845d034603ec3b481eb0691000e09387a9011a028c05287370f361dbc10c81070f56012c001809c80970e2407084730de100263d4800900470b443d7400980961d3c3d5815b0e6e02943b780e10f520e2436780950f46056c39b800900f6008401187630f160c7c18c838e813b010c04e83ba812b1eac0ad873700961d3c052876f01c2002418e809480971eac00487a900961e8c0d088e7080106860d0807f0f36056c39b81270dce060c0c481850f16215c3cc404b83421e6c0ad8737024e074402586e683cf0b2c3d341d1834201ec004815b0e6e1eac3d480df0ec602a418f831d063208bc2b980290f49068600487a905620ad415c87a70c321e8a0adc7ab0012049c3d4808d00fa028c053874f0ede0e240ad87a3057203fc07d87630ed20fec37b87a7067a0b2c19487f282b7056c3d28009010208ac148831682b7028c3a780a70ede1eac00487a902b61e8c0d082b1056a1e9c11682a707e106863d480a70ede1eac00482dd0962035e25480a30e9e029c3b780ff0ec601f406b80fb067a059e37b876882b7029c3b780a30e9e1ea415c86c905b900a63cd878b02ce208401440d780fa03fc169820c812b028c39b87a5024e023401280490896) (ReplayFast.packedGroup 6 0x9e2024c27507c21732023c13f027a03dc3f5403f816e174448a8310807b04141b4403b8f2e1d1a01bc367098100ce1798805019900be1ac837107a900a6014873a8057139c35340118cde0284017863304ea0044335862100560f1433480330c660cdc069856c80670f74218842d0542140c11f84df05e6024c11c831501a60154447813303b206ea015c63306d219440ca802a805f00441e4866a802319bc050866f0ce21884017827507d20f7c00f82110c8618340fb8009002100be1da866f0576140c0af86710c4209d41cb83e907ae007c10881730c1a07dc1d0402d87be2272015c3c50cd100a6004868a804b15b413a80250ade15dc0148575082a109c284850109ca1f3c20a83c50ae2156c1cb83e906c204d40b183b70cc20db42b1826f0cf615aa014c0290ace15d4198856c80530d34012c5770aea09d41ee8431082a14f42b6402387a609d200bc3eb0d0a003c31486ab0c29004e1f481f50a520ffa008c1bf055d003e13a83e90d0900260078017002600440df8169004a0024160401b884a16c2009c00f0012005c01686d50012005c0168013002202841f5800f003624bc1b482a300160db429d8169080e008c1f284c10a4a05640148711029e07543b68035005613c4314402d80da0b22014c6bb02420ee2011c3c500460eca00dc00910ee005c01b82c8802f002400d82c08013225c004826304a6003c1308259002e032c1fb83cc802f005c256401b801e011a004c02d107e002401682c50076006c0e580ed05f20c7c41b4009801e00b436a82c50076029401483690472225c19e82b103ee0854017836d003616641d6830104da002413b889f0e0e034c2c482170f0900be41f802d805209bc00782a5008e0044132825b079a002c29d823502d2100c20383c302ca00ca014c3690472003c016801100260994020803b058a002c29d8169037e028401781d5029e081401481b30f2100b6016800b107e00b601e800f005a006e007803f01e21b54040846301e60be403f801b0a6e08ac1278231079a198c0608174805b00fc07886d50102118c07982f906da0da444b80cb003a13243c0802d0396050c09e883702d61094050867d0b7217142d285c30b7e16dc1008806805b1b54040878105f201fc1b4823903ee08542cb802d073a05040b583010012034c44f81d9065e1bfa01ec00f112e11fc162803d0015011e005803f912e00f617c837f054a14ec06584ef095500261f2820507d600a410d80088047028409d802f03aa19f401a8163004500d60508600805f02842d940298dba1b6c0f081bc804b0d2c005400f801e225c1628071004a03cc014818f005e14dc10f402f8052003c162841f031e01c41bd815c805b073c0a2402b8dbe04a438e4029801e225c16280f100de05e41be808a804b0d5420481af05fd003e00782a5083e0d2c03280250fd600742c78940804b065c0c780710efd003e20f82a50696019400b800f038e03b408d80d50e11008607782f50252189c1a2836f06e6087411081fb0316210a00fc1fd042100262e184310d421702002c3330ee1000e3d480230f4e1ebc16b80050e6e1eac14580030f5a0e0c0044003863a000a002c003009a000c14980050ec61e8c01187a70f520acc3d58305050a007c1b586e0803f001443940038f4a000c3b780230f4e00143b1801f0f5204dc39b81710042026c01f400980061dbc01187a7000a1d8c00f8021013600a402487a308a612e417382b1056a17fc3a74003807a1d3c0048003008609ca001c0250f52027c01187a705aa042402e80050ec60d8c40c845f08f203e43b4802d00561e8c1158003007a1d3c01587a3007601cc0c1805f016225541a4801d046e076c0f4813902ee1e62016c7a90f4a00b413f87aa805b008c3d38229093e1ae43d4402b801200f43a780250f520e1c01187a7003e00a41394009804a1ea41c3809f00461e9c16a80050ec609dc00487a3005a089c15982e70966125c2ed87aa801300ac13b803d0e9e00943d48387013e008c3d38003045200bc3d186b9093e0022017c0230f4e08a401287a9070e027c16a82b305ce12cc24f86b8801312cc004402580461e9c01282cb0f5100963d7802f0f5a10ac01287a3006a1e840d487ab0f5a0c743d280450f52008c3d3805d0006027c1c4864f097200260048844804b00d43d081a9020e1eac01187a700ba00143b18305004a1cdc07f874f0096011c01187a7044e00143b1802d0492124c248829d067a03e44aa8768809709dc463402580860a2404b880f0049011e1588840806b1eac0028763003e1ea41c4803507521cda01ac03d0e9e1eac3d48389013e1eb401187a7000a1d8c207804b0f4a011c3d182b3006a013a023c295008d013e159827a808f00f4023404b8006017c3d7812100461e9c16f804b0116222c0cc87990f36141c25b82e909a21e8c1f6822b0522147a025c0230006048444588ac808f231c3a7402f807a1d3a011c0230e9e011c0178769000a1d8c07c8050808f012c02387ac809700143b180230e9e1eac00f804b05620afc3d487a3009e1cdc224844d092a09ec200405181d21dba027c02f0ed200143b1800301f21dbc08a81308097012c00983c08097008c3a7800300e900be017804a806b125c25982dc805f008c3a787a9008e00bc3d58383059e01940028763003e))) (q (q (ReplayFast.packedGroup 6 0x1434247850b09b2000400d83cb0012012c0158049003e18743288129103e21f42f2401b8026000c0c380198142006418580590042140a00cc0a100b2140c206803f00ba1304004890a8027006401f801308de1332009c013003300f433c401384ea00440508013006e00ec024842505f200cc0d6878c802700dc01d804905f20d9426680130032010c2cb801b028e0efc1d14043801a13340098161066a250201dc943000e00f411e8568806f148428087cf0a0a105401e8721014206fc01b80490cc202fc1e7853c806f02840698025068e0db420f40018b6a014c0018000800f0c9c432850b09b2140c26384bb038100062178011081a000405080590a060bb42d1400180a600ec290850b09b214043e78509094a140c26384bb056200441b2806303b600f4198837500ae028400481c900920dc41ae89430cc20bd417281a9040e12142438497006e1c7c0218001000e0114126828c80c716d405080590a1a123c00885a70ac216a2029c5af007b0284029803d0205014e0a6830900b100f605080590a06137c13a83dd012608e40318009007a014a031c0590a0a012420680650021017e47a804880b7172c2b085de80a7103426084cd086901361f085de80930124332404b800601543f840498bb208fc05082750416016428184c100920f74001865e809309d41f085d280770f2c015402f83fa143a011c1fd06e210e4385871b005e120c1fa802303b900ae389863b005610343b3803b00b2140c02484c0807718ec3b385f108320124452402b8056000c31a402b8c7610343b380a100b2141438981a7088d008620682ee803f0cac02d40138206053402c850309be091c187400380260f14001804b00420f2c1e2823d06d224bc20d890b0576140c28684c1091e004413a802b07be014c326861b07d2007a015c6090c0a02ec30340218076004c015804b07620ebc0a98155078a08f417e836904760174010804d036e0b1c0bf404d80b2140c240827500d6149c1f483d109ee1842025c02b00260ebc0a98155009500ee0158013075e054c0aa803b00971a7c1a9403b878a106a015c013078a000e09d81d500060284036400b80120d6c00540138056012c009803b0766101c00482af12aa047421d404b80760ecc009806300560e6c01482c300e2012a01dc02b002600244aa802b0026018c1328255019607cc0f7817b02f20de44754013832e00ec009802b00e2017c1d9804b81aa218201dc02b0026017c17b83c5031e06ac109801a80270f2c46383c50e7a0284199802b078a19f410783cb03060284202803b067e09ac13e852d00260c9201dc74b02de1ecc3d887c3008616ac2e285b70b7217040ce809905c212241bb804c805700ac0b6823d01a6012a015c1d5078a0f2c39e802b118e065a015c3cb02da0f14001802b0b66000c33e81630d2a1a6c171803a80db19f42d981630c0101ae26e801106e2187c00f860a80430164286848f0a16136428184c70976119c1b4805d0cce196c008862b0c2e150c193802111c10196219882480bb0164281840d09821334196405b8662194202cc23d085a10a420b8521067e0f243874037806e20aa026c0370369012e0ec80c90266012c026405786ca048c1bb838c806f00dc13a884909d6136c04982391072017402d8369123d00de29f8535006e1564290850308ce213c2a940378a7e00dc27585050a4210a42ab841700ad00de29f85350142019429c84230862103402c805d00b601ac1e285570a9614841ef850307b21204263839107f221d43e985450a9e06fc39880370a9901ae29f80650a720f142ab89270a6a016402e805b0902131c43a85450012153c434855080cb14fc29a805d00b6105c1ed84290a06119c427855480af0f1429c40558f2600a2029c6b10d821584381403f86ca0042018c23d10de20b411e81d500a600c4002886f047a00fc02b805501ca07fa018c05310de00c4002823d007e041402b806504d20adc033c6c302521bea032c7dd01ca078a02bc0a10dda04a435e405390de001411e872700ae18d4371805301420f8c0fc4057800a1de402b877504fe1dea02bc77900aa1dcc142877a80ab08ac033405381421b92018c86f00a62104002823d1072019c11581ff0061014e11e804f81ce075a01fc0a1009500ce38b818e802f1a3c30a4005847a20e412e8005014219da002c80904d200fc15e80170266012c00b823d03ae1ca4134883904ba0034489825f04a2202443780c5015a02ac019808711921ddc0028101050e0a0425f4005841e001201fc269107209740068017047a075c12f825110f602bc09980c5009600fc1bf80ad00671c2421d8004802f20e4027825105e20c4c02a868d0066202402a805304ba0bc400b8837031d005e0a881030826108400b405584a20974006859a80a7013c128825d05e20c4c02989190395014e12e82f1062614742108413101200cc11e825d01420af400bc67d0bce244c00b4051803a032c0d7404f901208f408e805100a60224027405380a221bc12e800d04a218e40bd818e80a3047412882f1062608f4029805510f60e040418089019e014202ac25d05e20c4c11e8055041e07140ae4055901208f4317813d0325014e1478251047a0bc4191840310de083c386835e80a3011c00e404f901621144458190809b02f43ae404b824a) (ReplayFast.packedGroup 5 0x39400480a9000a0bc400880150172014418f8321115e017c0078013006e0a6c034875b0e56005c3ac40119072095c01d859a801702a408b8515102202141d380c504ce060420383b28013012c001c23d009e20e4130823d000601dc1a4882d041e09143a8400587960f240228005007e010c0008393101211041218018800f1d9c0048013002204a400586750916001a00bc2830055003e19e82ac801b000c02a40098012007c0068275001e011401f80170092000c4898019085e002c289847b0982149400083950042004417c802300360fd420e84f7006a05cc0d280388037008400c81fd001610bc00189130982149422384bd00021fe427081b9006a08f4017801b02560e141c3814b004a00740154023804200640fe83f307fa1fe40ef836d12c9005e0058019085e000c489802103fa00441d58022801b0084001891300320034004801f03fa10bc005803f0a261c8c00b85ce801b09d401080031226000400c842f0016002400f81fd007e130428986af0e46149423d829908860fd41b6800d03bd00760698907006a0db420e838a800f207c003400b84ea0f841ee80590025002613a843100060064010800112260f741ca803f098211f426a84ed001605cc234800f008a0024024802d006e014c008812910fa0f241554009807e000c000827512260f74218847d09c6002401b80570cba006a005c913086200041ee803f0a3211b426085250042006400581f103da03ac0df8035083a0804278836d004e00c4024885f00120074008814d10f2189a018c0190e360042014c57d04e9003607583568017002c02980310017002c0c7800d03ee053413a8003007a10c400ec001125e0da401982a90099003602d8003001a002447d8343008e00a400e807100820b0a02dc00b031d01660018000809b0134328400b84ea10c40fb800b005601640018001122600f41ca830b0066090438a4059801600ac0fb8009009208fc13a84310006014c000891307ba111c25e801112260004235804d8d421872019c04d0a1e00ca005c27503ca000c00080590012002c11f857d058101661e480450006244c0008173061609d41ee800f069d015e0298031800600c2029c00304ea000441c8009047e15f2000c0010ced01360008066802f000400b400f8002003a022c0010cf9010e000814e807b00042f3403b8002150201bc0010c9500ce00086c280430004314401f8002185200dc0010cb100660008684802700042ee40078b66000600980a100b21434247801900020044001827507c2016c2e440018032004c0018001030e000c0048049002209d4003804c8003004c00180a100b2)) (q (ReplayFast.packedGroup 1 0x20e2001c23d0006002c002839d0021001611e8003001620e412b80d1018602a4178800500c213d418f800d0b09001613a823d0006002c41c82570186) (ReplayFast.packedGroup 0 0x21000224bc00340018006000401f80291071000e43780030762)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15088 : (runProg 6 (evenMask 217) (s15088,get4 s15088 0) p15088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h75 h78 h84 h90 h104 h107 h108 h116 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u128 (R u120 (R u116 Z2909 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2922 116) 120) 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s15088 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1560,(R u121 Z2955 121),(R (R (R Z5325 u26 26) u90 90) u124 124)⟩,⟨(R u71 Z322 71),Z1825,Z3591,(R (R (R (R Z5413 u26 26) u90 90) u117 117) u124 124)⟩,⟨(R (R u14 Z675 14) u30 30),(R u121 Z2128 121),Z3858,(R Z5741 u124 124)⟩,⟨(R Z1075 u117 117),(R (R Z2451 u112 112) u127 127),Z4807,Z7465⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z5345 u26 26) u90 90) u96 96) u112 112)⟩,⟨(R u7 Z344 7),Z1898,Z3647,(R Z5471 u124 124)⟩,⟨(R u71 Z751 71),(R u107 (R u75 Z2235 75) 107),Z3880,(R (R Z5859 u117 117) u127 127)⟩,⟨(R u7 Z1139 7),(R u121 Z2548 121),(R (R Z4903 u124 124) u127 127),(R Z7588 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1724,(R Z3234 u64 64),(R (R Z5365 u26 26) u90 90)⟩,⟨Z470,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3727,(R Z5603 u96 96)⟩,⟨(R u65 Z847 65),Z2318,(R (R (R Z4308 u26 26) u90 90) u124 124),(R (R Z6835 u88 88) u108 108)⟩,⟨(R u121 Z1276 121),(R u116 Z2647 116),(R (R (R Z5176 u84 84) u112 112) u124 124),(R (R (R Z7759 u28 28) u104 104) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1755,Z3385,(R (R Z5392 u26 26) u90 90)⟩,⟨Z564,Z2035,Z3778,Z5653⟩,⟨Z921,(R u62 Z2360 62),(R (R Z4768 u26 26) u90 90),Z7079⟩,⟨(R Z1471 u30 30),(R u62 Z2781 62),Z5262,(R Z1471 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),Z1590,(R u121 Z2963 121),(R (R Z5329 u26 26) u90 90)⟩,⟨(R u71 Z332 71),Z1833,Z3613,(R Z5429 u124 124)⟩,⟨(R u7 Z714 7),Z2159,Z3862,(R (R Z5773 u112 112) u127 127)⟩,⟨Z1088,Z2472,(R (R Z4837 u96 96) u127 127),(R Z7487 u119 119)⟩⟩,⟨⟨(R u1 Z41 1),(R u1 Z1672 1),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R (R Z5350 u26 26) u90 90) u96 96) u124 124)⟩,⟨(R u75 (R u65 Z415 65) 75),(R Z1920 u117 117),Z3663,(R (R Z5493 u112 112) u127 127)⟩,⟨(R u14 Z774 14),Z2255,Z3884,(R Z6311 u28 28)⟩,⟨(R u7 Z1149 7),(R Z2582 u52 52),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R (R Z7592 u28 28) u104 104)⟩⟩,⟨⟨Z163,Z1734,Z3341,(R (R (R Z5369 u26 26) u90 90) u117 117)⟩,⟨(R (R Z489 u78 78) u90 90),(R (R (R Z1976 u104 104) u110 110) u118 118),Z3737,(R Z5611 u96 96)⟩,⟨(R u65 Z854 65),Z2334,(R Z4485 u112 112),(R (R Z6844 u28 28) u108 108)⟩,⟨Z1341,(R u120 (R u116 Z2698 116) 120),(R (R Z5194 u26 26) u90 90),(R Z7824 u104 104)⟩⟩,⟨⟨(R u14 Z267 14),Z1760,Z3454,(R (R (R Z5397 u26 26) u90 90) u112 112)⟩,⟨(R u75 Z577 75),(R Z2053 u56 56),Z3803,(R Z5670 u124 124)⟩,⟨(R (R Z967 u67 67) u84 84),(R u62 (R u14 Z2367 14) 62),(R (R Z4788 u26 26) u90 90),(R Z7322 u28 28)⟩,⟨Z1487,Z2836,(R Z5301 u124 124),Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1602 u96 96) u127 127),(R u62 (R u57 Z2971 57) 62),(R (R Z5335 u26 26) u90 90)⟩,⟨(R u7 Z336 7),Z1848,Z3620,(R Z5447 u112 112)⟩,⟨(R u71 Z733 71),(R (R (R Z2185 u108 108) u110 110) u122 122),Z3868,(R (R Z5784 u117 117) u124 124)⟩,⟨(R (R Z1125 u88 88) u118 118),Z2507,(R Z4861 u112 112),(R (R Z7512 u28 28) u88 88)⟩⟩,⟨⟨(R u65 Z63 65),(R u65 Z1695 65),(R u62 (R u57 Z3129 57) 62),(R (R Z5355 u26 26) u90 90)⟩,⟨(R u75 (R u65 Z424 65) 75),Z1924,Z3690,Z5537⟩,⟨(R (R Z806 u78 78) u112 112),Z2259,(R (R Z4253 u26 26) u90 90),(R Z6796 u28 28)⟩,⟨Z1187,(R u116 Z2602 116),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z7601 u108 108)⟩⟩,⟨⟨(R Z189 u67 67),Z1740,Z3355,(R (R (R Z5375 u26 26) u90 90) u112 112)⟩,⟨(R u107 (R u75 Z526 75) 107),(R u7 Z1987 7),Z3756,(R (R Z5616 u96 96) u127 127)⟩,⟨Z883,(R (R Z2344 u110 110) u125 125),(R Z4651 u112 112),(R Z6992 u28 28)⟩,⟨(R u75 Z1386 75),Z2723,(R (R Z5198 u26 26) u90 90),(R u75 Z1386 75)⟩⟩,⟨⟨Z292,(R Z1787 u43 43),Z3469,(R (R (R (R Z5402 u26 26) u90 90) u112 112) u127 127)⟩,⟨Z641,(R u121 (R u107 Z2112 107) 121),Z3823,(R (R Z5703 u117 117) u124 124)⟩,⟨Z982,Z2404,(R (R Z4794 u26 26) u90 90),(R Z7444 u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u57 Z2939 57),(R (R Z5315 u26 26) u90 90),(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1614,(R u57 Z3022 57),(R (R (R Z5340 u26 26) u90 90) u96 96)⟩,⟨(R u7 Z340 7),Z1871,Z3641,Z5458⟩,⟨(R u71 Z745 71),(R u107 (R u75 Z2228 75) 107),Z3876,(R (R Z5846 u112 112) u127 127)⟩,⟨Z1129,(R u57 Z2525 57),(R Z4867 u127 127),(R Z7568 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),Z1712,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z5359 u26 26) u90 90) u117 117)⟩,⟨Z440,Z1937,Z3696,(R Z5588 u96 96)⟩,⟨Z811,(R Z2264 u43 43),(R (R Z4295 u26 26) u90 90),Z6811⟩,⟨(R u57 Z1248 57),(R Z2635 u52 52),(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R Z7743 u28 28) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1749,Z3375,(R (R (R Z5380 u26 26) u90 90) u124 124)⟩,⟨Z546,(R u7 Z1995 7),Z3762,(R (R (R Z5637 u96 96) u112 112) u127 127)⟩,⟨(R (R Z912 u84 84) u90 90),(R u62 Z2351 62),(R (R Z4719 u117 117) u127 127),Z7016⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z2744,(R (R Z5203 u26 26) u90 90),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),Z1819,Z3519,(R (R (R Z5407 u26 26) u90 90) u127 127)⟩,⟨(R u14 Z653 14),(R u121 (R u107 Z2121 107) 121),Z3833,(R Z5733 u112 112)⟩,⟨Z1051,(R Z2423 u43 43),Z4802,(R (R Z7448 u28 28) u104 104)⟩,⟨Z1554,(R u57 Z2945 57),(R (R (R Z5320 u26 26) u90 90) u112 112),Z1554⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1562,(R u121 Z2957 121),(R (R (R Z5326 u26 26) u90 90) u127 127)⟩,⟨(R u71 Z326 71),Z1827,Z3596,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127)⟩,⟨(R (R u14 Z676 14) u30 30),Z2136,Z3859,(R Z5746 u127 127)⟩,⟨Z1076,Z2459,(R Z4812 u127 127),Z7471⟩⟩,⟨⟨(R u1 Z38 1),Z1659,(R u121 Z3059 121),(R (R (R Z5346 u26 26) u90 90) u96 96)⟩,⟨(R u71 Z361 71),Z1899,Z3651,(R Z5488 u112 112)⟩,⟨(R u14 Z762 14),(R (R u107 Z2236 107) u108 108),Z3881,(R (R (R Z5871 u117 117) u124 124) u127 127)⟩,⟨(R u7 Z1143 7),(R Z2556 u117 117),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z7589 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1726,(R Z3235 u64 64),(R (R (R Z5366 u26 26) u90 90) u112 112)⟩,⟨Z481,(R (R Z1973 u104 104) u118 118),Z3729,(R (R Z5606 u96 96) u124 124)⟩,⟨(R u65 Z849 65),Z2319,(R (R (R Z4309 u26 26) u90 90) u127 127),(R Z6840 u28 28)⟩,⟨(R u121 Z1277 121),(R Z2665 u119 119),(R (R (R Z5188 u84 84) u117 117) u124 124),(R (R Z7787 u104 104) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1756,Z3386,(R (R (R Z5393 u26 26) u90 90) u117 117)⟩,⟨(R u75 Z573 75),Z2041,Z3780,(R Z5656 u112 112)⟩,⟨Z926,(R u62 Z2362 62),(R (R Z4784 u26 26) u90 90),(R Z7097 u28 28)⟩,⟨(R Z1472 u30 30),(R u62 Z2789 62),(R Z5264 u117 117),(R Z1472 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1591,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5332 u26 26) u90 90)⟩,⟨(R u71 (R Z333 u67 67) 71),Z1836,Z3615,(R (R Z5436 u96 96) u112 112)⟩,⟨(R u7 Z719 7),Z2161,Z3863,(R Z5777 u124 124)⟩,⟨Z1092,(R Z2475 u64 64),Z4839,(R Z7491 u28 28)⟩⟩,⟨⟨(R u1 Z42 1),(R u65 Z1689 65),(R (R Z3094 u28 28) u64 64),(R (R (R (R Z5351 u26 26) u90 90) u96 96) u127 127)⟩,⟨(R u65 Z418 65),(R Z1921 u117 117),Z3675,(R (R Z5508 u124 124) u127 127)⟩,⟨Z777,Z2256,Z3885,Z6725⟩,⟨(R u71 Z1167 71),Z2585,(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R Z7593 u28 28) u108 108)⟩⟩,⟨⟨Z164,Z1735,Z3351,(R (R (R Z5371 u26 26) u90 90) u124 124)⟩,⟨(R (R Z491 u78 78) u90 90),(R u7 Z1981 7),Z3739,(R Z5612 u96 96)⟩,⟨(R u65 Z856 65),Z2336,Z4531,(R Z6852 u108 108)⟩,⟨Z1378,(R u120 (R u116 Z2704 116) 120),(R (R (R Z5195 u26 26) u90 90) u96 96),Z1378⟩⟩,⟨⟨Z270,Z1761,Z3455,(R (R (R Z5398 u26 26) u90 90) u112 112)⟩,⟨Z599,(R Z2055 u56 56),Z3805,(R Z5671 u127 127)⟩,⟨Z971,(R u62 (R u14 Z2368 14) 62),(R (R Z4791 u26 26) u90 90),(R Z7353 u28 28)⟩,⟨Z1490,Z2839,(R (R Z5308 u117 117) u124 124),Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1603 u96 96) u127 127),Z3018,(R (R (R Z5336 u26 26) u90 90) u117 117)⟩,⟨(R u7 Z337 7),(R u116 Z1854 116),Z3632,Z5448⟩,⟨(R u75 (R u71 Z736 71) 75),(R (R Z2186 u108 108) u122 122),Z3873,(R (R Z5788 u124 124) u127 127)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R u57 Z2509 57),Z4862,(R Z7515 u88 88)⟩⟩,⟨⟨(R u65 Z64 65),(R u65 Z1698 65),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5356 u26 26) u90 90) u112 112)⟩,⟨(R u75 (R u65 Z427 65) 75),Z1925,Z3691,Z5545⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z2260,(R (R Z4255 u26 26) u90 90),Z6799⟩,⟨Z1193,(R (R Z2611 u118 118) u122 122),(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),(R (R Z7701 u88 88) u108 108)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1743,Z3359,(R (R Z5376 u26 26) u90 90)⟩,⟨(R u107 (R u75 Z529 75) 107),(R u7 Z1990 7),Z3757,(R (R Z5630 u96 96) u124 124)⟩,⟨Z897,(R (R Z2345 u110 110) u125 125),(R (R Z4659 u112 112) u117 117),(R Z6993 u28 28)⟩,⟨Z1389,Z2735,(R (R Z5200 u26 26) u90 90),Z1389⟩⟩,⟨⟨(R Z294 u78 78),(R u107 Z1799 107),Z3471,(R (R Z5403 u26 26) u90 90)⟩,⟨Z644,(R u121 Z2115 121),Z3824,(R (R Z5707 u124 124) u127 127)⟩,⟨Z1023,Z2405,(R (R (R Z4795 u26 26) u90 90) u117 117),(R Z7445 u28 28)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u57 Z2940 57),(R (R Z5316 u26 26) u90 90),(R (R Z1498 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3029 57),(R (R (R Z5341 u26 26) u90 90) u96 96)⟩,⟨(R u7 Z341 7),Z1879,Z3642,(R Z5462 u124 124)⟩,⟨(R u71 Z746 71),(R u107 (R u75 Z2230 75) 107),Z3877,(R (R (R Z5848 u112 112) u117 117) u124 124)⟩,⟨(R u7 Z1132 7),(R u121 Z2541 121),(R (R Z4885 u112 112) u117 117),(R (R Z7578 u28 28) u88 88)⟩⟩,⟨⟨(R u65 Z68 65),Z1714,Z3231,(R (R (R Z5361 u26 26) u90 90) u124 124)⟩,⟨(R u14 Z447 14),Z1940,Z3708,(R (R Z5591 u96 96) u112 112)⟩,⟨(R u65 Z840 65),Z2268,(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z6814 u108 108)⟩,⟨(R u57 Z1250 57),(R Z2637 u52 52),(R (R Z5136 u84 84) u124 124),(R (R Z7749 u28 28) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1751,Z3380,(R (R (R Z5381 u26 26) u90 90) u127 127)⟩,⟨Z557,(R u71 Z2016 71),Z3763,(R (R Z5641 u96 96) u124 124)⟩,⟨(R Z913 u84 84),(R u62 Z2354 62),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z7023 u108 108)⟩,⟨Z1447,Z2745,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1447⟩⟩,⟨⟨(R u71 Z318 71),Z1820,Z3545,(R (R (R Z5408 u26 26) u90 90) u117 117)⟩,⟨(R u14 Z654 14),(R u121 (R u107 Z2123 107) 121),Z3835,(R (R Z5736 u112 112) u124 124)⟩,⟨Z1054,(R Z2427 u43 43),Z4803,(R (R Z7449 u28 28) u108 108)⟩,⟨Z1555,(R u57 Z2946 57),(R (R Z5321 u26 26) u90 90),Z1555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1566,(R u121 Z2961 121),(R (R (R Z5327 u26 26) u90 90) u96 96)⟩,⟨(R u71 Z330 71),Z1829,Z3609,(R (R (R (R Z5417 u26 26) u90 90) u124 124) u127 127)⟩,⟨(R (R u14 Z677 14) u30 30),Z2151,Z3860,(R (R Z5748 u117 117) u124 124)⟩,⟨Z1079,Z2461,(R (R Z4834 u96 96) u117 117),(R Z7475 u108 108)⟩⟩,⟨⟨(R u1 Z39 1),(R u1 Z1663 1),(R u121 (R u107 Z3060 107) 121),(R (R (R Z5347 u26 26) u90 90) u96 96)⟩,⟨(R u71 Z362 71),Z1902,Z3656,(R Z5489 u112 112)⟩,⟨(R u14 Z770 14),Z2253,Z3882,Z6041⟩,⟨(R u7 Z1145 7),Z2560,(R (R Z5071 u84 84) u124 124),(R Z7590 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1727,Z3319,(R (R Z5367 u26 26) u90 90)⟩,⟨(R (R Z487 u78 78) u90 90),(R (R (R Z1974 u104 104) u110 110) u118 118),Z3733,(R Z5609 u96 96)⟩,⟨(R u65 Z851 65),Z2320,Z4399,(R Z6841 u28 28)⟩,⟨(R u121 Z1279 121),(R u120 (R u116 Z2693 116) 120),(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z7809 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1757,Z3390,(R (R (R Z5395 u26 26) u90 90) u124 124)⟩,⟨(R u75 Z574 75),Z2048,Z3789,(R Z5661 u124 124)⟩,⟨(R (R Z964 u67 67) u84 84),(R u62 (R u14 Z2364 14) 62),(R (R (R Z4786 u26 26) u90 90) u96 96),(R (R Z7133 u28 28) u108 108)⟩,⟨Z1484,(R u62 Z2790 62),(R Z5276 u127 127),Z1484⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1600 u96 96),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5333 u26 26) u90 90) u112 112)⟩,⟨Z334,(R Z1842 u52 52),Z3616,(R (R Z5441 u96 96) u124 124)⟩,⟨(R u7 Z720 7),Z2171,Z3864,(R Z5778 u127 127)⟩,⟨Z1108,(R Z2477 u64 64),(R Z4842 u112 112),Z7494⟩⟩,⟨⟨(R u1 Z44 1),(R u65 Z1692 65),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5352 u26 26) u90 90)⟩,⟨(R u65 Z421 65),(R Z1922 u117 117),Z3677,(R (R Z5514 u96 96) u112 112)⟩,⟨Z783,Z2257,Z3886,(R Z6783 u28 28)⟩,⟨(R u71 Z1169 71),(R u116 Z2589 116),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z7594 u28 28)⟩⟩,⟨⟨Z166,Z1737,Z3352,(R (R (R Z5372 u26 26) u90 90) u127 127)⟩,⟨(R (R Z492 u78 78) u90 90),(R u7 Z1984 7),Z3741,(R (R Z5613 u96 96) u117 117)⟩,⟨Z864,Z2339,Z4567,(R Z6875 u104 104)⟩,⟨(R u75 Z1379 75),(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R Z5196 u26 26) u90 90),(R u75 Z1379 75)⟩⟩,⟨⟨Z286,Z1762,Z3456,(R (R (R (R Z5399 u26 26) u90 90) u112 112) u117 117)⟩,⟨(R u14 Z606 14),Z2083,Z3806,(R (R Z5691 u112 112) u124 124)⟩,⟨Z973,Z2401,(R (R (R Z4792 u26 26) u90 90) u112 112),(R Z7401 u28 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z2848 u56 56),(R (R Z5313 u26 26) u90 90),(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1604 u96 96) u127 127),(R u57 Z3019 57),(R (R (R Z5338 u26 26) u90 90) u124 124)⟩,⟨(R u7 Z338 7),(R u116 Z1860 116),Z3633,(R Z5452 u124 124)⟩,⟨(R u71 Z740 71),(R (R Z2187 u110 110) u122 122),Z3874,(R (R Z5821 u112 112) u124 124)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u57 Z2512 57),(R Z4864 u117 117),(R (R Z7518 u88 88) u108 108)⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1703 65),(R u62 (R u57 Z3131 57) 62),(R (R Z5357 u26 26) u90 90)⟩,⟨(R u65 Z430 65),Z1928,Z3692,(R (R Z5571 u112 112) u127 127)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z2261,(R (R (R Z4263 u26 26) u90 90) u96 96),(R Z6802 u108 108)⟩,⟨(R Z1205 u56 56),Z2613,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R Z7741 u28 28)⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),Z1744,Z3372,(R (R Z5377 u26 26) u90 90)⟩,⟨(R u107 (R u75 Z535 75) 107),(R u7 Z1992 7),Z3759,(R (R (R Z5634 u96 96) u112 112) u117 117)⟩,⟨Z909,(R (R Z2346 u110 110) u125 125),(R (R Z4671 u112 112) u127 127),(R Z6995 u28 28)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z2740,(R (R (R Z5201 u26 26) u90 90) u112 112),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R Z295 u78 78),(R Z1814 u67 67),Z3472,(R (R (R Z5404 u26 26) u90 90) u117 117)⟩,⟨(R Z646 u78 78),(R u121 Z2117 121),Z3825,(R Z5710 u112 112)⟩,⟨Z1030,Z2409,(R (R (R Z4797 u26 26) u90 90) u124 124),(R Z7446 u28 28)⟩,⟨(R Z1499 u125 125),(R u57 Z2941 57),(R (R Z5317 u26 26) u90 90),(R Z1499 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3031 57),(R (R (R Z5342 u26 26) u90 90) u96 96)⟩,⟨(R u7 Z342 7),Z1893,Z3644,(R Z5466 u112 112)⟩,⟨(R u75 (R u71 Z748 71) 75),(R u107 (R u75 Z2233 75) 107),Z3878,(R (R (R Z5852 u112 112) u124 124) u127 127)⟩,⟨(R u7 Z1135 7),(R u121 Z2542 121),(R (R Z4887 u112 112) u124 124),(R Z7581 u88 88)⟩⟩,⟨⟨(R u65 Z69 65),Z1720,(R Z3232 u64 64),(R (R (R Z5362 u26 26) u90 90) u127 127)⟩,⟨(R u14 Z453 14),Z1949,Z3710,(R (R Z5596 u96 96) u124 124)⟩,⟨(R u65 Z843 65),Z2295,(R (R (R Z4299 u26 26) u90 90) u117 117),(R (R Z6829 u28 28) u88 88)⟩,⟨(R Z1256 u26 26),(R u116 Z2642 116),(R (R Z5150 u84 84) u112 112),(R (R Z7750 u28 28) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1752,Z3382,(R (R (R Z5390 u26 26) u90 90) u112 112)⟩,⟨Z559,(R u71 Z2018 71),Z3775,(R (R (R Z5648 u96 96) u117 117) u124 124)⟩,⟨(R (R Z914 u84 84) u90 90),(R u62 Z2356 62),(R Z4758 u84 84),(R Z7072 u28 28)⟩,⟨(R Z1469 u30 30),(R u62 Z2777 62),(R (R (R Z5206 u26 26) u90 90) u124 124),(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 Z320 71),Z1822,Z3559,(R (R (R Z5410 u26 26) u90 90) u124 124)⟩,⟨(R u14 Z657 14),(R u121 (R u107 Z2125 107) 121),Z3837,(R (R Z5737 u112 112) u127 127)⟩,⟨Z1070,(R u107 Z2438 107),Z4805,(R Z7463 u104 104)⟩,⟨Z1557,(R u57 Z2947 57),(R (R Z5322 u26 26) u90 90),Z1557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1574,(R u121 Z2962 121),(R (R Z5328 u26 26) u90 90)⟩,⟨(R u71 Z331 71),Z1831,Z3610,(R Z5424 u112 112)⟩,⟨(R u7 Z713 7),Z2157,Z3861,(R (R Z5772 u112 112) u124 124)⟩,⟨Z1082,Z2463,(R (R Z4836 u96 96) u124 124),(R Z7480 u104 104)⟩⟩,⟨⟨(R u1 Z40 1),(R u1 Z1666 1),(R (R Z3092 u52 52) u64 64),(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117)⟩,⟨(R u71 Z365 71),Z1919,Z3661,(R (R Z5492 u112 112) u124 124)⟩,⟨(R u14 Z771 14),Z2254,Z3883,(R Z6309 u28 28)⟩,⟨(R u7 Z1146 7),(R Z2581 u52 52),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z7591 u28 28)⟩⟩,⟨⟨Z141,Z1729,Z3323,(R (R Z5368 u26 26) u90 90)⟩,⟨(R Z488 u78 78),(R (R Z1975 u110 110) u118 118),Z3735,(R (R Z5610 u96 96) u112 112)⟩,⟨(R u65 Z853 65),Z2332,(R (R Z4441 u96 96) u112 112),(R (R Z6843 u28 28) u104 104)⟩,⟨(R u121 Z1280 121),(R u116 Z2695 116),(R (R Z5193 u26 26) u90 90),(R Z7812 u108 108)⟩⟩,⟨⟨Z247,Z1758,Z3452,(R (R (R Z5396 u26 26) u90 90) u127 127)⟩,⟨(R u75 Z575 75),Z2052,Z3801,(R Z5665 u112 112)⟩,⟨(R (R Z966 u67 67) u84 84),(R u62 Z2365 62),(R (R Z4787 u26 26) u90 90),(R Z7164 u104 104)⟩,⟨Z1485,(R u62 Z2792 62),(R Z5299 u117 117),Z1485⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1601 u96 96) u127 127),(R u62 (R u57 Z2970 57) 62),(R (R Z5334 u26 26) u90 90)⟩,⟨(R u7 Z335 7),(R u116 Z1847 116),Z3619,Z5444⟩,⟨(R u7 Z725 7),(R (R (R Z2183 u108 108) u110 110) u122 122),Z3866,(R Z5782 u127 127)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z2480 u64 64),(R Z4847 u124 124),(R Z7497 u108 108)⟩⟩,⟨⟨(R u65 Z62 65),(R u65 Z1694 65),(R u62 (R u57 Z3125 57) 62),(R (R Z5353 u26 26) u90 90)⟩,⟨(R u65 Z422 65),(R Z1923 u117 117),Z3689,(R (R Z5519 u96 96) u124 124)⟩,⟨(R (R Z805 u78 78) u96 96),Z2258,(R (R Z4189 u26 26) u90 90),Z6790⟩,⟨(R u71 Z1172 71),(R u116 Z2590 116),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z7596 u28 28) u119 119)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1739,Z3353,(R (R Z5374 u26 26) u90 90)⟩,⟨(R u107 (R u75 Z523 75) 107),(R u7 Z1986 7),Z3754,(R (R Z5615 u96 96) u124 124)⟩,⟨Z877,(R (R Z2342 u110 110) u125 125),Z4627,(R Z6961 u28 28)⟩,⟨Z1385,Z2722,(R (R Z5197 u26 26) u90 90),Z1385⟩⟩,⟨⟨Z289,Z1765,Z3458,(R (R (R (R Z5401 u26 26) u90 90) u112 112) u124 124)⟩,⟨(R u14 Z609 14),(R u57 Z2089 57),Z3808,(R (R Z5692 u112 112) u127 127)⟩,⟨Z976,Z2403,(R (R Z4793 u26 26) u90 90),(R Z7413 u28 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u57 Z2938 57),(R (R (R Z5314 u26 26) u90 90) u96 96),(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1605 u127 127),(R u57 Z3020 57),(R (R (R Z5339 u26 26) u90 90) u127 127)⟩,⟨(R u7 Z339 7),(R (R Z1866 u104 104) u108 108),Z3635,(R Z5457 u112 112)⟩,⟨(R u75 (R u71 Z742 71) 75),(R u107 Z2226 107),Z3875,(R (R Z5845 u112 112) u124 124)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R u57 Z2518 57),(R Z4866 u124 124),(R (R Z7526 u28 28) u104 104)⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1704 65),(R u62 Z3191 62),(R (R Z5358 u26 26) u90 90)⟩,⟨(R u65 Z431 65),Z1931,Z3694,(R (R Z5586 u124 124) u127 127)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z2262,(R (R Z4269 u26 26) u90 90),(R Z6808 u28 28)⟩,⟨Z1235,(R Z2634 u52 52),(R (R Z5100 u84 84) u124 124),(R Z7742 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1746,Z3373,(R (R (R Z5378 u26 26) u90 90) u117 117)⟩,⟨(R u75 (R Z540 u67 67) 75),(R u7 Z1993 7),Z3760,(R (R (R Z5636 u96 96) u112 112) u124 124)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2347 u125 125),(R Z4691 u127 127),(R (R Z6996 u28 28) u104 104)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z2741,(R (R Z5202 u26 26) u90 90),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z1818,Z3475,(R (R (R Z5406 u26 26) u90 90) u124 124)⟩,⟨(R Z647 u78 78),(R u121 Z2119 121),Z3830,(R Z5730 u124 124)⟩,⟨Z1044,Z2411,(R (R (R Z4798 u26 26) u90 90) u127 127),(R Z7447 u28 28)⟩,⟨Z1553,(R u57 Z2942 57),(R (R Z5319 u26 26) u90 90),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1630 u30 30) u64 64),(R u57 Z3033 57),(R (R (R Z5344 u26 26) u90 90) u96 96)⟩,⟨(R u7 Z343 7),Z1894,Z3645,Z5468⟩,⟨(R u75 (R u71 Z749 71) 75),(R u107 (R u75 Z2234 75) 107),Z3879,(R (R Z5858 u117 117) u124 124)⟩,⟨(R u7 Z1137 7),(R u121 Z2547 121),(R (R Z4888 u112 112) u127 127),(R (R Z7584 u88 88) u108 108)⟩⟩,⟨⟨(R u65 Z70 65),Z1723,(R Z3233 u64 64),(R (R Z5363 u26 26) u90 90)⟩,⟨(R u14 Z458 14),Z1957,Z3713,(R (R Z5601 u96 96) u112 112)⟩,⟨(R u65 Z845 65),Z2316,(R (R (R Z4307 u26 26) u90 90) u124 124),(R Z6832 u88 88)⟩,⟨(R u121 Z1274 121),(R u116 Z2643 116),(R (R Z5155 u84 84) u124 124),(R (R Z7754 u28 28) u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1753,Z3384,(R (R Z5391 u26 26) u90 90)⟩,⟨Z561,(R u71 Z2021 71),Z3776,(R (R (R Z5652 u96 96) u124 124) u127 127)⟩,⟨(R (R Z916 u84 84) u90 90),(R u62 (R u14 Z2358 14) 62),(R (R Z4761 u84 84) u112 112),(R Z7077 u104 104)⟩,⟨(R Z1470 u30 30),(R u62 Z2780 62),(R (R (R Z5207 u26 26) u90 90) u127 127),(R Z1470 u30 30)⟩⟩,⟨⟨(R u71 Z321 71),Z1823,Z3589,(R (R (R Z5411 u26 26) u90 90) u127 127)⟩,⟨(R u14 Z663 14),(R u121 Z2126 121),Z3854,(R Z5739 u117 117)⟩,⟨(R Z1072 u117 117),(R u107 Z2440 107),(R Z4806 u112 112),(R Z7464 u108 108)⟩,⟨Z1558,(R u57 Z2948 57),(R (R (R Z5323 u26 26) u90 90) u117 117),Z1558⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15088 ok15088)
