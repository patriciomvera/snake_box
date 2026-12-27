import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s36476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 1035944469373550632) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504384708614) (lf 134702523547656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808136231) (lf 101165002129428) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 116553870016519) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 7231916392896497319958) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 1116994971229945914) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 15301689444) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 5460866824533992112136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16376496348) (lf 855785095276511268) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143888236565) (lf 9150404801462079504412) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 8855401031261475225664) (lf 106115691405471) (lf 106115691405471)) (node (lf 122059885199514) (lf 7969930263337716285448) (lf 122059885199514) (lf 122059885199514)) (lf 3195179))) (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 102266124582956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564253833) (lf 1103490769752735756) (lf 14564253833) (lf 14564253833)) (node (lf 9076870067985174806694) (lf 6494001592850987663380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 12483387450) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 1103512761730449446) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 8781623039076013375510) (lf 974931) (lf 974931))) (node (node (lf 954848892909928580) (lf 1117009264881107028) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 8412553067204515938358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653084887) (lf 7674512142180183867400) (lf 135804653084887) (lf 135804653084887)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 8855464061865049227292) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 8412679180088710447180) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825364418639) (lf 8191020978444014092300) (lf 69825364418639) (lf 69825364418639)) (lf 3244351))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 1333088032240467976) (lf 9150404810258172526636) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13758980291) (lf 1103503964429336596) (lf 13758980291) (lf 13758980291)) (node (lf 1630363545428901930) (lf 7969849205141493235732) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 15301640203) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 12885934144) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 1103512762401538096) (lf 132506252353741) (lf 132506252353741)) (node (lf 2040053) (lf 792723697592205344) (lf 2040053) (lf 2040053))) (node (node (lf 963857191810515078) (lf 954848888546983964) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576050203) (lf 8412724203990356328502) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 747672307484590088) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 972878686393663536) (lf 3260687) (lf 3260687))) (node (node (lf 53328528793629) (lf 13690830888) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235342531) (lf 1080980466318524500) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 792710503452639244) (lf 53332287299617) (lf 53332287299617)) (lf 3162443))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 8855401020266358947884) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 134701314785312) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856897071) (lf 882787994900365334) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731785) (lf 1032199) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 136353669906516) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 1103496271069052996) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 114361557975072) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1026922978078392378) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 8191102041038283653128) (lf 15101272277) (lf 15101272277)) (node (lf 3277089) (lf 972886383511928902) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 1008908577555300392) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1080987063388291168) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 6124994653782087483412) (lf 15504007363) (lf 15504007363)) (lf 3391829)))) (node (node (node (node (lf 286727) (lf 3424613) (lf 286727) (lf 286727)) (node (lf 1026915284114751620) (lf 1008923970718318632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430036163) (lf 1103492968507588616) (lf 14430036163) (lf 14430036163)) (node (lf 15504007367) (lf 936830091722489876) (lf 15504007367) (lf 15504007367))) (node (node (lf 1663115) (lf 125353654517800) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 117659958689846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 1103503965503078436) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 855785094336987158) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161191059) (lf 1008911876090232843) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 15435907174) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 828739306377019400) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563509310) (lf 999900283352629284) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214830101) (lf 8486367050803601473564) (lf 2214830101) (lf 2214830101)) (node (lf 105015911309471) (lf 8486511185782886891584) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810589) (lf 666609712812425228) (lf 1810589) (lf 1810589)) (lf 3326251))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 117659287601196) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564237449) (lf 1103512759985618956) (lf 14564237449) (lf 14564237449)) (node (lf 16712081639) (lf 7305658332095684329492) (lf 16712081639) (lf 16712081639))) (node (node (lf 7527046280383705464964) (lf 13690830855) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 131953878499386) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418129) (lf 1103492970789290026) (lf 62127843418129) (lf 62127843418129)) (node (lf 1666396739890462770) (lf 855768595756744730) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558702747780) (lf 1035951068658057312) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 6051207670890045292552) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 9150666010240467468316) (lf 2080595991) (lf 2080595991)) (node (lf 12953518256) (lf 8412679184486756958292) (lf 12953518256) (lf 12953518256)) (node (lf 12913288357382309134366) (lf 828744804203675660) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 837764097147093036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1103473178237517846) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 7969876226739257507860) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302663) (lf 868359) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 125358016593996) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101206673) (lf 134703731900490) (lf 15101206673) (lf 15101206673)) (node (lf 8523817079) (lf 101166210138144) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780949) (lf 85770363011100) (lf 2214780949) (lf 2214780949)) (node (lf 104466155454634) (lf 1035927978309894198) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510288983) (lf 882780298318970888) (lf 6510288983) (lf 6510288983)) (node (lf 3277079) (lf 8191327243009885143088) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777233) (lf 15301640232) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 8855446079352376918102) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 891789696731185164) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342667))) (node (node (node (lf 1122439) (lf 10470088732) (lf 1122439) (lf 1122439)) (node (lf 3020251173) (lf 1008900882987483180) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898132676) (lf 134703328296992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 6493992586751244533782) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5436088337) (lf 918834384642424843) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880016) (lf 126458199326806) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1744981) (lf 1103496271203270726) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 972881979022753824) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845061103626) (lf 10469851164) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 1080966172667363386) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117015867454570708) (lf 7969786148149640167432) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309861) (lf 972888582535184458) (lf 3309861) (lf 3309861))) (node (node (lf 12013854883) (lf 102263037575208) (lf 12013854883) (lf 12013854883)) (node (lf 15369674949) (lf 1117018060370149476) (lf 15369674949) (lf 15369674949)) (node (lf 195719848542276) (lf 7969669061156398088212) (lf 195719848542276) (lf 195719848542276)) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 1035953265466703912) (lf 56627600613411) (lf 56627600613411)) (node (lf 127008023044291) (lf 1103512759717183496) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911015) (lf 6493992585651732906004) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 11543830572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 12214681654) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 134702523793446) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107185) (lf 972878684648833046) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 1080969471201902603) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 16107044970) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907527) (lf 5682263782215928414216) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 8191327236412815376420) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 8412679153700431380508) (lf 121506572230797) (lf 121506572230797)) (node (lf 860289795624386718) (lf 1026926275271098432) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 6493920523659648335884) (lf 14832804045) (lf 14832804045)) (lf 3244337))) (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 11543593004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712265) (lf 1103473178103300116) (lf 1712265) (lf 1712265)) (node (lf 1974501) (lf 828759098391920660) (lf 1974501) (lf 1974501))) (node (node (lf 385031) (lf 14362402902) (lf 385031) (lf 385031)) (node (lf 11745452199) (lf 116561118134336) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 134702523875376) (lf 14027448525) (lf 14027448525)) (node (lf 2007219) (lf 972862187813208090) (lf 2007219) (lf 2007219))) (node (node (lf 3691241495) (lf 1035953267681312868) (lf 3691241495) (lf 3691241495)) (node (lf 136352328261814) (lf 8486367065097252634678) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804116066455) (lf 7010438362724686807048) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 8781587019075087368230) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 963864884028997672) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 8412724220483030745172) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 7010456379322219577356) (lf 123710025162911) (lf 123710025162911)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 9150503889449974857772) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 1103489670912180246) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 8191327227616722354196) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 16107044871) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 136353133035596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 134706147819630) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 882802288551657504) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959255) (lf 8264916049926136627228) (lf 5972959255) (lf 5972959255)) (node (lf 855786745484361882) (lf 7896071256936496496698) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901717) (lf 972852292208558088) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 972881985465417790) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820304) (lf 16643981352) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505150469) (lf 1035945570495938646) (lf 55530505150469) (lf 55530505150469)) (node (lf 123709823844560) (lf 828753600296828940) (lf 123709823844560) (lf 123709823844560)) (lf 3490125))) (node (node (node (lf 1122313) (lf 1026906483658555399) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 134705073340448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 828753600967917590) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940557) (lf 1008906378532012043) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 14362329174) (lf 3959840787) (lf 3959840787)) (node (lf 1531270608053633044) (lf 1103496271471706186) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924184) (lf 999917870841004064) (lf 25233924184) (lf 25233924184))) (node (node (lf 10537361555) (lf 7084369465202851627036) (lf 10537361555) (lf 10537361555)) (node (lf 69823216705583) (lf 918839885556187200) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967005387) (lf 936849886690279432) (lf 14967005387) (lf 14967005387)) (node (lf 3260711) (lf 999913478834339920) (lf 3260711) (lf 3260711))) (node (node (lf 8338730055520019054755) (lf 105560230330408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 1103463281693196296) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789605) (lf 7010456383720266088468) (lf 15369789605) (lf 15369789605)) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 131948912394280) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277897) (lf 1103478675124649996) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526599) (lf 7305649324896429572116) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1103492970520854566) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 7969876227838769135638) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704491029) (lf 112157300195339) (lf 5704491029) (lf 5704491029)) (node (lf 100617327796375) (lf 16107159664) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 6272559592575707807752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935))) (node (node (lf 120956816408716) (lf 8486511165991677591580) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738356162593) (lf 1035933475868033088) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701911) (lf 7305577262904345001996) (lf 69825498701911) (lf 69825498701911)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 6863008545114027376684) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175202411205714526218) (lf 1103489670777962516) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61030076604459) (lf 936849887495585812) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 15033491552) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (node (lf 16174948559) (lf 1103492971191943216) (lf 16174948559) (lf 16174948559)) (node (lf 1859795) (lf 7674701303260138422298) (lf 1859795) (lf 1859795))) (node (node (lf 100615985488019) (lf 136348502573176) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 918834387998048310) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 7969669054559328321544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326221) (lf 855785096081817648) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 94566456066088) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1008922873220038740) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 7674539165976971395084) (lf 1843297) (lf 1843297)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 9150539918246993887276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 1103500666028621846) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574827) (lf 747680004065984534) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 16643981319) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 125358553464916) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 1103500668712976446) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 104465953177632) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972860937) (lf 102265050841116) (lf 5972860937) (lf 5972860937)) (node (lf 532525) (lf 9150449853951027707962) (lf 532525) (lf 532525)) (node (lf 136903762043093) (lf 828753600028393480) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326235) (lf 936856486981271620) (lf 3326235) (lf 3326235))) (node (node (lf 3422855203) (lf 100064014286888) (lf 3422855203) (lf 3422855203)) (node (lf 11953940565910645915652) (lf 9150612004428334268512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181492323) (lf 909828289194442764) (lf 7181492323) (lf 7181492323)) (lf 3260753))) (node (node (node (lf 1138699) (lf 327691) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 94566456573996) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1103478676735262756) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317645164718) (lf 7969741119849947774998) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 936845489248239752) (lf 100064618856502) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12550824099) (lf 131956428636256) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1103503968455868496) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521802424) (lf 828759099465662500) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550660251) (lf 8264961085922410414108) (lf 12550660251) (lf 12550660251)) (node (lf 96111964126363120197550110) (lf 954868682575216704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060556353738) (lf 7969849198544423469064) (lf 122060556353738) (lf 122060556353738)) (node (lf 3424553) (lf 1071978769453793374) (lf 3424553) (lf 3424553))) (node (node (lf 55528088969221) (lf 112157300195368) (lf 55528088969221) (lf 55528088969221)) (node (lf 56630687883331) (lf 1103472077786349576) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307497435301) (lf 7969687075554907602964) (lf 130307497435301) (lf 130307497435301)) (lf 3375457))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 116555346772008) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854511622) (lf 1103486371437723656) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13208400242012121219142) (lf 855765297221861396) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155211) (lf 116557292929064) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 1103492970386636836) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 7305703369191469744150) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 918839882200645639) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 131956697071716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834291348) (lf 5682227753418909384712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 891813892295540772) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 7896071240443822080028) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 9150548936441364922432) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843421) (lf 8191327221019652587528) (lf 1843421) (lf 1843421)) (lf 3244331))) (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630345) (lf 1103492968776024076) (lf 1630345) (lf 1630345)) (node (lf 16175128805) (lf 828753600833699860) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552966797) (lf 12885426183) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434573) (lf 1103478677137915946) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 738675003700281370) (lf 974899) (lf 974899))) (node (node (lf 116558702747794) (lf 1035945571099918422) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925142) (lf 8486340043499488362550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 7969660047360073564168) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 9150611967044938924060) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 8486466156383682871372) (lf 106115624272048) (lf 106115624272048)) (node (lf 12913153249393488019486) (lf 8781316788803793485836) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3277119))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732508168) (lf 819749698637578284) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13893198019) (lf 1103512760522489876) (lf 13893198019) (lf 13893198019)) (node (lf 1630361895557480490) (lf 8781505944386189901844) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 15436144742) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 116561923440716) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 134702926594110) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007269) (lf 101166075904032) (lf 2007269) (lf 2007269))) (node (node (lf 963870385950048390) (lf 1008892084880736284) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276699) (lf 8486511180285328752694) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 792708304429383688) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 999900284157935664) (lf 3293455) (lf 3293455))) (node (node (lf 6509830175) (lf 14227767336) (lf 6509830175) (lf 6509830175)) (node (lf 14161633475) (lf 116556689129556) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 101164465258508) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195211))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 9150548925446248644652) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 134701985955872) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574799) (lf 936831191234117654) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473609) (lf 1106046) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 14228111444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 1103500669115629636) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 118759604551712) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 123155772080156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 1035930175990972474) (lf 35738356244511) (lf 35738356244511)) (node (lf 136904298930389) (lf 8781397851398063046664) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326241) (lf 999907981276201030) (lf 3326241) (lf 3326241))) (node (node (lf 12013838499) (lf 1035930175722176552) (lf 12013838499) (lf 12013838499)) (node (lf 14295867589) (lf 1080987064327864416) (lf 14295867589) (lf 14295867589)) (node (lf 15504007331) (lf 6493929535256949604372) (lf 15504007331) (lf 15504007331)) (lf 3424597)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 1080981565829988392) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503777987) (lf 1103496267042521096) (lf 15503777987) (lf 15503777987)) (node (lf 15504007335) (lf 972858889278324756) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155085) (lf 126453166161960) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 123157516910646) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 1103512761596231716) (lf 14027448523) (lf 14027448523)) (node (lf 202317723467824) (lf 882806692101259286) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403111059) (lf 1026926274868150279) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 131956831289446) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 7674476113383164837896) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 1071957877390688292) (lf 3162371) (lf 3162371))) (node (node (lf 1946329101) (lf 8855301932278463594524) (lf 1946329101) (lf 1946329101)) (node (lf 7084410014100092207262) (lf 8855446067257749012544) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305045) (lf 6051198665889813790732) (lf 15101305045) (lf 15101305045)) (lf 3522861))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 123156845821996) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613961) (lf 1103464382010146836) (lf 1613961) (lf 1613961)) (node (lf 1974503) (lf 7674593213570546450452) (lf 1974503) (lf 1974503))) (node (node (lf 7527046286980976582794) (lf 13690830859) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502292496) (lf 1103500667370799146) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 882790193923620890) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 123152416636939) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 7896071254737473241142) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976631495) (lf 6124994647185017716744) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 7969885243834116915238) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1116978477951549468) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 963886875604074580) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 7969669056758351577100) (lf 15101321431) (lf 15101321431)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 7896071249239915102252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 1103478675795738646) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 7969885233938512265236) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 1106026) (lf 1433735) (lf 1433735)) (node (lf 62125695639569) (lf 126457528238156) (lf 62125695639569) (lf 62125695639569)) (node (lf 16174948497) (lf 134704134553680) (lf 16174948497) (lf 16174948497)) (node (lf 8121147495) (lf 972868784883023904) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675913) (lf 94568469331996) (lf 1543675913) (lf 1543675913)) (node (lf 104466155454618) (lf 100064014712886) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901719) (lf 891787497707929608) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 8781623053369664536624) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293661) (lf 15435874344) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 1008923972731666518) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709958095064) (lf 936825693675978764) (lf 123709958095064) (lf 123709958095064)) (lf 3375437))) (node (node (node (lf 1237127) (lf 10469212171) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1026915281496997932) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 134703462531104) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 828752501456273430) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436219409) (lf 954863185621057590) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564863632) (lf 14362165334) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 1103500669249847366) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 972885277557686304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 102815008792731) (lf 131951865233436) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956079) (lf 102263037968442) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967087307) (lf 855785093397463048) (lf 14967087307) (lf 14967087307)) (node (lf 3162407) (lf 999910180299456586) (lf 3162407) (lf 3162407))) (node (node (lf 15235080355) (lf 963875879145439272) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 1117019159881777254) (lf 14295801989) (lf 14295801989)) (node (lf 195719848542244) (lf 693635708623208468) (lf 195719848542244) (lf 195719848542244)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 125352782102568) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489704943750) (lf 1103463281961631756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 828752501322055700) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 11543085067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1103486373450989606) (lf 13893198023) (lf 13893198023)) (node (lf 16175194321) (lf 999900282413105174) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 16643981418) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 666607513789169672) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 8486466129995403804700) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 8855464081656258527296) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 828743704692031500) (lf 14832803997) (lf 14832803997)) (lf 3260721))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 131952938975276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1777801) (lf 1103478675661520916) (lf 1777801) (lf 1777801)) (node (lf 2040037) (lf 7969786154746709934100) (lf 2040037) (lf 2040037))) (node (node (lf 647199) (lf 14362001419) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 117660629778496) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 1103486374122078256) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 828753601236353050) (lf 2023651) (lf 2023651))) (node (node (lf 5838725143) (lf 125352782102535) (lf 5838725143) (lf 5838725143)) (node (lf 16644513974) (lf 864791191127326774) (lf 16644513974) (lf 16644513974)) (node (lf 9076798002144061571270) (lf 7231799291609604079624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 8191327237512327004198) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1008900880973791272) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 8486511196778003169364) (lf 6644359235) (lf 6644359235)) (node (lf 14967038159) (lf 7231817308207136849932) (lf 14967038159) (lf 14967038159)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 918828890439909420) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104460) (lf 1103490770423824406) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080994217999302828) (lf 8781623037976501747732) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695919) (lf 16107233392) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 13691240524) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5704933443) (lf 1103489673596534846) (lf 5704933443) (lf 5704933443)) (node (lf 8523800663) (lf 891809487940616224) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972877321) (lf 8412490002516081475612) (lf 5972877321) (lf 5972877321)) (node (lf 532539) (lf 8265006138411358617658) (lf 532539) (lf 532539)) (node (lf 8120967257) (lf 828752500516749320) (lf 8120967257) (lf 8120967257)) (node (lf 3244315) (lf 999903583229689918) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1032232) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 1117010363385987158) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 7969741114352389636108) (lf 1859683) (lf 1859683)) (lf 3178833))) (node (node (node (lf 2751602697) (lf 1116978478555529244) (lf 2751602697) (lf 2751602697)) (node (lf 3020201997) (lf 1035922480751755308) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898083468) (lf 134706147213344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361574202983892762670) (lf 7231871356900223533078) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879456905) (lf 1026920779659116598) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 125359358771296) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 1103500669518282826) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130745) (lf 828753601907441700) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550643867) (lf 7527091322972686172188) (lf 12550643867) (lf 12550643867)) (node (lf 69823216705567) (lf 7896161332227578953792) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967005339) (lf 972878683709308936) (lf 14967005339) (lf 14967005339)) (node (lf 3309863) (lf 1071971072872398928) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 105561572507688) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1103464381204840456) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 7231817312605183361044) (lf 15906676933) (lf 15906676933)) (lf 3244383)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 131949851967528) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335815) (lf 134702523580428) (lf 14564335815) (lf 14564335815)) (node (lf 135805726941383) (lf 7674584206371291693076) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 12214919222) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 112162668904506) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1103496269055787046) (lf 16040714439) (lf 16040714439)) (node (lf 16174948529) (lf 8191246163922941165590) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108525670547) (lf 112158642372619) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 16644030584) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 6493920521460625080328) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 8855446047466539712540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362477601) (lf 9150666030031676768320) (lf 4362477601) (lf 4362477601)) (node (lf 53332690001951) (lf 7453151215494289850380) (lf 53332690001951) (lf 53332690001951)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 8486322023603420708908) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1103490770289606676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 972878684514615316) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 15033171979) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 12885770304) (lf 16040583343) (lf 16040583343)) (node (lf 15101206733) (lf 1103496269726875696) (lf 15101206733) (lf 15101206733)) (node (lf 1859763) (lf 8191210137324945391642) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 10469310492) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341803) (lf 8265105215404137693238) (lf 4228341803) (lf 4228341803)) (node (lf 9076798002144061472918) (lf 8191029983444245594120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 891813893100847152) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 12214255656) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1035944469642133588) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 7969687071156861091852) (lf 53332690018385) (lf 53332690018385)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654346) (lf 954857687458938924) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871749) (lf 1103503964563554326) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929871) (lf 792716001010778134) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 16644104312) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 126458065109076) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 1103503967247908926) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 107764488110112) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959241) (lf 105563585773596) (lf 5972959241) (lf 5972959241)) (node (lf 532509) (lf 8486457139288823463994) (lf 532509) (lf 532509)) (node (lf 15101272279) (lf 7305658325498614562824) (lf 15101272279) (lf 15101272279)) (node (lf 3391773) (lf 972885284000301124) (lf 3391773) (lf 3391773))) (node (node (lf 2886000675) (lf 864793387331960872) (lf 2886000675) (lf 2886000675)) (node (lf 13758931139) (lf 1026943868799320160) (lf 13758931139) (lf 13758931139)) (node (lf 15504023779) (lf 936849886958714892) (lf 15504023779) (lf 15504023779)) (lf 3293521))) (node (node (node (lf 106507) (lf 105557411561479) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 9150666019036560490540) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 134702523777060) (lf 6376005711) (lf 6376005711)) (node (lf 131957436039342) (lf 8191102048734865047574) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1204243) (lf 918836583665713163) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 136354475212896) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 1103512764549021776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007277) (lf 7305703376888051138596) (lf 2007277) (lf 2007277))) (node (node (lf 12550627475) (lf 8412535038512355262492) (lf 12550627475) (lf 12550627475)) (node (lf 96114251522628260181950494) (lf 8265105220901695832128) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060556353690) (lf 7969885227341442498568) (lf 122060556353690) (lf 122060556353690)) (node (lf 3457321) (lf 7969930296323065118788) (lf 3457321) (lf 3457321))) (node (node (lf 10773096719422698307588) (lf 112158642372648) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687948871) (lf 1103473177297993736) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 738671705165398036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 1117009263874179112) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768159698950) (lf 1103489669972656136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 882786895388737556) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 117656804573224) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 112162400469046) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 1103496268921569316) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713616) (lf 7674638250666331865110) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10403094675) (lf 918839882200645643) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 136354743648356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 630578716770140168) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 936849888569327652) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15944730714125) (lf 8265006121918684200988) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 963875881829974080) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 5534689831825006821388) (lf 1810645) (lf 1810645)) (lf 3260715))) (node (node (node (lf 1597575) (lf 3539307) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 112161729380396) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712325) (lf 1103496267310956556) (lf 1712325) (lf 1712325)) (node (lf 16711999717) (lf 7010510426915794632724) (lf 16711999717) (lf 16711999717))) (node (node (lf 6346382602072256233604) (lf 12886007872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 1103489672254357546) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 747682203089240090) (lf 811091) (lf 811091))) (node (node (lf 116558232961156) (lf 1117010364392734806) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076626847213796245654) (lf 8855274924974350483510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 5682272789415183171592) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 972878685722574886) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 1026906485403975708) (lf 4228128799) (lf 4228128799)) (node (lf 12953567416) (lf 1026932873683042380) (lf 12953567416) (lf 12953567416)) (node (lf 12913288357932668928030) (lf 6124994649384040972300) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309887))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 8486340038001930223660) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 134700240994326) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164155175485482) (lf 7453367392674450538516) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433739) (lf 15435874315) (lf 1433739) (lf 1433739)) (node (lf 62125695672361) (lf 117661435084876) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 134703329247300) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007253) (lf 972867685371379744) (lf 2007253) (lf 2007253))) (node (node (lf 963870386419851398) (lf 85769020833820) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911211163) (lf 1008906380545622070) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401685) (lf 101164196823048) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223))) (node (node (lf 4362346525) (lf 14362001448) (lf 4362346525) (lf 4362346525)) (node (lf 15235375299) (lf 9150666041026793046100) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315872) (lf 855760899175350284) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244363))) (node (node (node (lf 319495) (lf 9060024331) (lf 319495) (lf 319495)) (node (lf 3288703019) (lf 8412724198492798189612) (lf 3288703019) (lf 3288703019)) (node (lf 130306155323533) (lf 16443179040) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 972859988789952534) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957257) (lf 1032203) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880044) (lf 123159664394326) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728707) (lf 1103503967650562116) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 122058139484192) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404098780955983101962) (lf 125354795368476) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956091) (lf 8855473085556978401338) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885013) (lf 828759097586614280) (lf 16711885013) (lf 16711885013)) (node (lf 3195173) (lf 1071965575314260038) (lf 3195173) (lf 3195173))) (node (node (lf 15235063971) (lf 102261695397928) (lf 15235063971) (lf 15235063971)) (node (lf 15369609413) (lf 1117018059967381604) (lf 15369609413) (lf 15369609413)) (node (lf 1035953273856082082) (lf 828744804740546580) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473749)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 125355869642884) (lf 1117010363385823272) (lf 125355869642884) (lf 125355869642884)) (node (lf 14430101703) (lf 1103500665089097736) (lf 14430101703) (lf 14430101703)) (node (lf 16577847527) (lf 6125057704176870785044) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 9329000488) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 125356540198966) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 1103475378334548006) (lf 14027448519) (lf 14027448519)) (node (lf 16175194349) (lf 891813891356016662) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 1035933476472012864) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 136354877866086) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 7969624018563054534664) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 7969885242734605287460) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 864776898818342940) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864796144299262110) (lf 9150593972437638709312) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305037) (lf 6124985642184786214924) (lf 15101305037) (lf 15101305037)) (lf 3178801))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 125355869110316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1777873) (lf 134700106776596) (lf 1777873) (lf 1777873)) (node (lf 2040039) (lf 7969741118750436147220) (lf 2040039) (lf 2040039))) (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 12483280954) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226540220432) (lf 1103503965905731626) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007267) (lf 891797393312579610) (lf 2007267) (lf 2007267))) (node (node (lf 3691175955) (lf 1080987063388209163) (lf 3691175955) (lf 3691175955)) (node (lf 12886417590) (lf 8265006136212335362102) (lf 12886417590) (lf 12886417590)) (node (lf 122609976533143) (lf 6493929528659879837704) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 7969903258232626429990) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 11543085096) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 8855401042256591503444) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 6051225687487578062860) (lf 15101321423) (lf 15101321423)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 8265006130714777223212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 134702523662358) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7674755343157132083220) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 868363) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 13691076684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8855446076609906966672) (lf 134704671424600) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147479) (lf 1071947978161569824) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972877333) (lf 7527046286976412385308) (lf 5972877333) (lf 5972877333)) (node (lf 104466155389082) (lf 1080963974583681078) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769429) (lf 909801896485847048) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522841) (lf 891817192172601406) (lf 3522841) (lf 3522841))) (node (node (lf 6509830161) (lf 868392) (lf 6509830161) (lf 6509830161)) (node (lf 55531042021443) (lf 9150611998930776129622) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709958095056) (lf 972854491231813644) (lf 123709958095056) (lf 123709958095056)) (lf 3391821))) (node (node (node (lf 1368199) (lf 10470121500) (lf 1368199) (lf 1368199)) (node (lf 3020251149) (lf 1035922479409578028) (lf 3020251149) (lf 3020251149)) (node (lf 8707800064226900869260) (lf 134704133701664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110620845065368920025317422) (lf 7969732112650693017622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 963870384875814966) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 1103503967784779846) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 25233924214) (lf 972886377069330464) (lf 25233924214) (lf 25233924214))) (node (node (lf 10671595675) (lf 136349911810076) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956063) (lf 1080966173606936634) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967087259) (lf 882806691161735176) (lf 14967087259) (lf 14967087259)) (node (lf 3211559) (lf 1071967774337515594) (lf 3211559) (lf 3211559))) (node (node (lf 12013887651) (lf 1008911876090232872) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 131949851967594) (lf 15369543813) (lf 15369543813)) (node (lf 1603336999258325028) (lf 6051225691885624573972) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 126450951569448) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564253893) (lf 134699569905676) (lf 14564253893) (lf 14564253893)) (node (lf 16577781927) (lf 7010501419716539875348) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098442) (lf 11543863340) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1103489671985922086) (lf 14966972619) (lf 14966972619)) (node (lf 16175194289) (lf 1071957876451164182) (lf 16175194289) (lf 16175194289))) (node (node (lf 7748434236364146507923) (lf 105562176995392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1032298) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 6051198663690790535176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 828759099599880230) (lf 3293443) (lf 3293443))) (node (node (lf 86321998758028) (lf 9150548916650155622428) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592305) (lf 1026926276613275712) (lf 4362592305) (lf 4362592305)) (node (lf 14832738461) (lf 7010429357724455305228) (lf 14832738461) (lf 14832738461)) (lf 3309873))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 136350985551916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882010476680) (lf 134702523645972) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2040049) (lf 855785094202769428) (lf 2040049) (lf 2040049))) (node (node (lf 647215) (lf 14362435670) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 1103489672657010736) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023635) (lf 7674611231267590848538) (lf 2023635) (lf 2023635))) (node (node (lf 5838921751) (lf 131948912394251) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 8855301946572114755638) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191327264458147414166) (lf 7305586267904576503816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260685) (lf 8781623047872106397734) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 1035922479140667432) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 8855446078252865290324) (lf 13356277955) (lf 13356277955)) (node (lf 14967038111) (lf 7305604284502109274124) (lf 14967038111) (lf 14967038111)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649251) (lf 7896161321232462676012) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495237412451287052) (lf 1103492969447112726) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 6125012669280108625942) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 16107044875) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 117661971955796) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 1103490773108179006) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 936845484885409824) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214764553) (lf 9150359765465805717532) (lf 2214764553) (lf 2214764553)) (node (lf 483373) (lf 8412580091001303466042) (lf 483373) (lf 483373)) (node (lf 123709622509781) (lf 7305649318299359805448) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277083) (lf 1071961177267748926) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 837769590141796392) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 117656200757334) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913040483) (lf 7674638245168773726220) (lf 6913040483) (lf 6913040483)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 327687) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068262641749675245580) (lf 1080958476085968940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 1103473179177041956) (lf 1695823) (lf 1695823)) (node (lf 131957436235982) (lf 7305658333195195957270) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14026940553) (lf 100062672109579) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 126458870415456) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1103512764146368586) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775325369) (lf 7305658340891777351716) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102815008776339) (lf 7822239228152575868956) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216672815) (lf 8265096213702441074752) (lf 69823216672815) (lf 69823216672815)) (node (lf 14966939803) (lf 999900281473581064) (lf 14966939803) (lf 14966939803)) (node (lf 3326247) (lf 999917876880851032) (lf 3326247) (lf 3326247))) (node (node (lf 55528088969251) (lf 1008918473160097832) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172895966150788) (lf 1103466580228128776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 7305604288900155785236) (lf 15906676901) (lf 15906676901)) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 136347898544168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712327) (lf 1103486371706159116) (lf 1712327) (lf 1712327)) (node (lf 135805726941351) (lf 7969732111551181389844) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 12483354682) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1103500667102363686) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919390896) (lf 7969930271034297679894) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670533) (lf 963886877550231636) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 7896044233139708969014) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 828743704423596040) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 882806693175001126) (lf 3482023) (lf 3482023))) (node (node (lf 120956816359564) (lf 1008892086894460956) (lf 120956816359564) (lf 120956816359564)) (node (lf 1441187619047604256) (lf 1080969472141819968) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701903) (lf 7674512144379207122956) (lf 69825498701903) (lf 69825498701903)) (lf 3522871))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 819749697295401004) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328513094792527882) (lf 1103496267847827476) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630363545429098570) (lf 999900282278887444) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 15033524320) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 131954281152576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 1103500667773452336) (lf 16174948557) (lf 16174948557)) (node (lf 1728691) (lf 7674755346455666966554) (lf 1728691) (lf 1728691))) (node (node (lf 118209782210711) (lf 864776894657396764) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959775259) (lf 8486466144289054965814) (lf 3959775259) (lf 3959775259)) (node (lf 9076798001593970114710) (lf 693629111553441800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 909828291610361904) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 12482723880) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8855473099850629562452) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 738667307118886924) (lf 53332690018337) (lf 53332690018337)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 837764100167843978) (lf 8265105209906579554348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 1103512760656707606) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 101165136347158) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 16643981323) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 14227947604) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 1103490773510832196) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 108863999754272) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056276323024916) (lf 112160655638556) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 368669) (lf 963872583295090746) (lf 368669) (lf 368669)) (node (lf 136904298930391) (lf 7674593206973476683784) (lf 136904298930391) (lf 136904298930391)) (node (lf 3440925) (lf 999906881764573252) (lf 3440925) (lf 3440925))) (node (node (lf 3422904355) (lf 918836583665713192) (lf 3422904355) (lf 3422904355)) (node (lf 14295802051) (lf 8855473106447699329120) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 675621310113693716) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 221195) (lf 105562176487464) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1080958477025542188) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1103486373316771876) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317645164718) (lf 7969759134248457289750) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1543675923) (lf 1026922976333217799) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 15033417824) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1103503968992739416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007261) (lf 7674638258362913259556) (lf 2007261) (lf 2007261))) (node (node (lf 6862900449933387776138) (lf 8486322014807327686684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405495) (lf 8412679173491640680512) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060556288154) (lf 8191246156226359771144) (lf 122060556288154) (lf 122060556288154)) (node (lf 3522857) (lf 7969930297422576746566) (lf 3522857) (lf 3522857))) (node (node (lf 88255274378863047984037892) (lf 963886874261880872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664488512300269574) (lf 1103475376321282056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 747678904554356756) (lf 1892455) (lf 1892455)) (lf 3440993))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 116556688949288) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893165251) (lf 1103490769484300296) (lf 13893165251) (lf 13893165251)) (node (lf 16040911075) (lf 891794094777696276) (lf 16040911075) (lf 16040911075))) (node (node (lf 1400971) (lf 123154362794024) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 116560447045686) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1103500666968145956) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713584) (lf 7969786155846221561878) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013707411) (lf 963875882433953856) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 15301853284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232775721031) (lf 6124949611188743929864) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640382) (lf 972878685588357156) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 8412724209487914467392) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810637) (lf 5682263784414951669772) (lf 1810637) (lf 1810637)) (lf 3309867))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 116559775957036) (lf 127005338427555) (lf 127005338427555)) (node (lf 1777861) (lf 1103503963892465676) (lf 1777861) (lf 1777861)) (node (lf 1892581) (lf 7231871355800711905300) (lf 1892581) (lf 1892581))) (node (node (lf 7526974222789667537028) (lf 12885426187) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 12483117114) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 1103490771766001706) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 101165404782618) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 117656804900950) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 9150422830154240180278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 675614713043927048) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 999900283486847014) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 1116978477548781596) (lf 6375612447) (lf 6375612447)) (node (lf 12953567408) (lf 1035940072937799756) (lf 12953567408) (lf 12953567408)) (node (lf 105785658228184424395685918) (lf 6493929530858903093260) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 837764095804915756) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1103472078725873686) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 7674728321559367811092) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 15436177510) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 123158993305676) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079633) (lf 134703463465030) (lf 16175079633) (lf 16175079633)) (node (lf 2023543) (lf 792724797103849504) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1116978477548240924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816351084699) (lf 1026920779055136822) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769431) (lf 855758700152094728) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227927) (lf 8781541988576371720240) (lf 3227927) (lf 3227927))) (node (node (lf 6509830173) (lf 15033172008) (lf 6509830173) (lf 6509830173)) (node (lf 8338874188302428700867) (lf 1080980467258097748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401054597152) (lf 882782497342226444) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260747))) (node (node (node (lf 581639) (lf 1105931) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 9150593961442522431532) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 134702925594656) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324327) (lf 6125057705276382412822) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 1138814) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 125358687682646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728659) (lf 1103512763743715396) (lf 1728659) (lf 1728659)) (node (lf 16577650871) (lf 130854232637472) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404224882845128286218) (lf 126454307012636) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 35738356211743) (lf 1035930177333149754) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711950553) (lf 7305703361494888349704) (lf 16711950553) (lf 16711950553)) (node (lf 3227941) (lf 936859785516154954) (lf 3227941) (lf 3227941))) (node (node (lf 11476983971) (lf 1080966172666970152) (lf 11476983971) (lf 11476983971)) (node (lf 13758931077) (lf 9150666049822886068324) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 7674521155976508391444) (lf 1876069) (lf 1876069)) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1117015860944044072) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1103503963624030216) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 6272631656766815633428) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 11543085063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 126456051843126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 1103478676869480486) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107217) (lf 936849887629803542) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 105560230330379) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 15436071014) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470535) (lf 5534689829625983565832) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 7969930278730879074340) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 8486421093999130017820) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144030826654) (lf 1008911878103760960) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101304989) (lf 6272559594774731063308) (lf 15101304989) (lf 15101304989)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 126455380754476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335753) (lf 1103472078591655956) (lf 14564335753) (lf 14564335753)) (node (lf 16712081637) (lf 8781397857995132813332) (lf 16712081637) (lf 16712081637))) (node (node (lf 385035) (lf 14227767307) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 112163071557696) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078771728) (lf 1103512761998884906) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007251) (lf 936833390257373210) (lf 2007251) (lf 2007251))) (node (node (lf 5838659603) (lf 123153758814219) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261814) (lf 8412580088802280210486) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804653068439) (lf 828744803935240200) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 7969930279830390702118) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 837764092583575592) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 963886876946251860) (lf 5033730115) (lf 5033730115)) (node (lf 15101321375) (lf 6125012663782550487052) (lf 15101321375) (lf 15101321375)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664867) (lf 8486367059599694495788) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 1103486372377247766) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 7969930269934786052116) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 1138794) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 131955086458956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 134705074077790) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 101166881308704) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214780937) (lf 7822194192156302082076) (lf 2214780937) (lf 2214780937)) (node (lf 102816283967642) (lf 1116992771602710582) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288981) (lf 936823494652723208) (lf 6510288981) (lf 6510288981)) (node (lf 3162395) (lf 936853188446388286) (lf 3162395) (lf 3162395))) (node (node (lf 6510092321) (lf 16107044904) (lf 6510092321) (lf 6510092321)) (node (lf 55531042086981) (lf 1026938371241181270) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062288) (lf 828752500785184780) (lf 123709958062288) (lf 123709958062288)) (lf 3457357))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 8855473077860397006892) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132620) (lf 134704670638112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110621361578709332567638062) (lf 6494001593950499291158) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 136353804124246) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 1103512763877933126) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 206716307161176) (lf 999907975236206624) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 102814874558611) (lf 10470015004) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705591) (lf 1116994970625966138) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832722075) (lf 891813890416492552) (lf 14832722075) (lf 14832722075)) (node (lf 3227943) (lf 972891881070067792) (lf 3227943) (lf 3227943))) (node (node (lf 15235113123) (lf 1035933474257109032) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 1103458883646619656) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848296484) (lf 6125012668180596998164) (lf 195719848296484) (lf 195719848296484)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 56628540137507) (lf 1080990361923141672) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630405) (lf 1103473177566429196) (lf 1630405) (lf 1630405)) (node (lf 15503777959) (lf 7231862348601457147924) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 1116987274648551468) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 12214845494) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1103490771497566246) (lf 16040714443) (lf 16040714443)) (node (lf 16175177905) (lf 7969849206241004863510) (lf 16175177905) (lf 16175177905))) (node (node (lf 1220629) (lf 105561572507659) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 136355548954736) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 6124985639985762959368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163))) (node (node (lf 120956816408724) (lf 8412724189696705167388) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362592289) (lf 8855473088855513284672) (lf 4362592289) (lf 4362592289)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (lf 3326257))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 11543756844) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1103486372243030036) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 891813891221798932) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81605370723245044590002182) (lf 15033171975) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (node (lf 15101206735) (lf 1103490772168654896) (lf 15101206735) (lf 15101206735)) (node (lf 2023603) (lf 936849887898239002) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 131949851967499) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644571321) (lf 9150449851752004452406) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061571222) (lf 7674521149379438624776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 972878685991010346) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 1116987273641295912) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 9150593983432754987092) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 7453178237092054122508) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 8265096202707324796972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082885) (lf 1103496267982045206) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 738672804677025814) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 16107266160) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 123159530176596) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 1103496270666399806) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 972874282441244704) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959253) (lf 100066027552796) (lf 5972959253) (lf 5972959253)) (node (lf 483357) (lf 8486367067296275890234) (lf 483357) (lf 483357)) (node (lf 14564384981) (lf 7969732104954111623176) (lf 14564384981) (lf 14564384981)) (node (lf 3293467) (lf 909834889216999492) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 864791188308672552) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 9150666042126304673878) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181475939) (lf 882806691430170636) (lf 7181475939) (lf 7181475939)) (lf 3244369))) (node (node (node (lf 79174032212100) (lf 1105960) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 1116987273641803820) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1103475378200330276) (lf 5436465227) (lf 5436465227)) (node (lf 131957436235950) (lf 7674593214670058078230) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14027202705) (lf 1080963975187660854) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 15033253984) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 1103500669920936016) (lf 119311307415701) (lf 119311307415701)) (node (lf 16711884985) (lf 7969741127546529169444) (lf 16711884985) (lf 16711884985))) (node (node (lf 10671579283) (lf 7896026204447548293148) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672799) (lf 9150539929242110165056) (lf 69823216672799) (lf 69823216672799)) (node (lf 14161633435) (lf 1071957875511640072) (lf 14161633435) (lf 14161633435)) (node (lf 3408169) (lf 1071975470918910040) (lf 3408169) (lf 3408169))) (node (node (lf 55528357437477) (lf 1026932871938015272) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 134699301470216) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 7674539170375017906196) (lf 15369543845) (lf 15369543845)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3441003) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 100067101294636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777863) (lf 1103489670241091596) (lf 1777863) (lf 1777863)) (node (lf 131407143297191) (lf 8781388850795878055956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 12482723851) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 1103503965637296166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 8191327228716233981974) (lf 974947) (lf 974947))) (node (node (lf 85771907383428) (lf 1035944471588290644) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 8264979114614571089974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 7010429355525432049672) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1026906484061798428) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1116998269160849472) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701855) (lf 7969660049559096819724) (lf 69825498701855) (lf 69825498701855)) (lf 3211583))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732508196) (lf 8855256905078282829868) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893214411) (lf 1103500665894404116) (lf 13893214411) (lf 13893214411)) (node (lf 1630363545429098538) (lf 1071957876316946452) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1103503966308384816) (lf 14027432081) (lf 14027432081)) (node (lf 1108019663920054450) (lf 747687700647411744) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 819742003734659206) (lf 918820090991149084) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576115755) (lf 963870384271835190) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 738665108095631368) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 936849889374634032) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 12885426216) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 1035944470984310868) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 747674506507845644) (lf 53332689952801) (lf 53332689952801)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837765199679471754) (lf 8412679162496524402732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871693) (lf 134701180551200) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574823) (lf 855766396733489174) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957261) (lf 16644137080) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 131955623329876) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761491) (lf 1103492972534120516) (lf 1761491) (lf 1761491)) (node (lf 16712130775) (lf 111063023042592) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261056276323008520) (lf 116558702215196) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1564735) (lf 1008908579568877626) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 7969741112153366380552) (lf 16711885015) (lf 16711885015)) (node (lf 3178785) (lf 1071964475802632260) (lf 3178785) (lf 3178785))) (node (node (lf 11208532131) (lf 954865381221548072) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 1035951068054077536) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 6051207677487115059220) (lf 15369789603) (lf 15369789603)) (lf 3375445))) (node (node (node (lf 352267) (lf 112155286634503) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 1116987274044571692) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 1103489671851704356) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 828759098526138390) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 1080966172666970123) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 126459138850916) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 1103512765085892696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941725) (lf 7969786163542802956324) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 819740901202378780) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 8486466149786613104704) (lf 106115691405487) (lf 106115691405487)) (node (lf 120960373571738) (lf 7969903241739952013320) (lf 120960373571738) (lf 120960373571738)) (lf 3162411)) (node (node (lf 10773348923200854310916) (lf 1008922871206674472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106338197510) (lf 1103478674856214536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 792714901499150356) (lf 56631493189671) (lf 56631493189671)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p36476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac0a1414180d605022fdc6c30bf5140e362850289ff1b1427f44fb8d8a13ea280c6c50a011be636086f882fb02140be4f7f80da3dfa86ec2bb208d405e0359016a1b7193438050d98ca20a2a86bc29901ce0e641665019809601ac80c50d58ca211a23aac07d0ea9104e03784128eab05a43aa824ca1a716dc831c4df0afd1d5683187548f4b1fdc3d247c98f4e1f22868c4bd08d11d3e429874ea19f01ec06e82710082023a866c62b05d1432e0ef82b9216701b485950c983be082a863c40f0a71421e24d9086a18b0ad433f47418932188205bc741016d430e025806920313ede0278fb6a18303dc24680d4a17f03dc24780d4a17b03cc03bc023003601da85dc76b012542e626385d0a16f10c42e85079855e41e285ac683095942ce308822ea1631ed4392471780c2020438b909e9f5f01847d7483f907e204a857c3b1212940b681680b6a0170a7480550ad81ee42a2855c7b70f8721543e150a9810e0aa406a473b80c202dc39d88530e4a01d4002820c94370b7c06a4a1981de429a50bca171432199c50d50a780da0aac06a50878572421a852c681095d1d1e0d5807d02020bfc3a350a3897e0352850c0c105d13ebe11d82d31f5e402a84fc47700c20ec41ff509d80c20ffa84dc0b70e76214c3e984aca13318ac33f5097883614da3a2c745016d425631c843c9f3716fc7cd471380c21c4a849c73b016d424605b873b10a61c9403a420d841a087241fc857107e1aa2847c1e1052127561b289d4a11b1a6c174508b8fa612aa844c7290f21421e30f867ea10b0e6416950838b7e12ba816d02d04411e8e41587a2a1030984171501d802602dc80e870e8f0f1fdc3c3507f80d606f4291814082c706ac03e81628f63210c3d8507d83c20a3283dc10320191efe3d387bea0f31a54174416386f2058c3d287f70ead1dae3b580b6a0ef015413e81e104091cf639e80b6a03f0d0405b901f02c53e6e05b84af1f361cea83ac39f065141ce0ef9028a0e31ba4199506f820601ac0dd813ea0db1ca4399424986820922802c06d200941ae0db9069855a0e32833c07f0491419655383531575418e4158784a0c3188c1054fb580d201347da505f8dee0cda82ec7dd0f4e1ce282dc7870fee1cda818c08301de0a04818505995ba04644b45057855608b23bdc8390ef5415605e80c9206940161559004a0a73efc2e250518c5a2c22827c5c5209b3efc3774849909621223a1c743016d1fbe3f7880310c51f8642b87e0a0971b4c2cc8708a09306dc1c8485990b621647f750478922035238cc0ed0e31411633f862b0cf5403603581bb20191dfe429877ea087076c30082228edf210c3b7472990861ca23a3c063016e1d1c09b504181a20e42398c8550e611e363c682cea0733e14402503180aa02923c0c8550f0140b6818876e8f73019481c47738342060c05b80910ed71cec429872e8e33020c02580a48e2f1efc05b87190e891c363b587730e1a1c5c39287bd20591cfe39f80b68e2702dc39d873f0e1a1c4c39287b9205b40b403a503f816e0ffc39f903d90861ee281dc7730fee1ef281cc1db043940be81780b6a06f023c166873110aa1e3a81ac04d00ed40ce044848b01a91d1e3a3903190861cfa812c1df204940be3a182d10f2b1c5c3ca502d800e0ffa815c667145d40a615b806d061e08b2813c82b0ea9405680a876aa04b189c105502390a61daa3a8c8550ea11ed642987b4a04302dc80fc751203b215439e501b817a0b8a80cc0ed00ed405e081813ea02b214c39250138e2e1dca808c63d201f217440ec85710394036188813e841b1dcc05b87170e85081e103801b0419402e0ed821aa0130b343c6c0b70f1a214c39d500780da0adc802c1df0459400e03682b703be08ba41bc8610d0e1c7638e8836a0031b247f687069fff007401882049f131b247c44ffd8d921bb2391c8590e462114376479d8d8a0f8c2c884fa8e431c843ce4ffb8d8a156437c4ff983d207ac35f4ff7842a39e27fac4ef0e3f1f9c377871f109d3fb67f688589fe7071c2e24ff1813211ca7f7c6c90e113fb639188450ddd3fae06985b69fd31b84360832b0df13f9e36486ee9fcb3eac0194fe38b8a13443fe87e309dd3f8636a87088f33216c3cc4fdf8fc2215c3fd4fdd8b0e1c02182c13506093f6e262869c8fc7212c3f1474b8e3e1d2a38dc71b0f360c127ecc7df0fd7216c3f54fd786960d3417c82589fab3f3c35f4fd3874e3f4617082d901a93f3e016802f0bc93f362ca809903313f2e36d8549026a145a7e4c6ad1f253f1e15882589f8b1c14342885910b620c27e1c6eb1f83170c7dfc84910961ff27dec4d109d93eee0f181e1069d3ee61a5834f010e078415982588a5714b429581149f6f01a47dac0f300ed3ece083811e9f63047c016820a9f5f1dac429878c8e9320ac3a446138c12184c35f4fad818e03340194fab83c6079435f4fa9893a03527d3c58d08dd3e9603480768fe3214c3f84fa3820604827d0c58d08e53e7e32887009f3b12ac3da8f9b90a61f4a29dc2af0cf914d629d86b50a693e6636785530ddd3e5e3288f958d5e3e4e2ca87009f231bb42f58f8f908e201e42b88069f1b16343804f8b896e132406a4f898dda1c1c7c3c8451f0b216c42c4f838d9a152c3774f818d9e1bba26dc4db09ba00ca7bfc1e7056208d211fc215047d) (ReplayFast.packedGroup 6 0x1bb2351c06b0d4545e626f91788bdb175c2f65203a3e20354042834ea403112c2248d96a3ff455c31f51fd8d0e47ee38e884ca3f3367c0a98d848d4701bc29a430788f2450c201430186021a8c18347898f4e1e228fbc059024947d615682e2a3e741b404751f1810e0acc06a40fd81fa04046c351ef80ba47b62fb820aa3d7017401951e98bc2479e37286bea3cb0b6c32891e381360a328f0c29503ae098c12551df836a042c0a351dd8c7e476e1af91d9848a0d228ebc38d06864402175c28501de02a2172c2eb017e0b928eac37d23a70bcc1a451d18b2a028c0ce51cf855a0e4287dd0fb0751473624e853aa397197c34351c9a37e16643ef91c79f0a1c128e2c4a71f8943ee87d85d0a387085478d4fe38a823f8a8e0c5d50bd546fe268854109dd46f630291bb902220128dac4d1236946e62a08599209617148dbc80110c546d62a0904b09de1f8c42f51b38b1613ea8d8c4df0af504a6082817c824704a400c8122a35f196438351ad89b21e728d5c2b3071d46a62d68444a34f136427d51a5893a19f28d1c0f1099946862f4919f9012207a8cec0f10151466e2c284d909f946663f088070bd21a94276519789a21f84276519589b214028c9c6c30e0146460b9819aa31f1b9c29e517ba2f619028c6c3e92317135c27f51898b32151c2e2518787d2140a8c2c5970e09460e3f184eca303135c27e46418cb219028bfc6b10e0145f62c49178a2f7206c3e5517982e615ea8bbc2b3071945d63d787d4a2e7211c37751718b0e45be36190daa2db1fec3fe87e1109213bc35086ee8bbb177c2ee8032a2d713642bc4a1b85ae286a8b4c6ab0e01459e2b085c8a2cb0b741d3516385ba1a728b0c2b522bf078412c515d810201ec8aa515b810201fc8a851598dd6455e424881ea2ab129c2295153857e0e9a8a8c5d70c85412615983452091453e03287bd207a404c39f800b0439453600c8204a297161c2bf483f907e18121bdc34106f5452602c820aa28f1cc43db4dd581ca03640718dd4a28b0ffc8a1d0b100e945060c3808ea27f0a641cc8378a27b1b0c105513b85320e643a187a506f144e606e844d0086024a89bc58f033944d602580a6a267124433c51318b66137c2bc512f836a042c0be512d8ca211c2895c0c1017e19ea894c1b5027d449e2fb83f5084e161427e512581be010c2278092822705f40898578a2471c9403a461b807601d230cc6190c361afa890c5e50d7d447e2c8911d8d8a1c0288dc5930e010f068618194877f0f041df86bea2331efc1fe501f80fe0a7c80f5117a02a0872232c28508c9445680a821aa07740ec10f508d81ee4232889c4990825444623d8802a21f01ac0dd80d4a21b06f409f510ba01a00647d2438b83760ab41cf831107154426157869505cd441e23e909a8d331a64380510585061c02881c6490e0144061c6838f21ff0bcc1a750fd8702035287dc2ad037e42fa87cc1bf1f5143de2ab84d70f3943d62e084aaa1e70eb41fe50dd837601ac86e50f1893a43927d4c2bb1f5140ee81d84028be317c435f50ef889e0242876c59109f943ae3078412a1d3200c3a287250f7e01d400383fca1cf1b0438041378a2604da872c2bb0cf9438e1da8412a1c3008c10250df8e5201d286bc04f1f4943061d683fe88cb119405443bb85760e3a1dcc3bb07721afa85dc1ad100542d60268fa4a15f20042e1509d852e08dc8425095824a424e2c98198a10b037402082711f61420e81b8140a087098486b50378dce0c82193c02f02810c7e18f86b7064d40d681d83fea05b1e143d183789f6301ec81b4faf80f642ea106c0650419216e032902c8ee7036c3b9485781d642d238bc47f0e2d215614b8fae8e1b019c386424980fe0922429c0e50955212e23d908290870a6484248418102425241ec081215d1d1e15187469073019c821482f80b23ec2416c06f218120ae23c909c80eb018403a421b80ca086a049c07b0125092e03f824a82cb01f40b2416980fa05a2200c06708010ffe03383fe811f01ec047443b810210ea1fec06707f9101603384048807019c201416780fa059a10fc065043d088e0328222843b019410e422180ca088209bc063026d10e60408438812301ec048409580f60252228c4a708a1093603f824c887b020421e482780d640d240ac84b10291fb642587ec8f37212c3cd477990961de2404c84b10111f3642b87cc8eb7215c3ad471190861c423b3c8430ecd200e42990928e17214c38547c190a6209a3d5c8530f811ea63d587a88f171eac3c5477d8f561df23a6c7ab0e99200640188008fcf200c3f347d190061f42410c8391041205e41c88168f9f20e43e7480b9072202a38ac85b0e29206e42d881a9023216c40847a78f4e20ba3eec7a70fb91fde3fb882c8ed31fdc3b447f590561fd23b0c82b0ec11c3e42a870e8f5f21543d7476590aa1d92354c8410d511c5641e86a880271c5400947118e22004a387c70f00251c2e3858012a0170194805505780da415a7fdc6df1ff53f1e0438fc69f6701647d940a9810602a2116c06d045911160448444846b01b411a423180da08c2117c06d045d08ce036823284bf021c12f4257810e095a12cc08704b1096e043825a84bb021c12e44fd8d8a13f209fc06b027d05160358144828f01ac0a340a78106029a052c083014902ae04180aa8287)) (q (ReplayFast.packedGroup 6 0x548705325830e4c92993c07f03b61c3a992c0db0121440e2c69102a6471ae428053218b22135c280531fa3f61a1298ec27101254c6e42686f0a633075410d53178cbe180a98ac65f06d2482a989c6cd0ddd4c468fd8ffca61f076c10647b9853a1ee2986c8591ff91e3e3b2878ea617192c38052c3846e4b0a984c0cb01760ba2983c021002a1b14092530582e64aea3b9c07d0ee53c3e7878239047a3cbc34d8f189e1f3bdc787823b0d363bfa756c1a31d493726745814f1db536d66da8ead030a37226dac187030236d2233c4670e014c063648704a5f319440518472a5eb414c37852f1876210e2975c5850e01340e6818d131a0234160c18d109a07340c68281851a79340e0c381811a054b8640085c4a28b00440029144a5bb17542f4488385ba0ea243ec87d0abe220a48fc06b00d24b82441c88310fa1bdc06680c90b6e008400a812500d6379496e48838aca21f2098c91f110504b6098812d20394b9e39287b507f923be8a38090910f082c442c64f0e0121f6319887710fa221400a802304164bf411c930090fb221406580bb00da01a400a80231b06357c97388871aa218d431982e91ad2082c6ab823710f9221e43b8fe900da01a46af806b1a72005401186330416355c11b8d69073e35e417f889a910b23bc443854925e21b7c44252e980da01ac78bc15302b63962477cf1711de1b7c97a48ef9fd24be4477862d25d624c49744f179e2e1b8445c85490a9e22c449488ac9e2f3c5c3169304a59f1a5c3804f178c6618d405d80cb05d20054011820b1e2d399e2868e669e2f0cb49674ef59dea08f478b49318dbe24a2479c8f3042a24c2982c89b042a230a981c237047235a2844d089059d4bbe06680c900de01ac97785b6a60301ac03492ff9cda355c0a78ec4a5e3221c97885491252221297ec06d00d601a46af92fb9cf2053c76552f98042005497a8929024a4bde036806b00d24bdc69581591bc14bde036806902a6053468b52f591624bce2a488b8925301bc03584d70a7123be31692f111de153c48fc91f042a23aa477c8ef042a24a2978c8870a9e220a977c4df0a714bb626c8585084a13ea975c54911de24a410a88869a7701bc03580691b0634ec2868d7c9247221447682150c5a248a974c92311da085444252e7819a03246f885b6a5cb35cc0a88d2ea5c337949708d1d00d601a4971c1491a5d4b860358de500d235126f2d2e1029e05546f252e19c0234de0a58e5c9a4334dc0a48d20a5bf053c77252dd80d235d243ec887039e21f296dcf630c023de28e3d1c70ff14b6638492d7a15e218a96ac58902e6065a6f3c14f02aa379a969c27705c54a3e9478890a5a301bc03580691d1a35bc0a78edca59f01b40348d591e2a08f477952cd847608e477c52cb84763cea964c02304154b1e3288fdca58b3e9400d822ca27f069489f52c3852e0832960c70d04394afe35c86bd03e14af612f92bb85e60d2a95cc1b50a4e050295bc58903394ad60ea92b3854a0872958c59309f502d61ff80b504394abe25590dfa1be1f5a956c477089210e41ea87b10f894aae0f3827b1f8d4aa606080bf0cfd4a9e7fc822ca54b018c0d88742a54713841e286bea543006c08f4223853a088a94fc18f02514a762c3843f22614a6e2ad85c90d463e2a94cc497252f0f14222529582820ca2949c96502322b62948c869023222b2947c8bf03ee21da946ce191c3a14346ef528b80d6050401380d4a51301b4117802901a94a1e42388070bd14a1636586eaa507135c940c6e70d7d49fe2eb85e8a4fb163c2e6527b8c7a403c38252798dfe49de0cc819700a602a293ac7d1101949ce3738532a4e31964937c5d72343468431e526d8cb217b4935c5d7100a206c31e52698cae176431e52678ca2028c146526587be0fb40195117901220d2450d11700e9225644a88a0a4c70464919526183ee17ba92fc55f1be1497604480850b1215f292dc029045949662ae8df0912b0d5444a523b8b1a48ea92bc4bb0ba149567c287068d531aa4929c7e709d949460418027002e0214927c125033549362ca846ea477192491d524b8106005c043802904160a3a924c083010e0a34144864f1b89491e2b084fa9c07020c04382dd1c05491637f828ca46b020c0429234a18f1b8c86352438b1615548c052418ce21fdc3a1523f9bf6060c6c5523d86de3e2291dc08901061304237523983ee48de2eb85eaa46b163c0cc46dba4621b6a917c5890e0121b604480850b0a48ba36dc86d06ae2282182c6db060948ce268854509dd3f6636d81350a8a046428b8fd909dd48c60419095804e005c0429095032948be26c857ea45b1bfc0cc52298c0e1afa754d13d051d380e325828c9b8b005c014820a9b6336c49148e03030a371238dc71b10bd36c66d88ea8a457022404290629be31b7c37c4db9830e06046dc4db19be2061c6d852298302060c6ca4dcd830a3732913c2b103ce08ba912c2ab2439488e0f681ef0d7d488635f81ef069d487e03f82950e8548760ef822ea15716dc05e84cc887b11fc1d88405215610f290dc0f70999486603281d50e15485e3008402a42b11142c391b0a42702042408802a4230a8c0d9873ea41f08e40ea81fa9dfb038c0728efca41b06dc1a2817ca4171b44383445b88b61c02904c2a904b1216642c8844a40f175c7c852059f1e) (q (ReplayFast.packedGroup 6 0x309e05f80bd04be00b40be403f8b0e464c21f81770b0e11cc8578447079200fa60ac29103c2082a01fc0890e0210dc130803f05520a449db93ab03e62b6456e8ae324da2b7a01fc6ab0d624f04897825f004600b40f380d5024e0ca40cf8c27182a00fc9e2818712de25644ab836f19ae16fc66d53c598da31c46338c4518c2037c23d806305463eba9d5c0892782091421b93aaa15f05dc2bb8587087e1104122808902f6094c38090af277a00cc25f83e708e5309e6208c3d0b7e30b260acc25184e16fc60a50af8d861aac360843700d601bc29e93c5094222b445f88e32766232c45885d70c8616648578822a78b11cc1e486c30d8222b445f93b3119622c42eb864309a2460e8c1881e82ef161c21f844101121164050809b02ee22e49de93c395420d5c4b153bd84a205e406a417782ee4ef49df53afa75e16ec2e08c70a7830acc90681b7004203529dfc95f06ae2a729dec08902f6094c456803282ef464c0bb4e519c16393c2df8e50a7772c2c3338b18a7730ad433d53b78d3a411615a909882ef09e41228437208a00840bd817723e24eaa9dac6c90d9e2a5a9d6c6c90d9e1b1c1948a96a7571c0436083a72759411613c904527554ec6551835712c94e8e9d893a2a76715342a08aeea7571c0434e86c1241a09140448437074e4eac0198253275b4eb48abd15727630d6c1a98958a75f31bc2df8cfca75b15349d253ab90d2232c45288d311c6072c32c8c72a08b0ad482253a9865e33329d3caa706ae25a29d2c96d06ae2aaa8abcabf15762adc5608fe70bae455c32153a392b60d5c54c53a190d20d6c45252af81ca4aba893c05d224d407e0d5901e9f6303747d85215892e4852754c6fb1d514c5e3689316a55b0ebc956521180ca48428e4c6d3239142ae24790aa860f0394183437b853e0dea9cfc47d10ad1c5e072871690ab038c42a4fa981063ea298ec041263934de0aa8d36a64f019499352c585564b129cec1ad02d14a0e3629282a41f00ec9075217890e485a877c0df21dd3f662688fd8a28300fc8a04249853e0922425c0e91095210e07388429083120c420483d88fe20f241cc2a11071491e2c59246a72316249c848ab8b0a22aa9b7c1e926dd4d6e02e935aa6a711dc9a9535185564d42992c03f26494be62ca92f8a573042c95c539b86d23f821ddc1bf077545e62c49178a253042c894446581e21192885c0f322154d2e305934a926315644985387a70e4e5c0545399888a13641db8500a72f006c00e939584b2034c22253938c024b029c8c1730af94e3e37f938d82e64e2e2bd86bd069d4e2637f9166a70f02fc0608259006211129c2c49d056a03529c1c4a70b854de642486ec915705cc9ac482583be08b23e7c2f3064109d69bc88d504ea1f3c455865127051f3e3e793851182020403d84530f96206c9bf47cfa70a23049bc88d5010201ec9c388ab094e22ec41287cf08aa0f241e7878b115d4e1e13a8651112623348ad85d7103e09bc40485ea904b2184426827526f2235434184a10dfe20929c2d37911aa09d4327938391260b1443c4825a706172429f85670ab620929c1c5970b56239445986d30e094dfe8ad88cca6f7155c27d53798dfe233432388c122b6208c3e8808100f619244558455079e22bc1e4881f1092136427d853f0aca155c412c8dd262622ca3c5c56126fd09d603d807f26f22354325864711262334460915b104a1e2c13a81f710f14de646688e50cb24de49bd8892a6ff13648d9537ba6fe2374040807f26f6207c42493819ffa23929bfc8790dfe020403d807f26fa2094411878b0fa209d40fb88c10c9a22ac229915d094222ec2b385d0a6fb020403f937b8c8223929bcc64f0c96230446a88cd22b620744198686a6ef07dc8e05375855608ca9b9c1f70eef09048e088070eed4dc6016801904154dbe1858230a6db077c118536b900600341fe53698d1647ec378536781c64b029b2c6bd06494d8e1d68400815703c40555361892e0ad433c52c1a28a4b02111c1db04453ac602c81268bdb0f3c2f64dcd86ba28d26ddcdbb1b9a3ac25f5c58b09f91b5e36b86cd0da62faa9afc0f305d14d761a782771f7144d688b86869f5301a40768fa89f471704257495381da44d24a7c04d1f4525364a68953079e253a9adc2770bee0784104535989b215ea9abc0df08fa3eba9aac5e300654cde3649336a6a70ebc2248438a6530d3c1c84fc783ce3f1a77acef504764ca29a8c61104654d3e085900ca69b24ec4a581f712c92e36171864b05d12dd62c7930a86330224035831d06323fe435f83c500651e6e3cd8b750a862e323cdc5410a8e2dda33bc1bb071d19d633a80d30ced1a9e32f870710be1e6c40a83030d4e18128dec5d52382197c8de534b8d661ab435c8ff926930aac117534780ae02928bac44f0086037c23c83ad22ea43cc3db903d0f5e1f5c1ea854f095545d6227804301be15142a483d522ea12aa9a2c07d020206a480e4bb78a8a15242a58bb6a6870eb423c844f008644947d7873302664d0681e83fca50f1b2c2ea92870dd94ace30092b2a67f16540ce533d8b22140299dc6af0d5614f299cc0cd01961a3433d53379fda1c12961c1d525854cd6809821ca66708142fd5331a0ce1e1c90f4dbb830e06046dd532f8e021a5c173532d86b60b32995c58708dd4ca611c8efaa1c3) (ReplayFast.packedGroup 6 0xa3422280550062029c05f80f122c6418433f45778d7a15dc1a7544589be463a9edc63127b5503ea07885ea887199c55c53dba3ca05dc8f28cdb23ca502c01f91e50a9a4f6c964c96512de4b244ae544181e2029a9edc54d06b64f265608ab7155e4b262eb83cf257b17a47c78fe6a5371f9c27952758bda46e693a8454a30725741ad8aae8c8b160c380418b8c62062a127c48b049d0f0e42492848317460c16e825304a2091421b864503162b745719151104221841e18ae121ce15bc95e91b90cce18a456d51b9950e1b549648706878710dc122929b15b9062e01f943b23ca4f244b48b15159a0f3c9ed8b1321ce160c57b854f031618a4584418b959a25a416e8437031621741d38b1528760d7c1c0920b237219548b183c3287f122c22253db879e1b249438b0927b614fc2a18aeb09be506a9edc43722e6062e3e687e103154f2616e8245086e454440f882310121f449e483cf0bda11540f9808b05214f2621b824522a2208443082dd15a64f6c56893c90c522b2a9e4c66727914f6e21b929ba8124542322c43723060b74583929b160a19143148afe8c8b2c0412286670c8a208443093c9a4164b261af83a6a53718ac58386c91602091421b8aff279e19128c1c63523053ef61e78fbca30710dc01f91e5048a425c128808928164f242c192c927b605e494d8cdb287e0d6c5578ab723062acaa1fc95d12ca25848c1c3cf22a213442a19182a87b25744b2919f879e467a9e4c437007e4794122940b212e4f245578ab7156a256c55d83cf22a2153440f88230fc61f440c5c4f3031611529e4d40b19b638f41ad86c912ba25944b183cf0a9a4f22a06d40d162950ee1de849308894f6e2bd93a18d7a0d2a964c34527b547962c491e382e64f6a01fc587007e4e342c39193011200fc220843f0b0e4e2c8f2817902f64e8450d91e325920a2c14681e308b20d2415d869ca593286c01980a1051947962c3843f01121c0416e91e50d5e1ac4145828d0af60d24050817906fe4b2406a51e39436478c06a54398c4e2312a1bc59108ae469aa1ac6e30c4150ce04484db09f613f41db811b006550c60e38986a85f03441c7542d903e202493f542b820a047aa14c2a904bd509e0db838ca84b2a841a98ab4a8470cdc63d54218daa0da4383541f87924be2a0ec4270b91506e3718532a8331b7c299541789e250563f3880ca827259c1ad8ab8a7834f0442f54118d721acc299540f90923f9aa06c3691521502e4b6835b157d4af61be92bca8131b249e75407908e1bc2a02c81d280720cc34254018da2197c38253ffa3821a1c5e0c2370c092eee5dd8bc0a7fb197c82853fb8dbe157c29953f981ee0ba271fce3f0d0638e25ddc65f17754a8e79f8ecf0b7e3d0a5eec6590cce2f725dec6590cce2ef21e1c3c3005e1b0436f853d25460bcc09f53f78cb2199c58553f580660bec27186bea33f175c8cf85e8a7e70d7c98653f18cce40029f4d199108d4f8e02e820aa7573e149cd515981d6426a832c01d04153e5e25a824f892e1a7201fc24f007d1c7e38f84f29f2b1534279424f811211042c380a327d2093c0cd857b09ce3e5414881e100b24f8a7cac2a904be006c092424f849e3e5c9f48587087e11040b8816d014641947ca915905213e569dc8f95278e028c15490a904be03dc0f7847321ce1c0435586c3082e4eaa8acc245011210dc0f981e127c6080c9f693f106a62af48ac8ab6a7e32aa455191598c82175c9e64fc986a62a8a127cf9727d2093a7cac0230196097a127c43f2772161c87393c7014611041228089086e3e543808fc90af61aac361915902e205b49f8824f05524f8c148805d276e4be29f8c25f01aa07849f5c2db05213e5e9f58f96a7df2a741a98ab09f2f161c7cb53eb8112110421f93e9014605c40b693eb04be4f8c154829100ba12f497c4fbf9f7e1bc29f6cac106a62ab28cfd19f0c854fae01181e114360a429f4c58702e63e5e7cb857aa7cf195c5df485990b21bba322c5d90cce19129eec659266d00fe01f93dca7cb1f9c4278fe6a7c7097c0658032a7c312ec2b385c8a7bf3e149d653dd8b0e4f6e2bd93d98d5e1c029ebc65920014f5602e8472a7a725ac1ad8abca7a3190432c882110c21c1a8dccaf712d22b7458a8aeb236a06248dc4e3d92de0d6c5604c27840617ea01fcc27007d38d671a8e3f0e0638f29e0c8491ff94ef66208c370e06310a9d6c65f2415309e044843f277a309c9e093c7225e161c12284370e021b0435886c3274e4ec49d285d7275a190c9e7d379103d4ef62bb8587087e091404484370e0245649de84c30b99456636186ab0d8201ac03788bf1196236c45688e30a7a175c36488b10c86150c8ac417792c60d6c55a403f807e4f0c01f843f011205dc45c84bf277905de129817b007e05dc2c38441011211cc45c83e700654f368cf85eaa7971b247c853c9a2e61f8440e84ed0d4a190a8b4ce391c0216fc71e5157956e42be1ad8964a12f257c1ad8ab099b725a460ac35b157500fe85793bf215e309c66d803f02ee022421f8c27278215dc2c38c1522d2439c8c9912f212e091421b9156a78f079c158825ea2af4ecc8ab5097a12e14f260accdb225e1c0436086b10d561b0c60a82a904be079c19493c586660e929dbc41d2757188431b526d95520d5c4b54cdb8036006412f80cf02f9)))) (q (q (ReplayFast.packedGroup 6 0x53160928196a9871b2c58754c1944e0d64558548981865222a5fc4950b6d007e042801f294952f6a4f8348a977008c0f8825501a952e6042802928c952de36486cf0d962d22a57c141063d52861f494ae917b22f445c94a0a96b0d6450f54b38bb2195c31f54b194520d6455954af8b26136443688ab02e613ec2bf9489092a155c2db54ad937e0d644d654ab8aa6152c57254a994660d6455e54a7855203bc17354a586960d34043949ea9470214043834ca943527c019816f82de5192a4fc2f905f600caa4ec0d301820b9aa4dc01b01515266122834ca92f0edc22254958cb24c029bdc4d70b264dea98fd31f1fcd47762ec866723ba482a8e2c6592389524e32c8684a923135c9bd529586fa0bcc94a5379a6f220d2a47d1fd1ff9523626b855909f5522e32f8684a327191c8c95489819e06fc7eb53cf848a4f3aa43c5990a8e4cdaa42c117032d512e2c4938d20c21934a2554838d8619347c954818b323fcaa0cc4d7283151fe36486cf169551f631a8b12a7131924873529b807e161445593890d8a4a6c3805333a66625a29c4c635271150662ac9418a8ab515455f547b8dca178c35f5479946e0d744b75477839e413aa3acfc7069151cea3286b70c4251847e382b7069951961a7834b05660962a2fc649223d51661799282a79f0d7c1a65389807e1b142c288ab0e02192c9c493979b9a25b29c4c03f09b2161436287010c9250ec323864b115610dc9cb8965129625bc9e789672712258ca2c853f0a8e506c4b05397807e1614362870128be0d7401f86c50b0a1c04325864709b24e5c9c48a2b0d9251cca3284faa8e714fc2ab8fe71452213c0e3859925c1517e325945ea8e307dc4e9546f9f1e1baa9c4c4c7271151b61798387069151ae2c284d900ba016428054698d820bcc37086bea2c7192c8b153cf8d924f3c9e44fc19f823f9aa33c63d201e4c02a32c3c9240b481493f5253a792403ca2e524fa49e28c28cfd253101940468cf90109fe316547f8546395720d645175461845a1882a2fc35d146d474e1af91d2a71f4e3c55a545d8cce1b44382545b879e4662a2cc5d71fce211c403881d0bd609a48a8545783ee3e42a2ac35914694e3e1ac8a2a9c3f28dc1ac8ac084db383470f86011c3100fe01f864b0c924e3c1369453944e0d744af52c581e64b12a28c24522a109b601f86490c964e3c136929b92d2192c9995275848a4752815d29b101909b601f864b0c924e3c323843720564684a2883cf0bda4544136826924e917b61e785eca8a319241ae895ca89f0d744ab502ba05600faa26c5990e094e3e37f9061271d4796370832b064146861ae8964a0571924323864b086e28b451283cf0c56192c3238a2d0bae40ac8d04811902221128f1c5d50d963e422b7c54d15e900fe01f91e50ade161c8f1895e904707dc4e1403f807e4794411544b8b0e05cc2bd86b90d7a3ee42fd845d033150263728324a3cb15bc2c3919323c949ce26f9272a3cb4794a04856f0b0e478c2c390e712d94796a04856f0b0e47948f18968a49f0d6455d51e5a81215bc2c3803f289a13042e4853f23ca512c21b924ea89b161c8f1944b086e258c2a6924f8bae493c9a685eaa89747944b2544986b228b2927c8051016206c4269151048a4e347f3896e813302649275409807e50242b7544789821732a04d333272e161ca2385d7086e0d7451b9449281218f2a24c62b2055510e371840f0a6550f6a218ac0a05740ac51b53f195fa199c57a501192960d644ad48098d961bb22b7c809271a15bc4af856f007e208a2bbc6550d3915be404938d007e4044044843712de252c4b493f10d8615dc22280d30c46259c33393c910422184905835f1fae15bc38053f1886e25a44ae8965079e175ca1e91b98bd209b48dc538d8b124e32808c03f2666202401f901127e218bc6e653f186ba28dc8c985830ade28ac1a686230a9a0d7c9f88a2e8aef00c400e8576a7931764333863ca023202401f8437279251242b7834d069e0d7c17993970bae0d746e68a37143e1b5480886670c5228baa24d3c9007e511e8738dcca7b703dc17153c9807e4f242c193970bae4b241e7835d146e28ac2a692bca793202401f84370e021ac41a493970bae0d7c1ae8a370d924f24808d0110e0d4f26333862b145d4e5e1ae8a2ca5930d74512519f86b64b22830d061272e4e1c9e448099012467c01f9061272e4e1c4af8589279305cc927519f807e2024411c35d144d202601f8631048a10dc8cf91e512d247944ae894b12ca0f3c8a885ed903e208c40487d10bda09cc22a519f807e18c41228437233d4e56179837d0695467e8cf933386ba28c28cfc35d145a467c51252c986ba288a830c02d005e4e522bbc3c5076e4cca0c5c055014d00fe01f91e5031615dc873856f069a0d3c17c82f32592511c830838ea59302f40688445003a029c147862f041515de2bb803f23ca062c83090968aef15dc01f91e503164b229c5c48b0b914b268308cda8aef4f6c01f91e5031615dca1d938b12c6191435586c312da4b2429f85430a6625829c5c03f23ca062c83094470aee50ec1ad94490b0619149c586b10d8605e41a4838f157e4f2429f854324e62acaa24c35b27b600fc8f2818b20c22ad29edc18b007e479483085b927b5511e05f80d305ae1114146801d014d418616e824f0516) (ReplayFast.packedGroup 6 0x226c5478411152552662c488e328ad52167e883a8a79f54ac04c4fef908e211440e8f8522a24f3c7f7540fa79a503c04c54738b2614fc49484fd09f604741ee8032a81f503ca9544118b261ac438082f305f60be435d811d00661044a3983430d2e0e9aa38d3cd0bda164c04c82f90d7a49e445581730afe16cc910811d0b26236ca2bc5572865503e918859305e60bec17c86bd115605cc2bf85b5032e538408e80cb017e00cc22080a903314f3604c93558d7a5432910c5930a02066c22e9398a4071b8c35f90d18bc24d52830c64907c643423cdc79b16f529060f78a40813302648308af6a35705cc1a55061813228ac83091ab0d9246e67f089c6a357026457e5061813249e457d47ef8fde145a807c1f71f1d3f862eb94569faf1b243758859908a3e147f7835f278905be3648858813302640f7816e94a346e42f54899853203ac804416f9482294444c8173069605bc1a74fb9a81e412a0b7c173048a49e40b7854727662b520b7c35f0b121b24a8b86ef108e211440e8f8522a23fbc21b85970af902667eb8fb90dce026436284d71fc102667dc8fd702de05cc26f91790b120d2ca32857f0b6a16cc1c3801b004600c4222809924053ee65208fb902e616241a5835f201e289ca42950aa01f05cc1a5835f0b120d64a5891b515613f5e7eb8a7182e629c48bc4fd7948205cc2c4950d069e46ac35794890afa41840cc845f0e013ee6520889894a33f5c52881efa97205cc7dc9465069e3f1c0f74fd78bda1b147eb8a5109ae1b9c7f0c17324413f5e0b985ed235652244554a718b6a46aa528c5ed14831364a8648df8aae460244cc5ed15c62c5451b854d28e2203a44bc77d287651ca2f6d52524f22bec93c9523279a17b446f86bd0d621adc35d82f3148249e453b85d7113229fc0b985892a1a45f42bf8597291216cc21b925314e2225c7eb834d056a09147e3900f0c4229ec3be943a912f226444b835f06fe3f8406a885d1f9a1f345288199079e022c22a48dfa4f222640b9858906960d3c7dc946506be3f1c46f81ef82e60d3c0f7803106960e042c4917909be16cc2bf94bb1f9a111246fd48529e917b69e6952329fa0bcc35886bd24f22c6c93c8a9524f22c4c2eb81730b1254348be857f0b2e52242d9843711be17b456848df91b6237c7e6877d01aa2c5c1bf9499201d53f60b994fd28c94f3693c93cd146954ae2c4817305f653eaa94c64908e5549e32c9520a01f1964a73900f0c7d549693c86891609417682e84aaa79b0d6493c8abea6371eac39751b990164c6a2f6c3cf0bda46e43214269a79a20cc403881d246e09a4a87542da85a543a407c80f0de14cc614a9330aa4749e45704f8f8dd6203e7c792368efb19247c9423f901e1df411f5255a4aa20c2a3ac0b70fea168a8e2c2f328ea1f3a5f1c2c9226a48da0b7c02d02dd2f765ee91c517c553f62c494fc8f8b1c4424187c5087154860fb9237222e4f32a8fc559230154762a789c2aa3751c451b55198a823ef2a8bcaeb15ba46d6a4291b4872f412c1cb85c4aa2b045c0ae55138b265232a88c2c90d0d4f362eb868704ca09bc9e6950ea38f1b4c32c91c70b89543e2eb863eaa134fdca62c657161d49e636081730b12531493c86df22f2137c2d9857f2442111417d801d076e065ca468124a98b16240b986c1298a1b7c915917909be165c8a5887d08824884a4f809f033148869109464a98b05cca8486bd28ca006c27384d90b12531293cd2792a1941862c4817320c215f2a86c58902e645f42bf9489297d542e51b91b5145149e626c9278aa1305cc8a5917d087e52242db5373842a4dcaa83c5d90db2195ca82c2150c09428e25890a2aa071a24a80d449156d53fe196925e877f0efc20954fd803600b4a6254fb832e0664a7cc053024953de06085b6a9eb29fc8da8a62a6d30b249b454f3821e050aa78c0d1099953be32f94caa9db1a1c41994a1106153ae162868aa9d30b1434354e589c21afaa71c4a729bf0b149b454d98cb2523aa63c437079211a2a50c81d1f0a4772a41c01b005a0492a3fc5992801512e400883a974f195c5d3527982e6162493c538f8cb250829c3c30f069146ae1a791ab069549e635e84e728ca006ca6246898c661a228e2c65717bd3fb67f68a4d059226ca7f6c2c7058a27b2344c1732942520ca6f8fed162e2bec56884a7162628d458d944b0cb2165c8e29395152a539c430871d0d120b144e851c5a8aa3fb69c794a102e6520ca6f85890d86512c2cb9279272a47142a68fed270e4f745698a97094e1b3c7e15387a72a2b34a3f94e29fdb05cca63858916321b247f68b111fde5174980835f29ca2c2a8e2c59715862b7457191c515bd49e63809489033249e404180bf01823f5c880938721a54e3ea508ad70aa205cc9c794d910be21249ca8f8115155366a5094df15f22bdca2594d915f9539e32c86d50e0953961a6834b0caa3f1c35e86b70c4250ec2bf54e3894e3f0a8e2c6c923891c8e3648723292953861c78fd6a9bf16248c954dd892a1112a25c1730b12512c2be54db8b2e45e2a6cc5972929535e32c82c7291d47eea4591fb250953563138b08a9a7075c388878320cd53460f09208a99f129ca4951e78d86176c8f351ffa3fe1bb2a66c6d50e0d2ee62a98bb8a9970b14a4754c985f20d22353c6d50d4d531e35d85df28c9)) (q (ReplayFast.packedGroup 6 0x4b636f88db0a4214fc37186e70dbe1b1c06580c900da226c47188c30dde211c42787e10e9620040969179072222741b788770666470a096c021002a049445c88ad10ce01b4948886909de3e547f981c709a616742e3815d02be37f401e80e50432085c09649298aae24a2acfc06d00d61aec3598324a43335643008d6ea24700ec90c9122ab3b157c351559b900e20748e09599aa1e07cc122828aa32f3f9c8cb8846ab2f0afc1d153ff8baa217442f8861100e205438e93fea647193c99185faab2b197c36592690bb218fca45948f090218140ed959381d64cc2ac8c6e50c41563e1f491a6a973187ca9e53e18b1a4f828dec6d123790dee0d5837aa25b028c89648bd8b1a22f28d4c589235141862c890609f5306fc7d4531d81ba4c728a0c0db228137962c18de4a6871624a5c51a78b0a469a89dc063268504b6031812c88db069489d446b88da1bfc23550358c0240d4959558d809e3f92ac5cb830131562616d82d501a9561e81e83fe8397072c2e2558585220a3c16a825ea7d747541be8277074d440604b93ea88e3020c0448470803f021404380c3018a440400f558381da02a2a72c58929c956060aa81491a5955fe0df838ca9cb540c2bf9131037203525cfc19d033204148fb4b4f969e2e7a971c4e1078d2f4637394e48daf1b5c5e851b186a628826f2c5ab236134766f28d4525c63472abec3ef08e555ee3818f00aaf30214043834eaacf0224ab35577837e0d2aabad0630afa55ce24785b6aae302e406282e2aadf0d8454b54b982e252e2940c4df2501434e869857caad3034cab4556d86be3e22ab5c1b50281406e067901aaad3030417150ef808643ba8a6c02d2299559e1db8032a09b1b24826556586aa28daab1d55f1c16348c0a78de8aac30b74148555faaba34e40aa8e64aabb05240a58d50aab70ccc44155598566097aaabc63904955556192832103760502aa9cd731e8208ec79240ff853e03faaa8d4bf0afd03fe1a080feaa9f0aec33f4b6f8d8648ba5a7cb6f06c22d3a7b9c0ef1ee555362208468a107420c18f4b278b122c9aaa5cf51259b3dd43818f76964f139c0b88b27166f53742bf4b278b12540c2bd844502e23eb24f4c16d0af5276e372953f0d7d27665938b3693af27644f4836113e527564ed89d513ad2dde5bb8d53259a3bcaaa4c3252a8f043c35f5545817e02f41c655438dce52ba7b9d2a90d393dc67b98f70aa7f0bd4a9f430d861a1afaaa0c51d0d7d359626f950296ef2ddc6b2553f85ee00ca4edc36906de276aa9ec2b9045d54ee35084ec96b3164c26c857f031e466a59bcb5906de2cdaa9ccf251e0e08e46b9553783760e32599cb330cce2cc2a1ed43d15753dce7b987031e9d2dde11e82371ab12dce5b98b76aa6b164c26d8033023613f2926c0a3249954ce35e8320963b0d941b48b1caa633d447a083991dc554be16489c69acb3c549668d64aa5b016c0924abf957e0d4c5554b2786d20d94593552b827a463aa92c6e12a19548e2c790e6aa2f041c08486beaa1b0bdc190512d8b2a44b2a85c3370641540e2c48578a9fb0d4c55454f5820a0662a70c6f71eb152ee1b293aca973139c2bd54b186ca26f2a57c337295d52663768ffd0d9a2f463658bd0a9131bb47fe94c2a8e70d947c4547186a62af2a33c21515014f069e09300a1fb0dfc87e4b838b1e1c025bbcb8316ed2dce2a88b72a8af0054012806900de0fd421a535589ca1112910c6591f892f5e9aa91ae975715445d54b738a962dca5e2cbc50a8a2f5a5c1c545170529562a8854b14a92eae2a58baa8b6729642a28a6282d716cc0b580990b1e1af4a2b84fb07c642e4362910d8b1e48827e6c539221a14ca0b5c5b30d8a05ac3be8fcc82d716cc36280990b1e48840b585b2a8af16cc2b08098a8670914a1951a982e615fa7e6c09909b205cca328031235105ae04c817311560d2ca32834f1f9a05ac2d6802323e146a62c788ab235215faa19c4370c85503e05f80bd071d500e19b8324a7e3175c31e53dd897649f29e7c1351d214f36156838ea6ab476ca8752798cb247f47f3525787924a1a2d9c09929fa0bec2d9522b8ab642e2910c6530e0146e62d59178a36b201ca0148239046289a7f7c567217105ae0b594889faf1b4c3f7870494831f0c3ea48bd8ace495a344d4b9013205cca328fcd0046035421f85ad272116ce2c784b382e653ea208c65704d107be26184b301a9058e2c984fc813302640b1868915e5058e45e8a410b261a2420881ef05e60be435b86bd02c6026493c817322f215fc2cb85b3244204747f78fd7160d2906a9581ee917b4d540f748978bb218fa0f7c1ef148210420f7c41103de1a2404c81730b120d2c1af8b0715b246d457345ed8a9a2b62208c0992a05058e344809924f22c1204cc16315ee17b404c86bd0b26104429f84fd023a13ec0b182f907ba22f2208c41128e117b62f6816301320bcc5158a8b0d9e46e2208c16301320bcc54586cf15fa175c17c86bb0d621af40b9858922fa15fc2cb843727ba49ec57c8655112e4fc20b1c0990822232c9e7859305f21af40b9950d22fa15fc2d99221023a515a07fc0ff02c51046a0793cd28e2026420893ce9fdf14fc494943288231af48bc85b302e616242bf9221023a10dc2cb922b0bae0bec17c86b728e65264a3392531fde4f7432a8f9905e6) (q (ReplayFast.packedGroup 6 0x16f42e08cf8abeb11741fa55f381be243422588eeabe3105c66255ef8d822bbaaf6c6c10a9e2bea5d9c5531765241e36086c515c1011e0238906abd71b9419455e9881e50d2a82c6d92a0947fe2ec865723fd468e32b91a324d1579e15f8e9ea2371b1488d54e18d8a0c8419281bb2a924a0c0a04f7ba9c23deaaf2d19922e5578e18b813eabc3094c1a743ef8b220fbc27d5577837255daaefc597283157762c385788607085418155db80c2018c0338d34abb306a40d08d269e8f11e423e8f468f1f038c14a81d70076098c11e82cd0f1e07ea975c5bf03a142161cc829921094a9e28e92a68fdf1b1497547098da61fbc38450718b2641c2ac1c04b2b05575e3649204a487490c2c585552bab016c27d55d38cb218faae8c6cf0dd9573e02c8fb3023e05ec1a555bf893a56faae6c105021215eaa99c5930a013aee32f86d11f8936be0d081a7034a3aea5ccc187030236ba1e3c441078d2d5e35a953296632e645ab836f16614e4e2439392ab97036403a55c9834a03a43a24eab856a097a6e3c5910a0536ce6d981850302371a6d9cdb3030e3aaa6facdf51b31381e6f78d8c9c0b367c6fc81831c1537ce6f981831c0937d670381831be937be6f781831bf940d624381d5075a40d2ae3c1bd088a16ac0178146ab8b0eb40ed84872069570e0fb8b04a6f34de434555c1951a07dc50f4db186de36c292dd25b01a956fe15d867aa5cb4b940ad814f1d2145368a6811eab7b56f40ad814f1d0d56f6adf8d2c90e756f40ad8872ab7f05446b455bd9aae054469455bbaa2e047aadccfab229156de2c5911c820304040b255b5a446095aad9c1e7216556c630586bea5574aac38055af8546200aad6c3b108fe0ffaa4bc48b292d560621b8578933306f40a249019202560468d49899332073c4c455ab83ce0ac411655a98f2e08cc08780cf027d569e36e86df2b4b08cc0678144aad7042cab555a3809a0492ad0c493077a104a8a7d14f07fe0034008820c933b197c9d682c9106d26364ce8b8f038e26324cec1cf038a2672accc2af214214eaacbd34b244a17eaacac3b729b9550e244847d0b8552be325828aa8ef198c2ce8704a80b040c0a153e5857208ca9d0c1bb02894e2e2d6938b0af14226071908900e94d9e23b84ac9f73151c7dc535989a2150c9f284eea5e71b2c3338704a5bf1ae42bd857f078a537252cc58921cd295e52c854f14cd29562a9855114ad16ce52a85b2a5a3197c91e51c38d0a445c2f451239f12448ca4751a388921a12891c35f2b2d42462c88472a0e3136c27d45a18b4202da44cc47b03662262816c81710c13f7627185389f334eb481c91c09de3196436485d91ffa3e249e094cb108e21340d9881d102e1c7431f860300ce0cecaca41dd867e077481690669ddf03ac23d90089d3f175c40588212b3217aa74dc6592ada0e9c15f948e9d27501431e4e7b80ba559a22cc459234535f62a191969a7701aca52810b006529c614b93669273094404c492780c24242492d29b124a1abc37e857a924b1a4415a849704be00c47ee84448f2f3fe411843bf81d60b3c25687dd0f2d0c569b78413077e00c418a8230922b1214879491388f21434879490d88fe0ec41fe4137836204da483c3ad09d60f52480c155029e378a44ec58526b121ce0a78e6c90cf3c9417f8f508e37038c03a44d38472448a10cc12d117201bc036806b043214fc44e88b1262621147c288e30b32412c99b835f0caa134c44d83290d761884461945d1195134e45c80cd019216dc10c889d1162238c29f9313108a3e14269889d05fa41c2269c06d0b32134c82546f58da61c6c82542198432238a290c1732741134e7cc8f26843322e406680c90b6e086443e88b11a76236c2a3806b1d3e053c778421991721664458412d9172086409686df0a9222c2096c8b90432154c096886709a60d6c43944d3825a219c10c86b725e624943738a7106a6240210cc521043221f446d4219825a148443388b90196032426988db0dc21b7c1c78219124e0da437a86f31ea11bd601080150aca1bd4476c125123d134e47685211172141426948ed825a148443386e11172166447c806b039e04d472e86f51cc9219e45c891310fa1b7c48a8599120d148609688a50a4222e4374812d10ce238c44d88b9019603241b4838f0662073c76c48678dce219c45845218dd204b4064806d004224e40b7835f2a8635f445c8939025a05bc374806d0042005419892d1123e049447686e30a42073c486855723863c92290cee50a423b8a476c90706d223b26bec12d01921ba4066806b00d214142db8d7d06623a4c96f8d749afb141449c80c9025a1ba4036802102de0d7ca574d619eaa18047a64939825a22e4363947712290c0e1778302825b22e409688b1019a0324037806b00d216dc471859912723a6c6be814f1ddd24e645c812d1162238c2cc80cd019216dc49c85472b423f9c4278801117222c4471859900da01ac06680c90b6e39ec0348d61029e1712ad0d1c311861b9444d86e902de0ccc7cc51c38c024cda7ccc06b05fe3a4a49cc12d113b22e446d88b110fa219e2cc88e290b30bf419944d392721664492421991da166447c412d8dbe236c09686df0dce22e4471889b1f32155c351859710b104b636f88b900d601a40108015025a236c456854d024a558a10bc54d209d) (ReplayFast.packedGroup 6 0x36146c3810b2cae3e8c83f8d9eacaf021434086831b4644ac87c48299052368421592011b2e03cc074847708663e946cf801921ea1f5c81e890d122614146c295b3837a0502414c42b240203a423b85bf09561f5c81e88291219496e81e890d0a0a496c0d181a11b0a55ac6c3525ba6a2019c040847701d2200c3e9843301d211dc6cf925b21e94d461498295052e0a6c6c78d8d2b66368a92dc42b240144c66c8823d01d60a6c3419227059e098c6c7426584ca12ba3c1c03b0f11089e0f381df051e194437f82891b1e089c11485fd006200b4014806d0f06367407b90bf287e496c6d08d9b226212440a38da31b0a18e4289843c8f07079c0168d8904c2363c11485fd0672074c23c80e926a2368c1508782a6a3079c0ef828904524d42b2ac39f1b251e0e033807f20ce1e0c3c0903d0e7a100c0d185052ca7051c6c2521f875a365a414c5070f8310cc6cf478981ca01d22cdc45b1b1a077c07587c10fa620a481e87f7090e019c25782650bfa489c90e8d8f056e487c6ca81af1b0a08c41d9c3131b250996243882b213e100c1328d9b0b360ecc6d0424b8542092c3c4866caca30c3c6c9564f87620ebc6cc84191b2d4c3e03f930eac9708ec680949788b6449e2188d9c88b7180424380eb0d06215c68084331b3e36247d187d7207a0ffc20183b104ca141c6cd845b1b4122863008487207a1dbc1ff80112565215e07582a504764e4a22bc457292d19be001800b1141116e0d085751b0d115660987008767067c23c83b307fe40f43eb8857088e53742ba802f1b0e06ac0d48d951b0a0c6c09f43b398260eac1d694dd1b2e161c22d42658762366c1d68d97000e00341d5829b0d0603ac23c80670e8a1d0c84d87dd0f4e1e1c22382650cda19bc2fe86011b1a0ecc6d08571224e362c8f092271b1d0ece0758683095e0a6c2dd87031b3e365421482b71a024874493823d1b1509961d883ad0766004400680eb08f2019c22a87cb1036190c132902f06a64cc2914cd89034244a46c3510b884636642158d9700fe0a940328601090e0eb46c48d932216365421883ff2c3e36725d8c60d24512d562a8855317612cc61aa835915312cbe5988b6706c22d22591cb47172a0d845b04b2196422cbc1b78b5496430da41b28b208a4b2cc41b483651645146e292851b0d7d187e30f93e4969f3b8c6a281531cb927664ec8b4e96a72cb41b78b529bbb054c0ac815b1bb959265ff83991805295e52a8a569b93252c08c8a2693d316244f44d6d9b9235b2723d2011c8d3936b248e4d089a3672b24c44f0892366a86fc0e521be4d9ab18cc87188e3204b248c2e85bf58c416e963508660b7ab19cc052bea302216fc2df05ba58cc36295a32c9552e624d94b8a1931b0c86454b9a972187c0188412ac971bf436083372c76333485c9638ac6758c416e96349f4711e47d156318d820b7419b963105be1b1416e8c6529f20554b1d5631ac960394325963100761b0416e8261066e5914b19808f0e661ca403a8239192259363159636ac671b040bf9632ac971b0416e83370d36332ab24c50d120d591e02e83f4ac8b1b0419b8c1a824f014c09355f580ae1b0c36295f4ac8711249b386392c831f543e1843aac7f0bf441c55f5876e57d2a11c6c1284558c616e963f2c614d9e2249366ac7f0b7c16e86c128461b140aa91f72c7558c6360833718c90b7e36082dd066e0b7cb188103189a053c632563185be0b743609630a7531b049d4563b8d820cdc61a44d38762134ab1cd5ef120d582eaf7960a85bf006416f82dd2c7557be36086c52bde15042a38ae0abdf1b04b1c95eeac7b1b041978c00ac773e94b1a56398a862beab1bd227244a0a3ab1ac6c1066e3002b19c6c5024658c619b8c6502aa30d2b17c00f07f958b61a781b7069158ae08c896e963f13b47c286a10e0927b61b28369163d24f64f681cf038e24f24f6c9ed038a250a5c2c11102f92d765ae8b3f06c22e12925c64b249558a625385c6ac4f13442a184ee9c0b36ec70250938106021484956258ac242e2b11c3e92921461e2c58561230d48fe044808307ca11aa869c0c70186022404290d29d4719447c94df5806e3ec26f6d23f1bd936f66de8ea3030a37ea6dfc1851b7d34166828d129b6b36d46fa56218b6e160c2bf50ff810e021487f561f8f7e5722b0ec6592995585e32590e6a8df51bc93f508f88e611bc1e4843724e105c6051865102e205b40199617211e499ab0dd61904a652f2b0cc03302f65292b0bc65105aa562421f8579217e11bab0ac43f0b5a15e2613c65105aa56240f7843f1f4d0fce32783f3184d584e147961181de029ab07c6c3110957fe36195feac1b0f3c93f4ea995c20f3c56848958d6200a40438017010655e47548894ac171b0436293b3a7662b52b04c0e501c632eab03cc850d3631e210fc1d50472087ab02d5fd15b1580e1ad8960a7674ecc5725601938e2bcc0fb8a2aabff0a0410355fd83ee289aaf7c6c515ad57b60b99394920f14fc48385510aa61bf435586c50d5e57bcaf685332bfe2b5aaf6c6c50b562b5a483c15902ae1b0436289072bfa57b457055fd822e5802483d5fd120d580689b90c317ed57fe20e85c8abfb1b042a8811912d957be36295ef0aa22b5299ac7bd03aa0a5c99a55fb83aa087614b821cabef14fc9d795f718d957e63da87acabef))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4401d842b1a0142b61528da300ee1244856534f8526165c03b934f062240346c3814501f614142938d992c82366c48687b70ea2595e9ce833907215906806802f00ee0c440a2934f052659046c8839f0ced590614d92151b4558fe0d9922906223652304c077028114c6030806f0b7614fc23d819f00ee304c40187d30e9247e404483bd092651d428284130a620514304801909ce276a298c0610b76067c03b94750a1205046c2451b8876304c0f481eb0a36108c68084df1ff214c48fc562f88fa12846cd8e4d0e9218e41d79640887700c420995a12d0e11d424c8d9b1b46368421d8d8d03ce363c31c841f0846105c6cf8d011b2e48042dd83af2c82214a21dc4991b4211d421d5587834e3e6a21dc41f0846105c6cf8d011b2e48042dd83af007a214c95787d504721f0c6c5843b03c218e46c7532788fa0a9c39f50479b2a06946c4460784761c6a18ec5bf034e366423c831d0bfa18046c68433244a367c6c5969b2cfa197c425431d8b7e069c6cc83ad08f20ffc3dd87f50866367c28385a28633365c6cc83ad08f2019c044819f00ee12543038da31b120c6403480f32cbe429c85482ad1b1a363c6ca8601034a561cb2c4319811212543038da31b1236646cb84a100ee304c6808435063a17f43008d8d244a0aac853805f26ea08bc01696790ae20c646c2431d875a11e403383ff029e1efc6c98d850a460c744cc956b1b1a0c446c382a51b2a01f4ae44607892a36646cb84a100ee0abcb2f84351b121a5403b8495055e597c6808c13208e053c6c2806b0a4641fc4cc8019005e043c30389daa08f00f41d6847900ce067c9b090f11b1e365403f81a5053e249c39e814f1b0a5a0483f8d8d01f64c9a3a4c19f0942366c726847709551c4e1579046826f59b40cf848700ce0a8403f80b710061d143a487250f7e595c38986011b1a48949ba8d8b05fa00ec03a96811b0a144cb1781368e2701fc15084872cae019c0cf874320261d143df80770e265a3c2018d850a0a5a046c6963f0289595e033819f0e8a1efc03b85fd0e265a3c2018d850a0a05040a282f7021e595c8f393711b1558de15582e705d21254b1b8d9b213e1edc3e19699107a363ab4cc4951b36427c3df872d033e09dcad581e704f6362cac2803b06fa01d46ca9657054e36140d78716aaaf0a84aab56378bfa5a646c682ab26ea0ba417396370c9e18dc1958d92ad3317f430091cd1b455a5620f9698833f03a46c4407780ee36640cf84231a01067e0cf9698a43f105c6cb419fad2a01deb498d9d00ee3634032819f01a2033c23c96771b0a06ec0da81bd1b2a361c6d08d89054601f4074873f207a3e6c34096af0a0e367cb538da3243e17f433e56a7ad625a9ab57c0771b1a59dc6c281bb1b2a0a8c0cf81b51b0e01f4b498d9d1b1203a40de8da100ca3e6c34084790e7e40f406880cf2d5d5ac6b498d9d08f259dc6c281b51b0e01f40cf80771b1a01946c480e903763654151873f207a06f46d080d1019e3e6c34084331b3e141cb57c403242e17f433e8da2ad5b10cc68056aba07a100ab4fd69f1a015a4eb4984311a015a7620e8d98ad2710b4b4c568384be4a9e19c81688c3b039c6c44077ad3a187468083b300ed1876b4e80cf18265a4cb4c8da31b260c4c11996830c3a4a9ab4ed69d2d3e3612b28d6511b295aa630b822ead3b5a746d196a7ad263402b4ed69d017a006c7d28d891a025a960a78d84ad4711ec49349af9b1e362c6c8828904c626bab50c4852d1d01de067822d017a01dab3bd6772d3f36243e0c1510f815a7606790b2ad37141c48a85a70fea1eeab49d6932d33367cb4bc15b1b115a4e6c480cf1826053c6c28d932d26363418982332d0608b430a851d1ff15a4eb49814f1b0a107c6cc80e1033e01840dd8d95054e06d46c3807d0e7e40f4b4b921f884e487c1ff56978c025a5620f8d98ad271224b498da1037a47e2b49c48708fa3664b48c41b1b395a3e2898402ad1b09dc173568b81ca249ab3ad6751b095a267d28d00ad0f126c20956858376051a8f6c4951b410c769a584790556039418e9685006a00ec01e8d8b1b2e077c8f6431d80ce304c39287290f6a0ffc2fe9227045e08cc6c781e906360c7435f8d952cb206cc0d58da10ae6361ab42c0e508f2019c15587892ad6361c03e96810bfa18441ff8da3207a5a0c18d8d95054e06ac39f5683845a00b40a156818556489411996571b1559fe23b83af087559f602483ad01d211e403387d70fba40f448990f307fe361428285070bfa368491381bd1b1e01fc0eb82a10e221d1407d967d028d03f61588d8f00fe0aac6c882b91b46018c14980eb08fa1a0c3a2873d0f4e1d4433686710c721c0c6cd8da10aea361c07e834102d145663419158acfb068c0d28d852cf70c6c6ca5547821a551a80ad01500e959e607996779a0259d60a78d88ace7053cb38c13f1b0959be28285132ca559b60d38d88acd714b46d04f9b88f63e6ab34c41d1b39599e911825eaccb1bfc85c56638112366c2188d9d2cc3108c4148d98acbf01a407980d4acbb069414c8802acb7361c19c817cacb301fc14f873e8443405411050ad852e0a746c890ad1b1d595e11c925b9b260c4c6c651eb877247aa7d1c1af1b260c4c6c2482981d2019c23b808100d220a46c8935124b61f5c39f81a5034e068c0d08d951b42) (ReplayFast.packedGroup 6 0xbc0858d8700fa02c419e80111b460abc15d82b5057236446ca8d8f1b1a18741a08065076605946cc87711b421f1c6cd939d090240820b2c0b10022368c15c8d8d02ca0ad46c78019017e0abc6c8840520160bf403b8145016200446d182b91b1a0ad46c781db015e006405f82af1b221014032810b1b0e0aec6ca83410c3a04341a8833d00fa043c07d802d182626bc0b48757204e1e1c05b8249090a09846d082090a5e17c2202c23b2d11059605880111b46042c6c382bb1b2a0ad46c78341067a03ec0b2876c876700446d1810f021a304c5d84011867a02c40858d8700fa043c08680af182600446c882a90556363c6c683b3080a442c68084830c263662241cd8d00ca121c3c9873c880b0ecc3b680b1002236441558d8d00ca042c6c382a91b1e076c19e807d015e1c4439e84051b324acc88580731a01101605880111b220aac6c68065067a042c6c3807d015e0ecc388873d033e59a21d9c10b1b0e02c40088d91055a36541548d8f06820cf407d81658ea205a2008c0111b1a00b4086810f1826364c18982310c2a56c2008c0110476592c1c58d00802318740b28da10912004468094970717108c6cc4011867a01940858d8700fa02bc39f903d0e86404c03b838b1b321804959885b00220bf4202850502890e2e19e810b1b0e01f40578927007a487a0b2c16508fa121c248416580ca187419e80b10216361c03e810f021a02bc01787430f2a404c0b28d95071634046c488430d06449a1c5c33d00ca042c6c3807d015e1cfc05880d3005e0e2c4508d98871714b420985fd0e75059606982b31b1e076c95981651b310cf608586191b0d0596609852d0c26104a058cd8902ca366c1d98da30ea6042c6c381a109060e2c013802100ee0cf406a80d701623634032807d015e03ec01680b7204e4c3cb418d8e8907120c6cc81651b36042c6c3807d021a02bc2fe95a10a4e14ac20b841d0846367c6d08d971b3a14c468044838766368c1c58027004201dc19e80d501ae02c46c6810b1b0e02bc30084870ea906b63fa85a882cb0ecc6d18483004e008403b833d01aa035c0b28d9501623634032810b1b0e01f408680af01f61d646cc8581027614ac1c88da1067206b4810939c8b031d646cc83b31b46120c21b838b004e008403b833d01aa035c0b28d95016236340858d87021e02bc07d802f082617f42c096211b411d661d98da301623634300838b004e008403b833d01aa035c0588d8d0216361c057847f0eab453c30cc1a11b111606032807d035a216c05b82fd204e595a1c5c027004201dc19e80d502ca36540588d8d071636642118d010476364c6c88311073e503a1c5c027004201dc19e80d501ae05946ca80b11b1a01940858d8700fa02bc07d83b31b46592c2438d911b1206846c980b70716409c95343b3867a043c0868c13176219fa19ec1651b2a02c46c680650216361c03e810d015e03ec23a87590c32363c1d985811b320cf4b258d911b260d3c1c54581876602c46c687590c32363c0ed847502ca3654032810b1b0e01f405780fb0932124c24d8da11b36368c0d686390e8a1d543e483391082593c680823b1b260e2c6c843b38216043c1d98d990932124c2c043b3816236343ac86191b1e11d4032810b1b0e01f405780fb07660cf66d1849d1b4206b405b9027067a4e721d9c1db08ea042c6c380af256618043ba930f0f7e06b41d98da1076242b624a8d9a8eb31d64680879381c236223acc19f224d18660b28d950c32364c18892288c3311d40588d8d00ca042c6c3807d015e02dc81380fb005a5a0a1d9c47507fd05960858d87021a03ec016835f02ca186481383b3093a1d646d043b382ca043c0868c13176200bc0b283b30216361c03e80af035602c46c68065021a009c010807701aa1e4c3a1878706be03ec016822d1b1e076c80f835d04911d669ce83410eb11e4e3c98da1090a12046cc8d9b0f8f4854b4347938ee2366423c8d9d0f2611fc6cd47938cf21314a6e47718a5a5a1a30cc1650766042c6c381ab01623634032807d021e04340578c13016e1e146d0877108f211dc6cc8d9b0a5a1864ad04771821a05940858d87035601f405780b11b1a01941d980b7004e008403b847501aa1e146d087930ee20d7c0168d9d217e03d46c48d911a020e6411d82d30d0219e42fe87b90eb11e1623d8485092359a46cc43b38042009c03b80d7033e03542488d9c82cb042c6c381ab06be043407d8021004e00b403b8da30766035c0cf80d51b3a1234247848b1b3236846cd870302ca1f1c41e8759845a363a0b2c19f1b3a123c6d080ad204e1fd40b285a503923622388c10d0216122424384831b4236646cd852b2b410ece6d1810b1b0e06ac1af80b11b1a019403e810d015e03ec016822d1b1e076c1a08711049a18e46cd8753076602da3a9c02f0042009c03b847508fa11148518d9c8e2303ec3c283b3a04e05a2116c34b04bd02c61d9802d045902be0578293005a08b405780b11b460a9cb2840b1815e0a4c01690b2815f0a4c0108027005a01dc6c682a5052e0a746d18d911b1e02bc12c8a1b0cf502be6c6829d1b1e0a4c016825f054a368c24b8d9b093636641d8849d1b4200848568d9d053a363c14b8d910546365405880af01f600bc00c80270672527c1a28d87273a1d4c3ac87c926a6365c9ae8d8b03aa)) (q (ReplayFast.packedGroup 6 0x368c31c888c8907089c6ce8d91026e01bc18c8d0100ee42a41d9935b09261a046cb8d9b08ab00f486f42279b22107409bd693044e366420383191a0201dc6ce819f08f204dc6cd909f207a1f5c22a8d8f010e42a48538d8d090614c43408695095a368c90082a50a5e4d6c11c8d8a890701ac6c283191a0202bc38b82a30cdd11566cc8407063234046ce81371b36427c3de901308aa120c6c6829d0446127c38b875385fa48a46c244839b32101c18c8d011b3a04dc6cd909f0f6e1f0c1138077090620f46d14455826e366c6cc8d9d044e01dc22a8d8d055643349444455880e0c64680909f0f6e1e040ed829d0e2e41e46d190472aae0ab484041379b32367423c83191a02067c113840700c2004403b8089214e363409b84550a62363c1749079055a368c6ca90472cb240f43b7840310721414386c2fd05fe594a298c077261242a222ac22700ee02248538d8d1b32101c22a8da3055e03540358d85093e4ee46c7449f88f20c64680819f00c2364c1cf8d95208e0bfcb2c876f0445115623c83191a02067c030801100ee0a9429782391b16364c1cf8d891b2a06941d98d8f2cb21dbc41c82fd2ce50ece154968c826f089c03b8089214e36346ce8d990632340434a8da3054a14bc11c8d8b026e0b748708fd0826f1a546d18d9d0d2e304c38083191a020a9429782391b160cf46c781370ad6368219ec2a925a5089e6cc840701a6089c37f8455067a41e484682e91b46367434083b32c9a36321d9c26108ea0c6468082a50a5e08e46c582771b1e04dc0ed8530867b115423a84070632340424f8d8d1b120384b498d9d067a368c24e8497076636846cd903d01024844337d6551b290cf618c8d01054a14bc11c8d8b1b2609dc1cf8d8f208e04dc38b833c8a5f0c64680819f27250ece18c8d012d26125c1d98d9c893f115437f8511093e3622288d5ab200a0a3a24fc3190b02340222ac40701a644241738da30632340434d8d9d0d0255a4008807708aa36346c98d890a5e59ca22ac3191a0211d41528d93073e36246ca81a50e2e366c24a8da110961c0c3ed87f70ce1089e6cc80d31826127c997847501a60c646808061002201dc1308455171a09ec1418d8f1b1601fc0eb82391b1a364c1cf8d89033a365407081a50b020a7c3a1937520ae1e1c11382490a2114c61258da10c7242b224fc4071b320c646808c132d26367424f9109092e366c84f87bf0e5a1e2401d91051b15127e23a8d990632340420396931b3a067c38691451826368c9598d8d093e366c24a8da1026e4aac6c7449f88ea366420383191a025a4c6ce819f228a1c346d192b31b1a304c21b849f259e58da203c7531b1a101c83c8da30c0236643a98d8d080e41e46d182a500ee01bc20e841f082e36746cb8531215219bc6c78da100fe10ea337c07700de42a46c783191a02367c2fe87550cde56823aac7551b39101e3a98d8d00ee101c34a869b05b2368c6ce82a50c023664037841f082e367c6cb8531215203546c780890eab58bc2e08d888a6312642498da11b36020421d44078ea6363420391091b4618046cc83192d2a3402203c7531b1a17f418c8d0100c201dc16a96931b3a067c3aa8d9900de105c6cb803d080e363c03f829d03b610ec6d0849901aa021401580891b0e104c6cd852d08ee0ebc9a28d848877105c6cb841f1b3e0c64680966d0a61101e20b806f0632004403b82772152017c203840d08763eb23aac7531b1a17f430086751b4507f611c81d500761e240fe87690e551d4e2fe83190be2340210fc21f0e7b00ec80a473b88b600f43df872d0f111c4e7fc822e8e2301447d243b5acd6361218ec033076a0ef418e8d968c77098c167438b85361cfa19ed1ed1b350c769b38d9a8633362418c87c11b090c6689386091b120c640d381a11b42361c2968d9910520cf218cc60907163644215863b063a368429683188c773624b308d9a863b0e2c6c88d892cc601dc31d8da308460e2c6c8842b1b2e0c746c4463b892e0abcb2f4609802218221c5c38b0c7610ac6cb463b88f24d446c4819f00220eb4388907f1b4216fc31d4711875a362423c9351033e367c2e0863b9b26019c6c4801100ee050409f900d0a0a0bf46ca83fd07321eec81e87610f461cfc0e8913f00fa05fcb2d451182fa361a22dc479218102c66cc8d8d052e019c0cf8475002201dc22d8da3092e12746cd8da101020ec4b36874310061cfc8098725207a0ff4b37850705fa02c46cf450f9b46125c6cd849d1b420ec404081d300ce067c23a801100ee083c0ef81e71b16363c14a82632cda1d0c39f93310f0e40f48f083fd07fe18ecb3785110a1e144c41f8d85067e59ea28dc51b2d51184e2f8841f0932364430984130cdf14b48fc4619833e0adc15882b91b2a363c6d181af00fe4c9a309c19f00620eac1da83bd1b2e366c23b92272a7a363c6d186832c8517c69ba85a99b1216066c9852f86265a92295c01123f240346c94165852e004403b87290ede05948fc82fd027d0d4611d82970c3a01842fe866f06a2200a186c141027e1474294830c89235a5c6804483857218449444405834e484a0b4c0f70e2502c605896ac802300446c281692d3d0ece84f8d9a86a311f43078da2867b15d46cd4169802259d2058c0b100e9059611d86070163001410d40af83463622008c0af01f6) (q (ReplayFast.packedGroup 6 0x15bc5d942ff89763e82171c6b50d7a0c8a167c2dd07450ac636086e11fd2479419183a326965504ab542658baa470a126d2e5169d092e26b83ee82cb0bcc0b2422b87c6371a113c64f0bf5086e1ac8a5c84130f2421b912c83b70d545504165a2fa46a4abb94be826f06fc2db40fd8ca20262059c651249902c635d86b3064101de0918d1c802303bc02a80a91f2640c2005c0e70715001607491108007000cb3b8d848007001406b83191a02018400880770c1214146c480030f6a002cb39815b0b02364c6cf8d8d0622149c6ca8d99034a0a8c9b5400b800a002c07b8d9d0c1211e423d966b1b3102be2df85a68007002c30483191a02304c0018d8d0be21b8c0578d9f0a3a3fe482b925b00071f4c3928d890632340400182391b16364c058815b1b3d02c6002800b1b1203dc6ce860901ae030400880771826149c28e85290a460c346cc8fab1b4211e48f785bf0956365c22392970e91000e002800b1b1203dc6ce86090a0a0c64680815b1b3e149c2918d991b4211e40d380030546364c9a78d94815f0c64248400bad260c6407c80048007001406b83191a020184b498d9d21d2000c3c44005801600140578d84800b182400580051b320c6468080b11b0a06c46d0851f23f102c60588d95000a366418c8d010a4e14aa058c00b000a36640d781b30769002e0598d9d016200146cc806f026e03f46c682970632340411d861d002201dc0b28d8f03b6365c01e819f124e1c94040800b2046366c10d849305fa47c417141db800a105c6cc4165816204dc07e8d8d052e0c64680861d00c201fc39f83191a0204dc07e8d8d047602cc6ce8729033e365c0028d99082a05920cfc03d0f1102ce002969c81630c6468080b123f200146cc80b31b4211ecb4840b3800a366420a851f1b2e5a4418c8d01007a02cc0028d99026e03f46c6823b08ee1e246cd872506a25682058c0051b32004403b81410a5a1e146d04005844e0fdc09b80fd1b1a0a5c18c8d010476187403b8857016211e46d192c10bfa067c6c78087056a03540358d8503b62194030873f124e43a43b78005026a086a0edc1af03b636520cfc0fd1b1a0c64680813704760a5c23c861d258217f442b8da307ee02c40cf954f1b29076e60981a90362361c6d090f10d1a15b4380419f81fa36340ed807f08f20c646808137052e08ec30e8061002201dc0cf873f21d21dbc282870d0435067e23c83191a0204dc07e8d8d052e08ec0088077035e36140cf821b0eea408c3928607000e05042829118833f06bc3a940fd833e0ae46d181372d263674341847d0562363c03f82b71b2a0a4c062806d0c3a0c64680801100ee0b3c6c581df04ca08246cc824b1b42184c2fe840f0456051c6c281af01f9092e18c8d0100c200440d996a3100600d43e9831c841311f430e83191a0208242fe936d049a077c03683191a02004401a803d0066365c1ef820a84131a0c125820884cb04dc0cf82930562363cb498d9d00fe0cf46cc826505fd0cf618c8d010c2e10ec3098da085ff365c18c8d01026e364c30e819f05260ae46d182b11b1e0adc6ca82cf1b165a4c6ce83f7075a10d417f85a926d90bfe18c8d0100c2004403b8c130bfa182c415830d207a18646c242cf80fe018401d823d04c6075c03a87250e561dfc3ca91e120ce083416683630cb6200a132c3191a0208f46c581df23dd09367d18926833f067c113d6931b39067e09b83191a02304c0cf8d9908f2089c2fe86110c2a182c6d1829b0d06092c104823d1b16364c2cd9073104a0c4c3388d950616361438186bf035e368438b85711b35082630e83191a021e2401a8007007a00ec4158d971b161ef42fb81df0f2a082413082ce84971a0c23c83191a021874392872d0f6a1f741324227833e366409b82bf0632340403b921d1b1600ec11e87890e561e54898822f0a1e4a22106c2950c75067e30b851a826f0c646808d91026e067c6c686170be1067e1138d9d1b2204dc03780770766067c23e84771b46366c157808901a9067e1d98d931b2204dc0378077033e368c157907901aa1b6c1cf94a2833f3644203820d1b1e0a741138d9d033e0c646808061049601fc39f876f04460bf41d9813700de004403b824d1b36022406a82ad05c7365417f9670849b3644203820d1b1e0a741138d9d033e0c646808061049601fc39f876f04461d0c3c387450f4e076c19e8639055a19cc126836f1b29092e1d9820d1b1e076c6c98d91026e01bc20380770166411c156839f01aa41e417482e30112368c34082611b3618e412543b3841a363c0ed829d063234046c982271b3a067c6c88137080e018406984750932124c24d8da11b36368c19e963f0362361219ec63900fe1d143a187a70f0e19b4aab868104c20b9a106c3191a0208346c982391b16089c6ce819f1b2204dc037806100ee42a41d9833d0932124c24d8681073e36846cd8da31b12365404082a5034a3e6a106c2271b3a067c6c8813700de101c03b8d93093e42a424184750932124c24d8d8b1b42366c6d181d501024ad415290130a62083224fcd93044e36740cf8d91026e01bc20383191a02018403b8d8f00fe0a743dc876f202614bc24f80d508ea12643a18da10a6358fc9528d84893f363c044888b093e366a297cd8f00fe067c18c8d0100c20abc1568da31b2a411c993449f8c1e) (ReplayFast.packedGroup 6 0x2bdc2e184a1094e2b34464c3e325f21f223edc03f0a0a2c542b485150cc7072c5884515807e2bdc2a485150c3b170c3fc8f8528fe414228ac03f15ee129c5668515007e2bdc2538acd0b0e439a28ac03f0ca21f22125c03f15ee151c989884f1002170c01f8af70a8e4c4c42287eb266e199432f86631f72232446684a7159a46b456e84d11afa085c28a95c90f7e116a0e5c505007e2bdc58a86350c5618c45898b09139a2c042a38fb926260d7c422884f0fb63e144008abb0c3a072ca0682f3235625a2114c22915d618ac125947c976715cc29c424b962a4fcc3188b0104962734584803f15ee154c3edd285108e201c9bb91651461092e3748b1515764c341af940d06ca1b9c55382f30692489c19b87ce84532bac58a8b1104522c043198b1329aa00fc57b94010cbe218499b871d0a7e153456e824b07de2b32302c1cf0a9e1712114caeb162204cc5848bb315ba00fc57b8b1521ee2b3425387db007e2bdc2a9860483e308a40f84bb3807e2bdc5888b151766129c56684a1176e18b45898fe70f92211c427919910020f242e292f9038e25a25dbc03f0a9e2bda5d9c03f15ee153c3edc03f15ee3f04302c62d162504ce01f8af7162a500432f8a5d0baa3aec3bf885d10be21842528807102a1c748e085e90c0a1a1c02490f303aa1edc3b2826f03f500fe01f8b110266165c3ed8b130c5a2c2431989cd16022c545d7c6d114bb197c9ff9400860b0bbc18249af8ac613f2446c58f21f60e923edc7db1629222e8fe86ec907f1584ac747db8266165c46588cf261a0d7c3ed8aa706ca2aec1d383551462222c2d681328fb704cc2cb930d06be20fc55d940d260a1f6a41fc03f162204cc2cb8ffd109a1c74986835f111a163c8a9868b0942174441f81330b564b54575811726b122364b4835d146204cc2cb930d06be232c46783a70b5a222e2d795888267273452e8b01026600fc5888b15111614fc4d78b131fce213438e868b057e211ca6f8a3117662b342c686511f1a1b145d7888c976714fca2d883e911b25a44d78b1314ba2c0401f8b11162a04cc445853f1fce213438e86850caa211c5d98abb1196233c3628add0246516c08c8acd187a30d49de888d066529765db8a5d12d12ede5db8c138c9e1b0c5c14bb7807e2c444d78b130266222c29f8a3129be27325d9c03f162226bc5898133111614fc4214baf81462e7c14849af8ace222e4d78abb11162c4c0998b150c662c047f48a91007e2c443168b09139a197c2ea86730d09222e4508969162a160c2e48a5d1602115c4454b8d881e1b8c26b853291171b244b48add0246154408c8fe7187e3fd444588470d4a2b3440383b4969f04647fa4a5d8d860d745188a4d8c9e19124d7c39319b622862c785ca911b0e141c181ee90874da44e64457a34e115c8b541338942210c56e858b22cd04be099812f2039222e4b4835d0e02194451848438942210c4144865962a2c4458486750cbe394a42dc65f10af1754a8244f382320d7427784f31462133c1e486510af611cc0b0808b0319210e2b3855b16262bac2508b1524fa25a408c9358907f158456e483d8a964f3a41cc3cf1f7a50542f44647a7b215e201fcb150c6a2c4c01f880b109a3f9c29f8646807f18ac5848631160217544e686351626131c9bb8a310c8e14fc2b0855b084e2b7457583b5159a4be401f4647898e191c414c5830b9100fe58a86470c921634260882915ba4e9c01f84690792465a414c6c522051fde2c694468c8f131c2d685af0c8e20a434e88cb119e3f443fb48298caa18d4589859727822c523fbca1b249d1f6e1ad89688c8f1bfc3ed86471fde2c4a323caeb162a19245668647160259942b08add079e35f23edc6ff24551f26518835506ba2a9c04c89688f8f1b8c29c47c1a10604fa3ddc1a7034a05ba3d3c5b513d1101e16284068f27131c2b447858aa22eba3bfc5d5280240b498b47718cb246d493f476da4aa1a123b4c65f04c91d6629c81031f991d5e32f93ad205a18123aad5ab0ea708cc15b83488e93163c2e8470d86460c9415b87128d233b24738814f1ab11a3e9ef88048d1b17541da4673906a2054a8244ad88f212b2336c5471f1d18765758abb154e0d948254619840e082c325907c871b148cab54309893a16240df8199071a06743398619061256fc0428fd10d8a0414ad184cb01f10c2615d81bf0b12066433686730c3206fc2c48199071a06740828085093a15cc31d87010dca187435f8309290a56fa339c589033a4c1c2c493390e0119c626886cd1fe919be2b081248cdb05cc1c8463b893a553a30ed0d122560134347869101f10e3615d81bf0b1206640b9838c8c33425487c46138b120662304c3510bca3f3c95045f78c224f922f8c35d06b629322d4c17d037215e22d3c96702322b6a2cdd4e7207249fa2c0c6592a1d15be24084388a631e2423c92e68a5f066402981968337016402a819a8a57450c486451ba18a553c1a4450f8c961fba24fc0532881124e02980a689232c7459544838b5e27a221dc43b0906350c11c8ec6890708f411b8d4088773b0469f823b1d7d101e32f913526ed0fc6369944d1fae4724431814925c10fbe2538684876b0f3c2f443b387e24cf21c5c6f102ba1d2c42743638ca20a421a8c02f003a047a19ec11912c50c7656f811912d50c665db93b2861b)))) (q (q (ReplayFast.packedGroup 6 0x1112815cb11228e4492810c0872709407603e90ba880b11dc074840521150d0e0db834317094056224863c9f0f3e047c39420a0174a6c5665005874e40427fac1f7146d3fbe26f85369fcb11f48ac4fbf87b623327d6c07f052a1cfa7d1c3cf20560ed27cdc46f268e11a27cbc35127313e4e26e811e9f07129c3454f318aae048a787cf071e8208dc7924d9d81be3672763c5d92a093b066ee81571a1f05446874ebf845e489c15582889b8f58ac5714115827604526d1c2e3056e1f6a6cec44b1b39368608c8a9c9b3f135c8d94d9d88ee3eba6cdc96d02322b826ccd56f1559365e17482888e1b1aec3864d959e9e3ce43418f549b270a8c14f8f1296473b6c76e8d451d863b841d680490a612c865908b229b2310c434e4d89821a5a122d4c5a90afd361e1b7904a967f1b3c3648b3e88af161422b4d7d8da6513260ac6e12b4d2ede2c1938a946300b4518416b8bce05aa593c56123592c5623f92f096271124b3f49af8b1626ba588c47921e52c2613c94a69603160cb0a4a198106286257bc2dd295d122e01b95ca88b3122c22c49158a0e2452575c5572319007e015801e8daf1ba436b4add8c965582566c58522d52aee26b9242954f01a4ac64a9189be5392520c2f72a9111b6073846c946300645934969a60e1c02467c14d2ab9007e00b801e919b161caa646d78d921b5a465c2f528f523263248f9690cb081c10581e12489210e02c8fe48fff047c091805b234d004614080108ffb120422485bf26a6290442947ed8b1a17423edc6b526c91f260d9870324811d6e2c585630b911c261f284688ddf0adc11941cb879e1534af240fd8aa63efc7f9403f83962c4c01f8af701fa2aec58a88cd1b0e072c3ed8b128bd7072c589803f15ee17ac56e854d0dde12842538acd0de2211c3e48b0103962c4c01f8af70bd62b742a680fd2332507c66d46ef83962c4c01f8af70bd62b742a686ee8db34fa437845eb8bd62bac0e58b13007e2bdc07e8abb039e154c378884f100258a487b8acc8bd7072c589803f15ee03f455d85470d9a1bac426884f0e3a20042f58acd094e171c1cd868a8bd7072c58986cd007e2bdc2a386d90bd625a2377c0fd10862aea2f5c1cb16261bac4278801007e2bdc07e8abb0bd600fc25088c88db303f460a46638b2e22aa30ec5d52a3250541da41cb8c5a2c2407e8abb06a62a9c66d8b150da2187457594db039518763168b09162a1b4401f8af70b32072a2f5c1cf0b8d13ce2cc92d88497192c88d422986c20c12099cea3013103f601f8af702662bac2a4822916222c5407e8b13007e2bdc0998aeb0b321b4c331824a81fb2c540998aeb04522c4401f8af70b3203f456684a70c3903f607e8a911fd204cc5758b15007e2bdc2cc866281fb161c0998aeb01fa134428a8adc81fb04cc57581350d8200fc57b8b150b321c247e5836f0fda2a9c3fe87011fe603f44b4438b826a0e2a0b8c5e70c6d04ce01f8af702e204cc2a98b12826700fc57b8229162205c42798add21ee2b3425384d70d8a14fc36f8fe90c6618b454889cd16022c2436c82150f2e2c242828b11162a19d4099865f1e62165c20e93fa89e72edc0b8c7ff007e1f243778b13119a13cc4b482290eb62c547f3884709be27a46b284410b2a15ec94e8865100e232c4678651014656240b8926705224ee49e381f3040657a458085d30bd521963778b13119a13cc8bc89688fff27343778b1304522c4458484f312d21d6c2ca8b150cbe532c51886510e021b0c31b46ef89e625a43ad85950d821bba181c6d906051d6e56687ff16262c5443285970eb6072a432cacd0ffe2c4c27989691aca137ca1d93fa8fff00fc57b82291622129c27989690de2213c40085c30b2e3622279cb150ffe2c4c82684f28fff08a458893fd007e2bdc1148b1109e61ffc38e904d16261b041f78d7d15991d6e368905089e700fc57b81c702fe08a458885c50b8e165c25084a7159a161c87b8add024604644328b130d921bac423875b0fc213ca432c2290c5a157c4324d8f8b2e413a6c2c13505dd348e8299312845300fc3e491651a462bac114803f15ee0d7c6c28969162a1664825886310023fca6c2cd2315d600fc57b8d85007e1f243258a591626143c56e8d2315d6085c57b4d23807e2bdc31a8b130aa6348a6c6c64b05ba1864ab04d23807e1f2416e86311602348c31a8b130c9618ac58492850baa211c40391c10bd207cc1e4829101462b34a2d937b15b9348e3188b010c6a2c4c01f87c90c960b7457b8969274e18ac58489cd250a1754423884d109e201c40b8801238207cca578291244e348c8b186552a0a2a446c5c37d22c9348e2508431085a12f424f85c71e1e06246914d89888e3594a1d9179154e137c01f8af7094e4fec5898d8916121b2c6c59273162a2a441b7876d8cbe1db26c5d3fb162614fc8fd8b149b134fec58986e30a6614fc2ab8add162a3f9c423945b0c4e2c026c3c59915d60e4c66d835322f22a9a6c2c599162935f62c386ef807e3e7c3e4421789a21b342a686ef042e211c42287e10fd6589c0a485169a03025c07c48cd8b2e1f6e58a86c903951bd63418ee68a2b15948d64229807e152457b41cb84522c5433181cb1622092c28a8b128397072c11442ef86de0bbc37a46638fb615945898663007e2bdc2a48f83109e20047f98969007e) (q (ReplayFast.packedGroup 6 0x4c410c88598b162162098c7db115a0534011832b00420054092886925ee21bc2a2862d026121be491802290d3005401081250fb601ac03495628fb743040114219804621f42cb959d04311c261d683d48717152c1c54023804621da102ceef0d0904b67b08f250c023dda012c5971141008e1028025025a0864199892900460094384858910d10816012812d0042005410c892911d902ee7888d8304723cca011c023004a04b4494821880df3b0c78485bf1e0901b611b8bfa8047009410c80bb040a1a8c0118021002a048401288b906664a4421691688047008400a8121029a01bc036806b0dce1f6c8c786bd25220ca41cf80231149081605d8025040a1b9c434c59711724bbc29f88db252221a407e886e90d345b47f98868840b02ec010801502420812384c06f00d65112353c2150d4d02ee010801501760494102c333123d008e00a8023110e081205dc01500420494012812d01761c24443819d00da01ac0348891114a10ec480814902aa2482448c14d00da01ac14287010d6241d44484709802a008446940cb8c9a1c2205dc19d017601ac03480150046464c10580cb251e02a4324870118be2fe40a78c4681970534036806905ba192c45f4025829a01b4034802501960b7432588b1110e25a445fc8bf0e0122c60a68631017600542c7858d014e3632065c583004a005401180cb0666081485f86310d2e4a3c63d8700914b01b40348e11114a345c11b8d1a914b08e411e8e208197032c45280150042047c01182050c621a5c947911d252230bc38048a5802a0084065811f00460814318928f1c224a44066c5612335032e263814d019a032c036806b004200548538125114a1bec35886ab11220ca41cf90990d3900962c18025002a008445888d3824a3b0242cd2ed0ba10096866814d10b201b40358069110e009438086b10d564c1c194839f117f10ec036806b00d224040648c4904762fca064c14f02922fc2012c0c900420054012828510d244dc09288b189b2158444dd1b30cf710942e84025804a194406684450c9e053486680c9019601bc03686370dca21a41d3835f0cf6188435c95030b2e236c98688e2910f0054011913d110d21668668891113622c4380864f10b122c62c7908c9137032c05d806d00d2005401182e7040a2dda448c06d00d61ac4355832490b3567c06680cb00de01b433d95910c6d032642c80c9113517ae2a881191f450326448910522220054010817f023e01ac03485eb0192377c68a814f1bf517ae0bf92910ac2162c8c0903f11b6234c45f88b107921b3490285ea81930054010817f023e02ec03680690b06032405386510e022fc411c8c3081930534010817f019201b40358d0502fa0bcc1be95eb0c6d341600a802102fe047c001806d00d23412888c6c31499341670382391a09441600a8891004644f4526820aa19b216444d508d80d201ac0108015023e3472448c35d1121384603680691c1a345411d8e109d83032c05d82e700da01ac03480150046081476089010875417e7108d1b04723842760c8d3058a2242475c2bf26f1216642c88eb0ac2008400a88ec923b045c68e48eb80d601a412648a58176005489b8b75220602a2098c131123a22944754d6980da4bdc71648a580da01ac09a8e7900da01ac034813525d234aa0a6c8ad20be053227cc58523290536452814d10ee01a47608d57220a13e46b44ec19d8221dc11d84f922213b060a692fc924334ac11b8d28914b008c00a820b114a22b20a6c8ad00d601a4011908d12423b040a6508d89f221dc036806b00d2354621d95bd02b6054443982371a5524868a488a58c660cda27cc4f901964c2484686312172429c2c6945689f321dc45280cb00de01b403488b9039e35442a9854f029a4c1c866843b26121a5c8468635086a248427c87009aa3229445c81cf10ee01ac0348d512ac64bf486682391d89444643b806d2222054c77f82391e314446036806b1cd239be11c8e6ea19b22b401091f7219a0cda885d0230e4a181a884c64f2235053603580691bba349c0a68d12a20b01b4034823d046e357a878c6cb21e143ee32b803ea1e3195c4454d238a8e348a1b1c0a306c543862b48ee2915b01ac0348021002a22b427481251a3922b60358069115a09342ab85610431219e4338e908fb701bc036806b0fb6463a27bc4f72a59437e36e86f8a19b24c410c50c18abe159c10c50bf80da01a45bb50bb898e1a72390c6570d090c063908300a16708f46af50ad8792469a853c58b2c4942568d08a2ca11744bc08591df036a4a5280ac6bf068e56d26f6d0150d09372e08c96269b5b36b46f64dbd9b7a06140c18e089b7b000c0c08dca9b5b36f40c381811b59420e37e85c8a103113c02183ad08b657e41eb4db780f602046db44058b7e101283cc48708052cfe3668b3ea07f15842c585028ea30eb41bdc067090e40fa0d5c1ab06f60d043cf875102cd415e2838e8c8cdb1b3433650538d7e414627384e500651bd637a8ecea09b3ddc3418f40a04b013c7d280bf204a4872823c5430a9a282279dcf3b0a1a39fa23ec47d0d0612ba756c10320aa050272ac6ed108e207444582630c7d34f636591fe8353015410541a19a7a06840d48e589a7b3ab472a4d25abb234f40d18d2497c3054c765448b80ea122c01c800297bb2f745f0502d892e) (ReplayFast.packedGroup 6 0xa6c7f240df81be44ea97ec0e72cb900160d38004815f069c057421f8472087a6b4d4a31ad14bde24a95c6a1eb11e487a52eb834e4baa0eec29f03b934eea518d3aa5e308ec5384d8da9463632548d4a3152122c609a88b115d940cea02903291632b144588ae4a5df5404976c16b1661265e43e94332259261e4c381cf132d4ba6973895b038e2ad2973c35b039e258a972cb07151a2c0c7c38ab6a40f481c01f4985959e2abc5428f8715a517c62f88984a5c33ff474b884ca5b307cc7c752d38a7e174418c52cf8b1e53d489b4ee98ac23ba2960c56109ba20f2959c09923f929964cb835d14c9269604c91b08cc72be40e786630b89267ea7e8abc8bc33f2455b440b933e26941edc6591af90f1e2f0840b07b613941e352918ab64a427c3c6591f0d45ae05e916aa55700fc55c938f161d4a9e41e8b808b9f4eec01f44578b56115c2e744dd8286501426e8bea971b155c5c6529189be16aca214bad8a9615445d65203a4064a444a552a18b0e194423984690142026c21f92a0a54b271c2a689c2a54324c46c6529794aa0d7494ac95f0a9a258a948c35512b14a3e2a58aec92f70d6c4bd52858b16487a932d0b12b593a962ab918a9c0f0a5c84440699dca3b846e18edb1dba01a472e4dbf8d8a192c5c18f8a965f573c27c48f786d226ea2bec17911ee15f435e957691ef05e42bf4175805e006454888f704a205d406a45258a4a2cba5ccce07173236fc7524b3d8d962cf292dc35515452efe2a88bbea4ab2efc2a68bdea49b24ec1ae89aca487164c90f524181322cc2915d565155948a65408355143d487e371840f0aae135c3ac88de89c300bc2708fcca3632a8c1aa8a2c9d8302fc05e80c107223b02598cb312362288a3e4c4890f91484e02c8032a4070d741ab8a2096e30f3c5b8520186ba24ea59ec6cd0d9e2cf2846c5ab2119062e0c5828aa2d3165c88c4f979f2e45a48cd51ff8ca2447a8feca3323f70d5455451f98b6242327abc6c51ead3e5e0bd858b09b222742bf85ad1f2d47c651f8355164947be519835d12d547b608195b2a33b489c8ce4121aa2e04825e8c0330bba2f428f5c2f323b94796517835506ba2a9404c8966976b15442a98bb4a3c3174426490b4a3930424a9651c3819e46d605e82e6a357034c209519da33a08ba823c34922b1133605f80d3099927f682389fca34316bc2e650a9aad642a28cfcab306a62a7a8cec2ab051546660e28988a32f537494d418b83160a328cacd731c760554771518f898a12d406a4ba98a9615445d4518d8aae3b8a8c0c3dd125145ce3ff919a96cf489c90e828a94e729cc1aa8b668e270b8c389516d8c1256ea8b5c58902da49da3d3c4df0f4d45a6893811ea2cf16a4082857e8b6b137c2da952aa2b326f41aa89aca29f02f4a7b5149a72a05e494a51478d8a136435f49fd93fa151c4ff5145870e0e2406a51438b6e06e42bf513f9d1e053c6b85135851606a4146501b85be406a898c13b023d449eaea84fca23b15442a58ad48f0b152c3c25119886e2b32882c1bf01a92d961aa8b64a1fb0f7401950f9917e174210bc599042d43462d59272a19b0bcc866834a960316b42bc8b0124fa110ca1f50cdaad60ca2860c11b006542fe1ad8ab6a153040c7024a4194825552826c38501a923ae8268f6e804b163c36480250ba20d7c25088eb074d2d3e2a88b4ea1471954ab6508d8b16423284cc3c91b3f15546cf508d8aaa172a7f7c9991d2114be2d58fee836f163c1d483a51106473c0df81b724fa1fdc0cc852f23393ba6199888c9d2f196443b488da46a22344504025804a4c326bcce971af2053c7744f979f2e537211fc23f26ed3f6e1708fda9f17092c04c4f67848e543a7acc8051036543a7abc4d71f15395e37f82909bb357343ff42eb8b26140c0ce805705d521ce4398dd91d8a054c72b4dd990e634fa6ebcf591bb2112c2248dd69bb33d5c2278dd89eb3376c7b3844d1eb141c619983a8a0b70a2c147905381de0ba2828cfab27c540ce8948196a04306dc0cb4015802a40827f9c01520a53f4e00a905090870054421488d802a22327e8c01521a13e2e00a92029d8300547e94e7b802a40ca710c01523d5384600a8e7a82d300540b44c27802a309a6c6c0152c35276e00a89da9ad30054b0c45dd802a177268dc01527e9341600a907095230054a5e4a5d802a562250dc015152125a600a95669263005487e4929802a54d20f7c01503dd248e00a953e92430054851491f802a521247cc015293d23de00a94a491e7005493248ed802a42a2471c01523e1236e00a8a1a91a7005487c48c3802a3f4206ac01501a922fe00a8f8a8067005401944db802a136a45cc81d102522c60e79628915b3e7c0b548a5a55a1a12089c1130af9224632890e68d430f3c0e5869f0d42467c2f44887a8b645ca437c55110dd21f632880a3051d21de38e95e70d0d21bea2d94068a4314848d448698d7a46a23edc3cf04c91a8e17d811e8493516c4194219a8960fba0a6c015271a45f4129905082630c3cad5406b808209ac0eb808f20b60922034c5132055008e08181408043551c0a0401590ee0054011862d1185005600a8131004608642ae86a30b2e053492c832b0bfa085447c86350c661b4447b8a5d11e5005609880150046008449881250432157403580691ad24bdcaaf41318fb6))) (q (ReplayFast.packedGroup 6 0x26fc11485530a961ba419886cf0d8a164c33186ed109a205c3d48b752c46189c259950716fd1ea6b118b7a8cc71b3c55a85cf956e2acc84c9204845308a401f43e18c9a0f8446642298b9e08a4a5a8a828b9f173c3318229261d198e33185cf04521ea2331c6310b9e08a433187a993762a4c1649279152d198e1148663151a1bc4423881d100e175c528927f150e07cc1e4945b170d198e11485cf0c9656dc5458a97039e1b241a98a811b1e402a2e7c229150512ce2c585612c46137495341c5838a262a1cec2c314c10d9e1628a4a866b193c5b742298d9e1bac19a839d0452213440b9507108a3e1431392aa84530d9c19a82290d9e1bac4228f850c4e173a1cec3670452273c7c389d286cf08a419a8abd0d9e1bac4268817137e541c3138ab8866b0e748ab839d04520cd49e98f871c790cd63d486cf0dd6211c1ce83670fc21ba419a895b1b96048c5588ab30232156c71d43d9946212ca1cec22925ca1b3c3758847100e48dc1ce8229103a0f640fb87a90cc63e1c97692eb0d9e08a457188871309198e3758847103a28cc3318ade8f531b3c37583670f17211c403873ba4fe15de1e4878a87b30d9c374833507b215dc82792ec8aef1b3c8ca43d98d9e1bac423880724fe0f246cf92c113890e7655b83670d9e1bac423880724fe0f2491b81f30bae163c40e86e9066a4cf44cb8aaf28b62ac4a4892c115650e2e147942905210d9e374833504520f6439d838b024615dc1b38987252638021b3c1230d9e1bac42887a9109a1c74423881d100e1ba493f915b25ce3b8c70086370866107c18e85fd1a8a3b7416480730d0e0e7432e83670ea115de0918ab512b6071c55881191c010e2e1ec838b22ae1ba419a86cf0dd6211c403927f07924b9c8c685768e7724f47718637086610b4213841f0bfa35147708edb0e763b721c5c6e90d9e1bac4238807066a2adc4ad927f156a0f240e38ee30aae0e2c55943d9a01e2df437482290d9e0cd48e483d911623e1c9b492e50dd6211c40e92eb268e129c56948b18d9e1bac423881d15be2c0c331c88725d62b3a1ecc35906a61b3c375884f1002213438e8817108e207440384e90b264c24819866305924da4a838687094219747e488b11d22109c20f84331d163a34697803d08b60eb43db87810f5e0f541ec8449246e07d483391508cc7198c4cf500f96fa08a436786eb109e2004423881d201d413e36786eb108e207497589c8a01f47244e389cf1392073c975962913812df61148b7d0d9e1bac4238807267a20748078ab725d64d12807d19f156d2df636786eb108e201c55a933d0dd2213438e86370bfa490c55e8b7d155e0fbc32c86cf0dd6211c403933d265e2e525bec6cf0dd6211c40e92eb1f922df4216900e9f930f8c97c4e0786b624ea6dfd37527ca1a72591c11d02361772114c6310451266e11d8e0692d308ec79c40b3a5f225a405942298452455c11493271646512456c86cf0dd621143f5879913362b9c6df934b15e536fe36786eb109e20046df86049337266c26881350a2e165c94d9390964708a499386cf0dd621147c28b23160e4e6c6dfd4db1f912c8e11493270d9e1bac422879915ce266c6df92ee84534c9c37483350452413c87086e90d9e1bac4238807246e49fc1e4850516460d6c84b888712ba156c9d491029647048c0f9833525ce3b8c700842d0c5610cc20f85a71a8a2c8c10a823d1d924dd476750e18d9e1bac423880724fe0f246cf92e72319413e977932721c208a49a586cf0dd6211c40e92eb06a64c1c827934795ae221c563504f8d9e073ca6d904ea60f2a744438a9aa32b270c44389c0a1c308a436786eb108e201c93f83c926f508a636786eb108e201c91b932704524654870835b2699438636786eb108e201c91b81f306b6438409a8960a1c31ba419a90e106b6425c983888722062572870d2e721c1465636786eb108e201c93f83c90d8a15dc2c5930b202115de973960307170e2c08b84f884534c9c36786eb108a1e644239351232a467c2bb816b045115de375884d0dd2192c9a3879316ea0b7c2bb8e9ea60f192c62682df260e0a2a8cfc6cf0dd6211c8ca86e90ad2403a8cad19f15a9403e3748335107a46548ef9405078108a61148a21201e26f29a8c24b25d94d3e0e3918c9b97256c6e58ab0a697156c9a3d3a916e94d1693f83c90d9e4dec55a8aaf03962ac299ecab7246e4ce64df81f714454c9e3159326a65f1b3c37588450fd63e14423881d100e456c93f92eb15662b0455781350b3235f482583cb0a320a9c69181cd03860dea993cab90d9e1bac42688170bb226fca1e9504a61f0d6c4ab48998cb249e49eb949511321a122e7c5cf28422c62986c65707dd4c2636786eb108e201c2c99491079249fc9725307828605148ef93a1021a00b4067822ca5d73e3c2eb946f257f07cc1e48996a33f20747c785d728de516c0f983c9158a265c0b5919ea32b20f4a029194a483136c12992be970f265c542499b84522a8a4c5c98b039e266a4c3c987038a50c45c351c9a48240420bac02702e946862c191a09fb719247ed414da4ba0532350c54d0d4122b62ca88ac88fb03ac23e40af88f602ba87ac0e921e9464607492ea89eb13d48e4513b8b124642518c02f146136de03e8db69b130c5c6c4412f80c604ba874c06721d10ac619582b09fcb) (q (ReplayFast.packedGroup 6 0x6244ab91111c9906260e08e45150e25cc0e08a8b007e2a142a686f1109a1c74423881d0312468c3138a8e92e707044bf897312f2153425386f1109a1c74390862712f93a363748659040b0ccc89141c1807e05dc1c986cf0dda3a3410281c11022213438e862710f32bd45658375a99e2c3a0e4c627159506264278801108e1f842a681891f29070601f884f1002213438e887510f224ec4e389c106ba15341f78f832c52196c32e81c903824022102c177007e081440883750c4e259a1bac35d0c4e1b0c5268a2e840b1b3c37688451f0a213438e839310ea21e449d835d13a646bca7394d90cb20dd41bb82049d1b391401f89c31022189c56d4e4d86ba287a723c357137939161f48e450a7e469a722c3e90c4e18c441f86c30dd2391c11386b90d661e5c7268e45057e3a345498a8f21e200fa746c6f1109a1c7440b803f1cb6397c4088f831595397e58588b11631396e57c881115e939363188627107e1bc44e3884d0e3a27044e7803f261a272a723ce47289e287a723c6270c6220fc723924c9c8b39141998f0e9c8b10cc7224e47807e47bc40891e49c8b0ccc5bb4e3b8aa2514a712c96306ba28aa70ac35d007e468c51740d583720352112d227044a416a12fcd03092602fc12f4dff914237ce216927c9bcf20445214dcba44e4e1a6d9d209073e0d222f5c5eb0aa21a7c4434dad8b0615ea6cbc5492901347e7128d1f047238526b3cb77086610ac8d340c5817a53c2043c087010602e40628d969ab700a401585e4941f430c7db828c93cf02ac2e849e59dea356c11b8d6693c73d6491b49e19f5644824efd5ab1cf127769ba83a6878727744ef89e313c220d42a683c2917349a445c950690235744408950693bb279c4f089e513c64c344ee4a0d85aa43e24fec9fd141e28342a08a049b1f0b144454219843258a20f7c1ef1f4d351ea1381988253459c22294dd01a204a42bd4d43826e54c2698cdb31be6000a690cde71a412e661e49246893f124c24f80c1173124064808dff1a86052c72d4b4396860d2a5a9c089017212f47cd4469a84e55fc2bd4331866211a24f6c6cf110d1676aa1859d266d0d861b089ed16a534bea2e86672b3621725e3c649097a0f8c8484bc5879e505c1da4bc38caa49ea5decbbd02b605446984bbd9a8e054c72f4483890603521c7c3492c5a0e3a5ddcbad17892e3e0ac8d6a96bf49747e9857a96bb034ca174b4597862ef45dd436196be2e3c1b08b4496a302fc060867c892312445ae4b1d803a00c40448ff2892312441b78b1d16a12f0e5e393e71785340eb09828a9733104c21a4a7794ee0d744d34a7b94f60d744d44a1b899a10d23b6c6d10ed91e9eaa8857a88871e9c2218a1a970f1adc35e853d8a6e107c29e4b6f96de340a5bfd2ff04724bea5bece4d1c8e39125bdcd15046e345a5b7cdad04722e625a1d56b063d110e22180d493730ab417349b79e4a054c73849b3936e26cc4d8948713712d065a093031aae08ec77f4b419e3242cc77b426b9de637441358f12967709dca684b37a4d648da596c48f0b952cae326911e9653034c8204a9d8b322eba540ce951d1e1a0c73f4a6187520e948e782ad236919ce33983ee9497162c2b384d711be1b7ca4684170eb1276e08c85d51f452616403881d24fe531c9f8421b89b2086c1db857e92f747a47e889da92ef1b2c364925492eb150c4434951810e020c14748cd8bae481495f92369163176433395048f53193c3f745cf8b0a588a22bd15b27e2454415094d28663568421a4189831258a2114c36f27ad086e26c8b37113905de01f81770452154410d833116520d6c4ba4331843608a42a9854b02ee0cc43d484570be2173a3d4cb2b165a17c62c596228663086c11485530a9605dc29f833108ae173c6cf83c9250a52dc902897a8b9f0d6c4bc44578a960d6c4bb43319656115c596421b8452154410d8177150d086e11481770a96164c10d96231511086e114859302ee152c2a9821b0662367c1e48a8d2bae2a5a198c54b1511086e5a08b3b243e524492b8b4282ef08a42a8821b02ee530210dc1770452152c2a983310b9e086c2c59623045205dc2a585cf06b228a210dc21b07d24dec1ad835912a1173e19882290aa6152c0bb88cd0f52164c2f843318d9e0cc437688451f0a211c40385cf1162367c1e4927f160e4a14a10866715fd22c6114853f0a9622c22e7c17723910cc611485530a9605dc55a86cf0dda211c4038ab31b3e0f2493f950082ef0cc41148551212e05dc114854b06621b3c2c585cf0dda213440b89852c46189c31889c515d2541c57649858d9e1bb442388072c06367c1e4927f22ad173e0bb82290a96173c466c58b2c462aca2e7c1770452152c36785ce82ef08a42a9833102ed198e1ad8962866308a419883530cc6154445a8a9d2372447245ac5530aa22b5a331c2290a9614fc2c9866310a2164cb1188b507d2461c923811d0d723414100822690a3588ca5546638b2608a42a586cf0dda211c403853f10a2233433188b11b3e4a141e4927f160e4fdc91e8aa2919b08a42c988510a961b3c37688451f0a211c40e88070a7e22c46cf8abb250a0f241ee801f24fe23e458391dd15fd22c63678ae7215a4812428c5530d9e1bb442388070a7e52ac26b84fb079249fc57946638d8a2dd2259c55315690cc611485511562) (ReplayFast.packedGroup 6 0x3ff44238807212a49841ae9453079e25721bad34d129a17ba054c0a907120dd49264389803e07f4a5b8ffd109a205c00f83c3071216ce7f0803e871328bc1c48a1e87873ff4426881715fe2a341c4c8b1007d07f65838ff523c62c3a058d61f07f902a605489d3003e02c4374833303fa18da046c96f011a2b4a0fec58b0d8a1c0434b83a30dde359a054c0b1015205e63748ee9249902a600f80b102f21ba477490950a7e3ff442390ad015105e605881790dd20ccc1c481f703f90e262b08f0683fb1ba400f80b11dd205e40fe86e906663ff442394b701524ccc1e48f8f1b3e5704a028561070f20f451441fd9ffa211c05483c9207d05e600f86e91dd24252058c01f02f202c40fe837581324562171c3330745089664e8cbd046e321a0fec179003e02c404c8973245102c694b94b70dd6211c40380b1212a514c1e792c9269a47044c7418984660adc1d141798dd2007c31b86e9098e46842c181790b5a0ccc1d4891f0d2e225438041798b06131c2e640b18dd6211c84a80a9900e4b742f7934d06ba28ba00fc627003e0cd41ba401f803e05e48e4401f86ea163c0bc81890dd202c41f48561230e588c923811d02360cdc35a86b90d7a53841138fc7003e07f41718da32a8a02a46a341fdab66172a00fc58f003e4714b1681fc81630dd46098179166218c4058853f06ea05e40c486e9003e0894373858f066e47141c481fc844b2eac5d68b730b66535c3c241fd870e43e2058c63102f2062436186e912a620fc32781fd044e1aec35985df044a0cdc2fd85dd0162555409c83c283fb20fc0bc86e90c62062432782610bce109c2158425066e3c1c6b98f6f03fa3c94112c225233920fe41f895386ea163c0bc81890d8622141798e1f0de221147c28847103a493c8ee946291e72cb42e8483f82f22cc23e7c353155d097e029825e8e3f3ff4423884519b64e8ca50941286eb0dd40bc8e3c86eb06240bc83748e1b16140bd821a8bf70cdc2b6437586ea3ff22eed19d0dce15b405881bb07875564834828a86eb211c422881d1f0a336c71e93a323d6504a186c593246a158487c4179861a0cd40bc430d82f2062431895ed06ea47f20bcc627061a0fa40c4817906fa0e0c36185dd073e0f0c32782db044e565c35c86bb0d66177cb3395851a06124c00c8aeb2aa9177618683e9031205e41be85dd24050c360bc830d057e06241be871f0c6229344c986eb109a1c7493693a727861a1c74d8f83174d0c36186871f0c6217ec71d45dd8c9e3bdc145456d8d721c321e1c1891cbe05e2186c18902f218c41be86f1108e2074901864f05220a2c4a982452ab24f1c2ef8a61168249b49d394b3139505e60bc83e90c4e06241d383c3061a393490143c382f21ea40bc83e90c621c7c1d381892386527490182f31b66469c01885571c890c363278b23044d05e6313871f0ada0c3494a81890c622ed40bc85dd06ae4e9c1e18ef1155905e638f853f031238ec2fd82bf02f229322fdc9770dda211c40e864f176a0c341458245296600fa2b6c6270e3e062431886f1109a1c7401f83a7057e15b441f85dd85e6475491387cf0dce2d0a2b6c2bf0e3e1bc4426871d007e06245d18123107e43fc8ea939504a605e45848a6102f61774479843300bd05e632786c305e643fc8ea93951b96094c380817b02f215b44798a5d0bf61acc8a4840d24e52e8e3788847103a480c8ea91ef26660914a5991e4907f4f0c9368f830d0e49e45d3471f8e3e14fcac7883e949b4e9c93694d921e22efa41fd1111c761c7e41f86c3149a1c7a530c427044d264e36494c28e3f18c438f8ee3031218c490190ff23aa0aa48e1858321f11c7e2ad81890d86298436b91ef28a64ccc90186f123aa211c42682451a7a1f8440e871d0b4e48cc38f89931c2a2e8a771c6c3149a3b8a77bc2270bbe5562771c189074e397e1be920297d7162c9ca84d917d6449ca154e5b8b1e49da4bfc97f007d3936179837d238a393435992829c9b0bcc1be91d51f8e2d0a722c5b7088a2b32591d597016129862ed8a61240507c617a81f094c31b94179837d23aa4e547e3928112f3422caf548518b6e55cc24e869c8cf70df4aac43edaa1a56cc18f43df80be00ca1ecc4270cf50dfe98894ce831318c40bb8189152600fc74d8a96831318c40c48177007e274c74689ce86eb00fc74d922a83931094a0e41c18b26089c5919322831300fc31881c90d9e18c40c4837f0dda213438e8c13007e0704408862706ea396a0e0c6cf03821bb21bfc37f03120f641ef859310a10f7e318803f07be0726567881103910f7e0c4863106fe0f6401f92b31022189c72d94e3145d0f660c481770dd23ba21bfc1890d9e18c41ec8c13007e1bb442688170e3a0dfc1ef8ac7159e2b0c5698a9b0a9a08a21efc03f0c4e396c1ef8e5e86ff06241bf817687bf20441ba437f8b1228c4869817325be089c1f683df11e605346c688f904a606fc1bf932887b318c40c486cf07b2026401f89790dda2134959922b0e3a5874a678a2a87b318c40c48177007e0f649158e8d23f925fe56f8e9b15c50f662c783d892fb0ccc5304979944a2b3cb0e8ad292e700fca44884d2456479440b88b083b7076c51541898c6206245498e4503122b7c0c489730d8629348f74973831200fc4e78af90a9a3e040e0c84d102e189c72f41898382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ad41e8c54728de1bac1e88e3d108a3e14423881d0a8e16648258fc1255a0d7c8ec915086771f2484b93a30ac20cea3e4c6cd12e912ce012878b156a1a8484b86e912b612cc19b934e8f17009466d8e3d0d9248141e483cf1b3e425a39dc53f231519a62a989628bd700940bb45e392be1a844ae45df908e213440e871d1bd9171e2a18a068b3b500428393168aef28a41ae89608aab0c1455444438ac22162015c02b088514662c48b5e8437161410d438984760e220f8c5e303e1143e2c7819689e70a9c3e4448381d2561a229d2b323dd0f2e1c99198871311e453843878da613ca008d5ff00210dee2c28dd923350cee26c85851f2d0c361ab8956839b045c8cd41c3a46a163c5808482811b303465e823d190d00960468025003e2c1c4e988e515a6238419d817f039a2bf43508ae30aa61bc4423884d109e201c3e6871d1002092c58c84a71f0658a49c183ef05820b2c0e185972a86200c397803f246e433c88c8452839b0cec046801f160e2b4c47380250b1e00fc0e6886f15c60dec3668af10aaa47e4506830d07060e9a1bdc577240907369da81cd240a0f3c571433b811a007c5838ad3004a25bc19d8afd0aa6071c378884d109e2004b1485c71632128401f864b05ba458c32a8e9e86770234569896f003e00fc0bc8b0712de17ac5718387039b1ba49da8a97066648141e48d9f15e240fc2b09405107905e61ab8aac815355dc2db408d811a00941308ffd108e2134403881d0e3a02a41c4850f007e49fc91b804902f213a40e68acf0cb222949f841cd9ffa211c403927f246e01241e4881d22b6175c4278801108a1fac7c2884d0e3a1b2411283cb15f2273c9bd81f50aa62bb42ce8d7d0b32348c33386690f760734097837b0a3105e67fe8847100e48dc4228f85109a1c7440e86c902f227044548ac7159e07d4a3b87230b0219648d794d903661a1419d95928a1f0e240468ffd108e201c2ef850f0e7600fa2efc3890bde2b3a287cffd108e201c01f960d12fd0e26012808d1ffa211c403884d0c960b7401f927f0a1e0e22054cffd109e20044228f85109a1c74423881d100e1b2413080a90bbe00fc91b850f0fce2704454895d158e2b3c0fa83570e461604a6c94770f151f9e403803f24fe0f242eb881d044a2be44b585852922365c57647a7954a0d5c4b345df81523ff44278801109a1c74423881d100e098401f927f246e177c0bc8acf138222a44ae8ac3158e1c8c2c094d906ae07d42a6859d0f17167c16593308bbf177c01f4179ac1a05e4a678ad68bbf192c16e83899d3e199c31584dc82f32be43508ade815302a40bc803e844b19646f641798f163ff2054c2251ffa211c40e88070bbe02a48ea8245007e16041c440a981521b240bc93be8bbf08947fe8847100e00fc7468389959e583456f422585ba192c7fe884d007e3a7c32a90ba815325741ab8a9a811b009404680a9003e00fc74d850f160502a600f8ac91ffa213438e8847103a177caf680a915e62d541c489c90c960b7457b8245245e00fc9e38225085a18ac8b18aff0caa225a054c5df003e02a42fdcb030bdf3a6c01f45df803e25947fe8847103a177c1ab8aa28bbf259456c86c923aa091401f8d8b1606574c3528b4e87132c0c0bdd4cf007d02a62c792350c96131c8b285cd2202234c8b1408d804a007c04686e92ab502365818e8d007d00960128a37011a48ac1ae809912dd02360128a3713a602a4046817b0712201c4198561214e1d2458c84a129d50e264e98ff506eb48dc01f417b804a51e2046c9d315c628dc56983cf24c220343f38551079e54ec443402586ea02340548025071205ec2eed5ed22b10e267fe8847100e16cc926417b9ffa211c40385b2804b28940128a2b02f6164c2a995ed144200fc7fe8847100e21147c2881d0d9249fc1e494911452412c2cc833b1f8611248a8417b9ffa213c4008a2b24064e541c4855702f645ca012c5dd0ac2429c0128a328bbb480c1c3c56117d50dd6054801f070e3ff4423880706ea16ce91c803e89bb2b2c1e78ada870f1b245128a2702f3154444340a9811a007c516801f212a57b492d408d82f202340548387249a17748ac4387803e02340bc838709ba28dc9da85b289bb007c046817909ba1b242d9838689bb02a404681791ffa21147c28a2b09ba480c91492431452361c51044dd815202340bc84dd0bbb490c2c984d922d605cc3d344dd94563ff442788010b0a487c1c4c94b1b2e28a21c3c9c9160e2b247fe884d0e3a28b484a8af3070e496c7c58b0282f3023400f8179139227044e386a1138505e6046801f02f22c1c0e5cae315a61a8457e4179803e023436481790b66072a1c3c2c51f05072e00f8ffd108e201c3648a27144a072c1e796010bdd05e64d2838914590236046801f02f2274c1bacffd108e201c4e489c31382583401f408d870e0dd437484dd06663ba47fa858b146e15844f3808d1b9d13761ba801f160d0e1e00f8375160e13741c38ae324c20f3c56944dd9486294c52d855113d90e1e405884d276a1bb21bac0a906ea1ba477483870d92007c2d99094870f15843748333003e4a1426e83871e0e152c5144387870e57021bac01f06e90f0e207855b0f8d0dd61ba86e906660e94446835f0a7e05bc2cb8df286eb3ff442388070d920e2451683752592514c71d88868713) (ReplayFast.packedGroup 6 0x568a580d601039e262699c8ab6879726241e581c71711262e2af89e6838b262c0e381c517152bae293814295bb017402b838a955706ec0114721a1fe1c8212dc09904b529c6041808908dd29b635a879c94c31804978483d907a500252dc173245e294e358834e8ee30f3c3b843f18a82166426883f093db1b0c4f646e3881e1b8c3ac427784ee081a526c44f1f3a116a521c4770892214a520c45b0f6e1cc489281f72101279e0a18145003202f47d249e593ce2904521823713ca14346954a439aaa14346944a419dea08f411d8e6693ab033c4ea48cfaac6377452088cf02ae349a520cddd1a1e344a4ebc9d71d063a146d391751d0128b67888f49046e3cca4ebc15113ad27fe2a2854913fd279e4f3850d1cd239bc6964a0b8a26360a4f5cbbd1af1275e76a8dc11da245d476949d5817a0ba24d8cd5116810e764ea89d686cf0d9c4d889eb058e282a1b3c39d06ce2e02515c0d321412836ad59375051127b63268f8c93cf279477d439d85920e724c9ce091a9e052c731497f8dc21be24bece3f1c6125de17b8fd48a7714ec71a48598d6a2162416c82d0c411d0624e874092e73c7c2428f2692c70c746e3865f0b4d07c612981f092a715947f446b99b7a3abc6de8db91bed0fce35c83f309b525362c388909297165c7e247578da21d5a08ac2f70229247e04c947891cf16642e1c5c3236e5002470c1cf156d16760ef859c914b1a5c31b47b38dca1eca1e8c58902e60d3c1e8906284131dc41048e928227161c0894897a37e3f7c6cb488f85920b0c5194887946607dc4e74323aaaa400c90e8323019e0502389c6bd05ea0bdc89384fd09de047a18fc6e10d821c4c18f4385870a04f418f42b185e60df415893948cf70a3414881e10cf521be2ab84ef10bb04741f5953290b31ae435e8a408d1f1a3c96e483f946a0d54555483da0724b72407d2231a05203693f803e8f67502408195548e430bcc4bd44e3a7ee00fa08ac4e30229178e12994c88b3b54f4912869c87cf0f9c9504555902621742ce44efa302341226ac79d1f2608aa182c1b702ed027e2ca809f27a90b662a88bb88453107c31041fd96c60d5453641b789aa08a41f180fd045213540db92f9225a1304a1b41b784521b1407e84d50dd207f445681b709dd07f60fe822921ee13520fec5e301fa05ac0fe862b101e00fa0fec0fd02d608a407e909309aa165437481fd0c920b620fec4d506be2cfca5586eb060a08a427484470726179c9438b3f29561bac423880706ea21147c2803f0aaa1c848d781fc8e4301242ea8b3d109a1c7440b8847007e155432b90f11a7a1c844068603052a03ac38482cd0f2a1eca2aac8450f322a4c2aa8aec860b21143cc8a8f15d20c14552480d903a098ca87803e8f93201c1ba422981fa135411480a30b2a06640b980fd09aa165411480a30ca247440cc8105173e049400d838a8983109c21692f88453130407e8099007e22d4406922b107a1f2451082292451203626088b50c5603f42608099296e1bac423880706ea20348ac483da56603f2407d22b1d36114a406c0fd0132179c4b995c085b33b0419983a507522ca416c91cf221e408482a87010fcf3194626814f18011c7e08194fa8cd316fcb0045e38dd24f12260c0fd09aa13040f7d3dd0b2a028c0cc81b90ca248d4613857524ce0e9c15981ee8af312ec3a444c1898213be07e86e902d625f2260c0fd09aa13043fb84ef01464594184916289df03f4374816b036f0ccc0db44d58bc6009225fc03120c912ce0f984b28963081c01240fd81fa05da1e8c43728a103f62f580fd007e51e432883d10bae4ed44738f910dda48140f9884d07921c743e68b1910ee195c5878651078e4a8425084bf09621a2c49882bf1b1a028414843d181fa05e60bc896e81fb1c7c2f591ff0bd63ff4426871f007e211c403923703e61f9c4068339101e1b2490280490ca23a5c130881d0fc219a457c8adf079a161c56f854d11a20c7407e84ef0b2e133c26a83d10af119a67fe8847007e1f9c38f85eb0b1a1944380884d1d2e201c91b81f3101a1ba4334478b8ca21e2c426480f807e3ff44238807246e07cc38f884d0bd6194474b87e712d620363288e0305ba2b7474f809b0caa458c25a8803926245923f3c71f1ffa21342f58651007e3a5c93685eb0f9b19443c5c2dd1d3e195425e91628e3f1c7c7fe88451f0a213438e8847103a201c364920306721e2c99985d7246e47bc32c872329b246bcae9868501d606cc0eb847b111e4cc23c5c71f1ffa211c40386c9007e175c91b8fe10f16273a3e4cffd108e201c01f85d7246e47f43c5c6c90cb2395238fc71f0bd619247fe88451f0a211c40e858724061c04358933323ba18ac8f2471f8bd61e2c32a871e8f1717ac260858d0c923ff4423898526651c7e26091a1247616343248fdb0d3a3e6c21f88c2859f3e241af8333059d19a61998123063a30d22f5c33b0bc707cc9da92068967203c01f44578bae00fa19dc33b003e42bc012801f156e0cee012833b23050f4621b845684bf097c1c5433b8bd600949d182f309660d6c66d85e312c21b343e4833b07a2198a2f1c02509660d6c2f5878b0cc6178c71e86c90aae135c1ad8cdb27460bcc90286ed0e3e0f2442790c71d4a1d2c33492e702565452259c5eb004a4e8c17984b315661b343e48cdb0676)) (q (ReplayFast.packedGroup 6 0x1435d86b7017a3244010869080a3001435d86b70d7a02fc648826104ce0142003c0911d92001c78f851f0a5a3c940a88e70800f001c78e80ed1ba2010c6918f23089e141458887b70f861cc41db4091800e3c746918f231ab2024478f86910a463c948ba84391ba1024628f852d136d001e6918f23000e11e420b8f1e80a340547894007800e3c942148d59015e3b22003c051000e14fc00286b70d7a024420c85388123001435b86bd062e04342968fcc80a33b2478d80911ab2014405880b988523c92058c0911ab203cc78a82990872374403d8505000a348c79180bd0172055c0a88e231ce214b480b8f1f1246019c1d580b0887303b46ac8ec9012302bc6c140079ab2056c76440059d9200146ac84391b05001600284231e3d00160768dd108723c940028d231e46024478e8007088e112caca8f20800f348c79184791d9203b46e884391e4a001405e90f50fae1f5481e87c30e624c9471183b7000e0ff4282850d1a590ede0768dd1076e3b22048cec901da37446918f2301ae113c02190f50fae1f5481e87b10e62244c3848047012239c42748e2302fe253a21cc433001a00121dbc0d701222c5469a40af8a4602560a78e70801b3b246948d58800b00146918f231e4e16fc76440059e4e353c78f800d1ba23b2403d80671a463c8c23d80d7034e0254002873f0fa611142558d59089e10ac78e4095815e348c791847b08fa35640798f1505320a5478d8f130a361f543e18731012a3c841d8844b087102566918f2301ae02fc1db931d1de607848af8eab04c20d146bc8094876f111c22783b68a37348c79180d7192212ac257844708961a043068f2088fb02bc6918f2308f6035c22287d70956111c225844f1e420ede78e83b7205911160388d231e4602f481e815b0d2205547928e230206008c2828b11080b13dc78e40af9e52101478a80f31ab23b240338d231e4602f4222851b10961f5c3e9847d0fe219ac057869102aa1414687451b880a3c5476481a701e635646918f2308f61984332847d0fe6169223ec0bd207a41e4b5085051ce2055468744459ab23b240d3807b1a463c8c23d80d7017a1cfc81e815b1e4a109c5d1440580f6019c6918f2305361a0c2418ec8801b353c78f80671e4e348c79180ef1e2a3b240068f2101021014794829b0d06120a202cf2107623b240778f1501da35640338d231e463c9c32a8405088a3c72202c47b007a290c22492af0fae1f54202823d0f621f0c14a83d713c62c4a222cf2107623b240d380ef1e2a019c6918f2308f6035c2228f131f5a40f41fe85070a35111679080ef01da35646918f23017e111423e827d22bd11f66ac8b770f063bca222cd231e4611ec06b80c1017e1c9439687b50fba427c25785fd0d0219e2006c0ef1e2a348c791847b01ae0034392872d0f6a1f7422284ab08fa0eac223902d1e51003676481a701de3c540338d231e4611ec06b8c91001a12ac257847d088e1a04794860d1e263eb4415903d0889183694c902d26c2183458e482b9d9203b46ac83ad02b63c7428dc4271e4911166918f2301de3c5423e8f2908f6035c257868101da356441585fd16a1003676480ed00ce348c791847b01ae1f5c3e9903d088a001480e800d0d223acc1fe845d8a0a55aa222c0ef1e2a03b46ac8d231e46030414d82951e523c4c22e844500620eac755882b0bfa146a22ec0ef1e2a0a54789829b1e5203b46ac8d2308ba3c8a6a7cd231e463c9c23d8d551a9e3c841de8d671ba203b40778d591e2a0a6c14a8d511e523c4c3eb902d0e52117604d845d22c23c745bb819e9acf3c9c6918f2308f6361c39c87dd1aa23c540798ec91ace35626c3cf271aaa353c79083bd0172361c6ac80f31e2a3b2414d82951e523c4c8168447263a4c942c38ef31c4657340f092129b0f3b246b3cd6702aa388a6c1c15b1e4935e60c18eb29acf3b2403880bd1af1353e6918f2308f6359c3ea87c31a9d35e60ad86911e4a149c0114d4f9a463c8c9a98d4e9acf348c79180d7095611246a74d559a463c8c793847b082a374407680ef1e2a35446ac80611d92348c791847b01ae1f4c80e815b0d223acc95c8f249aa3348c79180d7095e11f43408f290c1e2d4220ac4151d91353e20b8f1c882b01ec6918f231e4e11ec20a8d4f000910566918f2301ae1f4c255844f1e3a1054792841902b635626a7c061084635626a3c0631ce134d679081830aea3aca696c0231ce1348e07a8d591d92056c6914d298d22055429191ed1c45348e2168f2497473564764869102aa388c01185050a4e2e8c78f4d0f8046388a682cec91ab21a440aa90171c4508262eb80a3211e12841044d03a31e4caa11fc2c503ee08fa613c31d1b36169c69e90589827248c81b4beb8b2a583a5e8c25105192ef694983051b352ee64ec8305164127964f28b40976b166496b8d7c8adf0ebc226856f263602425d6c48f22092e9e42e90c086133ea41844ba3a1e6100c7af86011e3928d64e895c314692e2e8e183a697131b0c5e84b8183e60092181c36f06052dce1798dcb219928265e482c914112d8e2ba929a96bf0cb43708336969f2a2c54383f115112d0e6bd85091a692cfe79585091ce92cf635f8fab02223842596c297046e4c62594c44f02e31ce43ee87330f6240f41d6845b095a0f5c2fe868102e12c8e0ce8199020a) (q (ReplayFast.packedGroup 6 0x2c2c372914705e653f2150cb99257909ae58c86c9160608a401292d9007d099e9e482578c4e2c2a114c25704522c6212cc4c31fe1095e2c886c51f3e47ba114cffd108e207440386c9007e095c1148b0284af2c9c5f58452845b2074403803f04532334519816b23f507b632c931e83a3014c082818f023d06ae2cb93e0830f08540024183969a2d2432b8b4a812b025450b417d9aee08ec7a24167a43235da0b0cbe11a81049e894899929e615ea090c4791499042617282072952041c0848121066e3be2090c2c7058a26fa084c1072952081ca5682e5066e3be41648a22820f52a44c48107059252b2083d45529525404a8d94d9007d04064e281f71451035e2c6858f067502e67358d53029e3b0a057c3a913720e9204ac65f0cb22852048c3452ab101ae0eb955680a31eac58a402b882e469a010c46b21aa1c62002c0051d91003e091811f021213ea006d03d20f10016002800d1ab2003c7388149216a388a007c00d1ab200142198f2502ae209c711400d80e205540ad86911c463c94081800d1e4e0084007852715d605043d980d121c6568478e8f2108361ff4791400f804201c40ad8f25001a0554711869100a200ac007889d0245003e0dd817f019e3c9c0d3810301c2003c0a18b5713d1003e78d8eb312e6018464885050a3a14a40079223045900ae028807102b63c9400681551c461a440818141005637442ab94f880573acc4b98f1f1e4e069c0708183006e040c0a0850500fa018400284f71e3a43cc2b787b7207a00ac790405180e2056c792800d12e6008479381a702aa388c348810301c201840028085036a44a4ab587c10a0a01ac6e8807b00a205fc0e3817d241a451478994750b460a843fa8f290fb2437424b8f231e42112c255406b810a4a7c0c79145253a124a028d56b0a0a3c7c081803700a23c8427b8f1d121a1134477405180f655ac28281b50206018400284f71e3a43cc3db903d00571cc439f90ef052639ec791402180e2056c792800d1e4e069c0aa8e230d22040c0708061000a324435e86b70d7601446e8807b006e02bc17e831705e60bd478d84f71e3a01ac78f8973004202447598085225e06d4ab58d6502fe00ac73d85050172210c791826b2055024679381a701c2060c0484021819e0a4c010873f0a0a40f4879409182c23c6c01b8f2700c2025405c8f131b26024205cc07b04ae3aac1308f29011e0a9c3b5406b8206324429381412ad6030c75981830ade3c841de95a1108608a47798eab00d63c4a057c0511ba201c40ad8f25001a3c9c0d381551c461a4408180e11a0a41bc894940515d6033c75985051e3e25cc0c18095880a3c6c01b807b1e4e0184002856f21e63c843db903d0e62596439f808f1e260a6415382611e2a3ca449282e680a31aec35b807102b63c940068f27034e05547118691020603840308c9100a601440dd81b51d660254a028aeb015e155c09040af92e63c7c282807d1e36033c029808302fe003c0f6803307560ff481e873f05323c5413c8258801f3c7c789901f2cb2003c9a04095836a014c08182f50a32047a048c34100fa059c0d590270b41014602980830d761adc006869119223414010831705e60bd460985050a4e3c6c94f83ab1e3e25cc759807d07fa40f4b2c873f1e260a9c7558f28800f41b4892400580a2024475980051ba2060c7644005800e0014048889d1d6601440bf8ec90302388c0838126812301440bf8005017a04440be82f3012237440768d0481230014028817f06863c6c08880bd02fa0d1c6c98f13000e3c9c0d98d231e4611ec06b80911e2a03cc7648d590b7e018420a9659088a3c7a048c00500a205fc08880bd02fa0d1c789807f06863c6c6c980071e4e06cc15f8267012235647648187012a388a048cd231e46001c793847b000a1aec35b86bd01ae32440388061006e5a2c6ce8faf16ee3c842278b3d1e39014676480511ba2348c79180071e4e11ec00280d7017a16fc0578f1b012239c40588f1d0d22054405c40b1889e417487740af800e3c9c6918f230b7e01446e88005017a02bc8c883991e2a03cc6ac869102b604340a08f250a4e11f478f40af800e3c9c0d38d231e4616fc23d875f0ec61fc43ee85a510961c0c340912b1e5101466918f23000e3c9c23d800501ae02f407680ef1ab23c5476480610b7e069c02880911e360e6414c91910ebe1fc480e85a308ba3aca048c10d2bc501460768690800f02440288ec9000a02f40768dd1000e060c0c38eb31c462e1404ac04d0d45001e04a8f1d1a463c8c0768dd100a200140038ec9016243bc397874f015e36241a18e7102023aca057c0f31e2a014400280071d921aec35b80bd19223c6c1d08399130600841f68e71026a25c2028c0951e3a00140038ec90162348c79180d702fe0144759809101e603b478a8dd1245a010c22790ef1fe21cd439c87610fba4e7c79483091e360e841cc8299120607443b985c108f23c942108f1e80a302440bf80951e3a00140038ec901621aec35b8d231e46035c05e8c9101e603b478a8dd10086113c87780510e6a1cdc39c87610f2a1f749cf8f2906123c6c1cc829903a20b4425280211a8e3eba04ac0951ab202bc05c40b1834a068c78d8d891ce102be7648007000a1aec35b80bd192205440108e70812b3b2404a8007000a0434ad94091800e) (ReplayFast.packedGroup 6 0x204c21b83c9100e20748e094b303e6091426284c3158e43dc86c8ad702464dd419e86751c5d130e34684c2898b12d48969513158e1a3456b448b898a2bcc01f851b15f2147c2458ab4898b2ad428d8af9007e2bf42628af5138e0b24a6c862515f514a641b94208a3f2bf455a851b15f212d401f866317d60824579451b898a18ac57a44c5898a2bec0bb85fd098a2beca448847103a2bf455a803f0bb2199c31f94731f1209148e98aa0898b2bf42fe8ab50c6a2be4262931529764eb45458aa105e600fc8ee881d10660e5421f44c590c21c7431a8af90bfa2ad401f952f087d130e8d38ad6896b389404c81da86e32a841c986ed108a3e14426871d15f2098445b88bb15ea2bf4a0093ad0cbe06cc1b8888b29163bbc778803e896700fc2eb8afb15fa2e049e544ab879215948d3448b958e12ac24586628957196457e449389ae21ba245c48b09262bec25586c915f912ae2eb86ed0bbe0b9a249c5d70aca271c16486871066201c85685e889170e4c56b960d100a206ca12825715f90b5e16b8bd088fb2e6c1ad89a888df08249e1445d842a112e0028189a6ea0622222c03f088a112c93f8aa2889700fc4f5844524fe2a341b78b06888b00fc40288071f0a20cc21f8af916322bb42718d7c887f5424343443981b247cc24544298cb22ed2210d0fb162d10669cb8099107d1056223833a880b1d2445084a112950fb61e785d525ba20e4403855484d309a401f43d390ae46ec96e400f87d2162c8c3856100b2003a1e6c659007d0cc67d090c306610ede9d083a6875741d419943a18d7e248c3cb4399aaf63c221c0cb3f04722d0a1a3c381074d0d0e4b48d6a84a31b9ca85409b8b0e1924128809b253615d4529870084d757044dd4255aa362c1a04dc09b0c92094412a826b0c92161c5a942f1946a31ea135c5870c9245fc128826b098a12d4178893106910bc6128864901360954808426b8c92161c128809b04aa18ac13542a18e021ac41a4426b8c9211bc7b98f9a84ab05cc529958a84a3161c324825101362d8c38086b128ca095494d95770d1210fc35895770696238c8228fdb2021094632485870e02192412884bd2655094625e825084cf2fc4b1c8c0c84a31abc8d4914b01360d142c386491f3603bc802409b8c92161c13582670afa464c380924b05be0a84148828b0136094400a918f0d390a8613386490b0e1c0435791a92326492c2be826b27120a84128827d1a050a8616f86b12496192414683490136234c34e84b5228a24c40bb940a84cf09ac32485870aea10fc15087010d620b7cabb834b069e238c04d84c504cd0a861358441087e15d40448649005a006417d8d692aee0d3c47188db01360a442c3919326e109ae94d85870c92191a133c649051a0a44a9482531c21095e0b986590b024fc4122843710d20d3a104c6590b2a194410442478a9216648e3422d9672129c5a641ef82322a1a0ecd5831645066e5498215139d05be0ec86c3045a2be42c1819b02de47ec322864f1465066e361888523dd05be1168af90b0608a456f81ef03b2007c0b991b91f76066c28c8aed0b2e150c58c935902de045c1af913b20ee0d32116cb19045a2aa41148adf0a9a1bc44228f85109a205c423881d139e00fc1238b0b0c4e0762123d1dd11620bcc549422d84522b7c2a681d90de2211c40e803f067249b458c821715da08b42cb8d65086e099a116c22915be153437888451f0a00fc0ec92f304ad07be2c3916f03b308a456f88d111aa2c0c1358aed0a8613443669313108e211440387e1103a3ef456781ef007e0b9c2eb9237119a0f4c1e68715146605ac0ec8aa9048e3d9c17887c50c8507be9e9822d04d62bb41148adf0a864c4c42387e103de2be418e91be845b08a456f826b15da150c5819313108e1f847de8acf0d9a08b20f7c26b15da08a456f854316064c4c42387e11f7a2b3c182926312d607bc51995ed23f509ae1508b0b1012211c1148adf160609ac57c82a11616175440383b5159e163458c84bb0d9600fc271822d130a19448f742a184d62be4581840f0ab64344182426b84d62c2c581822915be1a845678305101221147c28847103a201c2ea86cb0b7200fc1739237079207cc229899724da0bcc8ee8b1884d709ac1148adf0a9a2c0c3788847103a201c3508acf007e175c91b927f03e60f249e98997295109ae1148adf0a9a16e458188d7036e1a843788acf108e207413582a10792103c01f85d708a6265c93691d504a20f1c2da892125410a861148adf0a9a1b64581426b84522b7c2a684b3160508a646b86c5045209ac57c82a1067607cc1a18b030bd6478c9e98b0b24da1b9417991d5097e4dc401f81e10066175c3368e2100b2294439d8aec86870a84135862716162024427880112d62be42e78aed1b2e2c62150cb1905422c0c2c983432c462bb21a1c26b15f2521c31384e2854308a41358af905420d0c576802503e619b401f434384d62be42a986f1108e201c18bd37b06130f2440642a184d62be455e82a115da073c2a986f1109e20042e2859726f62e341e4928716150a8655e826b15f2151c989884f1002073c2e2859709b245f44cf426b84d64a3c1508b031b3e0f2458c86c905cf481401f42a18be24a3c135c22904d6007c2c586c50bea1c02135cb03060a2c0c1358abd1632136415085d30baa)))) (q (q (ReplayFast.packedGroup 6 0x7be0f7895687ef029486c80a68747177c11b8dfb1c3a05446ef43018bd6048a014c635005106ae8e18346805306ac2cd86c10c5a18cc57f8029115a2a941aa8ea3145d00a63168fe907462b6c3198aff1616231c56583cf0052153c19e858f11420c041ec91e10b62405c2da85a480530f3c7f483a30c6618b4014945b106618341fb8623067a163c450874921ce0e9c2d888bf05aa194a311d1531f05183621584310e923dec253832a8b3706ac3168ae88b17040457345478dde277229dc39f033a065482492448a3f38ac0018e292056389a27fd4a30db513a686190d70521117601680191f9e346a0d5c63503550fde0c4839f16824dc48fb81c9a01a233a0d5c1c903550e8e36f83a28393072401f43a1882e3f32180cfe90b1e1d240cb8431056344a446741c98bfa00a40c48fe90cea0734158835f073e0e8418081c915250c0610a8ec71d9a20640a8830083933fa454b86d10e0e4ffc0e443a19e6a3d2c0cd8215046e2a5c7cc81c8856307342fe867500523fa41d382bf05623cd40cd8215152e10fc4198831103a3e149e49401086e165c6b242b1874e0afc0e685fd0cea00a47f482b111421d242cb84a108620e840cd8215152e1b4491043a19d9a056c6b142b1839a1b7c195854f05620e8456f83a3aa26135c0b184170bd50e862ec8687106a20c440a8f85262e22c4a0083f72bbe2a1a158c1cd0bb22c6454b8ae30ce643dc56941cd8bfa195c9dd40298dbe3fa43608231003600a401881eb09be0e820d5c63315ce18d45768fe9151208fc51486c11d462b1487d863515da17547f48a8907a619cc1e782b108de2b520c4c6351fd206ac0c481c98c662a320c4cfe9035626ec0e681ab08ba0ac44468fe9152e072432f81890df21b1c35a90df175e4ffc2cb870706f62edc1af81230a760e8a22ecfe9152e072432f8df115121be4363947f27fe26ea0d5c1c921be37c47f481ab08ba27120d5c1cd09d207242ea81890df21ad486f8fe9026a11744e9865f09fe270c2688545178a0fc44e38fd70356270227fc79d234e0f24312851f056113a60e681c90df237c47f4863313922b9c5838187026a197c2fb8c151d2907360e490df1fd20734549444ba6e247da0e6c45d139d072622581cd0df21ad486f8fe9151e2c3c56d91b30b160f243198aff0c6a072458585970b3600fa225d0df09d22b2c195844b161e166437c86c70c6a2c2c25384e31f8913a686f81cd15b629b437c41cda1be37c45748fe91be2437c37c86b503122c3c54781cd12ce2a3c2748123026a3f642a28de90b2e16648ef8dad067907362688189111a0cac2cc91bf0fbe1fac7e54189a1be062427f81cd161e2b6c31a8547111a0cac27183f08a8f062486f81cd0b4d13fe0c4844ba1be37c457441898312151c6f881cd15a9062630686f9022e1ad486f8fe90c4626bc87684ff079206240028215089618d44e7833d0c4b197c2cc947f107a2184319871d07de27da311c5470c1a3fa486f8189000a08544e145478a8e112e30689d3042a437c7f4844a8a8f183437c86230c4a151c2a28135030e30547484547911a151a312c623111a37c408c89608c4718d43068df10c46271410a8fe915da197c3198ae70baa2ebc3ab800507a6165c2fb84eb2599188e3068df11fd20cac2a08599026a3fbc7ba460d822e466c30690df1be23fa44ab8a97151e223431a8a930cbe2d3a306cfe903dd0e1e2a483868af30d94592433186720de2082d11d0a7e469c1f481050a962b9a082c53f234e0f748cd8331043604141e4805b09b221b4362803f060a49fc491897b10162134a4c43318a7e183429f91ad0b0e14fc374831909761e142bc8ba90c9a0f9431383308af315e437483190a7e3ff44268e3b0ca23a5c85c8bba8af31ba429f8579063118368d68baa8be3417c5bd823d047638321e0ce2d0292055473c8d5f22520f022f5c4d70eb1177e4eb8ed71d0e0524719416182c239622dac15b02a234ca2d2ceeb1a92054c73045a39d8a34fc0ac8dfa848f071c12345a1867a15242538681161e138c5da457d9baa03ac06e8d0a8adf192c52c456d859253622b1c36f299915564e18547823224ea28fc7690a3e12842cb875a8a3f158c2c5883d1d761dfc1e484a107ee140c8f08434872f16642a083968a37026c8cb44c5a6da2832245c6b3091512d60b78b16896701c45bf44ab8a8619c2245c6ad0ad90c2e1858dca88df13642c7889a86e300ec8858b2c867b0cac57d82b115f2122c25a833d15ea1b2c1b88af30966517c01f88b50f161baa1b8c2b10c622be219ec2b115f2188c1958afb09160ac457c8afd1ffa213425a8af309661f3401f432b856218d457c42b1807e12d41b88af30bae2bf432c82b11016208438e887724fe19441128ac68563122c19e84ab15f60cac7f4853f06e22bcc3f282b1158e254c92f8ad71f7a2b92158c48b096a0cf42558afb15fa0ac41b8846f15e512ae1b88af3096a122c37484b30ca24b8457e43718c4e0dc43198afa86e32bd419e8681091612d43658d3d24ea0dc219ec9c709562bec19e8af3151620443138af489570cf43198af2867b2a2c24581b715f60cf4262862d15ea271c32b84ab07a5131657284c5158e253425a44c595ae130e2eb854510710cf624581b715f62a2c34084b50c5a157c4e38af50cae541c45c821507a6) (q (ReplayFast.packedGroup 6 0x8ac73682db04260984732817f1a72038452c828504f636ac73e808f03ae1ccc3b381fa84570b6c9b890d70506233c88d91f6842700d47d28d39007600dc73682811b55084601381351fd226ea0e4c135025609ac97f8ec5216a0524015405f9bea36aa020c6c10c663a8c8ac88ad139100ae1038de91c3a04d41354027804e2714014c027005618d47f480291382010419589bb139e129c31689cb13a61b5432f876d1f8a0dbc2cb9179137901060148fe9137618d44e789d30daa101432f80408057009c31a8633005200ac020c62d139500ae4e489cf007e1b042088ea3135900a67f486df127618b431989cb1392175401481231386155401589c100820cac0e3854f1c15010631a89cf0c5a272c2c689d31122197c13489ac80573e8c2a7833d0a5e44a46f240298c6a273c36f8633139218b44e58fe9149643dc19589c1094e00a48c583c90ed2274a014c02b0601009e31681c91fd200a401386330082017c0f98071151208543bb8ae68393009c57441118222357c0a88d2a8083062401480410c661b0437986092a2e1ffa088cf17096501060138ae91fd200a40138041022218cc10888cf00e22a244b08ac515ce072410a84c523362b5408c89db1bfa05446f04211a3be50140a189e7005a08c45b78960839b048c02684d483932a245748a2926e62b9a088c94d004e00a42bb404180523fa431980411efe08c49b6823326ea006c05f83f68083430c01380291fd2010402fc82f26e2050c4674041a186009c014804100be0444115805309a9044601480db8246233a02fd0c31fd21b040a18145003200bc05e80d1014a104c328889108ce118c21a4041804e00a47f4805f218600a402080572c2226c2020d0c3004e00a402088ce80bf050c1db80192c2101061a8849e804f00a47f486df047e017c013802b0bd5009e87b84d70c661b7c0c48fe90d82547c8c5841708560fac3cb82130a7250647e681bd0ad6009c9b88111073e58445b78d1f000636dc0e48041269a098452e8475039a069406d41cd9bfa08e468940db81b6023c158872f00ca56ba0e4cd151c3a056c6fd405f847e18cc0148fe902460844894805f218610ac2188423039a017c21184310856430c7f48211225200a4091823f039107360e6800280bf1b040c48fe90dbe084411f8029024656a4894805f0c6618d417c839f05f62c248188d1f05620c3415483411bf234440ad8dea85f73fa409186c10dbe56a417d82b1061b519c55242fb83123fa4319812305f20e7c36086df2b5244a415882fb042a0c32158c2b11a2d0bee4b38b0f1b622a3a0cdc19b16150be61d3811120190ac6716815b1bf9084601481230422233a154cd190472383a108c029024608fc31986df1fd2430c21584310846000c10981c9039b081c0e682b08393000c13084c50a3e0be44b3821512ad04460169371046217c202fc029047e0444091805f042210342048417084618cc31a86df1fd21b040e494a3074e117452e83d307bd07267f4818906ee048c1cf85f126e20722108cfe903120ddc31986df0d82138410982a9073e49241d085f108ba430c2158431201a3f3410885710a690aa636f8fe90d82528c15442f99b6a34c481586b880bf3fa40c48377024618cc36f820700be0e7c2f890c3085610c4211800305f2084c0e642f9840e0ac69a682f88423000c2358b7d131e07366da8e051a6245d435c405f831218cc1038fe906ee048c31a86df0d82528c02f834b069244a45c582110be2108c154405fa9460624319820702463fa41bb86350dbe1b0435e82fb00be3f341a68423056104460148123047e18cc31a81cd02210f7e1ef834d069244a40dc8b8687bf094c58483de8553138422e82a887a7528c52e8b3b2c5a0d3435e9129037214f21d0d3710553137c7e641119fd206241bb86330dbe081c088839f0be2430c215843108460aa4109d12904250aa6001820705520be670e8e1b1c2e45d470c42a9a69a570410a8dee8223062431982071fd20ddc31a86df0d82528c088805f069644a45c582110be2108c109cbb30a690846a4e82a92cbe233a02fc6bd0d760bec17c8fcd0846105c20485f11a362c2402f41119fd21b7c1a683492252044435e8fcd0846233a0e6c1890672048c7f4839304c20ddc01f8675039a394c71782150422084c0cd8a87152e2a342a786d1175e4ffc19e87070b2e06cc9f08379150a1e7c1e7878120ce50b21bbcf7f26de1d4a11fc6330c6a00a47f481170742462c2d381ef063a4a4c10a85d5047e37242cd83391b8e258c35391bd10b62ebc1e9837703ea204c40a881d106a1a14343847b057e0b2c82c959b2a1e089432888a92661166e31a831d1fd207bc2cd8119277d166e4ac8dc706de1a9a1d0c6330c6a00a47f483c90742169c0f7929312c60f4a1d0cfe90dbe105c212842b005218d431983a1022e1b0426b90f72a3e0faca0c8fcd0a7215ac07d91290f2e166c2d181590b4a58440ab843a8b4b011408b8b6f1b6e16943068067121a0ec42da87b70b623572306c1571a9516d6033890d076257cc3db8d070b63075438745a582ae35322d1c045168258446dd85a3047234346bd8d7f2be636022d1cf2f1e563cb4af98dd28b37166c6ab81551d89166e08b81570b450e8608b81f326e2166c26b83a12315166e2d381ef063a4a4c10a91bd1b8d) (ReplayFast.packedGroup 6 0x4b8a02bc05705ea0bdc87e83e905ea0bdc02b9231023e049c46f405785ea0bcc050805b00ba015c56e81610dfe15640ce81108143135c32880a1076601641c5416189ae449c37f859315ba462c7d9825e824f1bfc105895082230cec9d240df87ba3a92047c4270dce04ec04740bb82761b9c798808f882e3f7202fc5e30131014e962802b0751010661a87008057000c199402794c606dc52f402196524492001c62d000500760ef81a88007017c86180bb1f6a4adc02f843100be108c7f48189004e0104010805301b6017c03890c30a0a279c11f863501760e7c7db92c51f6a03cc38886331f4a00740e685050b2e084c85591cd0056023c7298261000637a47278e491c96390415380de817718d4013805301b608fc7f4850500be279c8618021008202ec85a8fa50e22435c00d801d0462044410990ab024e023c1d18e2c824f017c05d81fa8223017c211802700820084029805f1fd214144f380db047e18d405d87111f4a006c11890d7145a42d43198127086205fc861839302220cac2cc8255045604d4289822d1ef9049e218850513ce430c2118a2d0222023c7258513024d02ee7f48189004e014c02f80db2186141405f80c101ea453c11980bb02c20724319802700a6036c11f8fe90a0a017c4f390c30042010425f9647082607360478e510655072605e80bf074e14ec04c839082c3568c31993708177014c0138505229e017c06d80bb02464d0cad140bb80be10ac7f480bf0466009c0298505229e017c07a8423004e014c06d823f008228b47f4850500be279c86181110bbe08dc1958ecb0b7e3cba02fc63303121bcc31a80db00a6008402080271fd21b0405d832b047e058402f8b03151a2bfc0e48ac882c32a1c56d8ac303922b7a02fcfe9004e0084029832b00be2a1430e8a8e80bf009c01080530c6a017c58585a11595017e013818900a6036c11f80210c6a3fa4020832b0a0a175410a8839159e073440287df25ba48cc93183c9022e25740b0805e839b3e14a3f8ad2839304d410a84a71d3a56a479740bb8176036c9b891f7004e14147f4802100a618d40628145119d02ee01385051fd200840298635018a05142668233083a036c02089e52436123c11f8873096602ec1c08a0b1a71036e06d91a682c3058450d823281b73fa40c480db0de618b49b7823103d6451a06dc62d031210ac37983c90392036c7f480270a0a164c819805300420104360841713ca446c15f839f0be61a5c91882eb023a13d41ee84ef24462a4422241c98392036c2fa911a8393469c0c4805d0416078c0f286f3228d036e06d837a82c31b0430b81c8822328b473685131e19036e2c284d901b6008410d84fa81b715cc893942b09f9023e0f785a7042a04d473c8e751ce636948ba8e7680a7160c01385051fd209a431990b700a64dc422191f7119d014e85b8633039a172c013850511e63fa40c482690c5a01041ec805301b627941cf84ff04f6023c2d78a5c811f06241cf91a7024606640b9816110e601040138fe92b82095408889eb011e08541b7854516b5058602080271fd221ccae08161026a08e469340db9fd2151a029c62d1fd2151c85b81cd0ba2009c2828fe904d2010436089e50e02119402988ce805700ac06d427b9fd2009c2828269119d073620e85d0839308cc0698314824f378c11b8de081b74a340f785a7252608543bb4021917a0082015d34d2b823f64b02402181b6008413d81cc8043036c86180270a0a3fa40158999067a15244a68041024e008405e81b921ae3e94702801b0c5a18cc4ab823112ce07247fb40218056036c09380270a0a55cc8a785b70b0e1c4424a8020824f036c861933e81b7009c2828fe90056266446786330d82049c09980da824f46b409140db867a009c2828fe900562664140402b804e0cf42828fe90d82161c093802b01b604cc3198281929a009c7f482811442287c6c28a3685032534103802700823fa443995c104aa07dc09a82ef1545036e01585871fd2009c282812706f6036a015c5871fd2009c2828127067a15244a6804105020dec0e690e7271200fc326802b1b920c7494995271b8d0a06861933f04f716548d6821084d326642e5423f8a8a152456b42138c5a444a108c1230253430c591408f826a12cc69c40418422023c020924c811f023c8ff804106a2023c2c287ff09b2469c38681288423466c047c0411276023c01389ff00821554091833d038e382a047c0410aaa048c01385051fd2023c4e189bb127604d47ec8de90b2e050c0a290a90b96006405e858d014d023e01385451385010601380410a8a023c4ff858f11421d2485c862d0b2e12844e78a011d76281a04bc2530691023e01380410a9211bc195405f87823b2a020c6330082270431a80270a0a3fa402f814313324d0a02fc21102fe06247f48393011e0e7c743821300be39b411590c31a72296413f878f1cf9017e1c98fe9031208441cf8e87012e09840bf900721ae39e469c8a59052e0a1c02f409784c23a1c0bf80bf012e36ac1158e6d104a39e414b8fb1008600dc74c842b1a7108ae6d58e8703e642744ef8288842708444e782130942081c736808f06be009c1159601070e0952115c0410d824432047c08f0082194c52c4213840e39b43a48e9d094e5802047c3a705b6023c0fdd0c3216a4ada047c211074e))) (q (ReplayFast.packedGroup 6 0x52c1c3c31318890e0e85e934887030aac3628233045e006c01683810626049446743818a0a1b1409281cc86f7046444b437785e653b401f436f87323c2a1a0c65906810d460d2825e8683207c42f8bd68657037413882cc862f0d6c4df4315867a17849f786a106010ad609189cf0aaa25f2063c0c3018e16da0c5c6771a75029e0c58eab0036029c06f424f856a093c33f430d8d0a08b6075847b04590806372939506fa4754af68fc712f107c61f9820103e10c063e78a9a85f7247c91541db87b6533c562407d80fa1bb43658ffd161e0bec0ed8abb00ae135c7fe83c302761b14390922a83b70bec02b8ffd061a0c5418085db28b2076a18ac5530de10c3637886ed0d963ff418642fb85f63ff437686cb0de24a445df430d8aa62f7a180cbdb02c629a217dc6f11ffa0b6217cc64d2af900ce019910685eb00cc44c42ef80661d42175c03309e504be019812e85af00cc97e400b8066002a159c03321d10ac60199474855300ccb45428f8066120a143c0331fc90a0e01995c8850300cc493427b80663bba13ac033258509a6019921084cb00cc236425f8066426a12ec0330e15096e0198744816f00cc05b423f80661cfa116c0330e85004e0198012845700cc3c6421b806640ba085c10d021e1414081821b0a46042a10dcbb1039b0734666410b821600bc90a810f2886103c09d8033021e043407d8019005a10cc2fb8bb1000a331c6658c01199244f463d80e509a5084e24e813683f72e545b88b7883df1474a7941eb920e30ea0f1d1f70d8a210a0e6c90718690726a7d812283530c4c30f40d5891e03520c6cc3f17e2054c61541899352269c32c89aa829b129c21440fd8bb2195c74940818132096c12e80bf293501fe9f891690e0901ee0328061048500ce019807b270101f608286f080f7211c03e807f00f6230203fc847103a18c4040807f126a190c2ec943880fb211c01f881d26f901ee40e937e806701ec45380fd11ba01ec0c6803280f31b845b940338066229c1ac8892806700cc2c4807902e6066203cc8a706a6227a019c56f0352078c051858900f200cc48881cd0352078c051858900f200cc49b809d0102053449a859724a618b446240338b120274051807d010201fc01988a70312072475e8eb51d720acc8bb846901a24d520e4c4a7039106260518189094e246c1b288fa83131b0403e807f1d6a09fc917407988b20314aba40338b1201e40a68a3125be165c01984e528d207ac482890f0312245a0f5c8e5010201fc0f5891911d21b541b493d083d745740c487cb275623d20f1c58903520274051808100fe2424496892f03c607ac0a692df125615c432c864128d2208447888612841078e48480790afe139c272803303c507ae48481e386a62a820e6c35311fd07261a988fa8353064436082750e0101ee03d88dd033b159c001418d84ea548a03dc8dd00061b040ce8275245e0cac2af886b00fa01ec0e38119031a1d743f191bf1165067645782750fdd0626040807b00fe45ec8aa416386ba09842f3816312de3ff44238807269a0dd20b1c2610132058c7fe884706aa201c2d989bc82c7098404c826124550586570854515dd049e61e8c330d06310a08fc4bb0fd904561c1904c81fb0d6c43540bb9a42264a047c08f00ae155c26b86e32335023e05d808f00ae556c047805b07d218da06fd07d052102ee84680ba81b711dc25740bb80b60fa405d924b0c96023c02b83eb07ba155c26b80db01be058c249811b157e23e41298033071e074416b40df811e502c06dc05702ed02ee047805b07d20f2487b8057067a02ec0bb8b04817712d40bb8b0d15a2129c2108264814303f48ab408f8aae015c06d94fe80b7155c8d34033806623e4af0405780b61b1402b85cf011e1b9c26b9050811f3a949bd8059250618242ab84d72262431a02dc5cf00ae1b9c26b86c5022a016c6ad86be80b702849bd83dd09ae2174047811b0dce1b140198ff9023e016c02b86e7280602849bd84d710ba0f74047811b0066045408f85cf00b6015c37386c5027a488c373950b01760d3c0c7828f114a0a2205dd069295e18da050c08f0aae135c2c284fb224e02ea047c55721ee173c02b86e709ae1b1446f80df1d4a4a0c0b186ff07d6023c4a88f570141047e2ab90f70b9e015c37384d70d8a0454941811f11be037c0b186ff0141047e36286e700ae135c08a85cf2506356c304849324462bdc02d8636822b155c26b90c70276015c36291e91196045443684930ffd045646f8ea50dfe0fac4a8803282231b9c09d811501220ca202dc05b07d2015c26b86c50dce016c2ac8111224e547c05d83b901b6585cadc80871252488c43e841725065044aca811f16b20a2208fc05709ae1b14373805b0ab20444893951f01760ee47fd80db2c2e56e404389292446105c29c907b06924a0ca088597023625ec2e983c9057e047c5548aa3154a2ab45d789bc823f00fc08f8861024e17a44038833087e51c2093caff28ba2c1a08fc80b0e3a0c5c21f8b02817702ec08f411180b6015c37384d70d8a1bfc2c8859325060ee431680a18bca278400d880e80b715648d3405780b6015c17b82f505e6155c752937b02c2047a02dc05705ee0bd4179805b0b22194423880a1264200cc08f83bd2259016e02b82f705ea0bcc35d85910ca211c405080330882) (q (ReplayFast.packedGroup 6 0x107c2e683d900221b0c36086fb037a56cc074802d003244f419b80a5055e12749458a5d01de0bfc0128d9b01ed029636281230d861ab435586c10df6188431b82df05c2029417f802504d904e637e86c30d5a1aac360869b085a172c46781bd02d24eda090c6fd0d8a55ac38f410b9802319437e86c50df61f9c0aa81b50082040c0e440e998ca1bf437d8c010fce0554011804081c3317c36083330dfa1b140aa82f1185e06d409c81c8815b0bc40aa8023185d00ce360833718ca58d40aa87e7004658ea00bc6c30d621b046618ccf2aee2ee2008c0330bfa1414362813f05fa03a40d1813b0242005c05685270a46109c216810b01c2004410f803b192e325464d83071482055460b94f91861042e0308c6118d6319c6388c6d18d20a8c0d9848501ca4d8c064c7bf04b5004605686c3021604fc07486ab024200cc0d18527085a109c291801700c204ec09e85fd0a0a1bf436286fb0d5e03246e28011097e081c9f581e3054a2e7c1308475225e36bc150828302aa30c2150ccd719a633548158c1c8507038403082a3047e40f420181551875032663a8c89190231f463f8c85090a0a8c1419362815b005c085813f01d21aac09081a3027a0bf401985fd0a0a1ab435782a128361d0415280c9015a056c62f40ad815a056c63040ad83aa08e410f80ad01c240ec63540c998de327466c8c8701c20a8c06442a58d86371452e82068543103c01940178066103c150813f01d21aac0d1813d00661ab4357943528360abc3a082a501e63e9400b965e854b03a43568033286a0abc09f81a3027604f428286fd0d8a30344838bf1024654b492882a508690a860748121034600cc2fe85050a4e148c2198c0f17f62fdc6038c03090a0194151842d0806302c141c7bf050504860d1810b0a0a0e7c0908c0101e6209c156412182160e7c0908c6502b63332090c10b073e068c2918ccf0a4e331c63280e101d2001409f82fd006617f437d8427085a087c6628ccb18f616fc00881211835068e074813f021600cc35586b1064a0e7caf540e9821600cc2fe85050d5e184430b82a10f8e10ccaed87e7073e03a40d18c6b18e6311463382a7035e109c2168c6918da039417741a381c2053c6298c5d189e121c15381a52d5608fa074c0330d5e1f1c21985fd17e62fdc6088c071806068c1538427085a301460580e905dd0bc636186c502aa053c615844b188d0a8609f831b02160c4c1d2428f8d861b0410382f0827f1b0c1478207027e470c08586c10d8a0ccc63d8a35036e2b642a88ccd08660a82147c5050dfa1b04362828f06660844156c43303990a3e14780d10d820ccc150cc0118ca1bf437d8155029e010480b8c4c851f042c16d82d5112a1b041998c01074a3194887814f189901ce37e86c30d821b1437d812300e504fe315803282170a84147838505be1bec1c186c1065e00cc35686ab0d5e0ab49fc90530a2257a41dd853d021604fa150c28f070a0b7c51580330d820cbc66186fd0d5a1bec0bb89d9054256ac9dc95e8870b0e0c360832f0d86081c63d898904d64f3412a836919850a3e1478383a0362752147c6ab0d621b0414782ad0556542a147c38305be55a49ed95712cbe1b0c10386fd0d820cdcb1a942318ca0a3c4c4438380661b0c360810927f2414c9af82610bfa141436086c5081e0cdcb1a964518ca332c66384792056053c2018cc5189a1edc09d87312a5a4504b1d42a58d5a1aac0b4882c80671b0c36080330c6d09de36186c516aa058c52a41d98d8609da064c1d50472445430d4033806603cc06482df0a0a1bf436186ab0d821b14357869b08561a541038433084614e441381cd20320cdca9484b103b209b65868a351b3609b207bca35185d01ce5de80408067032401986c105be1bf43618207284658d419b8a35131201cc07b8c65051f053c0ad81cf189a3334b0085230b9901ce35586b123ea0c840bb40338d821b0c16f820701921a0415f86ab0d620e0c0198a3517f231d463d8061073e317c1948c7d02b60a8c643852319120a3cb03403385be032436182070d020afc258844700662fe463a960718f6018434a80e5073e322c62f8c7d054a0e62019c2df01920e0c36186c504aa01cc411807305fa03242a88033072200141c2838a87230b7c361855105fa032435586b1073e0ca409e838b18c2327434d85230ab6326c3348c9e87170b7c36184b104720e2c9e085970fee058c4d6438b847200ec15293190eea408c3df87250a0a1bf437d869b14e2230c90b8789081a33a2019c6c305be12c42238681006501ce16f86c30962111c06486810d8a2b642a8807300672fec6008065073e1a6c34a8bf71806302c60880e90f760a8c019407385be1b0c3628ad90aa212c422380c90d021aac358806107160e7c194813d072201cc11c869b0d2a324c6308ca119360a9c1ccc1a500650e4636182df0962222494e88c287171b0c35586b106420c940028ccd06be149c11c8f89198e180450843838d821b0c1038333180231ec0028a35047206dc4e4438197f6301c3008c1081930e0c1c0922505561b14119822f003600b4092838b18020c4c5f980c917ed0e2e2ad853f05be0e2c34a8399083e0e421ccc6c306260c6c2918c7b19a2330c667870304a90e4699d8597067a4bd40a7815518550e2e16f86c30d8228d463d8c2f02aa) (ReplayFast.packedGroup 6 0x3942fe808b084e32d41d6845b0f6e1efc3d7872d07ae07dc03a408b80222ffc09f8cbc801b004465d80e5004231e401d86fd0d861b0437d808b0522042451a8025088e11cc2138cbd04e6024c399854b0019008600886c30d820104864801d040e32d401a8c1904c20082039d5f51971010602e90c8801710b402086c30d82002c643841d027218da005c073001601040b0841d084a0114083814b0e4a1ed481181690022029465b8c8f196a0eb411c80b4814b08f4afd80a5192a0eb4ad69363122a0ffc64c8505193e121c04480e11941041e020800b00e6058420e8425008a041c0f3902902b63192083c1070e4a052e0a5815b0022318c0c0c23d0e35041e00886fb05160adc21287b502d2041c6528ca726c624541d695ad0a0a32b41ff8ca9037e121c04488bf042632ba0b4cc8118fe0eb4ad69363122a0ffc64185051912121c04480e11915041e3da80610022075c0838cb7196a0eb49b1825d0a0a143407d8c4b06365a12083c6c30d8208f4071829504c601d43958795059a0e4c08341618bfa01c2039c6c10d8601cc2fe863680e710746038425180a01045fc8c0d00222ffc00586c30d5a1aac360807317f64edc15d8161046e4cd20b0d3632b5a2454af78c09181e13240df8e7a80e701045fc800b00221b0c36086fb02c212ec6008131061e0a2c039832e82c3002c36086c30c6e3034357960b04ce431c83d8c00814b004465b95fb192d002e21680710bfa010400886c10d8a10740058c7917f2320463e8c8701c601842128299008a31fc1d6813d1912052c39287b52b5a4d8c1ff8c830a0a14342438c471916184463a823b014a27f417e84bb25ed052e0088c790d82181c63a815318f60ccc1898c46827b06cc24280c91229002e20e80710bfa004409e8bff1806301c2128067180a0eb40a5823700162fea0a5c13d084a3014038841d180e00445ff81390bfa010425086c30d8a273c0a58bfb023e57ec3ba87bf122a4d8c28595ef09760e9c5fb8fc52c9207ea0a5cc07084a30141d68067180617f4005c6111822121c1ff903d00222ffc0a5800b17ed052e0d28bf6827b107400886c30d8200ec09e8cb719aa08f407180750e561e541d38c6b2086041a09ec42500760184038841d027217f4008813d19a632d411e80e300ea1c9481195fb192a1844673848705ae31a209ec13d027f00440ad8c62827b0eb401d85fd09421b04362823d01c6273c03a87250f6a24541ff8401090e142c7e285c7143904e62fe8011181a32f46758425007608f40718ce300ea0eb439287b520460ffc2438cff0c22327405ac1d5016904864838c328217042c660411f980a301c5fc903517f5042e0088cb5196e31e481a8c8e81b3004407180d9183101c636186c10c6d01160388c0500922fe2020c0450081038637e82bb037e43e41094041883a010407040ff80221b0c37d81df062656ac074d135040d010636186c5085a4dc402091f70256052c0c640418d861b1422586c10d86010431b85fd01d230e4615803d0666004461982fd0626029461840e98d821b0c0209371085a004419b80e9201a0e9a074c15918b103863618c07085a4dc460680e117e603a45f889070a0a141cad98c0e81d31b0c362844a81c31b0c362850d120e112c5f8404180823314022c05d00221b0c36286fb040e12fc89e83f508c2037a020c0110d861ab435586c10d8a12fc6588c01007a18dc20e842d0bfa331c6668041000a188411d860725e21c9423f87b519924d8c28289fd097640b2020c6fd0df601140ac8040814b08ec14b82210c0d01ce2588a3480e300f401d8c7e80232254008404580b24322008c6fd0d8a0114094804500e6004403880a517f202b662f80e10159029602286c100221b140748161008a1b0436180e9146a004405286c1002203fc3628ae115de2b4422b883881ff1b0c3608b0481d3004403986c100e20cdc1cf8333004a03fc08580a501d20402085c6c10d8a14fc08f831882031b0c4e440e98d860954364807d108a1fac00886fd0d561ac436286fb0d5e27144e189ad09a203a40b140ff8d8201cc038833300fa21143f58337004a1b14008839f0dfa1b0c35586b10df61abc88e80a504aa1b24085810101fe57f2085c6c900fa21143f580110dfa1b0c35586b10d8a1bec3578ae715b203fe2688217067a03a61ec8dff04b2165c28b812b06520aac0e140a5898247446378c0d0242053c62c4071802201c2039c6fd0d8a57fc5cf4071821603a2022c071027a1b140918011057e1b0c35586b10d8201cc09c82fd066e0e4c1cf83292ad604fc6cd807d1b8e213438e80a517ee300c5fd8bf5034a0a8c032818101fe2ff40ec841517f24d34022826105be09e418e8bef291e4d5c34540a58dfa1bec052413f80221bf436086c517e210cc21892d3187d04f636281230d8201cc09c8313027a366c6168bf1185610cc0a88c3e827b01cc10786c502460afc37e86fb00fa21343bd82430aaa02945f841398d8a048c37e86c10df601046008d9b014b03cc7db90c30e2210c4239833a80e71b04199807280e301c436281230dfa1b0437d80a5185a01040a78333062630aa052c6c30d821b145de814b02aa0e1c632407180e21b1409180110d8204e40528569063231bc0aa8c3e82731aac35886c11a3a0eac19b40a58dfa1b1409181390ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c45fc8c85191231e463b8c8118fe58240d8847b1f5a40f458840718d86162a036c0110119003629f86ab0d5e003409585370d8a1bf42e486c106310106008806c801b0044020800d00db58240758bfe80831bf429f85c9000e315c02096391879010608186c52a5a004437e86c30d821b1437d91f729f2332c642952905220cdc0128a34801b14fc3628041181e00345f9847b0b7601b45f881032a5a048ca7c8c0502fe02c45f7406d920e13ac2838c05082e301a020c00700da01043eb87290dfa14fc2e480110d561b0436286af0632141429b853300e232c40e695f1020647dc01e818118f501c600886c1066e0ccc18883a680db004437e853f0b921bec34e86ab0d821b143578cbf18b60c6466785050a660ccc48381a905fa04ec6208c9f23ee0dc464440418b7611ec8528006801b303460586c5181e420c2dd8ad68017150c4834007801a002c00880710bfa001c020806d17fe328c64796090f72408c39280110d861b1430d807518f200d401c9371024a30ca036c041000e01c42fe800d0016004436186fb00da081c9b88261226a006c0e9808b2c12029464d8297043a1dbc81187910e4a0b341c98092814b0044b0486fb0d86081c89a81d3003609849b889cf0bfa1b140528393016a01d401c81251862049c1c4860f187502d6392872b20461e5410e82cd052a3232052c6c10df600443618207226a074c00d93710bfa024c3929023043a0cdc00240938d8a01d401c81252c75022e00386fb00221b0c0368207226a074c1468041139e01c42fe800d0016302c5fd8683043a30443ba860f0f7e024a020c00700e2003400580110d861bec0358207051a01040458c0b17f630045fe829701d61b0c10382610bfa1b04b1a833307260bf411187750ede1efc3c882d10d063044307809281171b0c362823b089630c40aa8c608083001c008800d00d601c40058cbb17fe328c6478cb1011632d42138040811717f400886c1011632dc22d87bd20260ccc17e82228117004420f8041997a004436186c502b2112c61940078016004436186c10082081c0f0907704c244f401a805d00b2001c65d8bff183232d46199609224a113c0b88cb702b2107c65e4007800e01040f0913d00b2017401a86c3040e098483b8071001a002c00886c10afa022c11d8c9b182e32546189125089e1ce40b887dd192e05649cf860f083e33fa045c0110016010483b857d03c244f402e80350d86081c13080710d82302c5f78c05224a113c39c81710fba301c9cf860f1821001e02090770016078489e805d00b200d4361820704c201c400680110d82273c003857d0116302c5f78c050d0644942278c1102e2183c603408b8116326c612829700ea10e439587952659022e2fe86830116325467383890c1e3372045c5fd033e1c9439387b50e62116c8928c290c1e3082003c01119762ffc60c8cb5000e067a020c01100da31e40068c8f17fe002cb04806b0082098430d87270eca483a036c00d00d6273c03885fd0016004437d806d0116302c5fd86832bf630443ba80410c1e1efc1488093980e56b422d9632811701c4006806b139e01b42fe800b00221becb04808b19361a0c65080410c1e0a4464b861b0e4a1ed484f845b193257d464a408b80e2003403589cf00da00ec2fe910b2bf501b62fe800d00162fe463a8c8507121a0c640860f191501ae035806d17f208ec63a406d847a01b2035c01117fe31e411c8c8e808301c42fe86c30d820104006800b0022273c0358bff18f2323cb04821f0c3628d436787251116408c95a406b8bfa1a0c0358bf918ea322c1c4860f190101ae07586c30d8228d412a8f8927820a6423d81b304ea2fec01d82a88083003400580111816326c65d8c852c1208ec39e95fa801b1b0c360800d0c6d008600886c30df6077c074400d801a002c36080410c2e0084006800b00d6184436086c302120e4c10385fd084e022c0498683191633fc11e803b146a02946778543060d029636289c281271aac36086af139e08f463d8c87012614e4189833281271b043628bba811733ec6748c85053608f401d81810e4a1cac3da87952b5a0cac67895f5184901ae36186170042081c00685fd00161844045806b19d1022e02285fd011633bc6738c8b08b642c40c04021801a002c36080210083302c308807318210086006800b0d8601840108ce90c2233bc34189cf047a331c6408041003a41cc07f8cdd18423354629844f035e0a1a010c61104c200342fe800b0d860084035809319ce00f422d87b70f7e1cc43969125030230a400e8c8a81270034045c6c100e71a0c25a406b802258243608cfb19c20a6c1778ccb06660c3c1898cd7035e315a010c0110df60104148828b2bea00846428cf1007649940c040218042322c67a803b030242c484f4021ab560a6c34189cf047a320c63d871702620c4c63e81af188d00362fe800b00221bec65d8bff0c2e18440728cb7198200840068c1900d60a2cad58cb102620c4c6598c4b054e06bc177871700e632d2035c011001617f45ff8617196e18446608cbb001a3064072802118f23d1c36186c1021228d401282551962111c0458093196a57d465c909f1f8e1edc651878100d5024e03080e500221b0422d903d0fae0ccc256830f062619946598c4b035e08fa045c01117fe00ec0058cbb196e) (ReplayFast.packedGroup 6 0x21046608ce7194200f430340a5804201b46038c0917fa30441c08639087900860108007014a01b435586af0152036c3158231005a3f3206dc42d014902a600384c7001a123c00886b10d821b140548137074e0324b05879319b1032636186c11771008600380a5098e0034315842d004255cc06780c88043004437d80070c56489c010828b014a10b4263806d0d561abc29c8313199a09dc14740c9800e029425e84c709960034247806d0dfa1aac357822f251200c40de943f0a72450a052c06d001a165c003868100221b0c36286fb0d3a18ac86586552a7a36fc913828b003600c40e9808d17f2321463c8c811dfa31dc63d806108f20a54189830f188e31f40d78fad04be40f422383f5008a31fc58883ad025d023636186c101b501b60068597000e004436186c10df601b4315841d0d3a195404690cb244e03845fc408d80da107c606841d1816004437e86b10d821b145fb85d10b8202341d396492c7a09443cd408d883a004400386fb0d3a18ac31d800c80db1074036408b865e330a036c0070d02004437d869d2c1218ac20f84170116338c65e8cf7007a0234643806d030211543958cf30f2a08341278caa811b004465e80070c561a0436186fb040e1674130899b1939022e052808d0a0a241c0088007083e022c36186c50192081c9b8818d1d62039402c861881cb028ca1d40c9814a001c00886fb0d3a1954315800d0b2e1b0c36080c9049e038614580db946a4f0412a40c98116054c62340a5811a141420b841f0116036c48380112c121b0c36280c90fae1ca40528075031a112c03540db8022001c37d90870d39032600880072c121a0436180c9040e098405280e101b6001c340801119764d9c65c40e1800e1a0400880e0814b00f40524071800e1a04008807101c332d44cd8c9480e30044b0480070d0201c406dc99b19324d9c64d40c9808a029407080c8814b054c628408d8022001c20b841f0c56582437d869d01161b0c36086c5011a52e4ad084bf008a01ac03a872d0fba02944fe80112c12011403580750e5a1f7405280070d0216e406480e101b63382070c0112c1201ac03a872d0fba001c340807126ce326c642826f133503260a98c54814b001c3408ce319ee4d9c679408b801a001c00886fb037a14b4045869d064e0232045c00d0a5a06f400380110df6131c428406386220cca006c00d085a003400384c70d561abc07085332c160034003869319fa0384675848500c633640d98011197a0a6404580e300c20034003868119fe18ac17580e50c0200f464e8281244e008403640638d5e1aac0708533001a001c26380a50116018400880630d26582c67e8cbd19d633fc24480e3053603a462c85130362032487940e98dfa1abc18891df0af5018e35786ab01c214cc003800d00c603962128ce281c3107400640b18d8a048a052c00d000e333c63284c7085a33342de841d199a333c35586af198e14cc2838ae48117003400386ab0d5e022c0528c0d0a6e018a052c00d000e1b0436287930116003420d933a811700340458093885a3032045c01117fe001c36086c50df6018c282890717e2040ca7c91f717de0a445fc8271098e295a031c6c10d8a131c18c400d81263004049808b00c62fcc0068c0d0a4e301c0338c0b181e11ec02085050d8202946028b11207a0ccc18883130162300a052c00d0126109c60640938116003400380110df61a74b048093014a004436080e1083e105c65e8cfd199a338c23d8333035200f41888c9d01ca3362070c50500221aac3578533084e03846638cc519620eb401e8531047a08ec63d90cb0009038600886c106660c4418980e119ba32d46728cd3192a11e414c81b304760aca070c011007a03846768cb719aa325c23d80e583660a6411d828081c300f4030801108f22c441d6903d0a6202d40588cbf0476327a05ac011192608ec65940b1802206cc134823f0532323a052c0112c1214143608cf719f2332c2938ce9090a109c1998ce106220c4c8798cd7193640f413440938d561abc29e408b80c6003437e86af01163164ab5857a81171bf436086c50b9a15a2038c0070d02004465d8bff08aa32e2031c12b0d561abc29e800d000e004437d869d0caa1b0c03881f3040e432c031808b0d821b0c5e686fd0d5e2f4cac08b3681171b04095865500221b0c35586b101162f3c800835f06520b8c0bb408b825619540459001060a01f400886fb109a3a7c5ea408b8d561ac41af83290609018e00880070df61a743618071097e023410382612196003432a86810d821b140318cf9181e32fc6768c9f052e11e411d8389077e022c2ff810110722812045c6c30d8a1b343758847100e4f04503868d1425018e03181b10a26022a046c49b21d5022e0038681002233a465b8c07192e010423d8297047608aa038c00d000e004437d869d0caa1b0c3608071011601ac308922729720a2c0468a3504aa4cdc2898cb7047a301a046cc890a263202045c6c113a2004437d869d0caa18ac08086c50dae1bac42688170116280450385d5266e144c301408b802218ac36b86eb108e1f8437d869d0caa040437e897501160cec4c292631289022e00886fb0d3a1954360808b02c626cc1b189f5290e27ea045c6fd0b9901c6003862b138a00440038063001a1bec34e806b244e52e4145806d084e)) (q (ReplayFast.packedGroup 6 0x29640e88070bae089493f4007800e45b2050c00710b1024e0038976811b001c322408b800e48ba040c007115901d60038b7480e7001c5d84071800e56e2036c007154d01ae003951680c7001c5c1405d800e1df2029c007261501260038ff8808f001c9114045800e1a62021c0071f55010600386be807336844ac40178a2a005a013c0070265005e020862b0082189c8ff8043235a158401c90f70212005c0238a7714f601141ae802714fe091c533404594f629dc4aa81892a42251a00bc0410c4e47fc8d68561008614fc01c90f7060a1bc4422884f1f0a20045328017008a102c4d0404797ce2f945ec8bcd1346091c5f44045802e29941ae8d9714d5010e0038ea3235a158404c80410c4e00e420c8305236101068d68591085a01045e382f90c6d01068d6842d0082117c3f740418b22032c830863680773dd46ba815b1dc900e68ff800707c643dc43684f909b21454a2f80390c4e0f1c465810900762e9c901403b85e6080201cc0070b22436ca2f85150c6d00de01e80491a7d00d600392c68067001c380402185f6480c99991dd23c9005e0db86e913220d740134015800e3a8a008c0070c9648ba006c3790f4a08b2005c2fd0141001e00580110df61bf400386c50422003434e90c3002e005429f86c30d5a1aac36086af084618dc29c86211776409409396310522241c2a58a34802f001c356800b08461aac36086c300221bec218869d0c6e18848128021002a14fc37e90c308e60a44084805309620c4c14740158016001c00886fb1b22002c0198cff002232f400386c1086201cc67b400b800e1b0c37d800b009e081c89e81e1141d002e0038433002a005c4838505022e002c36086c51b360c6400390c3226d005e005800700221b0c36086fb190e28d48618290802b001c37e86c504221bec00880150522002c36186c101ed002e36286550016165c01a93c1002e371a01ac00b0b2e1b1432a80070dfa00cc00b80b1187e4f0421885d105b100ce21980068017002c00bc6c5000e1bf40944015a186001a005c0070862001c21980b1002a002c00b803319ee4ebc19e40338d8a13acafb8ad6802f02c461f80070d561b0436286af0632108c299400b8d8a005cafb8ad70042002c61c40218856001a00bc0070856338a00ac0070dfa173421785ca801b10c4003c015002e01b400380110d561b0437d86af001a1a74216853900c600446008cb10d56005c03686af000e004437d869d085a14e400a85050042038466880e5000900360068015000e18ac31d4015802a005c01086b10d8200cc128808a8067004400a8cb30042324c14b8c0301c602d400386810d861b141c982d30f221ca4303861b007231f42258c36802b1aac01086b10d820054a858011074d005635880150696004436082e30191005e3588033000e005c263800d00421aacab981bd065202a2019c00d000e005c263848f026d005e00380110df61a74315800d0c7600cc006800700221bec01085970d561ac43608851074e06f4194832f002d00ce00685af00220e9c0194015801a15d400681b9000e004437d803700761a7400a80f9008200d40038043008a01b401d84350df6004434e8655004201acb0480750e5a1f74038800d008e14141308597071a074404680ad1a39011e010806b04c2271400685970a4602341788c5e8077001c01b8043006a0114010806b008200340dc808500da1a0400884cb098e12f406a8693052655cc282803b008e0984844810a808f0204055403b804201ac03680070d02004406c803b0a5632dc6408047184100d60038037008200340dc80210d0200443619077040e1864130803500b20174263842d2ae6141406d899b193a241c618405d801a001c00886fb0d3a12748224043806e001c315800d00221bec021403b804201ac0038681002232e464c8c8318460a5c01d804784e24222020c037000e18ac00680110df60104021c42500861a72020c00700da00843158c09001a3014020806b023e3044021c49d21890106003806d180e00445ff86c30d8241dc1038bef0c32098406e80432272113402c873302e22fc43d88c0b008e024a01bc00d000e01b4010862b0d02004405286550c7600dc5ff8c0717f630246018067052e11fc074869300ba302c602804108920d445fb40e9801a165c00886fb17f20a2c04640db8022048465e4037806e001c315800d014a18ec02e86b1004201ac00886fb0516411a02ec6b10692004437e86c30d8a1abc02e84bf040e4dc430c9647014616a201bc0610d62001c03680210c560034052863b069219540dc8681002200dc06d9609086a03a407f8c97192a326c6498c9908f20a64224825f035e0e3462440ff801a165c00386810d8608ec14b899b0c0e098439582070f2a0b4c1c9808d284503a60368435000e0084315800d014a18ec3408011197632dc65a8cb3194632e46478479053a112412f81af071a312a06dc0070d26029201bc039007a00dc61c929f183d029600681b9010a001c01080110df61a7426580d5057a001c00886fb0d3a131c006842d004201b435586af2ae6141429c80a501c2036c6518caf191a03962438a6081b7001c00886fb0d3a109401080db19be32e467a8c9904765712070c06d19d607ac83d8cc681b7001c00886fb0d3a109401083b1121a1edc3df87c30e5a) (q (ReplayFast.packedGroup 6 0x5e318800080230004007801102de0cd43138e3d19b63bc4a09401180164722006c6571b1d002e000800b003e17d4046400b93da0002004c00922e20002004c5850002583c00480010c62003c313803f04523bc48f240098012000400f84d9248e17e403140098002007ca3584d90b0a0fa48a6850080030004008807521290006045803f0dd2002425a800d06723ff44228f85109a1c7436482610022003c374949529b2524c32c91af0ada0b2c160847b036600041bc82fd040a002a000cffd109a1dec03a800080130024006c01100190026004801100ea014c06b801727d6455a00bc177098e458c851916480130044004800d80ea4ec2004c009001a005c6c58075217d005e0bb8e03002e19548b184b90996200a00bc1770dd20b3a006c01100ea2592004cffd108a3e14426871d0d9209840088075001e005c01282fd02de51dca4a94d9292646bca6783db0ada167c16582c1001221c44c8822d001a1e9419840099ffa21343bd807506ae0de4000c7a10f461d9c05b806500c2000400481ff0481009637484b502ee01d47fe88451f0a213438e86c9292646bc01284a106be19442c38fbf14e24ec41f38d8c802f01d457940118022005c04580750bf5022e03a8b06804b01d404f80b0802f01d4583800f0022005c0b7856d007d005e364801102ee01f44228f85109a1c7417e8075001e2e444858b9329b2524c8d79495058206cc11687a506f20d4c03a8ab6802300442c7805300ba01d425895008023004403a89a4801f274c06a800f0116098401286311ffa273c42688450e3a3e1406580951f120fbc06c949329b216ec1ca82f510fe005c44040d99406005c4fc409581aa18c404a40cb81aa18c49e080958c4e0252012c0d5004a003c2a68fe7109a1c744e08631007e533c4e74025801e15347f388451f0a213438e808b04c2009406588750136273c01f835b05e9032e06a808b17d624ea045c025001e16e404c924c804b009400b80d50c62273c4e98ffd109a1c7400789c1299e2732012c0751392003c2dc92a513a63f9c426871d004a270404589cf094e522c31389ca8117391c49d801122b10096723893b17d64562007c0cb1276391c06a8631001e0c5c065893a801f273c04591d5048a003c0128393011601f44228f85109a1c741ae887513a600fc4e1855105e900964e780d50196022c03e884d0e3a211c40e87e11292250c4a289412ba627b4a4986410d4a24fc224855509e1003e06a80cb01b20094007833c81b327b419e40d580ea2722065c0751392271c04580cb016a1772065c631139e022ca5682610196022c03e88451f0a274c01f86c9235e0e54a6c40cb80fa21147c2884d0e3a21ec4f989f10d9252548d794d9292606cc14c827a811705dc03a89c913a618c42f789ce80eb01d426c830500fa211c40380750196035419d808b06124ac2045c0750116015c06580d50676036c06c811b09ee491c0b240d980ea032c06a833b01b6046c27b808b00ae036403e884f100221147c2884d0e3a491c19e80dd06a62acc01f80cb27da076c6be899f0c5650f206eca99153e073c8c493ec81b701d406580d5067601f44238807061254ca03ac305019601d403e80db01b20374424830105e600fc0b78ad30d920d0206ec07d108e201c1e783b50d3e0b9a06dc0db01962b0a06dc07515be036c06e803f00fa211c40e825715c5037606d807500fa213438e808b27de2b7c05a8ad702f62b8a06dc0cb00fa211c403833b03e60dd203ac0d50116032c19d807501960cec06c807d0bce0c5417981cb067a00fc06d86a105e601f4423881d260a0f441af8fb915a9036e4278801108a3e14423881d15862abc1cb83d115890366065802501ab07cc03e87c9108d032e01a808a810f371404340c986da0dcc54c408b807e032c06481b700fa211c403923703e60094324809b0116480a065c0c9036e01f44228f85108e207440382fd0726032c06a803f0bae48dc0f980252a361b2432c87230b0246bc9f885970366077421b8715099e577206ac0cb019206dc03e8847100e221c91b8a748197032c0b780c9036e01f4423880706ea0f34a8d40cb8dd212d406580c9036e01f4426871d29d2274a065c0c9036e01f44228f85109a1c74980859702de53a434284a102c649f490040c9a5da4042048c28d0122065205ac58f016a430c967913723c2013433740b5816a0e9c065819d075248d406a848f0191035606585ad01a9032626480c881ab02d468083a7246a045405a819d20e1032e05a819d074e0ea491a927d099212dc064c115066502d616d82d50b1e00cc1428199246a05b40e188bf0ae649f2059c1f3004a3aa458240a38abe000a04fc505013e2d1c4998ba50d9e154c375884d109e1c7440083ef1f064e0cb14865b0cba069c07381ad016d027e1bf8ac8801b2b248d8807d108a3e14426871d05fa027c5b088fd0cb21b24a4994d927821c1c2cf83950532003204fc0570bda0d5c4b2809f057e5364583409f813e12840f68b06813f028c32880df0522027c9b880b281631964a4381051742129c0f640ad96062b7c056910927a502b61f480ad06fa57b459740ad815a173c05891d506fa489c1f482270d664332058c63321fe2cac00f83e9038211f2056d0ff05e607c48f340418c16185402040ab96ee0ad2054c6831781) (ReplayFast.packedGroup 6 0x5c00080d4802f156400b802b065a3fea015c5852c46015c02285930056156400b9010808b015c022802b0ab2005c8e4404580560f64a46402b80ae035402b80018002032a007c00d001e027a010c0890afd0006000800d02d5003e010800d001d00860068098803f09fc9164011869e0d340df91d6801f160c008800f068e16bc02281aa80234e540b980ca801f022c0158333003e000410380d91c26405c735800f010205cc1d480b901e60082007c00f024604d48468010803f022c318801f0b0605cc0258198808b01142e6402b833a00ac02c80ac805700ac6ff404b8b1e0ccc02d402b822e163c0cb802b226e06741c690c31a3a02d419995ed01a900ae01583a7226e1d242c7819700c6119402588cf0b5655aa015d1370e9203c42c788f3246a0454015888c80b70ea401980ef050a02ba02cc1170199014e74781491dc100a62b28002804b019c09e4021816a396a00bc50500510036006805d09690036006803500c90036340844700a6016405b80d7001a02d419e84a7088e008400b800100b60094058805f00ea153c03085971aca10dc22887d110761a12030d3830ff61fe43f08b1e80bf15045da405b811e01d42a48bb480a7019400b80010042036c02980b701ae02d419e84a71d761da42cc83c90162016c03a40538042036c32f80170002019403e8053004a02c401f83ed0ed220f4347942d094e128c25481b3053e0ac2029c06500421a0400b8001007e003404780750da6016403f80db013a20c4029833c80b3019402f8681001a023c03a84d9004201841e49247234e0cf429f805880c3008400b80010d02003404780750da6029c01f405f802e00040108025016200fc03080750da613442a2805e80c301940128017000200fc0109291067a129c3b8405f8bae13b435487e305da0d0202cc4a71769005e02c84b50c4e005a02cc05900bd005e02f917100ca193c01f801700c2023419e406181b61764010865f0ce6014c030883310620bcca50405fa2e201940108091016e035c25a80b5067a129c31380db00be00942a780b5067a129c02f80950b86165c6b28437016a0cf425380fd007d025619e80750632239a02fc65f0da2023c03a85991f89017602e80d700b3017404a80590a420164325806300be00fc31880010bae008421b851b25360f141de85970aea494c1a5834d2576036c35b893900c2518436a8bc28167574c8ed91ae80ff3e1440d807e814f175c2f49271100a10dc7c291851599027626c924707924b7441e88050b2e206c566843724d200fa04dcedd0dee3bb2048c0d700ba035202cc05d012a01643258a5a80b3016413c83450c26029a02cc63104a6192c053809b04fa082c02c80908137029c12983450c960a4404e8631000200fc04d85970a31029e02e80948137192c31580db1a5e008202ec03f05ba029c32584bd0d3a017405980d11192127404d811281670b7432580a7097a1a7431590c50c6218ac05384bd00ba0b74325869d2a9e2bdc1468055097e2a4405b40a79106029c8b184b909960ccc701811522c9029e31582dd0c620e4c325868104c2195406e916505760ea45b392a90cfe13a423a849b06660bf4188867b06fa576c053824b0066064c0c880bb120203ac05982950436349442a81a0816700044f180b32859037625c954f22c900060008b0481b7000458640d9800228d206bc001157d0356000883e819700049cb40b780024e92058c0011d5102b60008d9a813f0004a2a40958002502a045c0011b9901f600088d880eb0004577406580022b42030c001152900960008ae08043000458d401f800225b200bc00113a100460008994801f00044c0400d80022c6c1e684b4801756ac11886ef299100260048a6f0592293a004c2c3058a2e5a000c00d00021ea4006800900160bea006c025003e00040078011001a005c3189489108a07f45398f8500422d945374021ac3a196452285631475005e0068017002200045f587a6801b005c008801f0002003c006863117d649b401093a6801b52dc3189489109a211440b879900c201d40068065147e0c0c53e407594ea29e451e92d1148d0186030835516d253bc5b54061a912213440b94b7001a47c41aa8060802f007c0058001001e18c400b4065949222c451c406191622db200bc6e92912213438e80168023002c37480010c625224426871d003e003c0088017807e12d4010887880231ba400080170c625224426871d003e0044007803f096a00845879493094248fc1f083e5254100867788811152d005e00f800b001e026400b94b723ca4ccc8f7800d801a3bc46f3401f80160044000800f00ea1ba417e807d108e2134422884f0e3a3e143a58017003e018419c82f323aa0df412286270cea489c0458123184e2b5c5a28e431c5e019401080ad0d0e1a142a9823b094a09940af4021903a0082045c01100c247541799579003e005c0058001244e022c8b8833a81171ba41228c27024601f44228f85108e20740f080210406022c0888b8881171ba425581230cea04142b48e5309c62bc2030c00f0002005c00f86e9096a00fc0bc8ef10c4e1e9a00fc00b002e0004007801f05f61ba425a803f2c3a3bc43138a2e803f2fac313833d00fa213438e86e9096a00fc029801f15a5014e1f794cf298900963138000803f3bc456540118022)))) (q (q (ReplayFast.packedGroup 6 0x3d63418b1881d74db406f82b713a6056c02f40df81be274c071c005042a04ac54b403b800a05f40b386012595009603e802501c642ac26680c51ed639ec07a803a81c7025c03e80c700d20094071801701d611e407b812702ba3db424a81010b6e05440de8e94824f19d47bc40f7812e01a401280e3018e005c075847901ee040604b8ee51dbe003c24a8575026e16dc7538ed9037a049c72e82330a1a1d1c00240f780fa1a0c06380970b822f72071cf3d1e8612542db8ecf037a054473f402580d2031c03e80970a0e2ba401280e3002e13348998f451d9e16f45e4865f1795038e2dd833c804b031c03480970a0e2ba406d807d004a005c2dd8a08804b031c03e84a1099a44cc06f8005052e180421884251aee05f47af80e3139e274c012876c81bf04ac119406981be005c21880691add037e04b833d0b823b72066c507027d025e04b80c781be027a04bc07d02023dd48a7800f02ba03347bb80c711d6273c0968f3702c6025c07b8f690c722fb20b1c1011eea05740b0c4e31eed04b691395531e1e013c0f0805b041503de24a8d42818f453c00780cd018e55cc5d681bd2a62049c119886701ee060a080c10115d20cf42cc8b0e820319d42cb8161025a0404aa5812b0ddd040604f86b701c21d5408041618b2e04ac7bb815f02c204cc092848d11d6552c4e781871699058620b8f5b2b423da4209805b083a108c25f80171ae654e422a865f13a5057e1188233006246aa0aec00f2349056e6cc80b282b3273c0988d94815708cc01480aa80cb381c05b40038006019204dc0031fd9003604d800c82af000c82d401180060042043c003010d002600180088193000c064415380062c020a6c0030315052e0018300829318bc006407980f2003209fc00306cd04f600192e88277000c9e641399316003209ac00320a504ce0018a2a8263000c1ce412f80062752095c97f001904a600188e0824f0c7c006412580062d72090c0030921047e00193a2823b000ca60411b8006267a08ac0031661044e00191c88223000ca80410b8006518a084c0032951041e0018b20820b000c292410180064fb207fc003131103f6001959881f3000ca0740f780062cca078d469001903be00193d281d337c400640e78006228a072c56700190386370800c81bf1b7400640dd8aca003206dc003156503660018ab081af000c55740d58006256a066c00305d1032e0018ab88177000c55e40b7800626fa05ac003156d02ce0018ac0816318a400640af80062a0a056c00305c9029e00189ee81471bdc006409f8df2003204ec0031445025e0018b9c812b000c54c40918abe0032047c003001a157c559408d800623dc4df408b801a000c17b802d0dc208bc19295372a490226006858929f6065c2b2802080a7000ca564017801a000c00b8d710c6a3b840ad8155227e3dbc71c85650abe040c55591f729f2014c0118f4f1e0a376c0bf89d51e7e08f48424053802e35c40918ee102aa38e2026c00d02061594ad140179dc2005c7b7815102ae3a3c71c81031d5a0004ad14017801a02242b2855f002e014c71c804d2b46048c7d2914f2685005e00680030abe02248618ee11d5a55ac0ca8017067a073c4ad4089801a159c00692591ede25fc0448e39280a3a3c0a88ee08113055c77040478062011a024c0031c79011e47c8096808b003400188f928d20e3a010c00309b2161427d842b0886047401080012c1e446c00a801f09de0f74022956b031e011c5af824c808f003400180012ad6161426c80210df201c40238049065a0a24389906b065102160018e1e803f000c00081731156003c00f801080ff000c808402980060cb2013c00d0aba160c2d585ca80070034013802900062b0c03f819d067a2b4c1f8862d0c6a2b2c32f8ace800701f40068085007e01fc0ce833d000614fc044814d0c662c1a044c00d010a18cc5814085801a00fc03f819d067a00a4001853f010a2b8c0a6863515bd021601f84c300ff003431a800d005201fc56a8027158a02141e7863315cd0216006819d067a01fc0138ac515da129c001800d0a7e109c2168f7a804f00340428015033a01f4229800d011200a4042819d067a005401f8027144e0174517865707e228da013c00d033a02143198015004e46c4006819d010a009c01f841106aa18b45524089801a02140ce8027002a01fc54f83551451021600680850c6600340ce833d00fe00a45738ad912ca0dec5834085801a18d4006807f0052067419e808515da2b7c4b5837b1631021600680290246067419e807f000614fc04280890116023408c835d083e38dc047894d1451023e08c81c724c61fa47f1874d0a260572046c00d0c5a067419e807f12c2259c54e896e811724ec006819d067a01fc4e2837b13a5022600686f7000502160148ae3001a00a403f8ad512be067419e8247007d01fe051800c805300a4006407d8c6a003203ac005025a4b6c284905680d33d840ad8edc80cb2ebc2bc8b3480c31434574405f9ad63c0411e8f3880bb18b4006405b8c66003202cc58509f5015e006800300d224f44c3898d038a0f2c7b8954b1f322ebc2dd836080430214010404389b2010a007c0cf1fd5003600680d5001e0034065404b89a21b4c38a40458afe53742bd402b906620c440e8f850165005e6ed8eb7030a38e2000c08f0b9e) (q (ReplayFast.packedGroup 6 0x136c00b800900ba000400d9240802f005c0214007803e008400b805b07d60174003401f800200842c283d92236007c04c40218032469a000c44301ba047c00080210225000606e85850002140c21588cf2ad6065a00ec667007d000e03c800280370c2c00140198146000a00bc0e10011003e00182fd0051003603f811501020442005cdc7007204641b280d4801300a40014005800a223c4d64005858600c2001c00301ca017400180910016038400180190bce03740028009097e37149b8832323ee1af40368d1c80130014005848b005e038400180dd086610b420f80170012397476d8d451dba00dc1d684791a6e01dc68e817f00d653e46e1844f21de1ccc39c903d0f621f7458883d510a6144c7f140098006006406e800b01c200bc002842d002e10cc245800d1d1639ac01680771a3a1304a41806b29f23afc0048da8801b006401780050006037400580e1085a005c219848b029e01dc68e8d6d0172520c035802d29f2130475f8d090013028422780f102950016002956b0076002c070807d000600642f389cf086600340a080c3037604bc00480a116ee003c0388194801300340a080cf0012000cab5803b085a001403e8019243a022419e888700dd003e00580e1004a2ddc19080551245003600580e10032179c08780928013002c00180090075001601d800300160014004c00f20fe47b496a808a800b000cab5803b085a001403e80190bce4d0c0a08089025e006c00492a2800b55ac00e807d0cea00ec08b8195000a430c77381551aed0016001841f00fa14fc32a865f007a00340118601025e04cc50c80048047000c37a842d002d007603e800301ba010400e865f1c02520c011804d0206274c067812f23ee08bc21d401d80fa3804773801d0045010600180dd007a197c19e81cf01b60fc406c403d95fa073c059403b80060374091803b027a380201dc00301ba01f44b1813d0cea3b9a017c427000500b62f381528033016c573801900fa2bfc0ae8b07067a2c0c32f81291dcd006600c8b070b320cf200ccb07067a2bfc00c8f6307f60fe4033800300fa14fc219842d084e35d400b8f5d007a00b47b58b0328fe197c25388631ef20f5c40080fd092e43943d68f431ea60b5c2e2402d807a0fe422483d700a21eb200cc41f0005002e03e80030122002c00181ef028a050c067802d021a006402082348033000c00581ef028a033c0688143021a00bc9d0804f003200b4a0291df008a053402381970a1e1654062805d083e04bc01d8158809f01cc33e40478016050c0a280cf008a000c06e805b00ba10b409793710155011600581390005007606780d10cf9002e02e800a803702b4103960101363be2005c01b0006024419e801d01b602bc05b80cb0166061c6c2800b0129007600d8047067a00744dd80030a7e073c2e287f91f0a4e6c4e9401d80060374022804f003a2b6a027c00301ba2a1a022c0030122014c5748a89003b011400e804e80a7006c0228047067a18143fd87e1123a48ca023c01b067a000c0488045008e274c027c0b3152e2c3c0c3835300162ab2023c59901b62ba44e28a89003b08541b4801d000901162198002803b1bbc9ba936d00bd006e07280038006016c103801b086204ac00e80c700a604540058b76803b006c001801c801300244da80a700630b1c4e7401d8d3602b200dc0c7000601f400d805b008a007401840458006014a00ec5971051006e00b812b00b60074001807d0036014c00180318212000c1038111000602b40188baf00123be40fb8a2e803b01f400180ad01d2057c00e84131ffe014c2118b76803b126c24c812500b603a404b80030062081c1b7826b01fe58041b485bb1ea5006e001820701d2025c05685bb2c023c0c0668ef8800704ac074801d000603440a24003808a03a400e91df000601f400d80c7006226640a18145280a00bc08680cf025e104c1a5867d0076552c71a8131171d00ee002834300760412022c0e927420072012cb7700b612fa00ec24d000701f4063801b003a04bc09980fd01e604ec47680250846000c1a486b7013d000e03e800501d200c40228121020a04c403a821500b6165c0018106808b03a47448d611e9a01847a84025a1860074079807d026604bc09d80e91d5a477c0a3819502ea047a00ec025086200748618e570ba1009686180c70036001403e8045033603a42118025086e011c218842b003a395c02791df0afd013e0748025086e375c034807d018e19d40748097150214345624045885610c400e90c31cae0112023c6b5013d0076027801d1f4901163288472803b10ac04f86b500b2013c02d820b03c207949b884bf00fa021c218842303e6031c13080e9017e02f406080ed16a203e4022814710ca2e7c2e885b700ad006e063801d01a604ac04180e9006208c4377815f27ca569400d804701be02c40b040df8062138c7b240b18062138c0748f5501ee3a5200ec0d3025602c4ad58149003a52ba058c2ab26ea02c409a40d38256031c26240318062031c4e9812b26ea00140698b0e8063031c0188b0e81a7085454b403193a6038c03e80df056e034c09580eb1e723d0411881e90062489c07483490826569479d812081d7037c15b80d3025608c401881e90572489c1a480e9082656940758431002e03d47b28f551d2a3ddc07bc50d0241) (ReplayFast.packedGroup 4 0x2dc0658007013a016c05a84070165001e02d803f016a0004059800b016e0364004807d0176017432c80cb0d0e1b4441993ff100e20748f5868d01ae194400380328017016c005805d0195002e05a80b70016003e03e80ba80171a042fe80b3001e1b4400e809527fe482c064801b007d001e000801d0da203649ff93ad003e16240058006803f018c08f401b8002007436893ff275a2ebc2ea82c901ce0b1404e80d905960b0415f801b08f6096c3df801f0042204c30180a92382278c59b8805067e0ec402583fc80430074052959b0ca2035a00fc5d5106620d440388150152470200dc00101b21f6c34280d710661944acd400f80360b24065801d0da2039c1608339001e02bc179805b003e17545d793ff275a06cc1bc803f0f4a00ac186401b96320b24059400393a600844d689cf0046016c4e4805d139600941af808d0036009c00140258002270c347876d07920f3c250806525f22702011c33d0046016c4e44023804226b44e780250052008c1e68219006a2702014c0250002270c03283cd002a1a1c12489c0804b0004a8e4023873602da010c359016d007e4e482c90169006e4e994b1016d005e4e48aff133a02d2003c001067a03642a7812301aa04f41bd808f1c150006000800921fe007c03f80190b0a001c28183eb09fa))) (q (ReplayFast.packedGroup 3 0x3bc08d803f002201749fb401180022b7c0408acf079e49fc4028f85000e49bca169421086e0914549939102e651b4008400f800e0d6c005807d059200fc32c85292a222f8c41981f3103a1604122800f0ca208240ab895728da047a007c00f001600fc32c85d7000e5444419881d0c7a0ebc2c082c900fa20d43bc807b102a2f8c0fc81f506a6098400c805d0cea00544ce8baf262e0dac833878709021ef4009891507fa03ec7a585050a2604bc0a08ea0802b000426e400f8016001c01f865924fe445ca88400b801601f402e800716322c3c96e8807106643eca88400b80022b8c1e78ad3002a0122003c05d001e) (q (ReplayFast.packedGroup 1 0xd941bb8aa28003002c042807d00160424003800100fa002c00285e706b20034512800f00ba042a007d1cb222e1a32000c001023a002e005807d001e) (ReplayFast.packedGroup 0 0x403e800280030004003805b160e002403e805d16062bfc1648017003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36476 : (runProg 6 (evenMask 217) (s36476,get4 s36476 0) p36476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,(R Z5152 u84 84),Z897,Z897⟩,⟨(R Z1789 u36 36),(R Z5990 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2632,(R (R Z7072 u28 28) u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4149 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5313 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z7240,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4414,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2187,Z6713,Z2187,Z2187⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7522 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z653,Z4964,Z653,Z653⟩,⟨Z1582,Z5622,Z1582,Z1582⟩,⟨(R (R u109 Z2347 109) u125 125),Z6874,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R (R Z5194 u26 26) u90 90),Z942,Z942⟩,⟨(R u100 Z1853 100),Z6074,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2665,Z7096,Z2665,Z2665⟩⟩,⟨⟨Z292,(R (R Z4260 u26 26) u90 90),Z292,Z292⟩,⟨(R u7 Z1145 7),(R (R Z5333 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z6446,Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7289,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4582,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1389,Z5425,Z1389,Z1389⟩,⟨Z2221,Z6743,Z2221,Z2221⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),Z5044,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5719,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2418,Z6898,Z2418,Z2418⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5220,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u109 Z1902 109),Z6158,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7141,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4291 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1189,(R (R (R Z5351 u26 26) u90 90) u127 127),Z1189,Z1189⟩,⟨Z2070,Z6530,Z2070,Z2070⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7400 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4911 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1461,Z5488,Z1461,Z1461⟩,⟨Z2243,(R Z6780 u80 80),Z2243,Z2243⟩,⟨Z3386,(R Z7693 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z762,(R (R (R Z5077 u26 26) u84 84) u90 90),Z762,Z762⟩,⟨(R u65 Z1701 65),(R Z5783 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,(R Z6935 u80 80),Z2472,Z2472⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5282,Z1076,Z1076⟩,⟨Z1963,(R Z6298 u80 80),Z1963,Z1963⟩,⟨Z2832,(R Z7194 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4309 u26 26) u90 90) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,(R (R Z5380 u26 26) u90 90),Z1228,Z1228⟩,⟨(R u121 Z2123 121),Z6610,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),(R (R Z7448 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,(R (R Z4943 u26 26) u90 90),Z599,Z599⟩,⟨Z1554,(R Z5576 u127 127),Z1554,Z1554⟩,⟨(R u100 Z2279 100),Z6815,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3472,(R Z7750 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),(R Z5108 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5847 u117 117),Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z7040,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z913 u84 84),(R Z5158 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1793 100),Z6006,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2642 116),(R Z7077 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4168 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5318 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),Z6390,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7248 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4443,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1368,Z1368⟩,⟨Z2196,(R Z6721 u28 28),Z2196,Z2196⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7528 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),Z4986,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1591,Z5633,Z1591,Z1591⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6886 u80 80),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5199 u26 26) u90 90),Z958,Z958⟩,⟨(R u100 Z1859 100),Z6098,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2697 116),Z7100,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z296,(R (R Z4269 u26 26) u90 90),Z296,Z296⟩,⟨(R u71 Z1158 71),(R (R Z5337 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2046,Z6470,Z2046,Z2046⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7298 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4654,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨Z2225,Z6750,Z2225,Z2225⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z5054,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5755,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2427 u45 45),(R Z6907 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R Z5234 u127 127),Z1044,Z1044⟩,⟨Z1925,Z6182,Z1925,Z1925⟩,⟨(R u126 Z2812 126),Z7148,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1200,(R (R Z5367 u26 26) u90 90),Z1200,Z1200⟩,⟨(R u100 Z2074 100),(R Z6546 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3019 57),(R (R Z7413 u28 28) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4920 u84 84) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5502 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2249 12),(R Z6785 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3427,Z7727,Z3427,Z3427⟩⟩,⟨⟨Z773,(R (R (R Z5082 u26 26) u84 84) u90 90),Z773,Z773⟩,⟨Z1712,Z5799,Z1712,Z1712⟩,⟨(R Z2501 u128 128),(R Z6939 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4058 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5297 u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1971,(R Z6318 u80 80),Z1971,Z1971⟩,⟨Z2840,Z7204,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z343 7),Z4327,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1233 u84 84),(R (R Z5385 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2136,Z6634,Z2136,Z2136⟩,⟨Z3071,(R Z7457 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4948 u26 26) u90 90) u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1560,(R Z5581 u117 117),Z1560,Z1560⟩,⟨(R Z2291 u76 76),Z6835,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3495,(R Z7755 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5114 u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1752 100),(R Z5862 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7049,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,(R Z5178 u84 84),Z921,Z921⟩,⟨Z1805,Z6026,Z1805,Z1805⟩,⟨(R u116 Z2646 116),Z7084,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z269,(R (R Z4190 u26 26) u90 90),Z269,Z269⟩,⟨(R Z1128 u94 94),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6410 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2908,(R Z7253 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),Z4459,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1373,Z1373⟩,⟨Z2206,Z6732,Z2206,Z2206⟩,⟨Z3321,Z7561,Z3321,Z3321⟩⟩,⟨⟨Z687,Z5023,Z687,Z687⟩,⟨(R Z1605 u127 127),(R Z5639 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2391 126),Z6890,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6118,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z7118 u28 28),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4278 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),(R (R Z5342 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2057 100),(R Z6494 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2953 121),(R Z7303 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4674,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5438,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2235,Z6755,Z2235,Z2235⟩,⟨Z3373,Z7626,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z5064 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5768,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6923,Z2434,Z2434⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,Z5266,Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z6202,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7167,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4301 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,(R (R Z5371 u26 26) u90 90),Z1206,Z1206⟩,⟨(R u57 Z2086 57),(R Z6566 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),(R Z7436 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4930,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1499 u125 125),Z5512,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2258 12),(R Z6789 u80 80),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3443,(R Z7737 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z782,(R (R (R Z5086 u26 26) u84 84) u90 90),Z782,Z782⟩,⟨Z1731,(R Z5810 u127 127),Z1731,Z1731⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6961 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3677⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨Z1975,(R Z6338 u80 80),Z1975,Z1975⟩,⟨Z2850,(R Z7217 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z364 71),Z4343,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),(R (R (R Z5389 u26 26) u90 90) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6654,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7483 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u109 Z632 109),Z4953,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1568,(R Z5607 u127 127),Z1568,Z1568⟩,⟨(R u109 Z2332 109),(R Z6843 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3503,(R Z7760 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z859,(R (R Z5123 u84 84) u117 117),Z859,Z859⟩,⟨Z1756,Z5958,Z1756,Z1756⟩,⟨(R u116 Z2590 116),Z7059,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R Z5187 u84 84) u117 117),Z935,Z935⟩,⟨(R u100 Z1848 100),Z6058,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2651,Z7088,Z2651,Z2651⟩⟩,⟨⟨Z288,Z4248,Z288,Z288⟩,⟨(R u7 Z1137 7),(R (R Z5327 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6426,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2920,Z7268,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z453 12),(R Z4539 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1381,(R (R (R Z5416 u26 26) u90 90) u127 127),Z1381,Z1381⟩,⟨Z2214,Z6736,Z2214,Z2214⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5037,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1614,(R Z5646 u127 127),Z1614,Z1614⟩,⟨Z2407,Z6894,Z2407,Z2407⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z5208,Z973,Z973⟩,⟨(R Z1893 u45 45),Z6138,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2735,(R Z7132 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4286 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5347 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2062 100),Z6510,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2961 121),Z7365,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z531,(R Z4730 u127 127),Z531,Z531⟩,⟨Z1447,(R Z5463 u127 127),Z1447,Z1447⟩,⟨Z2239,Z6760,Z2239,Z2239⟩,⟨Z3380,(R Z7688 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5072 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5773 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6927,Z2454,Z2454⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),Z5275,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,Z6218,Z1954,Z1954⟩,⟨Z2827,(R Z7189 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4305 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,(R (R Z5376 u26 26) u90 90),Z1217,Z1217⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6586,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3033 57),(R (R Z7444 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4938 u26 26) u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5519,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2271,(R Z6808 u28 28),Z2271,Z2271⟩,⟨Z3449,(R Z7743 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5101 u84 84) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1736 u36 36),Z5841,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2518 57),(R Z6995 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3692⟩⟩,⟨⟨⟨Z194,(R (R (R Z4127 u26 26) u84 84) u90 90),Z194,Z194⟩,⟨Z1105,(R (R Z5309 u117 117) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6358,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2874 u117 117),Z7223,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4366 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1279 121),(R (R Z5400 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z6678,Z2180,Z2180⟩,⟨(R Z3120 u128 128),(R Z7512 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u109 Z641 109),Z4959,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1574,(R Z5616 u127 127),Z1574,Z1574⟩,⟨(R (R u109 Z2342 109) u125 125),Z6852,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3510,(R Z7767 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z880,(R (R Z5144 u84 84) u117 117),Z880,Z880⟩,⟨Z1779,Z5974,Z1779,Z1779⟩,⟨Z2605,Z7064,Z2605,Z2605⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z5153 u84 84) u117 117),Z909,Z909⟩,⟨(R Z1790 u36 36),Z5994,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2634 u52 52),(R Z7073 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R Z5314 u26 26) u90 90),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z6378,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,Z7241,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z415 65),Z4425,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R Z5405 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2188,Z6715,Z2188,Z2188⟩,⟨Z3231,(R Z7524 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z654,Z4982,Z654,Z654⟩,⟨Z1584,Z5623,Z1584,Z1584⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6878,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5195 u26 26) u90 90),Z943,Z943⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6078,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2693 116),(R Z7097 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z293,(R (R Z4261 u26 26) u90 90),Z293,Z293⟩,⟨(R u7 Z1146 7),(R (R Z5334 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2033,Z6450,Z2033,Z2033⟩,⟨(R u57 Z2941 57),(R Z7293 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4602,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1390,Z5426,Z1390,Z1390⟩,⟨Z2222,Z6744,Z2222,Z2222⟩,⟨Z3341,(R Z7592 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),Z5045,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5720,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2423 u45 45),Z6900,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5221 u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u109 Z1908 109),Z6166,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7144,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4294 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R (R Z5363 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2071,(R Z6534 u28 28),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7401 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4914 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1485,Z5489,Z1485,Z1485⟩,⟨Z2245,(R Z6782 u80 80),Z2245,Z2245⟩,⟨Z3388,(R Z7694 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u65 Z1703 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6936 u28 28) u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5283,Z1077,Z1077⟩,⟨Z1965,(R Z6306 u80 80),Z1965,Z1965⟩,⟨Z2833,(R Z7197 u80 80),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4310 u26 26) u90 90) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5381 u26 26) u90 90) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),Z6614,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),(R (R Z7449 u28 28) u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,(R (R Z4945 u26 26) u90 90),Z620,Z620⟩,⟨Z1556,(R Z5577 u117 117),Z1556,Z1556⟩,⟨Z2280,Z6817,Z2280,Z2280⟩,⟨Z3475,(R Z7751 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z845 65),(R Z5110 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1749 100),(R Z5851 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2548 121),Z7042,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5162 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1794 100),Z6010,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2643 116),(R Z7078 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z247,(R Z4172 u84 84),Z247,Z247⟩,⟨(R Z1124 u94 94),(R (R Z5320 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z6398,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7249 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4445,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R (R Z5409 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2197,Z6726,Z2197,Z2197⟩,⟨Z3317,(R Z7530 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u30 Z669 30),Z4988,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1600,Z5635,Z1600,Z1600⟩,⟨(R u126 Z2386 126),Z6887,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R Z5201 u26 26) u90 90),Z961,Z961⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6102,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7102,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z297,(R (R Z4271 u26 26) u90 90),Z297,Z297⟩,⟨(R u71 Z1161 71),(R (R Z5338 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u36 36),Z6478,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2949 121),(R Z7299 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,(R Z4659 u117 117),Z493,Z493⟩,⟨Z1427,Z5434,Z1427,Z1427⟩,⟨Z2226,Z6751,Z2226,Z2226⟩,⟨Z3357,Z7614,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z5056 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5757 u117 117),Z1659,Z1659⟩,⟨(R u109 Z2428 109),Z6913,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z5238,Z1046,Z1046⟩,⟨Z1928,Z6190,Z1928,Z1928⟩,⟨(R u126 Z2813 126),Z7154,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1201,(R (R Z5368 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u100 Z2075 100),(R Z6550 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3020 57),(R Z7419 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4921 u26 26) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5505 u117 117) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2252 12),(R Z6786 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3437,Z7729,Z3437,Z3437⟩⟩,⟨⟨Z774,(R (R (R Z5083 u26 26) u84 84) u90 90),Z774,Z774⟩,⟨Z1718,(R Z5801 u127 127),Z1718,Z1718⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6941 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4059 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5302 u127 127),Z1082,Z1082⟩,⟨Z1972,(R Z6322 u80 80),Z1972,Z1972⟩,⟨Z2843,(R Z7205 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z344 7),Z4330,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1234 u84 84),(R (R (R Z5386 u26 26) u90 90) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2151,Z6638,Z2151,Z2151⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7464 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z628,(R (R Z4949 u26 26) u90 90),Z628,Z628⟩,⟨Z1562,(R (R Z5583 u117 117) u127 127),Z1562,Z1562⟩,⟨(R u109 Z2323 109),(R Z6839 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,(R Z7756 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z853 65),(R Z5118 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1753 100),(R Z5868 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7053 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R Z5182 u84 84) u127 127),Z924,Z924⟩,⟨Z1817,Z6030,Z1817,Z1817⟩,⟨(R u116 Z2647 116),(R Z7085 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z270,(R (R Z4191 u26 26) u90 90),Z270,Z270⟩,⟨Z1129,(R (R Z5324 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6414,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2910 116),(R Z7254 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1375,Z1375⟩,⟨Z2207,(R Z6733 u80 80),Z2207,Z2207⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z696,Z5024,Z696,Z696⟩,⟨Z1606,Z5640,Z1606,Z1606⟩,⟨(R u126 Z2393 126),(R Z6891 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R Z5205 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6126,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7124,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4279 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5343 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z6498,Z2058,Z2058⟩,⟨(R u121 Z2955 121),(R Z7322 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4689 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5439 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2236,Z6756,Z2236,Z2236⟩,⟨Z3375,Z7627,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z5066 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),Z5769,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u109 Z2438 109),Z6924,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R Z5267 u127 127),Z1054,Z1054⟩,⟨(R (R Z1948 u46 46) u54 54),Z6206,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2821 u117 117),Z7169,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4302 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1207,Z1207⟩,⟨(R u57 Z2091 57),Z6570,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3030 57),(R Z7437 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4931,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5514,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u12 Z2261 12),(R Z6796 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3445,(R Z7738 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z811,Z811⟩,⟨Z1732,(R Z5812 u117 117),Z1732,Z1732⟩,⟨Z2507,Z6967,Z2507,Z2507⟩,Z3689⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4114,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u30 Z1093 30),(R Z5306 u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1976,(R Z6346 u80 80),Z1976,Z1976⟩,⟨Z2851,Z7219,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z366 71),Z4346,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R (R Z5397 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6658,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),(R Z7491 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u109 Z635 109),Z4955,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1569,Z5608,Z1569,Z1569⟩,⟨(R u109 Z2334 109),(R Z6844 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3505,(R Z7762 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z864,(R (R Z5126 u84 84) u127 127),Z864,Z864⟩,⟨Z1758,Z5962,Z1758,Z1758⟩,⟨(R u116 Z2598 116),Z7060,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R (R Z5191 u84 84) u127 127),Z938,Z938⟩,⟨(R u100 Z1849 100),(R Z6062 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2656,Z7090,Z2656,Z2656⟩⟩,⟨⟨Z289,(R (R Z4254 u26 26) u90 90),Z289,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5329 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6430,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2923 116),Z7275,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z473,(R Z4551 u127 127),Z473,Z473⟩,⟨Z1384,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1384,Z1384⟩,⟨Z2217,Z6737,Z2217,Z2217⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z703 u94 94),Z5039,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u30 Z1620 30),Z5650,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2408,Z6895,Z2408,Z2408⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,Z5217,Z976,Z976⟩,⟨Z1894,Z6142,Z1894,Z1894⟩,⟨Z2738,(R Z7133 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4287 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2067 100),Z6514,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2962 121),Z7367,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,(R (R (R Z4905 u26 26) u84 84) u90 90),Z535,Z535⟩,⟨(R u30 Z1449 30),Z5474,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2240,Z6761,Z2240,Z2240⟩,⟨Z3382,(R Z7690 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5779 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6928,Z2459,Z2459⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R Z5276 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1956,Z6222,Z1956,Z1956⟩,⟨Z2828,(R Z7191 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4306 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z5377 u26 26) u90 90),Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z6590,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R (R Z7445 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4939 u26 26) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5546,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u100 Z2273 100),Z6811,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3452,(R Z7744 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z823 1),(R Z5102 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1739 100),(R Z5842 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2535 121),(R Z6996 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4137 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,Z5310,Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R Z6362 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7224,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4379,Z387,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5401 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,Z6686,Z2183,Z2183⟩,⟨(R u126 Z3204 126),Z7515,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u109 Z644 109),Z4960,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1579,Z5618,Z1579,Z1579⟩,⟨(R (R u109 Z2344 109) u125 125),Z6865,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3512,Z7808,Z3512,Z3512⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5147 u84 84) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1782,Z5978,Z1782,Z1782⟩,⟨Z2611,(R Z7068 u80 80),Z2611,Z2611⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5155 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1791,Z5998,Z1791,Z1791⟩,⟨(R Z2635 u52 52),(R Z7074 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5316 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z6382,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7243,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4427,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z5406 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,(R Z6716 u80 80),Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7526 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4984,Z657,Z657⟩,⟨Z1585,(R Z5624 u127 127),Z1585,Z1585⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6884,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,(R (R Z5197 u26 26) u90 90),Z954,Z954⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6082,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2694 116),Z7098,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z294,(R (R Z4262 u26 26) u90 90),Z294,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z6462,Z2038,Z2038⟩,⟨(R u57 Z2945 57),(R Z7294 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4614,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1391,Z5428,Z1391,Z1391⟩,⟨Z2223,Z6748,Z2223,Z2223⟩,⟨Z3351,(R Z7593 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z5046 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5742 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2425 u45 45),Z6904,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5230,Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R Z6174 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2745 u61 61),Z7146,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4295 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1195,(R (R Z5364 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2072,(R Z6538 u28 28),Z2072,Z2072⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7407 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4917 u84 84) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1487,(R Z5493 u127 127),Z1487,Z1487⟩,⟨(R u12 Z2246 12),(R (R Z6783 u28 28) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1704 65),Z5786,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6937 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1078 30),Z5292,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1966,(R (R Z6310 u28 28) u80 80),Z1966,Z1966⟩,⟨Z2834,(R Z7198 u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4311 u26 26) u90 90) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1230 u84 84),(R (R Z5383 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6618,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3059 121),(R (R Z7450 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4946 u26 26) u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1557,Z5578,Z1557,Z1557⟩,⟨(R u100 Z2282 100),(R Z6829 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3489,(R Z7753 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5111 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1750 100),(R Z5858 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2556 u117 117),(R Z7043 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5163 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1796 100),Z6014,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2644 116),Z7082,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z267,(R (R Z4176 u84 84) u117 117),Z267,Z267⟩,⟨(R Z1126 u94 94),(R (R Z5321 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),Z6402,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2905 116),(R Z7250 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4450,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R (R Z5410 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2198,Z6727,Z2198,Z2198⟩,⟨Z3318,Z7548,Z3318,Z3318⟩⟩,⟨⟨(R Z674 u46 46),(R Z4990 u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1603 u127 127),Z5636,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2388 126),Z6888,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z5202 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6110 u80 80),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7103,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4274 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u36 36),Z6482,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2951 121),(R Z7300 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4663,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5436,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2233,Z6753,Z2233,Z2233⟩,⟨Z3359,Z7619,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z5758,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2429 109),Z6918,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,Z5240,Z1049,Z1049⟩,⟨Z1931,(R Z6194 u28 28),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z7158,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1203,Z1203⟩,⟨Z2080,(R Z6554 u28 28),Z2080,Z2080⟩,⟨(R u57 Z3021 57),(R Z7422 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4926,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5507 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2254,(R Z6787 u80 80),Z2254,Z2254⟩,⟨Z3439,(R Z7734 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z776 12),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1720,Z5805,Z1720,Z1720⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6942 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4060 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5303 u117 117),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1973,(R Z6330 u80 80),Z1973,Z1973⟩,⟨Z2848,Z7211,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),Z4334,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z5387 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z6642,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7470 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4950 u26 26) u90 90),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1563,(R Z5585 u127 127),Z1563,Z1563⟩,⟨(R u109 Z2325 109),(R Z6840 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,(R Z7758 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z854 65),(R Z5120 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1754 100),(R (R Z5870 u117 117) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7054,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5183 u84 84) u117 117),Z926,Z926⟩,⟨(R u100 Z1846 100),(R Z6042 u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2648 116),Z7086,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z271,(R (R Z4192 u26 26) u90 90),Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R Z5325 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6418,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2911 116),(R Z7256 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z436,(R Z4466 u127 127),Z436,Z436⟩,⟨Z1376,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1376,Z1376⟩,⟨Z2210,Z6734,Z2210,Z2210⟩,⟨Z3325,(R Z7578 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5027,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u30 Z1608 30),(R Z5642 u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 Z2394 126),Z6892,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨Z969,(R (R Z5206 u26 26) u90 90),Z969,Z969⟩,⟨(R u100 Z1866 100),(R Z6130 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z7128 u28 28),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4280 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z5345 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,Z6502,Z2059,Z2059⟩,⟨(R u121 Z2956 121),Z7338,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4711 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5440,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2237,Z6757,Z2237,Z2237⟩,⟨Z3376,Z7629,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),(R Z5068 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5771,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2440 109),Z6925,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1060,Z5268,Z1060,Z1060⟩,⟨(R (R Z1949 u46 46) u54 54),Z6210,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,Z7175,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4303 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R (R Z5373 u26 26) u90 90),Z1210,Z1210⟩,⟨(R u57 Z2093 57),Z6574,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),(R Z7439 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z557 12),Z4935,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5515,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2269,Z6799,Z2269,Z2269⟩,⟨Z3446,(R Z7740 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R Z5088 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),(R (R Z5813 u117 117) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2509 57),Z6987,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4125 u26 26) u84 84) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1099 u54 54),(R Z5307 u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨(R (R Z2872 u117 117) u127 127),Z7220,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4355 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R (R Z5398 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6670,Z2171,Z2171⟩,⟨Z3107,Z7494,Z3107,Z3107⟩⟩,⟨⟨Z637,Z4956,Z637,Z637⟩,⟨Z1571,Z5610,Z1571,Z1571⟩,⟨(R u109 Z2336 109),(R Z6845 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3506,(R Z7763 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z868,(R Z5141 u84 84),Z868,Z868⟩,⟨Z1763,Z5966,Z1763,Z1763⟩,⟨(R u116 Z2599 116),Z7061,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R Z5192 u84 84) u127 127),Z940,Z940⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6066,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2657,Z7091,Z2657,Z2657⟩⟩,⟨⟨Z290,(R (R Z4258 u26 26) u90 90),Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R Z5330 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6434,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2928 u128 128),Z7283,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z484,Z4554,Z484,Z484⟩,⟨Z1387,Z5422,Z1387,Z1387⟩,⟨Z2219,(R Z6738 u28 28),Z2219,Z2219⟩,⟨Z3335,(R Z7589 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5041 u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5651 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2409,Z6896,Z2409,Z2409⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R Z5218 u117 117),Z982,Z982⟩,⟨(R Z1897 u45 45),Z6150,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7134 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4288 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,(R (R Z5349 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u100 Z2068 100),Z6518,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2963 121),Z7383,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z538,(R Z4908 u84 84),Z538,Z538⟩,⟨(R u30 Z1455 30),Z5476,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2241,(R Z6764 u80 80),Z2241,Z2241⟩,⟨Z3384,(R Z7691 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5780,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,(R Z6932 u80 80),Z2461,Z2461⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),Z5278,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1957,Z6230,Z1957,Z1957⟩,⟨Z2829,(R (R Z7192 u28 28) u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4307 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z6602,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R (R Z7446 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4941 u26 26) u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5558 u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2274,Z6813,Z2274,Z2274⟩,⟨Z3454,(R Z7745 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z828 1),(R Z5104 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1740 100),Z5844,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2541 121),(R Z7038 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4138 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5311 u127 127),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z6366,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2876 u127 127),Z7234,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4397,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1341,Z1341⟩,⟨Z2185,Z6690,Z2185,Z2185⟩,⟨(R u126 Z3205 126),Z7517,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z646,Z4961,Z646,Z646⟩,⟨Z1580,Z5619,Z1580,Z1580⟩,⟨(R (R u109 Z2345 109) u125 125),Z6866,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3515,Z7823,Z3515,Z3515⟩⟩,⟨⟨Z887,(R Z5148 u84 84),Z887,Z887⟩,⟨(R Z1787 u36 36),Z5982,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2613,(R Z7069 u80 80),Z2613,Z2613⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5156 u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1792 100),Z6002,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u116 Z2640 116),(R Z7075 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R Z5317 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z6386,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7244,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4434,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5407 u26 26) u90 90) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2194,Z6718,Z2194,Z2194⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7527 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨Z1590,Z5632,Z1590,Z1590⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6885,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R Z5198 u26 26) u90 90),Z956,Z956⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6090,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7099,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z295,(R (R Z4263 u26 26) u90 90),Z295,Z295⟩,⟨(R u7 Z1149 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z6466,Z2044,Z2044⟩,⟨(R u57 Z2946 57),(R (R Z7297 u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4618 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1392,Z5429,Z1392,Z1392⟩,⟨Z2224,(R Z6749 u80 80),Z2224,Z2224⟩,⟨Z3352,(R Z7594 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z5052 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5746 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2426,Z6906,Z2426,Z2426⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5231 u117 117),Z1032,Z1032⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨(R u126 Z2809 126),Z7147,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4296 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,(R (R Z5366 u26 26) u90 90),Z1197,Z1197⟩,⟨(R u100 Z2073 100),(R Z6542 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3018,(R Z7412 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z545,(R Z4919 u84 84),Z545,Z545⟩,⟨Z1490,(R Z5498 u127 127),Z1490,Z1490⟩,⟨Z2248,(R Z6784 u80 80),Z2248,Z2248⟩,⟨Z3425,Z7717,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1706,(R Z5787 u127 127),Z1706,Z1706⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6938 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3911 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5296,Z1079,Z1079⟩,⟨Z1968,(R Z6314 u80 80),Z1968,Z1968⟩,⟨Z2836,Z7202,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4312 u26 26) u90 90) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),(R (R Z5384 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6626,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z3060 121),(R (R Z7452 u28 28) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4947 u26 26) u90 90),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1559,(R Z5580 u127 127),Z1559,Z1559⟩,⟨(R u100 Z2285 100),Z6832,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3491,(R Z7754 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z849 65),(R Z5112 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1751 100),Z5860,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2560,Z7048,Z2560,Z2560⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5176 u84 84),Z917,Z917⟩,⟨(R u100 Z1799 100),Z6018,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2645 116),Z7083,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z268,(R (R Z4189 u26 26) u90 90),Z268,Z268⟩,⟨(R Z1127 u94 94),(R (R Z5322 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),Z6406,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2907,(R Z7252 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),(R Z4455 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1372,Z1372⟩,⟨Z2200,Z6731,Z2200,Z2200⟩,⟨Z3319,Z7557,Z3319,Z3319⟩⟩,⟨⟨Z683,Z5007,Z683,Z683⟩,⟨(R Z1604 u127 127),(R Z5637 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2390 126),Z6889,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z5203 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1862 100),Z6114,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2703 116),Z7106,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4275 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R (R Z5341 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u36 36),Z6490,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2952 121),(R Z7302 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4671 u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5437,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2234,(R Z6754 u28 28),Z2234,Z2234⟩,⟨Z3372,Z7623,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z5059 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z5760 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2431 109),Z6919,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1050,Z5242,Z1050,Z1050⟩,⟨Z1937,Z6198,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z7163,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,(R (R Z5370 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2083,(R Z6558 u28 28),Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R (R Z7434 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4927,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5508 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2255 12),(R Z6788 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3441,(R Z7736 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1729,(R Z5806 u127 127),Z1729,Z1729⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6949 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1087 30),Z5304,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1974,(R Z6334 u80 80),Z1974,Z1974⟩,⟨Z2849,Z7216,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R Z5388 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6650,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7471 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z631,(R (R (R Z4951 u26 26) u90 90) u127 127),Z631,Z631⟩,⟨Z1566,(R Z5586 u127 127),Z1566,Z1566⟩,⟨(R u109 Z2330 109),(R Z6841 u28 28),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3501,(R Z7759 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z856 65),(R Z5122 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z5954,Z1755,Z1755⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7055,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R Z5184 u84 84),Z932,Z932⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6050,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2649 116),Z7087,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z287,Z4246,Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6422,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2917 116),Z7261,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z440,(R Z4467 u127 127),Z440,Z440⟩,⟨Z1379,(R (R Z5415 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2212,Z6735,Z2212,Z2212⟩,⟨Z3326,Z7581,Z3326,Z3326⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5036,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u30 Z1609 30),Z5644,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R (R (R Z5207 u26 26) u90 90) u127 127),Z971,Z971⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7130 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4285 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5346 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2061 100),Z6506,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2957 121),(R Z7357 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R Z4727 u127 127),Z519,Z519⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5441,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2238,Z6759,Z2238,Z2238⟩,⟨Z3378,(R Z7648 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),(R Z5071 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u127 127),Z6926,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z5270,Z1070,Z1070⟩,⟨Z1951,Z6214,Z1951,Z1951⟩,⟨Z2826,(R Z7188 u80 80),Z2826,Z2826⟩⟩,⟨⟨Z334,(R (R Z4304 u26 26) u90 90),Z334,Z334⟩,⟨Z1212,(R (R Z5375 u26 26) u90 90),Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z6582,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R Z7440 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4937 u26 26) u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5516,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u100 Z2270 100),Z6802,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3447,(R Z7742 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R Z5089 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),Z5814,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2512 57),(R Z6993 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R Z5308 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z6354,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7222,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4358,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6674,Z2177,Z2177⟩,⟨(R u116 Z3117 116),Z7497,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u109 Z638 109),Z4957,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1572,Z5615,Z1572,Z1572⟩,⟨(R u109 Z2339 109),(R Z6847 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3509,(R Z7765 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z877,(R Z5142 u84 84),Z877,Z877⟩,⟨Z1765,(R Z5970 u80 80),Z1765,Z1765⟩,⟨(R u116 Z2602 116),Z7063,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3805,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z5193 u26 26) u90 90),Z941,Z941⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6070,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2658,Z7094,Z2658,Z2658⟩⟩,⟨⟨Z291,(R (R Z4259 u26 26) u90 90),Z291,Z291⟩,⟨(R u7 Z1143 7),(R (R Z5331 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,Z6438,Z2024,Z2024⟩,⟨(R u57 Z2939 57),Z7287,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4570,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1388,Z5424,Z1388,Z1388⟩,⟨Z2220,Z6739,Z2220,Z2220⟩,⟨Z3337,(R Z7590 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z705,(R Z5043 u117 117),Z705,Z705⟩,⟨Z1637,(R Z5652 u127 127),Z1637,Z1637⟩,⟨Z2411,Z6897,Z2411,Z2411⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5219,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u109 Z1899 109),Z6154,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7136 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4290 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5350 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u100 Z2069 100),Z6522,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7398 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4910 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1458,(R Z5480 u127 127),Z1458,Z1458⟩,⟨Z2242,(R Z6779 u80 80),Z2242,Z2242⟩,⟨Z3385,(R Z7692 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5782 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,(R Z6933 u80 80),Z2463,Z2463⟩,Z3651⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨(R Z1075 u117 117),Z5279,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1960,(R Z6294 u80 80),Z1960,Z1960⟩,⟨Z2830,(R Z7193 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4308 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,(R (R Z5379 u26 26) u90 90),Z1224,Z1224⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6606,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3047 121),(R (R Z7447 u28 28) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4942 u26 26) u90 90),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1553,(R Z5571 u127 127),Z1553,Z1553⟩,⟨(R u100 Z2276 100),Z6814,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3469,(R Z7747 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z840 65),(R Z5105 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1741 100),(R Z5846 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2542 121),Z7039,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4145 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5312 u127 127),Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z6370,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7238 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4411,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5403 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2186,Z6698,Z2186,Z2186⟩,⟨(R u126 Z3207 126),Z7518,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R Z4962 u117 117),Z652,Z652⟩,⟨Z1581,Z5620,Z1581,Z1581⟩,⟨(R (R u109 Z2346 109) u125 125),Z6870,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3517⟩,⟨⟨(R Z889 u26 26),(R Z5150 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1788 u36 36),Z5986,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2629,(R Z7071 u80 80),Z2629,Z2629⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36476 ok36476)
