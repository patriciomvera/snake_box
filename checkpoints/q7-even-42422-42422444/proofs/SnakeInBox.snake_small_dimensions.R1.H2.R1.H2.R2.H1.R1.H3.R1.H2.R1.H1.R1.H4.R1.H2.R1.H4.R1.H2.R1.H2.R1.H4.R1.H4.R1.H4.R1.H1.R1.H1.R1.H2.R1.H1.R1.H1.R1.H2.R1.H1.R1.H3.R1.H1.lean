import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24018 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8412580091001303466042) (lf 286725) (lf 286725)) (node (lf 1080969475564863632) (lf 972852292208951304) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1540295949652901910) (lf 3244303)) (node (node (lf 5436219409) (lf 8855446078252865290324) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405487) (lf 882787995705966614) (lf 106115691405487) (lf 106115691405487)) (lf 14966964382) (lf 3490145)) (node (node (lf 10537312397) (lf 1130488178931875862) (lf 10537312397) (lf 10537312397)) (node (lf 8412670170696942895236) (lf 108863999836230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449894987) (lf 8265060165114212745244)) (node (node (lf 3959791659) (lf 1130512371275055172) (lf 3959791659) (lf 3959791659)) (lf 112713566560397) (lf 1728691) (lf 126458870415456))) (node (node (node (lf 9463472261) (lf 136351925076026) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680295) (lf 882806691430170636) (lf 34638307680295) (lf 34638307680295)) (lf 5973385289) (lf 3178801)) (node (node (lf 14161207443) (lf 9150666049822886068324) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389105) (lf 855785095410728998) (lf 106115691389105) (lf 106115691389105)) (lf 15504007363) (lf 3375481)) (node (node (lf 12819095707) (lf 1130507970409906202) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 7305793463174249873470) (lf 44535120453701) (lf 44535120453701)) (lf 7315497005) (lf 105564659515436)) (node (node (lf 130304007577771) (lf 138004682096720) (lf 130304007577771) (lf 130304007577771)) (lf 5302214727) (lf 2039929) (lf 7084387488397454164012))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 855785094202769428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6376104011) (lf 3195205)) (node (node (lf 100615985488019) (lf 1130496974085505032) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624729795) (lf 101166479114282) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 3383707)) (node (node (lf 123158188490896) (lf 1130534359494672422) (lf 123158188490896) (lf 123158188490896)) (node (lf 57730333810761) (lf 909834883848290372) (lf 57730333810761) (lf 57730333810761)) (lf 131957436235950) (lf 131953610063926)) (node (node (lf 4228243495) (lf 7969741112153366380552) (lf 4228243495) (lf 4228243495)) (lf 62128917192777) (lf 2105595) (lf 8265096202707324796972))) (node (node (node (lf 385055) (lf 126457259802696) (lf 385055) (lf 385055)) (node (lf 1126004372998078634) (lf 828753600967917590) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 6241820701) (lf 3391829)) (node (node (lf 10404224882845128286226) (lf 138001058463756) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 117111747289283) (lf 972874283515314224) (lf 117111747289283) (lf 117111747289283)) (lf 1071983720075411622) (lf 8412535038512355262492)) (node (node (lf 1417349) (lf 138000521297968) (lf 1417349) (lf 1417349)) (node (lf 630859) (lf 130849266532432) (lf 630859) (lf 630859)) (lf 1153054011731837104) (lf 125357748158536)) (node (node (lf 11216124826914795126800) (lf 7305766411889671651336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 121510330785989) (lf 3252619) (lf 8265006136212335362102)))) (node (node (node (node (lf 1204357) (lf 8486403096093294919738) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 972852293282758664) (lf 1466531) (lf 1466531)) (lf 8120901717) (lf 3490073)) (node (node (lf 1187977) (lf 126458065109076) (lf 1187977) (lf 1187977)) (node (lf 105015911309487) (lf 972859988790345750) (lf 105015911309487) (lf 105015911309487)) (lf 1585320401323098192) (lf 3457381)) (node (node (lf 1302559) (lf 138001058545686) (lf 1302559) (lf 1302559)) (node (lf 6912811079) (lf 111063023091786) (lf 6912811079) (lf 6912811079)) (lf 1630363545496207434) (lf 8265096193911231774748)) (node (node (lf 102815948431523) (lf 1130534361507938372) (lf 102815948431523) (lf 102815948431523)) (lf 130305886822541) (lf 958549) (lf 131956697071716))) (node (node (node (lf 10000375941) (lf 109964048269376) (lf 10000375941) (lf 10000375941)) (node (lf 65425170161687) (lf 999900281742016524) (lf 65425170161687) (lf 65425170161687)) (lf 8120967257) (lf 3359031)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (node (lf 12953526449) (lf 101166210482214) (lf 12953526449) (lf 12953526449)) (lf 107598678076773038304280644) (lf 3473785)) (node (node (lf 14966841503) (lf 137999044706330) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 7969885257028256448574) (lf 48933703852103) (lf 48933703852103)) (lf 15906676941) (lf 125355869110316)) (node (node (lf 15906250925) (lf 138004682096744) (lf 15906250925) (lf 15906250925)) (lf 7449731143) (lf 1693419988130267224) (lf 102266124582956))) (node (node (node (lf 9887797121270329483268) (lf 8265096218100487585864) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16711622839) (lf 8781505944386189901844) (lf 16711622839) (lf 16711622839)) (lf 190221820592202) (lf 3162439)) (node (node (lf 100066162565266) (lf 1130512367248523272) (lf 100066162565266) (lf 100066162565266)) (node (lf 15235375299) (lf 972870984980430890) (lf 15235375299) (lf 15235375299)) (lf 65428391780391) (lf 105563585773596)) (node (node (lf 1368227) (lf 1130512369530224682) (lf 1368227) (lf 1368227)) (node (lf 119310502125765) (lf 1071964470836527172) (lf 119310502125765) (lf 119310502125765)) (lf 1974385) (lf 125356808634426)) (node (node (lf 11879702695) (lf 828759097586614280) (lf 11879702695) (lf 11879702695)) (lf 101553901350691461298454544) (lf 2105565) (lf 8855446056262632734764))) (node (node (node (lf 1433745) (lf 8265096220299510841420) (lf 1433745) (lf 1433745)) (node (lf 4362575931) (lf 855785094336987158) (lf 4362575931) (lf 4362575931)) (lf 15101304989) (lf 3539285)) (node (node (lf 86871888846994) (lf 1130534357749841932) (lf 86871888846994) (lf 86871888846994)) (node (lf 125907840344261) (lf 891817192172601406) (lf 125907840344261) (lf 125907840344261)) (lf 62129454243941) (lf 7822257242551085383708)) (node (node (lf 125355869618308) (lf 138002266783818) (lf 125355869618308) (lf 125355869618308)) (lf 113263389532354) (lf 140753663525040) (lf 1638472)) (node (node (lf 106114751783085) (lf 8781505937789120135176) (lf 106114751783085) (lf 106114751783085)) (lf 119311307415701) (lf 3514795) (lf 112162400469046)))) (node (node (node (node (lf 1597587) (lf 8265096210403906191418) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 7231790286609372577804) (lf 12282388627) (lf 12282388627)) (lf 794713) (lf 3440925)) (node (node (lf 1812111379) (lf 8855464099248444571744) (lf 1812111379) (lf 1812111379)) (node (lf 864796144299262110) (lf 828753601236353050) (lf 864796144299262110) (lf 864796144299262110)) (lf 1153045214564942040) (lf 3285391)) (node (node (lf 4228112407) (lf 1130514567211335702) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 118759604551760) (lf 127007486189767) (lf 127007486189767)) (lf 893029) (lf 8855446047466539712540)) (node (node (lf 102266259726498) (lf 138001997692998) (lf 102266259726498) (lf 102266259726498)) (lf 1062970472097464460) (lf 8121147447) (lf 136354877866086))) (node (node (node (lf 13221666949) (lf 8265096213702441074752) (lf 13221666949) (lf 13221666949)) (node (lf 135802505339063) (lf 76972793921548) (lf 135802505339063) (lf 135802505339063)) (lf 136903762026697) (lf 3277119)) (node (node (lf 14295408787) (lf 138001460928574) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 1071957877524906022) (lf 1597507) (lf 1597507)) (lf 13134604257418583777348) (lf 3219847)) (node (node (lf 12953297041) (lf 1130500274633703462) (lf 12953297041) (lf 12953297041)) (node (lf 48933166964745) (lf 1071961172301447230) (lf 48933166964745) (lf 48933166964745)) (lf 1957999) (lf 1409068)) (node (node (lf 1433647) (lf 828743704423596040) (lf 1433647) (lf 1433647)) (lf 16040714443) (lf 140754200477912) (lf 8265042159511796252716))) (node (node (node (lf 112711552835717) (lf 9150593976835685220424) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638710399003) (lf 7969885233938512265236) (lf 34638710399003) (lf 34638710399003)) (lf 794717) (lf 3342663)) (node (node (lf 5972860937) (lf 1130525561388253192) (lf 5972860937) (lf 5972860937)) (node (lf 55530505183301) (lf 972878686393663536) (lf 55530505183301) (lf 55530505183301)) (lf 131407143526567) (lf 123155772080156)) (node (node (lf 11476983971) (lf 138000118644778) (lf 11476983971) (lf 11476983971)) (node (lf 118760746303684) (lf 8191327255104513048646) (lf 118760746303684) (lf 118760746303684)) (lf 62129856716849) (lf 125357211287616)) (node (node (lf 12819226795) (lf 891813890416492552) (lf 12819226795) (lf 12819226795)) (lf 1744981) (lf 17249018081) (lf 8855473077860397006892))) (node (node (node (lf 1695919) (lf 8855446073854818779212) (lf 1695919) (lf 1695919)) (node (lf 4362575901) (lf 999900282413105174) (lf 4362575901) (lf 4362575901)) (lf 1008927826794610844) (lf 3359067)) (node (node (lf 1286173) (lf 1130500273425743892) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 999903583229689918) (lf 125907571875973) (lf 125907571875973)) (lf 62129454243913) (lf 7379562406379015110684)) (node (node (lf 10847144912193109418018) (lf 16845832296) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1679437) (lf 2023651) (lf 131955086458956)) (node (node (lf 132504104607917) (lf 7969876220142187741192) (lf 132504104607917) (lf 132504104607917)) (lf 972894631594852500) (lf 3293449) (lf 8486511180285328752694)))) (node (node (node (node (lf 1409359877) (lf 125356808634426) (lf 1409359877) (lf 1409359877)) (node (lf 1466517) (lf 7453160222693544607756) (lf 1466517) (lf 1466517)) (lf 53332287332425) (lf 3195179)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (node (lf 35738356260913) (lf 8191210137324945391642) (lf 35738356260913) (lf 35738356260913)) (lf 843875) (lf 3482023)) (node (node (lf 1302679) (lf 1130494776270176282) (lf 1302679) (lf 1302679)) (node (lf 126457260597442) (lf 118759604682840) (lf 126457260597442) (lf 126457260597442)) (lf 7584194637) (lf 126454307012636)) (node (node (lf 59926672416811) (lf 138002266128458) (lf 59926672416811) (lf 59926672416811)) (lf 5436465227) (lf 16712130791) (lf 2031736))) (node (node (node (lf 110510650499205) (lf 123158187999296) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015642742935) (lf 7010438369321756573716) (lf 105015642742935) (lf 105015642742935)) (lf 136354476007636) (lf 3440961)) (node (node (lf 14295408773) (lf 1130484879457419272) (lf 14295408773) (lf 14295408773)) (node (lf 13356277955) (lf 828759099868315690) (lf 13356277955) (lf 13356277955)) (lf 129757741859012) (lf 3441021)) (node (node (lf 105563720745104) (lf 1130512369261789222) (lf 105563720745104) (lf 105563720745104)) (node (lf 44535120437257) (lf 891820483728162884) (lf 44535120437257) (lf 44535120437257)) (lf 13503521126143398363182) (lf 116560447045686)) (node (node (lf 7449485359) (lf 7969669054559328321544) (lf 7449485359) (lf 7449485359)) (lf 1071978770998051014) (lf 140754200232120) (lf 8265060173910305767468))) (node (node (node (lf 918828891648401540) (lf 9150611991234194735176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 32439015923739) (lf 8781650059574266019860) (lf 32439015923739) (lf 32439015923739)) (lf 6510321749) (lf 3211601)) (node (node (lf 1269787) (lf 1130488178260787212) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 8781505959779352690736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407143297191) (lf 6862963500321660567580)) (node (node (lf 15235113123) (lf 1130512369932877872) (lf 15235113123) (lf 15235113123)) (node (lf 118760746303624) (lf 972888577166475338) (lf 118760746303624) (lf 118760746303624)) (lf 13577312604388730732592) (lf 1572928)) (node (node (lf 16040583343) (lf 999900281473581064) (lf 16040583343) (lf 16040583343)) (lf 102762974726248130400518164) (lf 17248821441) (lf 7527109351664846848054))) (node (node (node (lf 3288473613) (lf 131955086458956) (lf 3288473613) (lf 3288473613)) (node (lf 11732417495893935505438) (lf 7969849206241004863510) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 123160269275294) (lf 3490139)) (node (node (lf 10537361549) (lf 1130514567077117972) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182341) (lf 107764488208452) (lf 125908377182341) (lf 125908377182341)) (lf 66527500738633) (lf 7527172387765978988572)) (node (node (lf 126455515504802) (lf 1130514569895690302) (lf 126455515504802) (lf 126455515504802)) (lf 44535388872717) (lf 2056403) (lf 126458065109076)) (node (node (lf 1080969475564880044) (lf 8191246156226359771144) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 5973270551) (lf 3244301) (lf 131953610063926))))) (node (node (node (node (node (lf 548869) (lf 8855301948771138011194) (lf 548869) (lf 548869)) (node (lf 3959873587) (lf 999873890375827464) (lf 3959873587) (lf 3959873587)) (lf 1777753) (lf 3260687)) (node (node (lf 9731940489) (lf 9150593983432754987092) (lf 9731940489) (lf 9731940489)) (node (lf 106115691405471) (lf 7969876227838769135638) (lf 106115691405471) (lf 106115691405471)) (lf 1843297) (lf 3514795)) (node (node (lf 14832345237) (lf 1130494776001740822) (lf 14832345237) (lf 14832345237)) (node (lf 8412670172895966150788) (lf 999907981276201030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449894955) (lf 8412634117704157593628)) (node (node (lf 3959808043) (lf 138001863278660) (lf 3959808043) (lf 3959808043)) (lf 121509793849485) (lf 1126035161941164210) (lf 131956428636256))) (node (node (node (lf 10000343173) (lf 7822320312737077985344) (lf 10000343173) (lf 10000343173)) (node (lf 34638307680279) (lf 909828289194442764) (lf 34638307680279) (lf 34638307680279)) (lf 8120901717) (lf 3211569)) (node (node (lf 12013756563) (lf 131956697071716) (lf 12013756563) (lf 12013756563)) (node (lf 12953575609) (lf 882806693175001126) (lf 12953575609) (lf 12953575609)) (lf 15504007331) (lf 3408249)) (node (node (lf 14966579355) (lf 1130511268944838682) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 882809985938522174) (lf 48933166964805) (lf 48933166964805)) (lf 16175177957) (lf 109962706092076)) (node (node (lf 11611234445) (lf 1130525566756962392) (lf 11611234445) (lf 11611234445)) (lf 6375989323) (lf 13872496543863466164312) (lf 8412553061706957799468))) (node (node (node (lf 42334217805837) (lf 7822338331533634011208) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 972878684514615316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6376103963) (lf 3227973)) (node (node (lf 100066162565266) (lf 1130500272620437512) (lf 100066162565266) (lf 100066162565266)) (node (lf 14161600707) (lf 7453340383171314171946) (lf 14161600707) (lf 14161600707)) (lf 61029808365639) (lf 94568469331996)) (node (node (lf 1335331) (lf 1130500274902138922) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 972885277557784644) (lf 48933703852041) (lf 48933703852041)) (lf 131957436039342) (lf 136351656640566)) (node (node (lf 7449468967) (lf 6494019600652427411464) (lf 7449468967) (lf 7449468967)) (lf 101553310987325458780586000) (lf 2056429) (lf 8412670155297269645356))) (node (node (node (lf 647199) (lf 9150666034429723279432) (lf 647199) (lf 647199)) (node (lf 1126004372998078618) (lf 7453250300183650320406) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6241755165) (lf 3424597)) (node (node (lf 87421711769747) (lf 1130514566540247052) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840311491) (lf 8781623053369664536624) (lf 125907840311491) (lf 125907840311491)) (lf 1108012517094375590) (lf 100066027552796)) (node (node (lf 1876141) (lf 1130534360165761072) (lf 1876141) (lf 1876141)) (node (lf 614467) (lf 999917871512141912) (lf 614467) (lf 614467)) (lf 132507124990128) (lf 126457259802696)) (node (node (lf 91882494649641645491191824) (lf 855758701360300040) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 117112149942421) (lf 3318163) (lf 9150485880549023481910)))) (node (node (node (node (lf 1335429) (lf 109963645616186) (lf 1335429) (lf 1335429)) (node (lf 1466515) (lf 999873891047030792) (lf 1466515) (lf 1466515)) (lf 729173) (lf 3522841)) (node (node (lf 11879456905) (lf 9150666041026793046100) (lf 11879456905) (lf 11879456905)) (node (lf 105015911309471) (lf 82470352060438) (lf 105015911309471) (lf 105015911309471)) (lf 15101321433) (lf 3506533)) (node (node (lf 2080595991) (lf 1130507970141470742) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347394) (lf 972888582535184458) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1630362445313294378) (lf 8412670146501176623132)) (node (node (lf 95669055742114) (lf 1130514570432561222) (lf 95669055742114) (lf 95669055742114)) (lf 1062970472097464516) (lf 2023543) (lf 136354743648356))) (node (node (node (lf 1155205) (lf 8265060184905422045248) (lf 1155205) (lf 1155205)) (node (lf 11437512784544503578646) (lf 101164465848332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8120901705) (lf 3359035)) (node (node (lf 5704491029) (lf 136355548954736) (lf 5704491029) (lf 5704491029)) (node (lf 17248559289) (lf 972878685722574886) (lf 17248559289) (lf 17248559289)) (lf 13134604257418583777378) (lf 3506553)) (node (node (lf 12953313437) (lf 1130525562596212762) (lf 12953313437) (lf 12953313437)) (node (lf 57729796874311) (lf 8781541996272953114686) (lf 57729796874311) (lf 57729796874311)) (lf 15906676909) (lf 126455380754476)) (node (node (lf 130304007577741) (lf 7231754255613330292744) (lf 130304007577741) (lf 130304007577741)) (lf 7449862223) (lf 141303956299961) (lf 8412580083304722071596))) (node (node (node (lf 95118293082253) (lf 8412670170690432434248) (lf 95118293082253) (lf 95118293082253)) (node (lf 136902151184567) (lf 7453367392674450538516) (lf 136902151184567) (lf 136902151184567)) (lf 190221820592154) (lf 3211591)) (node (node (lf 1543675913) (lf 1130514566271811592) (lf 1543675913) (lf 1543675913)) (node (lf 8338874188302428700867) (lf 855785096081817648) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808136231) (lf 109961632350236)) (node (node (lf 1400995) (lf 1130514568553513002) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 972886377069412422) (lf 110514274869385) (lf 110514274869385)) (lf 62129856946225) (lf 1523770)) (node (node (lf 12819243183) (lf 792708308187611144) (lf 12819243183) (lf 12819243183)) (lf 14295916739) (lf 1941725) (lf 123156845821996))) (node (node (node (lf 1695889) (lf 8412670172889455689804) (lf 1695889) (lf 1695889)) (node (lf 4094124077) (lf 882806692101259286) (lf 4094124077) (lf 4094124077)) (lf 14832804045) (lf 3359063)) (node (node (lf 102265185861787) (lf 1130485979774369812) (lf 102265185861787) (lf 102265185861787)) (node (lf 112713432342661) (lf 909831590682116158) (lf 112713432342661) (lf 112713432342661)) (lf 66527500755045) (lf 8412553052910864777244)) (node (node (lf 1324087980348203042) (lf 16845832272) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 13826097355) (lf 974899) (lf 116561923440716)) (node (node (lf 132503030849709) (lf 7305793433487435923464) (lf 132503030849709) (lf 132503030849709)) (lf 121510330671253) (lf 3178761) (lf 8412670160794827784246)))) (node (node (node (node (lf 1597603) (lf 8412670162993851039802) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 7453151215494289850380) (lf 12550824099) (lf 12550824099)) (lf 8120901705) (lf 3162407)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (node (lf 864796144030826654) (lf 882806692369694746) (lf 864796144030826654) (lf 864796144030826654)) (lf 1859683) (lf 3309935)) (node (node (lf 6375596055) (lf 137998776270870) (lf 6375596055) (lf 6375596055)) (node (lf 127007486173379) (lf 122058139484240) (lf 127007486173379) (lf 127007486173379)) (lf 893005) (lf 9150593952646429409308)) (node (node (lf 1417261) (lf 1130534361642156102) (lf 1417261) (lf 1417261)) (lf 8707854107422429315212) (lf 974951) (lf 1884262))) (node (node (node (lf 1613957) (lf 8412670166292385923136) (lf 1613957) (lf 1613957)) (node (lf 101717107859607) (lf 8191327223218675843084) (lf 101717107859607) (lf 101717107859607)) (lf 136904298930377) (lf 3350935)) (node (node (lf 10537312389) (lf 138002266234954) (lf 10537312389) (lf 10537312389)) (node (lf 5033730115) (lf 7969849215037097885734) (lf 5033730115) (lf 5033730115)) (lf 15906676963) (lf 3375485)) (node (node (lf 15100780689) (lf 138001058676774) (lf 15100780689) (lf 15100780689)) (node (lf 57729259986953) (lf 972881980096708670) (lf 57729259986953) (lf 57729259986953)) (lf 7584211047) (lf 102266795671606)) (node (node (lf 3288719403) (lf 7010429355525432049672) (lf 3288719403) (lf 3288719403)) (lf 14966972615) (lf 140754200477880) (lf 8855337969871575646252))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (node (lf 33539064422427) (lf 909808493958610964) (lf 33539064422427) (lf 33539064422427)) (lf 761941) (lf 3391821)) (node (node (lf 153937533648916) (lf 137997836943368) (lf 153937533648916) (lf 153937533648916)) (node (lf 55531042054213) (lf 101166881767472) (lf 55531042054213) (lf 55531042054213)) (lf 127008828350631) (lf 126454307012636)) (node (node (lf 12013854883) (lf 1130534359763107882) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 972886378143219782) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129454063665) (lf 126456722931776)) (node (node (lf 16040452267) (lf 909828288926007304) (lf 16040452267) (lf 16040452267)) (lf 12544308438262711230532) (lf 17249018049) (lf 9150666019036560490540))) (node (node (node (lf 113261375897744) (lf 123158993305676) (lf 113261375897744) (lf 113261375897744)) (node (lf 4094009373) (lf 101165136936982) (lf 4094009373) (lf 4094009373)) (lf 1826911) (lf 3391835)) (node (node (lf 10478164998020038606868) (lf 138001058529300) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377247941) (lf 104465953521726) (lf 125908377247941) (lf 125908377247941)) (lf 66527500755017) (lf 7822284264148849655836)) (node (node (lf 127005875298467) (lf 138004682702958) (lf 127005875298467) (lf 127005875298467)) (lf 44535388921925) (lf 2023635) (lf 136353133035596)) (node (node (lf 132503030833297) (lf 882780300735184904) (lf 132503030833297) (lf 132503030833297)) (lf 990909030104334484) (lf 3326217) (lf 123157516910646)))) (node (node (node (node (lf 4630585349) (lf 8855473085556978401338) (lf 4630585349) (lf 4630585349)) (node (lf 1515669) (lf 675616915288408076) (lf 1515669) (lf 1515669)) (lf 66526963769429) (lf 3244331)) (node (node (lf 14161191059) (lf 8855473108646722584676) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047702576) (lf 828755801064947750) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15504023779) (lf 3359091)) (node (node (lf 1564831) (lf 1130496975293464602) (lf 1564831) (lf 1564831)) (node (lf 126457663258823) (lf 122058139566174) (lf 126457663258823) (lf 126457663258823)) (lf 7584194605) (lf 131951865233436)) (node (node (lf 11068532865974057410602) (lf 1130534361910591562) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 5436465223) (lf 16712130743) (lf 8412535047308448284716))) (node (node (node (lf 9664798852) (lf 125357211287616) (lf 9664798852) (lf 9664798852)) (node (lf 7010591510958326464662) (lf 828753600833699860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136354006204616) (lf 3522881)) (node (node (lf 954848892909928580) (lf 1130485978969063432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 101166478917674) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 3473789)) (node (node (lf 123155906789520) (lf 1130514568285077542) (lf 123155906789520) (lf 123155906789520)) (node (lf 57730333745221) (lf 7969885260326791331908) (lf 57730333745221) (lf 57730333745221)) (lf 132507192058063) (lf 123157516910646)) (node (node (lf 3154468903) (lf 675614717875765256) (lf 3154468903) (lf 3154468903)) (lf 53331750395977) (lf 2056379) (lf 8412634126500250615852))) (node (node (node (lf 918828892453732493) (lf 125357748158536) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11584834534455804051498) (lf 828747003898052630) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6510321741) (lf 3244369)) (node (node (lf 1946378259) (lf 1130494775330652172) (lf 1946378259) (lf 1946378259)) (node (lf 112713432342723) (lf 891809490222497840) (lf 112713432342723) (lf 112713432342723)) (lf 135805189808295) (lf 7084324429206577840156)) (node (node (lf 1417379) (lf 1130514568956166192) (lf 1417379) (lf 1417379)) (node (lf 118760746287240) (lf 118754235842640) (lf 118760746287240) (lf 118760746287240)) (lf 132507192107185) (lf 112163608428616)) (node (node (lf 1450033) (lf 101164197412872) (lf 1450033) (lf 1450033)) (lf 121510599237843) (lf 1157561459784024256) (lf 8486340043499488362550))) (node (node (node (lf 5435957261) (lf 136353133035596) (lf 5435957261) (lf 5435957261)) (node (lf 11732417495893667069982) (lf 8191210135125922136086) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15034212510) (lf 3318163)) (node (node (lf 14832345243) (lf 137998642053140) (lf 14832345243) (lf 14832345243)) (node (lf 8412670172896167502018) (lf 999906881764573252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528037642313) (lf 7822320292945868685340)) (node (node (lf 126456052375714) (lf 138001460625470) (lf 126456052375714) (lf 126456052375714)) (lf 100344827939109294114947140) (lf 2056371) (lf 131955623329876)) (node (node (lf 1080961229026328720) (lf 891787499989942280) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7986733127) (lf 3326221) (lf 136351656640566))))) (node (node (node (node (node (lf 548899) (lf 105565599039546) (lf 548899) (lf 548899)) (node (lf 1499315) (lf 74773770665992) (lf 1499315) (lf 1499315)) (lf 6510288981) (lf 3293455)) (node (node (lf 1187981) (lf 123159530176596) (lf 1187981) (lf 1187981)) (node (lf 106115691372719) (lf 882787997316579350) (lf 106115691372719) (lf 106115691372719)) (lf 12986944728738600517712) (lf 3391845)) (node (node (lf 14832345229) (lf 1130496975025029142) (lf 14832345229) (lf 14832345229)) (node (lf 8412670172896167501956) (lf 108864000032838) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7449698347) (lf 8855355975473992138780)) (node (node (lf 10994520702001000833058) (lf 1130522266879852612) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 130305886871693) (lf 991349) (lf 1835104))) (node (node (node (lf 1122437) (lf 8412616123096857378880) (lf 1122437) (lf 1122437)) (node (lf 34638307581975) (lf 101164465651724) (lf 34638307581975) (lf 34638307581975)) (lf 66526963769417) (lf 3244337)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (node (lf 12953575601) (lf 891813892429758502) (lf 12953575601) (lf 12953575601)) (lf 1035953273856082082) (lf 3424633)) (node (node (lf 12819095703) (lf 1130512368456482842) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 7969876249829001691198) (lf 57729259987013) (lf 57729259987013)) (lf 16175177933) (lf 116559775957036)) (node (node (lf 15906218155) (lf 138003205652568) (lf 15906218155) (lf 15906218155)) (lf 7449731147) (lf 1693419988264583272) (lf 8855274919476792344620))) (node (node (node (lf 9887652997286160605188) (lf 9150503904843137646664) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9076653868811560468630) (lf 101165002719252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241738779) (lf 3293509)) (node (node (lf 10604437650) (lf 138001058430984) (lf 10604437650) (lf 10604437650)) (node (lf 15235342531) (lf 882798992432857130) (lf 15235342531) (lf 15235342531)) (lf 61029808365607) (lf 100066027552796)) (node (node (lf 2886000675) (lf 138001058709546) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 107759119499332) (lf 57729796874249) (lf 57729796874249)) (lf 1080995317645164718) (lf 1490998)) (node (node (lf 7449600047) (lf 7969759126551875895304) (lf 7449600047) (lf 7449600047)) (lf 101553901283135817486237712) (lf 2056413) (lf 116559775957036))) (node (node (node (lf 1216014783430770704) (lf 131954818023496) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1126004372998013082) (lf 828759098526138390) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15101305045) (lf 3473749)) (node (node (lf 102815008792731) (lf 137998105182220) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182403) (lf 1071953475720249392) (lf 125908377182403) (lf 125908377182403)) (lf 1108016365720617126) (lf 7084387479601361141788)) (node (node (lf 15369347205) (lf 138001461477438) (lf 15369347205) (lf 15369347205)) (node (lf 113813212455107) (lf 8781650096957661364312) (lf 113813212455107) (lf 113813212455107)) (lf 1153054011731837104) (lf 131954818023496)) (node (node (lf 11216124835161333678096) (lf 7969849198544423469064) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 121510599237829) (lf 3350935) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 8412634134196832010298) (lf 1597573) (lf 1597573)) (node (lf 12550856883) (lf 8781650052977196253192) (lf 12550856883) (lf 12550856883)) (lf 6510288969) (lf 3195163)) (node (node (lf 1450129) (lf 131955623329876) (lf 1450129) (lf 1450129)) (node (lf 864796144299327662) (lf 972859989864153110) (lf 864796144299327662) (lf 864796144299327662)) (lf 15101305049) (lf 3359079)) (node (node (lf 4228112411) (lf 1130511268676403222) (lf 4228112411) (lf 4228112411)) (node (lf 113812943986883) (lf 999910180299456586) (lf 113812943986883) (lf 113812943986883)) (lf 1941613) (lf 8855392004271011168284)) (node (node (lf 102266259734699) (lf 138001997496390) (lf 102266259734699) (lf 102266259734699)) (lf 990904631520952460) (lf 8121147495) (lf 1867876))) (node (node (node (lf 13221601413) (lf 8412634137495366893632) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 882782498147827724) (lf 105015777091751) (lf 105015777091751)) (lf 123709622493385) (lf 3391803)) (node (node (lf 10537312403) (lf 137999045009434) (lf 10537312403) (lf 10537312403)) (node (lf 17248559281) (lf 999900283486847014) (lf 17248559281) (lf 17248559281)) (lf 13134604255219359170628) (lf 3539321)) (node (node (lf 15100797085) (lf 1130534358689366042) (lf 15100797085) (lf 15100797085)) (node (lf 44535120453641) (lf 972881979022901310) (lf 44535120453641) (lf 44535120453641)) (lf 15906480301) (lf 131952938975276)) (node (node (lf 15906218125) (lf 7453115184498247565320) (lf 15906218125) (lf 15906218125)) (lf 13893198023) (lf 136905775325369) (lf 8855301941074556616748))) (node (node (node (lf 112710479126669) (lf 9150539933640156676168) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711688377) (lf 882786896194338836) (lf 16711688377) (lf 16711688377)) (lf 190221686226970) (lf 3227975)) (node (node (lf 5972877333) (lf 137997836746760) (lf 5972877333) (lf 5972877333)) (node (lf 1613893) (lf 909828291610361904) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798918) (lf 112160655638556)) (node (node (lf 1466531) (lf 138000118448170) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 999907975236288582) (lf 119310502125705) (lf 119310502125705)) (lf 62129856913489) (lf 109964048269376)) (node (node (lf 16040468655) (lf 855785093397463048) (lf 16040468655) (lf 16040468655)) (lf 14295916691) (lf 140754267504860) (lf 8855464070661142249516))) (node (node (node (lf 1433759) (lf 8855392030659290234956) (lf 1433759) (lf 1433759)) (node (lf 4094124061) (lf 891813891356016662) (lf 4094124061) (lf 4094124061)) (lf 14832803997) (lf 3424599)) (node (node (lf 102265051635858) (lf 1130494775867523092) (lf 102265051635858) (lf 102265051635858)) (node (lf 125908377215173) (lf 104465953325118) (lf 125908377215173) (lf 125908377215173)) (lf 57731273498697) (lf 9150422815860589019164)) (node (node (lf 1324114368627269666) (lf 138003206307928) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13691871426) (lf 1666396741098553394) (lf 125358016593996)) (node (node (lf 132504104607919) (lf 7453367386077380771848) (lf 132504104607919) (lf 132504104607919)) (lf 990910679573217476) (lf 3211529) (lf 116560447045686)))) (node (node (node (node (lf 106663500726404) (lf 116560715481146) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550824083) (lf 666609716033650700) (lf 12550824083) (lf 12550824083)) (lf 729161) (lf 3227943)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (node (lf 860289795624386718) (lf 101165405175834) (lf 860289795624386718) (lf 860289795624386718)) (lf 6913040483) (lf 3375473)) (node (node (lf 6375858207) (lf 1130525562327777302) (lf 6375858207) (lf 6375858207)) (node (lf 113263121064130) (lf 12348883024) (lf 113263121064130) (lf 113263121064130)) (lf 892973) (lf 123155772080156)) (node (node (lf 33538393350187) (lf 138002265931850) (lf 33538393350187) (lf 33538393350187)) (lf 1062970472097415308) (lf 7986798647) (lf 136355548954736))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (node (lf 135802102669463) (lf 972854492306014220) (lf 135802102669463) (lf 135802102669463)) (lf 1117015867454554312) (lf 3375425)) (node (node (lf 117108525670533) (lf 138003608412254) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033746499) (lf 8781505954281794551846) (lf 5033746499) (lf 5033746499)) (lf 15369789637) (lf 3391869)) (node (node (lf 15101075613) (lf 1130507971215212582) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852101) (lf 8781623061066245931070) (lf 48933703852101) (lf 48933703852101)) (lf 7584211023) (lf 109963377180726)) (node (node (lf 3288719399) (lf 828744803935240200) (lf 3288719399) (lf 3288719399)) (lf 16040714439) (lf 1153058410315055288) (lf 109962706092076))) (node (node (node (lf 774704907479523460) (lf 8486529204579442917448) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 34638576115739) (lf 81370840432660) (lf 34638576115739) (lf 34638576115739)) (lf 761933) (lf 3457357)) (node (node (lf 1261056275651919880) (lf 1130534357481406472) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 55531042086981) (lf 1071957878195994672) (lf 55531042086981) (lf 55531042086981)) (lf 135805726941383) (lf 131951865233436)) (node (node (lf 15235080355) (lf 138001058758704) (lf 15235080355) (lf 15235080355)) (node (lf 110514207752328) (lf 999907975907491910) (lf 110514207752328) (lf 110514207752328)) (lf 13577312605488510992464) (lf 131954281152576)) (node (node (lf 12819226791) (lf 101164197216264) (lf 12819226791) (lf 12819226791)) (lf 12544308438262711230484) (lf 17248952545) (lf 131952938975276))) (node (node (node (lf 1187857) (lf 8855464088253328293964) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 1071957876451164182) (lf 1564735) (lf 1564735)) (lf 794719) (lf 3440987)) (node (node (lf 85837127663780156267462668) (lf 1130507970007253012) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747289221) (lf 1071961177267748926) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642341) (lf 8412580074508629049372)) (node (node (lf 127005875364007) (lf 1130511271360757822) (lf 127005875364007) (lf 127005875364007)) (lf 44535388921869) (lf 2023603) (lf 1671244)) (node (node (lf 132504104607889) (lf 891787498379329544) (lf 132504104607889) (lf 132504104607889)) (lf 990910679573102740) (lf 3178765) (lf 125356540198966)))) (node (node (node (node (lf 1409392645) (lf 126456320278586) (lf 1409392645) (lf 1409392645)) (node (lf 12349489300) (lf 828753600296828940) (lf 12349489300) (lf 12349489300)) (lf 6510288981) (lf 3440941)) (node (node (lf 10403111059) (lf 9150621013826612281444) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028284) (lf 7453250308979743342630) (lf 175926223028284) (lf 175926223028284)) (lf 15369789635) (lf 3473779)) (node (node (lf 1826975) (lf 1130500273828397082) (lf 1826975) (lf 1826975)) (node (lf 126457663250626) (lf 1071978769453793374) (lf 126457663250626) (lf 126457663250626)) (lf 7315693645) (lf 136349911810076)) (node (node (lf 11879686315) (lf 138003608223824) (lf 11879686315) (lf 11879686315)) (lf 6376005711) (lf 16577781943) (lf 9150404810258172526636))) (node (node (node (lf 109960827576452) (lf 126456722931776) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651925158) (lf 828759098391920660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 136354476007624) (lf 3547567)) (node (node (lf 1237015) (lf 1130488177992351752) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 972878685991010346) (lf 14161584323) (lf 14161584323)) (lf 61029942616135) (lf 3506557)) (node (node (lf 123158188507292) (lf 137999850012710) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933166948361) (lf 891820485338775620) (lf 48933166948361) (lf 48933166948361)) (lf 132507192058031) (lf 125356540198966)) (node (node (lf 4228243499) (lf 828747002958528520) (lf 4228243499) (lf 4228243499)) (lf 62127843418185) (lf 761917) (lf 8855355984270085161004))) (node (node (node (lf 918828892453707908) (lf 8855473093253559795784) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11584834534455804051482) (lf 7010456384819777716246) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6510321693) (lf 3342673)) (node (node (lf 3959660571) (lf 1130496974353940492) (lf 3959660571) (lf 3959660571)) (node (lf 117111478853827) (lf 972874282441506864) (lf 117111478853827) (lf 117111478853827)) (lf 1108016365720846534) (lf 8412490002516081475612)) (node (node (lf 15369347235) (lf 138000521101360) (lf 15369347235) (lf 15369347235)) (node (lf 1663051) (lf 1071975465952673872) (lf 1663051) (lf 1663051)) (lf 141303419363505) (lf 116561655005256)) (node (node (lf 62126769446957) (lf 1071957875511640072) (lf 62126769446957) (lf 62126769446957)) (lf 119311307530437) (lf 3187075) (lf 102266795671606))) (node (node (node (lf 3288473609) (lf 8412724220483030745172) (lf 3288473609) (lf 3288473609)) (node (lf 11732412989545260630046) (lf 8781505945485701529622) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123160269275294) (lf 3408225)) (node (node (lf 86322065875085) (lf 1130525562193559572) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 107764488405060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449976875) (lf 109961632350236)) (node (node (lf 126456052433063) (lf 1130525565012131902) (lf 126456052433063) (lf 126456052433063)) (lf 100344827939107644646129676) (lf 1859795) (lf 136353669906516)) (node (node (lf 8855301943827497320592) (lf 909801896888844296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375923735) (lf 3162383) (lf 7379562422871689527354))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7822320309438543102010) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1532083) (lf 8191327221019652587528) (lf 1532083) (lf 1532083)) (lf 5973385289) (lf 3326223)) (node (node (lf 11879456909) (lf 125358553464916) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372703) (lf 909809593470238742) (lf 106115691372703) (lf 106115691372703)) (lf 1585320401457348696) (lf 3424613)) (node (node (lf 990878240020267148) (lf 1130500273559961622) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1071965575314260038) (lf 1630279) (lf 1630279)) (lf 6644391979) (lf 112160655638556)) (node (node (lf 102816082665643) (lf 1130525565414785092) (lf 102816082665643) (lf 102816082665643)) (lf 121509793800333) (lf 958565) (lf 126459138850916))) (node (node (node (lf 13221568645) (lf 8855337980866691924032) (lf 13221568645) (lf 13221568645)) (node (lf 65425170161703) (lf 972878683977744396) (lf 65425170161703) (lf 65425170161703)) (lf 6510288969) (lf 3309873)) (node (node (lf 7748434236364146507923) (lf 9150666050922397696102) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559295) (lf 909828290939273254) (lf 17248559295) (lf 17248559295)) (lf 1876069) (lf 3449251)) (node (node (lf 14966579351) (lf 1130514567479771162) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 882809987549134910) (lf 40136939708425) (lf 40136939708425)) (lf 16175177901) (lf 123156845821996)) (node (node (lf 11879686285) (lf 1130534363252768862) (lf 11879686285) (lf 11879686285)) (lf 6375989319) (lf 1693419988264583256) (lf 9150422824656682041388))) (node (node (node (lf 9887797112474236461060) (lf 112163608428616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12953526455) (lf 7969849205141493235732) (lf 12953526455) (lf 12953526455)) (lf 6375956507) (lf 3342661)) (node (node (lf 12215107735) (lf 1130507969201946632) (lf 12215107735) (lf 12215107735)) (node (lf 14161633475) (lf 93465468338218) (lf 14161633475) (lf 14161633475)) (lf 65428391780423) (lf 102265050841116)) (node (node (lf 6644097059) (lf 1130507971483648042) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745161) (lf 972885278631592004) (lf 57730333745161) (lf 57730333745161)) (lf 131407076245678) (lf 109963645616186)) (node (node (lf 11879702699) (lf 765686710423339016) (lf 11879702699) (lf 11879702699)) (lf 101553901350691461298487312) (lf 2105581) (lf 8412724198492798189612))) (node (node (node (lf 1302673) (lf 136352864600136) (lf 1302673) (lf 1302673)) (node (lf 1126002723126591642) (lf 792716004769005590) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101305037) (lf 3490133)) (node (node (lf 102814874558611) (lf 1130525561656688652) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747322053) (lf 882809992917844030) (lf 117111747322053) (lf 117111747322053)) (lf 9076870067985174806694) (lf 7379535384781250838556)) (node (node (lf 1876101) (lf 138001998348358) (lf 1876101) (lf 1876101)) (node (lf 113263389532354) (lf 1071975465952804952) (lf 113263389532354) (lf 113263389532354)) (lf 140753663541424) (lf 136352864600136)) (node (node (lf 11216124835161333661712) (lf 855758702970912776) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 121510599237781) (lf 3482023) (lf 8412634131997808754742)))) (node (node (node (node (lf 1335443) (lf 112162668904506) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 1071931485487693832) (lf 12282388643) (lf 12282388643)) (lf 8120967257) (lf 3391773)) (node (node (lf 1204243) (lf 136353669906516) (lf 1204243) (lf 1204243)) (node (lf 864796144299327646) (lf 8781650060673777647638) (lf 864796144299327646) (lf 864796144299327646)) (lf 17248821465) (lf 3457387)) (node (node (lf 6375596059) (lf 1130512368188047382) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 111063023288394) (lf 127007083520195) (lf 127007083520195)) (lf 925805) (lf 8412724189696705167388)) (node (node (lf 102266125508770) (lf 1130525565549002822) (lf 102266125508770) (lf 102266125508770)) (lf 1062962225558880396) (lf 991351) (lf 131956831289446))) (node (node (node (lf 1220741) (lf 112163071557696) (lf 1220741) (lf 1220741)) (node (lf 105015777091735) (lf 882782499758440460) (lf 105015777091735) (lf 105015777091735)) (lf 136904298930389) (lf 3244351)) (node (node (lf 117108525670547) (lf 138000118751274) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027620231119024) (lf 101166210678822) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13134604257418382426180) (lf 3187075)) (node (node (lf 15101075615) (lf 1130496976098770982) (lf 15101075615) (lf 15101075615)) (node (lf 57730333745223) (lf 104460584615998) (lf 57730333745223) (lf 57730333745223)) (lf 1080994217999302828) (lf 136350985551916)) (node (node (lf 1062946280693907596) (lf 630578719991365640) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14966972619) (lf 141303956054201) (lf 7822320301741961707564))) (node (node (node (lf 112710479093893) (lf 116561655005256) (lf 112710479093893) (lf 112710479093893)) (node (lf 136352328261814) (lf 882786897804951572) (lf 136352328261814) (lf 136352328261814)) (lf 1810525) (lf 3293511)) (node (node (lf 5972877321) (lf 1130522262853320712) (lf 5972877321) (lf 5972877321)) (node (lf 46734412161093) (lf 101166881570864) (lf 46734412161093) (lf 46734412161093)) (lf 131407143526599) (lf 116558702215196)) (node (node (lf 1859747) (lf 1130525563669954602) (lf 1859747) (lf 1859747)) (node (lf 119310502109321) (lf 108858631127110) (lf 119310502109321) (lf 119310502109321)) (lf 62129856913457) (lf 123158187999296)) (node (node (lf 11745452199) (lf 882806691161735176) (lf 11745452199) (lf 11745452199)) (lf 116562394103954) (lf 17249018097) (lf 125355869110316))) (node (node (node (lf 1695903) (lf 116561923440716) (lf 1695903) (lf 1695903)) (node (lf 4362575917) (lf 972878684648833046) (lf 4362575917) (lf 4362575917)) (lf 14832738461) (lf 3490135)) (node (node (lf 102265185853586) (lf 1130496974890811412) (lf 102265185853586) (lf 102265185853586)) (node (lf 117111478853765) (lf 972881985465417790) (lf 117111478853765) (lf 117111478853765)) (lf 66528037642343) (lf 102265050841116)) (node (node (lf 1324114369164197927) (lf 138003608961118) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 13826089154) (lf 2056439) (lf 126457528238156)) (node (node (lf 106114751766673) (lf 882780299124572168) (lf 106114751766673) (lf 106114751766673)) (lf 990910679573217428) (lf 3227913) (lf 8412724203990356328502)))) (node (node (node (node (lf 872488965) (lf 8412724206189379584058) (lf 872488965) (lf 872488965)) (node (lf 1515699) (lf 7231799293808627335180) (lf 1515699) (lf 1515699)) (lf 991321) (lf 3309863)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 999900282681540634) (lf 1581121) (lf 1581121)) (lf 827491) (lf 3457393)) (node (node (lf 1302683) (lf 1130534358420930582) (lf 1302683) (lf 1302683)) (node (lf 1035941177416278210) (lf 130854232637520) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7584194661) (lf 125354795368476)) (node (node (lf 26941055131661) (lf 1130525565817438282) (lf 26941055131661) (lf 26941055131661)) (lf 1695823) (lf 974903) (lf 1966192))) (node (node (node (lf 1188989885118226436) (lf 8855446067257749012544) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105015642841255) (lf 828744804740546580) (lf 105015642841255) (lf 105015642841255)) (lf 123159866671304) (lf 3408193)) (node (node (lf 14295474325) (lf 1130480481410842632) (lf 14295474325) (lf 14295474325)) (node (lf 6644359235) (lf 91266445082662) (lf 6644359235) (lf 6644359235)) (lf 15906676933) (lf 3416479)) (node (node (lf 15101075601) (lf 1130511269750145062) (lf 15101075601) (lf 15101075601)) (node (lf 57729796874309) (lf 1071961172301643838) (lf 57729796874309) (lf 57729796874309)) (lf 7449927759) (lf 112162400469046)) (node (node (lf 4228259887) (lf 7010438362724686807048) (lf 4228259887) (lf 4228259887)) (lf 16040845519) (lf 136905708208312) (lf 7822338316140471222316))) (node (node (node (lf 918820095555379332) (lf 8855464086054305038408) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 34638576050203) (lf 972858890352525332) (lf 34638576050203) (lf 34638576050203)) (lf 761885) (lf 3178833)) (node (node (lf 153937533632520) (lf 1130485979237498892) (lf 153937533632520) (lf 153937533632520)) (node (lf 97926090784102505085681668) (lf 7969849220534656024624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135805726941351) (lf 1277980)) (node (node (lf 12013887651) (lf 1130507971886301232) (lf 12013887651) (lf 12013887651)) (node (lf 972888033719779464) (lf 1071965570348154950) (lf 972888033719779464) (lf 972888033719779464)) (lf 13577312605488510992432) (lf 136352327729216)) (node (node (lf 16040452263) (lf 972878683709308936) (lf 16040452263) (lf 16040452263)) (lf 12544308436063486509076) (lf 17248952513) (lf 136350985551916))) (node (node (node (lf 1140957193) (lf 125358016593996) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 7231979443291280621590) (lf 35738356244535) (lf 35738356244535)) (lf 15034212558) (lf 3473755)) (node (node (lf 10537361557) (lf 1130512368053829652) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311429) (lf 909834889216999492) (lf 125907840311429) (lf 125907840311429)) (lf 62129454227529) (lf 105563585773596)) (node (node (lf 100067236438178) (lf 1130512370872401982) (lf 100067236438178) (lf 100067236438178)) (lf 42336231399437) (lf 2056419) (lf 125358553464916)) (node (node (lf 864788446912544912) (lf 7969885227341442498568) (lf 864788446912544912) (lf 864788446912544912)) (lf 6376071239) (lf 3195149) (lf 126456051843126)))) (node (node (node (node (lf 4630618117) (lf 131953878499386) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 792710505600253964) (lf 1499191) (lf 1499191)) (lf 66526426865737) (lf 3457325)) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (node (lf 175926223011888) (lf 828759099599880230) (lf 175926223011888) (lf 175926223011888)) (lf 15369789603) (lf 3252619)) (node (node (lf 10671579287) (lf 138001058578458) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 130854232637544) (lf 1646665) (lf 1646665)) (lf 7315693613) (lf 100067101294636)) (node (node (lf 97318390292621) (lf 16845176912) (lf 97318390292621) (lf 97318390292621)) (lf 7449747535) (lf 136356019617974) (lf 100067101294636))) (node (node (node (lf 109960827576452) (lf 131954281152576) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651925142) (lf 792714905257377812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1117015867454554312) (lf 3178821)) (node (node (lf 450583) (lf 1130494775062216712) (lf 450583) (lf 450583)) (node (lf 15235326147) (lf 999900283755282474) (lf 15235326147) (lf 15235326147)) (lf 61029942616103) (lf 3539325)) (node (node (lf 123158188507280) (lf 1130525563401519142) (lf 123158188507280) (lf 123158188507280)) (node (lf 57729259970569) (lf 909834882237677636) (lf 57729259970569) (lf 57729259970569)) (lf 131957436235982) (lf 126456051843126)) (node (node (lf 7449468971) (lf 828753600028393480) (lf 7449468971) (lf 7449468971)) (lf 62128917192781) (lf 1711431637323710524) (lf 112161729380396))) (node (node (node (lf 253969) (lf 9150620998433449492552) (lf 253969) (lf 253969)) (node (lf 105015911211163) (lf 8191048005539336503318) (lf 105015911211163) (lf 105015911211163)) (lf 6241820749) (lf 3375445)) (node (node (lf 3959676955) (lf 1130500272888872972) (lf 3959676955) (lf 3959676955)) (node (lf 125907571876035) (lf 96764003221552) (lf 125907571876035) (lf 125907571876035)) (lf 1108016365720846502) (lf 9150359765465805717532)) (node (node (lf 1876131) (lf 1130525564072607792) (lf 1876131) (lf 1876131)) (node (lf 5167996995) (lf 122052770775120) (lf 5167996995) (lf 5167996995)) (lf 140753663541484) (lf 123158724870216)) (node (node (lf 11215908654132681342992) (lf 7231979435594699227144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 119311307530389) (lf 3195139) (lf 7379562420672666271798))) (node (node (node (lf 5435957257) (lf 8486511196778003169364) (lf 5435957257) (lf 5435957257)) (node (lf 106115691405495) (lf 7453367393773962166294) (lf 106115691405495) (lf 106115691405495)) (lf 123160269275294) (lf 3440993)) (node (node (lf 121506572230805) (lf 1130534358286712852) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412634141899923931268) (lf 1071964475802632260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315480619) (lf 7822338307344378200092)) (node (node (lf 1400875) (lf 1130534361105285182) (lf 1400875) (lf 1400875)) (lf 100344827939109294114897932) (lf 1859763) (lf 1736788)) (node (node (lf 1080969475564880016) (lf 909801898499457032) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1540295950055702550) (lf 3211535) (lf 7822284280641524072506))))))
set_option maxRecDepth 524288 in
private def p24018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x305c5dc8c4d00ca18042f08615181e05bc2658948982f16ec151828d043e30540e881b9182e232c4a5807d00ca312c6074c878d3e185260bc5bb05460a3410f8c1503a201c408d8c170372321c6228c4d193d321e08d81b91942019430085e10c2a329464380f7194532960dc8c0e9947241447780cb1181328603e8079116d327e03286010bc218546078c9d990e252a64dc11b0546022409c803b0c2600245fa45ef8d3e17ba64cc8cb1772232264bcc1703c6240c4b98c39125e046c60a8071192224e45dc8c958a0a24ea61cc5bb1871324e041803a99230ff4240893e991f02040324c8d8d8218aa645c06f052932265dc898c990f246c2238481129d32160118baa990716ec2bd856f023630541208294990324ec265898a98ff1ac42fb4c099812078263ec21f181d31ee48c892709962ee44924b85810224f234dc56d0b7e2e1434d4c79931a0a3c4ce4c7780560152625cc4b0c292ece49d88cb18c201f45d94c758bfa1abc2fa4c7380420152638c5bb1039184e2e280210046041a2f2c3a50752262a2f1c6510bbb01942f286068007184c30b85dd0bc617ac327800298df178440dc60100c9037e62681b90b76246c4a4894d11820ea42a8881b01be31b603285fd0c0217742f085eb0c9a000e001803698d71a7c3264c6983460632633c1b90b76319c1cf8551103606040f086210bba17f4309806518c2037c48c4c67927a263463083a90c2e178c327830b056a2654632c3af0901318e60b896e98c305140b64c5f820204e262ec00f0321316e0e881909893256c5dc895891c32ee44c741e383c630ec60c8c4911c225124aac9251772249a470c95512e6078c6248c3b18b6238262bcc5700c9316662c839f1199316e0cb85c30b8215944b585510fa92556624895498ab008c01d4c4983aa08b45fd41e383aa0524624811b03c5312e34f860083c70754042802b12e616ec148829500e60a5c11c8c451896064c62a895503720e5c01d8c5b00fa01942fe85dd0c42078c2a8896a98b70e5c62cc1b9189a2334032855118af18140f186278bc6189a62ac9090216247a629cc511256044c4804c518216043c48a400380060c2a627c50512213136040807d1199312e2bd821d180f04046034c49845a05da623c5bb03021d2a621c5bb05423106116828c986f087c14b8c3e98432ec40ef4c1f836a16ec0328c0b0c020a5c2f0828d0c2a087c0b549738236310c6108c4111aa30dc60f8139020223fc4b980cb045e245a622c0f91855310e2dd8c1f05193106610802b186e00ea61fc1df176205aa610cc21187b30b461dc5c30b7606bc61cc1d1186930de61085c30b76019c034829103de02140d78c3582960642619c39b021e30c603285fd0bba195c23a83c2985f183435885fe985b046c2dd81cb054a0a42610cc2112e530ae2dd80ea9853019c0fb4c2782422fd2612c095018530866108c15982a091c2dd8c2382360a42610cc15045e245c3988c1912a601a40e58963032e23a410d802b11fe00ec06588d4982b16ec60a4c1f854625ca60cc5bb183130762f186169837185c03285e30c0930362dd8c0c983307440c64c178b7608bc60ac2a30519304e004800f02d130460308c0f828a05aa606c09d01dd302e0ef8c0980ca188435785fc980f00a402a4c05874e0e8c601c9931772266a600c02500752ffe034829497fb07545fdc14902ed2fe612485b297ef075434bc14902f1179e2f3869697eb16ec077428f87661202146c28f00da0a325f9c5bb03b2151c5f8c06f05212fbe173815588d60fb20a9c15302aa160a2d3c3d50cce169c2f4c5e90d552fb622e84868c6b18d414e4beb809a0e52079c0dd01e52f5e5eb862a97d3081410e4be78b3609242da4be58b9e16c25f1c14d00292f860a5802b02d118a631a86c10c512f7e038847e97bb16142d3422b817e08aa308c6110cc71a9c33146098bd218225edc02f02d12f6632f86718d8219c25ebc6c10d412f5604681f68cd71b043354bd383ea07b40394bd182b2074c0c54bcf8b2e104405f83fe979b073c0c54bcb88d614a4179838a979310bc2e885b0978f1a94353867e978b12e42e583ec9787002400882fc9783098c133814b177f07440c54bbd811600ea5ddc5c908ce04f409d811b055d0d9e160836697730eb4160836e865f0cbc500832b13ed2ede2e885b8865f2eb4502832f13e92ed600081b502da2ece0f08bb18c261abc31042678b76099a5d7c06b00de04ea5d6c341065227ea5d5c089007905360a6814f0b052ea61d68314974f0ebc1b74ba58112046409c4ba3876e01ca5d0c09b079d2e7e2338390973b174c2dc45b78b3216da5cdc08900750d3e044834f00792e6604a80ba8283119c1ca413d8282019c09e4b97886616e25cac52d0b992e4e045803e97231924357865686cf0eb41b3447b9196111c468447788f601bc23b4b8f8b7e0a6c35a86b70c6d2e360b3815f00292e2e2c884290b4d2e262bc8b8788de17325c2c6c10d652e0e35186858d6e1a120cdc19b0b7e187c34c86ba970315e45bfc52d16fb119c2e64b7b88aa0d842264b7988a2112a5bbc5850b1e105c2d34b75814a03a25b9c57d0ae6138c26e81d702ed2206207840911012dc62c285910b4d2dbe1e583cd00292db6101827704d2096a5b5c45108ea11225b4c1dd0a36066a2d1c5850b45) (q (ReplayFast.packedGroup 6 0x353e655896e9a9b16ec12b8d31129d352e11185c10a8601cc6a4c0870ad1351e4bc81d9195625a26a1c5bb04ae350c6988d409a8b16ec0e9819100260ec41b74d4384ae34de22382230b8a170c2dd8d3707620dac1b7837100260aec1ca8d43186625340e98190986701fc1968c329a8716ec0d881b700e6064404389429a6f16ec4a58d3183a630d2328c60105af17bc01b4223822e088c03f892905ae088c03f8c89132a111c111807f0ca1342e4d383fd122d0b5e08e8119044601fc114c91307fa2672111c2d7022e01bc0368229044624945dc8d091a612646621894489fb181c032422384520b5c666810900de01b408c811b023a346c6a18d411a16095c03285ff0c061ac4348860d0c62264469b8bb91a8a0f44111809301c1088e12b84570a0a22cc13c827d09fa140c138822287a30f4448a4d45934e111c6014d37999a350412b898f088e262c13e836f043e34b24c8c2d700da01bc114811b1a86042408e8d0b00ca17f435786570a8634242a48991131e26341a28447078a34dc4c54d439a8606f40df89771a1225fa6a1cccd128e252468489989a530e644d04d0b80de01b46a18c05131e342c6944d439a12263c1ce898c9a3725dc68d897c9a83311c69fc447129d34f610f827c9a770fa421f4d3786e20daa114c2291a6d34e61b883c29a6f0b5c183806d0aee15bc0a484dd02f10fee1fd869a9a6b111c699c3fd122134c616b8ccd022e341e658892c933306f4683422984520e9c1cd8651823a2672114c06f00da150c2a4854709760b5c66681091a6208a44a8899f037a0cb40328d330c020f1434f83710c9a0dac18582b5133108a6698806f00da151c25d82d7199a0ccc114865106160ff415882b506de046448846518212193434f860100ca06f408c83fd120908a6037810905ae33340368547097634c41998d330a86152408e894f133a06f41e480650906181c328830b056a11dc1144d338cb6197434f86330c9a181c185806505620ad40de836f129534c6698811b0232242e1fe890a9a63047408d897c9a5f310c4b749638a0a258a696c01302ed34ae48383fd12bd33f61998c6c845301bc4cb8bb906de263c15882bb19f9088e11482230d3534a65dc89969a4f07743ac45e58bca264c1d0899a9a4b17042e185689a4717f40324d219a1a06dc4a342d782320b5a68ec91b1a330514324495587460e9c4aa4d139a26070c0e289349a2725040e0897e9a0730d44a948e191c2265a67ecd03130d306e223894a921b132c681464b844e088434d42d79a2601b42dd82d7186a2412324cc1b02d90b5e689811d122a33f44818d19021201bc03681bb05ae245c2a384bb02da185c33d860500ca01fc48942d79a26240c0dd811d122a33f408b890105ae0f46223891085af346408b8901021201bc5dc836b06de243c1b88011001a0ac415d84cb121a006c193830b0c92192c32686af0d621a7c31f85df0c020b5c003806507a2024403b88eb11ae040405d4d1980da16ec0a1814503222412317c6150d3e18bc13d4d1784ae1f72689c0bd022e01b4689811d1a2e320c4904d1780da02f46898d171a32347268fc0b707e534761fe89771a372ee422389789a3302f40368c829a2f320c4be4d139a2602f42bd856f04ea089412287449a2b11d43f94d1380da02f464189350af615bc1228117123216ec689892f04ae02fc3ee4d1380da34462dd8c349a1f120c23b4d0d837a06cc4ab4d0b80de01b41d083a5131e269c684c4d90a8d03f600b801911b603f44764d07838a254a682c06d17f5340e193830a9a0312ec0bc4cff84f6152414b81fe980b0eac6024c4b989605ba67ec3a3074e24445dc890e996f16ec0e58cb699f7025410e4cf9839a151a66fc14b19bd190e34f86428ca318cc328419f8b76067c0c64c7598ea019267bc5ff00c930be12b8065185e038267ac1cd0abd31062dd8c4099e7021c0fb4cf185be2e3266fc5bb19bd23ce06588f28897114423a844a99df11d44494ce7811a339a676c5bb19d70484674c1cb0521339e08b8bf5001e30342bd856f185a09140e4817900e607fc672c53b19c717042e1855e99c307240fb4cdf838e0642666c5bb199918b635b862c99bb008c5cd4cdb848e08fa66cc65d0c6617ea66bc087034e07da63bc087034e31da66acc2d1239334e45e8cd1804a2e6a667c6a50c7117762ee865c999b05440e781909997091c10e4cc9839205da663c5a5198b16fc35186b70d6931560338c548b4f161421184530b4d17a62f48666998707245fd4bc7978e121a660c5bb05420a32659c57b196519ce35b86728c6b025c07b80ec8c5718ac36086348d4b1a9c3524cbf924230344854909921232f6606891e8cc31adc3304cbb8542247a65ac5bb196932e60a5818e996f048414a4cb5831e0634007806d17e9303608f8c0c81fb16ec04b80fd01d9301e0428c06996732a410e4cb192361414493447b88f622f2657c5c10b860edc6534cad929e0ff44a44cab8b760494117829498e7020c6394ca9812e309a653c5690a8532962a085470a920e5c62b4c9f80122e6a2f0c1db0bc1326e0358c00988f252c5dc8948983f05146238c1e8bc3325c2f08972982f07442dd818d0322064c0a18c1e8bc3326c08d8c15054601a409c85e1073e0e941d48c89132917862dd82a3051a087c60a81d10372) (ReplayFast.packedGroup 6 0x664038836b06e20d8a263ccad120a32ac4a2427b833209ec03881b106d60dc42818ccd098d140e0cc827b00e20dbc00981b10b7614e40e3818f0a0601f403f895c8a07016c2b78199177215dc273836f05760dac602810f00ca17f435785eb0ada17142e085c30b760e542b280530a06037440e8533103d15b64c9898900360c9c01b4539833209ec038836b06e206c4263cd4106c730cc4a6427b8332016c1fd8363199a350466689990886111c4a6827b00d6260a13dcccd129a3014087899900ca180c348863112a617042e185bb04f6130c2b289871285130e666899904f20a5c2e085c30abe07fa13dcccd129a0cb4602810f13320194302867b0d26180c34886310c021a7c32685fd0d5e195c4a988af04aa094415b84bb0986131c2b6869d0d321a3c13d89430aa20f14289850a84f705f40bc821f002609ec1b6829706e207fc2a483c4856f14e428782b687f701f403b807f129a25740cf88e486c7016c2dd8363186a0fea38cc0170091140e38d85330e310fee02d8c05021e09d468980650c0a19ec34986010d3e19342b78199177215dc27384430b763504457892f0996207429c825504a2143c4a682b792de0adc1fd43638b76340a0a3c0650c0a19ec34986010d3e1854324816f0a72051c113854b0d35066602d8447088630140878223132a01fc1b181b100ca180c34886310a06252c0cc897903aa072c49d8c1f12b506662238995133617042e185bb04ae06640e48b908333111c0cc899a8a073014087899500fe06c403286050cf61a4c4cd88b30b82170c2dd81d1199a071c4bc893b0aca256c2a8881f0a72302412a82510992131428a869a86c7111c4ca807f00b6266c2218c05021e088c1b18d11129606fc03285ff0c02180c358869f0d22186430a86310a062ec44bc8c15985a078a5d8c995133617042e185bb04ae01cc0468b918aca256c4c3c551103d140e0df82230b7624ec28189790c9731f414a4503927605140df88b3021e095c0c2827904fa145413785030c950d8e223899500fe016c4cd8c05021e088c2dd806b07720c1c688894b037e019430086030d3e1a4430a863106c6346c14a821f181e24ec116896886c7111c4cd81bf132a043c2e085c304ae09e414b855f0b76207c2a881ff12b5066612b810f037e09f410f84471276089406383d080b7016c0cc8bb907620dac1b7898f06e20ac415d898700360c9c4ce807f07360d8c0d881d912fa04343284363873601fc2a185470a9212ec1e28b9112dd06ce03e83a119f9066602d8997088a22d44ce807f073206cc03881b1039a075c0ec81d312be24fc4be894f028a043432480650976180429f869f0a9218546048c0f03320654283864a8367016c4ce807f044616ec0d985430a9234444a7836300c20434628897d052a0a44616821f04720a5c4af893f03cb07945d88c0e86c7151c25d805b132e0e6403f836312fa31bc4c0898f1a1224fc0dd8d1893030e6415a896e86c7151c25d839900fe06f403286010d3e193430a836312de263c6848c61127d25be196830a8367016c4cb899d076a263c60a897d1a22253c0d98d4f18a106ce2dd822305220cb402d8997056a0e6403f8c6f061612ec2a08549130206cc4af82a112dd26061cc80650bfa1abc32b898098df265c1cc807f0c9a1a7c3008065036630b44af4c1580b60ed44c7832d056a0e6403f810d1a22253c0de80650bfa1804357869f0cae193418584bb0a8215244c0c361078924de1d38c6f126d237e03e807711bd24de326861506160c9c630893680b7016c0ec81b100e2111c4c08d1b12f225ec4c1c36b06e230ca4c0c05b03ae07340d880710886111c0878c151a022ee41b5836f06e20aec69a84bb0a7e15244c0895d131a260c03e83a700360c9c328c65100c92606087807f073a30cc03289810bfa0ce43578d438cae0f1269ac10f1a6a25744c6898300fa0e9c69bc32718d934d6087807f073a30cc68c89389a0322cc4ca895b127601fc1ce814500ca19242fe860109761abc34f853f0c4218542a481e102d614540ca84990c95305602d81d3088e34da02dc2230b8a17042e18d010a86016c1b58c1506dd016e680854300b6111c4bc8c2d1a49340602d8447076a0ec44c58d471a69016e11185c50b82170c6aa805a982b0aec6a9807280b7350c0de8d4b088e043c60a83d1132a024c03f839d00ca17f42ff86010d5e1ac434f86570c1a1864326861501c2016c2a185470a9212ec6a8898b1a1224ec112814502e1016e4ca839d00d60ed44c5832d1a02016c0c24d4b982a088c2e285c10b86350c0de8d4b1aab0ec41b5836f00e6150c15d8d539a920e526a5c447021e265403f839d00ca17f430086af0d3e195c30a8d4b0a86151c2a484bb1aa2262c6848c61127535461ce807f065a353623a83c89a97111c4ca807f021e0e7403286010d3e19342ff86b10c321834111806b076a262c1968d01030a016c070808f018934060a18005028a0c2c680893a80b703c42e285c30326352c02a805b005a0e2a6a5c5c50b8616ec1c888e30086203a6a1c4471a86351469bcd37188d350e2dd8c35129530566a18c1503b235344be4c159a9a25f460a896e9a87350c6a883b106d60dc46a581b103b225ec6198d1a9a97170c6a883b106d617141b782bb1a960e526a8cd43088e25e40ec8c1512d1))) (q (ReplayFast.packedGroup 6 0x25f2348cc4b00c918c60dd8c0e8c0b071c039460380ca17f435785eb006e0004324456d8b760634262c1f300e5110e046813a853313044d440db890604ea02dc0db0886016a13ec5c10b86076465342798b82170c14c40df811a152a02dc0df04fa016a06fc0db00b617042e183b3076e131c06f84c504f225642b285398aa21e5a13cc22300e216ec06d805b07661a4c06fc0db00b60edc26383b30aee15bc06f897b04f2078c49e84e70993132c3c94279844601c42dd80db01be25ec14882a112d5037e06d805b076e131c1d780df04f213240f1850512f1132602d83b70b82170c13c856501b6131c06f832d075e0ecc06c85770ade139c282822312b63204633427981b6016c06f83af00e2088c2dd827912f20a44150896884f3016c1db80db033f141426340df80b60edc06d819f01be33340f1894681bf016c1db85c10b86067c2b2832d01b6131c1d980d90aee15bc2738279006a250c49784cb01bd067e06d819f199a26444a3419f81b6016c1db84c7075e0ecc2bb856f09ce1324301856d0a72067c61689468adb17142e1804106ea0e442b64603990231c22b6c5bb101d132606d805b072e01c411185bb01ba13240df8539033e251c14882a1128914e666f88dc8993016c1d7835399be252a0dfc01706ea011c2fb86b10cb206fa06dc05b0446036c03f835308e631e2262c3b313190d4e02d80db00ee01fc472807d12ba140412b8075044600d42bb856f0b760c1c264847d0a9609ec29c89a109ce0dac49e83810916132c26283531011152e0e480728993016c1d784c88a730c1c13d89950a0a2682280c8e5033e253213dc5770ade09ea264c0db00fe01dc03e805b044e26544ae88e5033e14144a644c586620c9c4c244c386720f0a222c1d71a110fee11287dc86bf0d7c2404363897619221afc3b3076e264a14cc1d7194d036e1b180da84f707342718546844f0edc4d041bf865a343c1e140db80b6036c1118c6481b7036c0df839f074a26520dfc0db038a043402d822300ca17f430086030d5e1a7c34886570c9a18c40df8ccd1296089c666827d04f625344a18551065a343c1e4427d8446120213dc1c9199a0714035894d065a260425d8477090605f41e4821f19fd06fe06d805b037e016c13cc2231a2201c42404255876609460468072837f071408680650c021a7c3268223129624bc0df8227851e25220dfc4cb1302253206dc05b01b6266c6948953199a09d4689810d044601942fe86af0bd606fc1478992837f06fc19689a0837f088c2dd8037002e1204474807118d106660db81c11261051e2e085c303a6329a06dc223076e120202dc05b0332036c5dc898f028e0954128897d037e318c62841bf934e089c0df83a9028a132c324425184aa043412b825084ab01fc4ce4251934e09444af899d0b82170c2dd85510aca207a128cbb9134e263c1d481bf00ca180434f864d0c2a094430186910c6207244ce825512de12ec69e817c84ab0724158836f00d6130a128c9a7037e263c111893f028a132c0b8821f044a031c48a414780b606644d380db1772263c1d4894f199a24fc0e184cb04a230e44be810d028d09460cc894f00fa0fec0e3895e828f051c5dc8c6d131d051e5dc898f065a267206dc05b0332269c4cb80db00fa01dc4af88e7028e067e0e3819e81b7016c0cc89a7132e036c4be8c39028d089e49f8d2f03c5036e02d8199134e036c666814681b7016c0cc89a701b6051e282894e81b7066449f805b134e0e9408681c500ca180c3488631088a22d406d895f04f6152c0a3827d04f2089c11082990a021a6a0a3c54b021a071412a8251028e1324262869a84f707142dd8c0904a7064c65c40db8bfe1ac42ef85fd0d5e17d40cc85bb038e067c0c6819111ce064c0a180170e3201141af80db000d066602d827b04a60d8c0cc807f182a25ea0ccc27b00b606641298363098e06fc602810f00ca17f430086af0d3e195c326853903c6346c281897a8a73016c602810f04f606641298363098e06fc03286010d3e19342fe86af0cae14e45dc856d0a070cb428182b68a7325ec621896a8a0714cc6a642b7865a25bc15884751a720db212cc06b03fd094e13d825306c6096403e807f12f6072c4ae425980b6066413d825306c6131c038836f05760ac40d88bb9180a043c03286010d3e193428181cb04b224dc26582b68a07016c2638d1b126a24344ba42538a72094c221c07d00fe25ec616895c84a709ec02d853903322ee4602810f04a60964602810f098e06fc03286010d3e185422184cb18c1110e49a82b7992e24ca12cc9771272307c4ac425380b63014087827b0a72131c0df80650c021a7c30a856f03322ee42bb84e70b761814129881d0ada132c616893484a7043c0df80650886096412982b70a051a4e4bb82910542259a302c69d13190ade15b856c8a07088c2dd89350a060a4215bc6050cf61a4c300869f0c2a19340df82230b76051426582b702e222c410f82948d3b06fc11185bb127a25ec0a284cb052a087c0b8456d985a25da29cc27b06c7095c2dd874a84f7016c13d8363199a30544a3436380b609ec2638199180a043c1b1853900e206c40e881c706de346c49a89570576132c03e8d3712e914e668883628a070a8449944c792e625fa1b1c27b03322ee44a384c700b6254c49781c31a82) (q (ReplayFast.packedGroup 6 0x1a440b585330286207a0dfc07d00b616ec0df800f031e064c0f08551125106fe11180c4800f051c1288007199a24dc12a89370b76088c0778097181a0c1c2f2822111f2088c2408c0d0b76088c0778097185603c41138945037e14144744221926e16ec11180ef012e303447c81b304421414685422187fa253a0d9c957122d023e4ad89631285001e0a3805b0366001c45982b7115e089a003c147036616ec11180ef012e003c60682210902051c0d98c0d0b76088c077800f012e0884047814704a2344c0d98c0d0af615bc1228255060e17940038d2b196a064c183856f0aee139c4b38c0b099631c413b8690800f06cc60682550b76088c077800f012e088418385e5000e23dc4b5814519021922110c5bb00e206444af41b3860e15bc2bb84e700b624b42648918832b016c2dd80710322050c324816d1166000c1968226828f09440d9827903660adc0d98223090209440d98147181a088c2dd80ef012e065448180cb11d9065612881b3028e303411182550b7603bc04b819503a606644a28363044223e21b1cd250a7d08860a28363074623f20cac5c10b86329a0a3c19900b6088c49389190902016c0a3891b028a13fc283891d00fa22b4459892b12aa192403283630c0214fc34f85490c2a302460781950b2a0884220869a856f016c1118481116509561118c4511bd001e15a83a10332088c60680650bfe1804358869f0bbe18542808007011f324448140078b76088c0778097011e30340a28007003223ac1128c0e8367094411185bb076a095460680ef012e239c12885bb00e2088c12a80ef001e06442f18097181a016c1db88b3056e05e425d81b28bc734346908942836724544cf89950366257215bc5bb0446094412a80ef012e303415b8913019623ea15bc251033215b403888b484ab016c1db88b30ada0ed41cb806b00e2088c48e8927125224940db88b10bc60cb4032837106e60dd425d85fd124623642a086af005a01642a4865703260f246528483052e04fa128c05b044616ec12889210fba32fa128c223056e037c15b805b044616ec498825117720dbc492801101dd094612a82b70446254412881c70b76088c0778097181a25ac47c896f8b76088c0778097181a14144a2496b8b76088c0778097181a25624b4c5330f2d24c615b8223090224c24a8ccdf126d24c612a8d13056e016c11188b312620d741b7801105620aec5fa8923125a31ec19383a90616193434f86010ada0192498c56f04aa0adc111857b12a224c46068251048a071c47b89670a0a34cc4cb4967981a342a4a8c25500b622cc68982b7044615ec2b785bb12ce30340778251048a025c0e388f712a225641fe8c4e92cf01fc18385e500b624b448c89270996178a49bc05b1a0d24c602d8928856f016c15b822700e2095411185bb126224a460680ef001e025c0c88c8912bd089e038805b044616ec11383af125226540778505001e06444a64931856e016c4948937133923de2b78577060e139c49c8930856f0adc12a8071044616ec47b8c0d01de003c04b819112be2ee4473c8e7121d257e4a289590a0a23e24a2c035194523de02d8925125a2ee466f8cb0856f01c412a82230b7623dc60680ef001e025c0c88999115e05e425d82b7075e257c48ac07f072e178c47cc911019623e215bc25511ee22bc2dd822301de003c038817909760c1c1dc805b116616ec038822311ee03bc00781911332025c606807f072e01942fe86010d5e1a7c32b864d056e23f648a80cb11f922be2dd8071044603bc0078191012e30342bd856f048a25141d788af12bf044448b891112af141448248af9332255c49c88af0996256648b88ff819623fa4abc3070ade15dc273807f072e178c49d890d921a24424a2cc0d0af615bc12283070b7601c411180ef001e0644008839700b622cc1dc836d06e225144a848e9988a23a24a8c3070ade15dc27389a7127e2454265890c928b2664196807f186124e64a984cb125d24c64978905121b08943fb48f780fe0e5c02d892d038a23dc6668cb1075e22cc49580650bfa1804357869f0cae193428148f780b624b466f8cb1075e016c496891909960c1c0e2807f072e22cc1dc892b00ca17f430086af0d3e195c32682b691eb0704497425584aa016c472ccbf124216ec11187dd81de025c06588f484ab15b412a81cd044609422b6c05b044601dc03f88e5188a24a212ac05b076e22cc1da83b1072e09540de81cd11ee15b43ee48f780b6088c2dd88ef924a3034077890f012e239e06588f68adb016c2b648b580b60edc45983b1072e15b645a8927132e3034699425584aa333402d891b0a03303448285bb044603bc04b80cb11dd095628081cd00b6088c473827b0a8e150c18384bb0ada311c4a6892f12a20e640e0834504aa22cc30148e78a02073402d83b1076e0ed449888e7121a22cc0e089388a0301dc03f850092730e5c0e6805b116a1f7649487dd126f30341fe891291cf016c11185bb124a239c4a4493180b6088c2dd891911ce24ba486c05b044616ec493894b11cf317407748b586c222c2459c111022a2454606892a91630cb42f18065097617f42a086af0a92350a2f1c5e3130122be64a8940903f063c0c98c08901f0ae418a480980e216ec0c8818d0286064c61f47dd876e267234ec94f07662522349c10d021e) (ReplayFast.packedGroup 6 0x1e66f800680b731d40244007800e016c683810d12f2067c4a3405b80c2248402d88b280c31a4c02dc28f037d001e001800700b6341c030808f028e231c4b2808b0552050e0a18138828f15ec2b782450b76095c0a3893b07f624420a3c307028d05be22383d1044a24fa0a3c4470a0a0d7c4d3408f80c2016c047819f12f1023e2b7805b0aee139c0308d070af6001c12285bb04ae023c49d89111336320411287da811f018402d8d070af615bc003824504ae023c0a382250365051e2828940811f15bc2bb84e70b761f6c28289410532264a030c05b1a0e15ec2b78007048a251c4978905044a0184183828f1a8101862bb856f1292139c49c87f680b7001c00181cd00b622f40458061120206fc49283fd1255016e003805b028e0ed424081cd011e022c03941478af615bc12281bf011e051c4bb890b12f9051e0df825707a2051c4c583fd132d051e2e285c30b760f44223893f131e08941b083f90fb2268c1c8838b00420d3a047c00308f5016e0e680031182022c02d8061876a01ca02dc905037e32b2003c00700b6018c04780611749023e2bd856f011d050e309803a81fb141422389a680c7000c465850511a9016e0e6808d00e6000c031805b1179023e154823d193e030a031c3b70006018c223805b11a1018e001805b119501863098b9a80b7327c06240079236016c64e80031182252c4a983a5000e018c03280611299018e00188c112a60e9404586010d3e1934223869d056a24e4185831f007a0024062405b8006230404581cd00e60edc02d406180f6237402fc0211925016e4a58d3f1235001e00381bd037624d2003c8f5128d000e0038c2d00b6000c0ca800680b7001c00182230b76075414a822d1966001c00182230b76075414a8239199a03f46298937185a051a001c007044616ec0478003181a03bc008836f00e2320a001c08f02de03f402f8061000e016c11185bb12322474001891b03a20a4414a8191052e087c009880906dd000e0b7805b123a24640478bb9124a0d7407e806300be0184003814312e631ec6308003065a24a20a1c0fd00be018400382230b7607641d88291052a150c14b821f0a920792047c007044616ec0a180ef001e316c0a1822302de001c0f08973011e311461d87310a0214140cb88e283c3001c60681d91905050e0b780fd00be0184003805b044616ec48c891d03c230640e8819103260a4414a8143186d078602d892701fa017c0308007044616ec49b891b03b20a4414a8297043e079460885490c2e150c2a0867b076a12ec3278929130224920dfc3b704f503f600381bf0ada03f41148195832a078a07ec1bf044616ec07e80ef00220dbc03881e081fb06fc0b78bb9000e016c48c8925123a06d407e89730752132c60b8d1c837f001c0df82271952001c11185bb03aa0a5411688f3000e088c2dd81d5052a08b402d8908845330b40034227800e06fc11185bb03aa0a54116805b123d06fe003857b0ade06fc1138c0d04aa33b465b82a10481089e03e800700b633520dfc007037e06c41138c0d1905089e2dd8007044606c4148805b123206d465d891c837f001c11185bb037e03bc0078c5b044e05bc00380350b7608a44b9808f07520e9429b8535188e1d2c0c08bb28453089c1cb800702de09f2113c16f000e06fc0f081d103b2023c4b985010a0a307c49d41e1981a320c00341bf82de016c48e8927123206fc1cc8928837f016c00382230b76019460b8601126e246c34f81d90c2a192a0b7c00700b6088c2bd856f0b76072c1488295054232f4120400780b6001c4724147876e09e2003c25100b6088c0038147199a178c0ca816f17720d7402d82230b7606fc6018c49124a01f4077801106de0db41cb83af06e201944c688e10bfa1544357865708ea0f1a0dfc2230b7607840df80ef04aa004404b836f06da0e5c1d783711a56256403285fd0d5e195c114832d044315441e241bf80b6088c48e8901125a01f41d480650bfa1804357869f0cae19340df83fd090224aa0f0c05b0446303448e892d00fa0ea403285fd0c021abc34f86570c9a06fc1b78011018906fe02d892d0752247403e83af1252140c4954195876209e20a3c00700b6088c0a3816f98ca22ca0a3c0071772016c11185bb11de0944003819901fa088c2dd8147181a03bc008836f115e0ebc1144147833203f41ae805b125a247448c8c7b075201f468e814706de0aec49183270c05051e02d892d07520d7463d8195123103f65dc805b04460ec41b7801105762fd4491891d124a006c193807d006e17ac35785fd00ca0e6c4944007828e001c66689370b76088c0778097181a23e40a38007199a24dc2dd822301de025c6068ccd036600d447f85051945001e003814704a2016c1118d13037e303407e811111660a3c48740fd84a2051c0038d13037e16ec11180ef012e303447c81471a26094400381bf044203f41d28d2881fb32d40c985bb044603bc04b8c2b01e2095460680650bfa1abc2fa8959044e05bc07e80450346236a0b7c0650c021a7c30a85fd0d5e18842fa819303c214cc324816f06c2000411280490346235a113c907019623c2110c5bb044603bc04b8c0d12de25620dfc05b044624b449b891d124e249448c83a5037e0a3c45941bf80fa016c2dd80650bfa1804357869f0c4218540df8901044a)))) (q (q (ReplayFast.packedGroup 6 0x1f6a474c46507d9239e2cd88e58b9e16ca471c2e707e923862b785cc91bf0fb446ec57d097107460e8829291b7173c2e643058a4615a217dc2fb001a0c122acc4410bce156246cc02d0702235e15d82fc91ab16fc26348d38ba21732468c5710b61233e2288486919b0bb41fa48cb8bb21242464c57d097200cc15e82fc918f17542e648c58cfa1212461c2ed1789230633183d489ff0b6427f8658917f175c2e648bd85e6347a45dc0b507e522e624f849d002922de20d83d3059a0e52262c1eb09891136229844c916b333c14e412d826604b403948b3811a04e2458c50d0b9922be66285a2915b081c130481f8296062a404c44b0cea1f763528bdc8a17125c28547db8bb217323ecc08500e51b0615c834906291afe01680568d7b0dac1b782bb02811aee35e810b0d751af635e8a5d02262a6235ec111021a045452f46bb821e043453d46b980fe01dc03e8a1e8d6f008402b46b5806605a400980b706051ace03580690a851ac60b482090439197615c865c809301ec00f837900911abe08c82a5027d1a9e094847e8d3f133c26a8582894b12942c1469d88da173234dc2c50586160a34cc1bd185d1a4e0d38c068d23188417e468f855a1732346c3b306391a26092807283fb07340fe85250aba1732343c1cd03ed1a0e03681388d0314942e6467b88d6173233cc293041a099a337c28300e5199e09486668cdb00cc17e430b818a004418a416d8c420c02002c16d000a0c2a333c1d9174519761d983148cab0de4023465388d60fba327c2170b05193603480670521192e0d685cc8c930ae417e464780260bfa320c14d02d118f615c831c8c370ed415c83168487090c30d463b83b20a42319c2b905fd18c626485f70539188615f82bd0b05187e01581ad0712016230cc10f0bf9185e2e785b88487321c318423b847615d412144c380fe130a30ac46f1775184e2dd8bc08c1f0d0c5d644ad8b0e12b2257c587095d0f5e2c483d687b316241ec43d58b120f522d2c5850b4916a62c285a887a716241e9460d84de2da2258c587096112a62c384a88957161c255460b8d4e19b2303c6a70d0d11ee35b847a8c031adc32945ff8d6e183a2fec6af1a4517de31e863a8bd718f430545e58d061a022f1c6830cf1177e341866e8b7f1a0c333456d8d321a3a29bc6990ca914d634c86888a0f1b0434645038c661972280c6330c8d13fe358864089931afc2df44c78d7a16fa23dc6b50b7d111635985be88831aec2df43fb8d7216fa131c5bb04c509962dd826484c316ec13043d186ba02421d2c10d11650e8e0018c98874316645f2436385822ea21afc02517250d3e013834e86a7000c46a42b78006234215ac003119d0a6600188cc852b000c465427d8006232213cc0031185095e00188c084ab000c45d4253800622e2128c003116d08a600188bc844f000c46342238006234a0f2c1191849078e34c861e83c317542b441bf855617342948168837717645be40c38232030a0d9c52d0715067e246848f0b99066608e848b0275065608e848082df17241574091985a001a031cc0f03023082003c063000e000c2dd811701de00245cd88cb118e045c61580f701e231146068003118622ec65088b7117206dc088801d02de01142fb86b10bfe0244466416f8006064c0cb8cb51181018e0318007181a15ec2b785bb022e03bc0078cc9047e0aa4673414380220c0a031c5bb000e045c0778009011a30342bd856f048a000c031803b118d018e2dd811701de00246228c0d00c5038600188c480c7023401d80030b8a170c45f88cb117608941b083910fd1001e6688063000e333407080031196067c46a40e18006075c657847a80c7050c0318007000633340704143800e33440a14147823201ca0a1c003011a11ec08e83b70a9503f60a4816880cb000c04788c680c30ed42224007800e000c6694007800e000c66888c6807b009401f400782de001c0308195023a06cc0a380fd074a0664086800300ca22fc5c2893d0112154409c813f0c26120c01e831f079219743198607012101960868007033201840ca85c10b8615940d9811d028e03f40a183a50006313446680650aa2180434f864d0376021400188cd074a047414788c9027e0ad4265830b09160ca446741bb800623342e285c3116e0e441ba8878828702240a141b3821a0a5c0a381b301fa334400185bb04a631620d9c14719a2067e0018505118106560ca816f800605ba0cac003088e3344468416f99a2232a0a3c00319a22352031ccd100c503f60018cd11185018603081d31a21038666888c080c3001c00180611196252c12b805f1296256c2e185bb035e238c0cb87a880c3001c668806081230e6464740618332043400188bf119a230446180810732095c0a280650bfe1ac43068619030a064c0cb88b70056301c04288b900aa024407880e0800f001c001808f1179001e00380610006231c0338c00811f00945de4061800e15ec2b7806112760464122891106a608942dd8d1680c3337c003811d0af615bc07e824500c20c1c003806f000617142e1847b1a8205bc12b808f07160d2c40740fd8232001a047c5bb06c21f62030c00700de09ec0308979098e141466f894680c315bc003806f04f615dc273857b00c224ec4cd8c81023209144864061800e0474003806f04f603f466f8c1b129d) (q (ReplayFast.packedGroup 6 0xb341f94b839706168a62fc52312a51c561d885628e0f1c1c43984630e291c1e22d845d0e0d30de2918c3698bb11544374c598a2614444354bb38a4e2eca384c45108ae1c2253dc55f14f6158a49bc51f08f51a2e25889370d152fae2378bea98a71c041b54c518b762e1a627c0330601313613784c69897021402a4c21988a3082624c3b10abd19e6233849084cb03a433c82648a1705fc2854c4783ee158a622ccf50ad1310e67c8568987f15fc3094c39811a1a0c0fb48d58b12235202ec02b00b9159e1638566986f173c2af4c3589c2158c4ca8cc298671444619470180e201ac380427f841a09fc1314c338a2a144c3dd470183ee30ba37fc70118661bfc22d87089867117423188688e03117c22c84610e0130c613a829a985f0ec42b24c2b8b7608344794c2586a2009c1ac4c218762151a33cc0e90cf1256e24b851112b5307e16380a50029306e035836e982f13cc3c34c15815e0052608c06f052522ee23582f51175300e036806f1805303e0908290918b19cc462450b8a22142a606c2c906dd22de23786a30cc222da602c5bf0d15007600e805a98070644009836e98030ba44a94bf5859a12e208fc11f013a03a25f2c3b10a852f6623d86a30b512f3624d860f8b321372197c32f0c1d11362268bd907a5169e05585a6978310cc2484bbb822e01ca5d9c1f115390bde17b839485af01fc16b437f88c60dfa5d8c42912bd1a66086869896a7022401e4171822205c24cdc51116a503ce13680f28d5f0234357498b8666262a4cbc9971335241e27589068cab01ec32a4915839624525d6c5250ad124b6232892c9753048c074498988de26225d2c119018912be28884ae92f702744bd49518a1e2542478c4e911e11c6603b8718972f17445cb40ed8b7603b400880eb00de0dbc0908006971716145c54ba3876e074c0394b9387661b025c8c5e916ed2e3e21684909713083411e4b85806a0b341aa4b69839205f20bdc14902f51bce10382628dd31ba4134826d0de52b065878b1f0a0a2b025a9c2d5095d21d628785130a2221d25a2c46507dd215e27b8856967b167418c489d89ee13c427d889c961b0cb44d148618a6621824cac59d093613724c6c76709de1d8a197c98d065d183e4c68a050c1e28224c6c995131921663b0885789f61e2a169c2d505a61d6a42ac4e909ee13d442f46b790b2215c42a408381061ada57fc14b02d103ce22b80f29587160c3108abf8946005254ec5d70ac92a660a88bcc950304640428c5e94f707dc29381fe94c7023409c813f03ee07fc2a0c4690baa264a29fc53f00e2150252fc02d00a929762058411082e220a50fc13b0fb604e250dc03d175601ac0068314942f11ac1f94a1181f2015a505c45307a506160c2848893fb0f3c2c149dd8a522e1a4d4c5730b0209124d3cb1d161a141455f429f83ba09bc14f49a393460ce419f8b4e93472ce41a28b3c93430cdc4fa498b8656262a2eecb8908de0fca1e3c5dd078d267e0c08b6c933b163c5ee499b93362cec1a38b3c93370cf419f8b52932f0c9c1998331168d2656198832d06662d6a4c9c5270b990f461e88294932327f41bb89ae931f114c1ea498d931a0d0c1a28b52931b2d2c1a38b4e93170c944f744e5864e2d12270c4e50ae213824c4c52d00a60e524c3c5230971092e2cd824b12792616196832b1415260e29585cc9303093449e497f82c607ea4bec49b09c518a6314829c92f7047c06242d7878600fe16b865a8043008401f4979801a004c4bbcb6f07e125d61da831692e701bc035813e92df01ac034854692d70e044b3c2bb06d1054e0a9817692c70a8c13045678592160a2b1c5630b8e159a01fc083007d257e45a85a892bb0ec4164836892b711042b6850892b315b433b4957818a09124aac5bb0b990dfe139837e92a7126c25c48d7897200cc46b437f8a42010c220853706fd254629984990a11253e2968053035d253616f82f10029050e0048142929700b402e494995fe27741938b06928f166449e49458b0a109422e892a9287118405589289283250450d8373142d25061ba8377150124fe2cc85b2927b174c2d9493b8b02087249cc185090d24de2df83d2926b148c2e6493186c22daa497c46f072124b621683ec92571f741fd44ab892e12aa115c597045524a620583d4924f06041b08ac314c6089454e49258882179c2aa4923888212a629a84a882b309ac0ac48c191820fea46ac8d507a50f860468921029233242ce81c902d207dc0fd8523093612e415282050d1e160c10e823f07c2040c5cc492183921a5a3bbc02d00b10b463bb876b04b70b443ae41598a2a06042228c8d04b5055e0ab81590b05247e2c1815904cd24765b5840f123711d448cc6730cfa121a48bc08d055207da48ac08d1227046c0394911811a243e08e8072921b0ed418d490b838e062a484c1c7033a0632483c4f909ea2172478c51711e1215e27784f309d6215a482c26f053912be24b84ae920700cc0b6490186ea0dcc50848ff8b0a2dc41378cc491fb09bc0ee8b8e91f7005c1ba804691f3072c0fb48f783960a4a0c2c5e5098d05160cb8145030923d6019801491e71284317c59d0b0505c60de8145044a18bc0b84201823e027406441f9840201a40fc47ff82061732374c6e904e21ffa478c495095523be2e985cc91db11942e648eb88ca) (ReplayFast.packedGroup 6 0x2dea338ca991159013e103804e8cc7154c604463989422afa30ec52505ce0e2a306cc690029181e17083f2809f013c3c245e380660bfc29ac01302d111062888440809f184c06c804f01ff103c07f450b80661902257c29303b2075427044ab8a4a0e52027c04f0f31113623a87c50a1511062d186a30d0a12aa206c24f04390856098807282af3014257404f881a013c0ab889283c708346338b8882ff09242db415782fe055c2068207049a087405b8b9d080621cc226888482ff16ec23787d502ae1034103824d043a02a405b8675112e221449486650a6a23c44a3889482af05fc20681571112036441c87cb18c6161c10a85e31991055e0bf8207081a013c220815703c511063dc86630f81078e206820702fe078c4348587042a178c66480d90ced078e30e883082ff081c206846f02fe222405b80e701ca087406282490c0d05fe206817f0f95055e2cd863904920a2c0ab821d01ce00bc3e6417f881a11bc2dd87d5107219c4456817f0cea09bc28885870882078c30688968ce316ec3ea82750ce219d622988848ce314442c386748cc7102c226461d881620aa303c5bb0faa198c0fc87270ce21e0c13785110c3a181c25584f70ebd19d647e87828ce31f8441b86710e9e19d2415c44d105522262368207016e325a441c46f0fa9202623a8808907f173c417c59b17f12026228841112322daa243c45108ea1044243867d0ce624c23e6c0c501fa09020c2c3bf0309112e28785150a221f32206c40d01b21044228891b08951f5629288da8d1716ec48f8bbe8cef334c3794675817e299a338c4f70e99198e2378431016e238a2b6c3b10ace0dba285cce716f10dee1b0837a889b0d8416a8a0b089a199406c856d0a16099a2dfc62105fd156605f87ea82af16ec5df8267001e055a242c569011e0d520abc013079e055a222c2d50d15101e0eb815285ef16ec5e842158a2a313207fc58f1011013e3c2804f080e0854656886901fe1dfc2228485040e21e42ac867505ed156620d86a50cc62e2c1ea87f90152332a222c2070b0a1114242c77508360d8424244458f7a21e43ea883f04de111433882f78ab22dea07fc78505ee03fc4ab85d30f3103fe65680ff111e03fc203887b083a16fc10a88aa8b7f0d842288485877e320a213c451190103fe17b8cad0ba611442dd8207049a16cc10e8b9d0b32184c054840301b203fc63e844b0cea19dc331856d07aa222217bc40705ee0ba44a842f7995a1dfc20382150f2e322423a858908a20bdc41787bf04de107449c42f788a20d841df84490ce619f420e8484842b059c17b8215130e039c678441f87761222203c04f080e109c4418cad17ea21cc429888506c20b3c20f8a0b089a16fc06c86ab04fe2dc43f94bf5991232b443487690eea33143bf4883995a2264433888f11061144662804f10f521be1ae838a884f013c21347c5859a0e2a213ccad084e22142138cb5080e22643e5883904de324a2acc0d90c25109e6568869080e15643db886f111e1f1442788350776161413784268ab332b4203820702ce184c2ac852301b221a46448cab083233f441787bf04de0bdc5fa88d48ab3081c30980d910d21ef42c48cab19fa20bc43d88790f7e13ec1e081dd04de1562655c5891a0233fc42348c584922fa2206c2070c25101e203804f809e25441718caa880f101c4398cad080e21bc67c8407195a21a442384190b1232243df882f04de11d449c4407995a081c30980d9081a221442982cf080e32ea206c371195a081c30980d910d2340c42783bb081a2312681c51319f232b41b88869040e184c06c8cfd0b1233fc680c82904de1ed267fc4450ce22dea67ec2cf083232ea67cccad0ba6093467ac4370b71339e33a86631415337e23a8bce99ab253425c4951809e14a417b84b8911321bc444888d06c22542669c11b03a3099c0e882628d2b07742ab45078a0e1a523a7c1dd0e9d333e0a484e299932dec4394c3f875e0da210ac5230c2630fc10982151299242e0a5890a90d3114c4344cc586c2106416783bb07a60dec29b86648f6f144c28a87b6997f041c0428058997b0d8443d4cbb86c2113265bc00b00260bf2434c45108aa21a2317c49b0c5d324e22988531926107c46a4cb58a2614543dc4c9390e60b3c42942f7893e1274649404f88de14a402782f6996710a444248838a2a1f5a202c883080a103c659444d88a61132441c883081232d2441c8830826212265ac40710a132ce206884c996316442c687f6995f031411d4cad99460be41728cab82be324a462c44b08ea2312654c5851255329e1e68b8c994b171c25c4ca3816e11b464fc3f3193b0f3464cc3cb1719325e647811b04c5325664882629927324400a80e7177d324610982150029323e0838085027d2f461308bd10b05323617989669913144c28a87be990711d4640c8c516d51ef628985150a1e1ef2213c42703091f4e28a850f0fa531f629188da987f30fc25c4c5189c6137c618c3b5062930062948c0092af14a462846398b36083413082631532039407389568c3b077430e86390c1a05fc618826098f731cc1aa4c798b7600541098ac298e30aec1b64c6f8a4e2552636c1c90ac131a62ce84a30b051c4e22884570e25319e54c826098cb11ac02782f507292efe1338bbf04c5318e228845510e522be2c288ae98c3))) (q (ReplayFast.packedGroup 6 0x8144794003887e100c45e8523000602dc1f78579111e28d2001c43f080622f4010852300062e7c12bc5d5123e1242001c0410042148c5cf85d50f82223c001816718a62eac5b58007052a094465c83530546141412b89c2973f101421f4701846a160a21fc523087e1754020802117f205045cf82e30e020dba5fcc523087e1f042ea80410042223c62980070c9a0a8c01e8bd984f2095c1284abd85e60e5221fc43f146b22f405b8c9f12de0be40af843d118d25be17283cb07e519560b28562887f10fc3cc46018236193409f443f917a00842918655009e32e44b7843f0722180221fc21b087e2af45688a27032e1cc2300c0210caa059c5d5804f0a4610fc5ec8c5f097223e424e8a35141218044cb87b497b3008445e8107022e013c5e180ee92df148c5ec871512dd2f6646b849d06d92ece09482629487039c0568106946b2b8451a819719722b224ebc08d027d25be1b7849d05c612e24aac36309c123e63b484f30f2505960388164917b172418284690cab01040468419027d11f60138baa8857066c2af441980da30a218bc26f04d21ea2151c64d11f1066e4b7868682cb01ac0fb4041826a175c14b80210a461524020846d12aa17340cd819303e230ec0d7816502ba001c0c88d4517560d746018c2f03620d4c13c8227074611f41d48ca1074a315a0cdc5d70a4611b42e68579026204ac01e8251033609e412b8007117a0c5a12bcc190e62065c12b419b8bae148c0f68c2d000e22142af401f803e1952020c5d70042148c02089550b9a058c21f819b19a20ad413c82510856065c65c825683370d7c5ec40418042148c151804103e205740d7819103a62eca020c0410193148c2eb856880830a8c21f8cd1020604ac237844f0552010410e8be904160322020c42b083210240cd804081930324408c9d71486032c53742a381f6040c15187b7840e0872151c2a30de5066e135858503b61edc0c0819a80830104408442585760052020c41b0849008602085d717f204d40104bf98a4611b405b85cd0af20fcc0b382f302c6352402c40218082175c0108523020a10fc2e68bd9880a0ad2523c36f000d266e120823d024a0312493c21b01c11d7e033875e8f9707540bc40e383b2151a026c0e3148d01060b18927009a11bc01587cb0082148c5e8899b0971291e08c80a6933715c42bb838b181a15b40388c4692eb208413b87fa924f00ac0b1804118be2fe402c48d98b0a2f623e5c0410a46127425c47bf864a27da300c9750ac50c5e617836a808301042dd8523111e058c02740418a4601042ea816318b9010601687bf0c021efc010802d062e01040c987cb05fa101415a849b009a0b345c68bd111b215cc628892719c2158a493c4d9065e3024493496b9336291a493c67512d6213a46cc0ad043a18bc12747cb8082064c17180850eed1efe0208193062e126c291802d080610fc23682f305ca0fa41ee877700d2019c03580870c9a158c2b485c1031a323465f8c67002a2f4404e85830c5e162c26b87bf0ff62084493887a8f7f16145ee86a303263224631847b012309ac1378804808300b402080910c030b940af88c683fb2e345e88c04812323640208163062e00b401087bf05fa0134300846f0122335c0fe807106f918060208163062e00843df85630a760c5430047bf8572180619787b486fb0c5461a4041862e126c291802d059a0104201843f05e60b941ee81630eee021c2b485c117a2160c2c587d717ba1a8c30087cb0f7e0d841be4c67801e03ba226c59d1712160a18bc523089a064c18b85d518bb15a46228cf2980b02b410e4317889a064c0168c05087e008462e808703ee016403882e3062e313262ec44d032600b4602843f0042158c4b7805905c625d4626c32f0ed13026135826f0ff93016179877717f3021c5fac96f0ac52d7e15c8bd0900f1d143a582770eb1109621288068ceb114433a4b5584822afe050858292d7145446a444d805a00842918163089a021c02c81f7070201b41e8888f027d1ec65aa898516bd1ebe195834513a111362b1844d076225aa226c52302c615a42ea85c90ac600b4010896f00b20bcc1718b8d12ea02b421e842b157e0cbc06c87b1089a1eba5f9c0ad00292f46104820b002924ae2c28cb112552e261078b88885710ac20c4b89842200525bdc5470ac52b6e53383fd15b52afe6478973157d2de60eb817896d72fcc0034abf80da151a1bec45b06f9107e22d841e94f30d84439437d8a260df2463c46d16de005405783ee911f11a4463441990ce223c20c8898933729e406589e4931b167c2c14959820a1732497c053125d255e2cd88ae91a711a446940998132026c2c148af842208f23b2c98d0ec9146628c88ae8cdf163c2d24281850219ba4a8c4690fb524e62058415104524c62298c5c92530ecc1ac436586ca2e7a48fc39106cb1af41b28ba68857108c21587ae92371024209884e909b102c426491988161054427484d882a213247ec81f115923c61ac8c2500751fe62c887f8878f15441e348a780d2019c149488985720c62442c3b100e520e627688a6906f13e427a8764906302dc206482f817e29ba3eec3fb0b1e1f72415c68513351f862ce84de82af055c50547cd8ba220ba3e2c04f0f83175423489548f7316642e884330b611d7e03584808e9f11b41f7472792b2) (q (ReplayFast.packedGroup 6 0x2fc5444d3d8bae07d41824bc7978e267269cc599179a25f40eb8bfa8c7b0d6c31e835888ff047423f422b893625f426e81d719c1080e101822a9183162446043fb84e6146c1fd4b4b88c202ac5c883d493ef27dc5a54d218bae348269bc8a90a6622aa425c5870b12212a69ac2e9130d33e667c85689093104420584151091341e0188d069a670a345774bb782a222b413381d50e4f04841494509885e2eda1b0c3610e4e142253fc40f133927b6433840f10a5156e2ae855b0b991b962bf8211041e1b6e4a689868db31b9436d82690db11b96137826b0dc91e9e139826d0f4d1db64f7837513d90b4e4a08a7e85a30b4c168876c9a5f1a6c18a4c678016003c05d468380d21a0a168c2d105a60b3c3b04bcf816602b431c42d385a60b42450c36f071920a613b882890f700bc015810690e70814306c2950c1919fe04b80e88c17021402bc02900ad109e45083e708d61194201842710f621cc23a88c50fd22f3c305867f18cd109e23288a1084e0d846978809113134be218880910a5321e10580c294f311d43c2491d8d360c62213c46508061e141dd836108ea109a450c8a10b1e100c5ee846508d629e420186ab0bca319a450c91d08ca1e1244ec4650879193e32785b291372f4452385828f0f1e1c27484f10ec11e1e3b184f70f0d20e627687888d6f1adc44e883909f213cc44d4839913a2284253889d10712e0e64384f9170534ae1368ca885930b241b64d2988d61f52692c5250baa2df22d2c2770b4928de2eb852703e215a24dac2f5142d243e2e4839489930a742fb84630991230623080ab118121fe211887e875f0ebc48749b18b8e0aba420c20d1081204640889b1146e03444da49b1819e03344d8447f975e11fa547ca8f141a032c52c4d2380da05e2690c1f1055d27de190833913ed32ee1738cba9a3f0bb41f8857d130d347620482d508be0f4a643c4f9096124de1378936925f00240568cbe922714b402749078a5a24ba08ac39d022a17f242ac1d9122507260e48cc3188607da35bc6b7120e21544314c6b842e23d201fc01b067200fa0b5c027007500160da839b0656130466c865b18d6321c00240a38146029426d400180fa00040b5419184c6064226dc4d309b6160a148c4d10521206e1cf81c510351c0610880a10e01346e2e585689a3311941f94d1780fe1942689c3b506392afe0468146813f027c55f48f58c4223d2670c3b70a85298e08d8a62806f01fc01b4cd98102154c1e44a53875e33820e1c4bf03850c8619089f1065a2d0a190c321064e2802526cbe910fb00bc05d48358e0621ac079880c900b20d440280f30ded20f6211842910f9207641e881d04ee1fda3fac7f5107609dc40c4a1596e21fd2480c9011499284e5098a5306ee2852509c37906e6284a01fc07f007e180a5a6c07b06ea0e645a6804498bb00cc181460386e631720e1c1c30c052d3666c83c4902b099c09082608fdb1fb440a827710691b9e414827104d21b9a4f9c32d064227ca501ca0306662d320c2c45b03090f5620483d497af02ac1ea4b6d96e22f5c5b648ed8baa23b246ec2ed11ba24b2466c465085a2332688c42d1689343e292855e9a1b09344a3495b8b0e256a685c52d170d34262ba857f09b929060658a4093470ccc4d14d0787d20c02471c43111c5340e29484b891b7149c46d4d018a26118c23d4cff84e6117423d4cfd8922172c2af45a58b22169243fc42910fd33e651a855e8ac314f42b04cf38b3a0912678caaf14e608945794ce7822e110a670c2c706dd2ece11e8241024a2d5406246478016191a51ac3b71469048e0918bb299a7291c15d8006999711b41f94cc995d213045504cc580ee00da65dc46b07e932d62c4846108f532b6656878b0f2a13a43c84cad995a1e242778786995b13ac27a878e995707642a14ca1802e011264fc1c10bf9325e0048c9684bb080c12e4c9780220bfa0e7c52b097105460a881cf02ed324e08c8c8e875b0eb4160831c991b03f4641c205048e00bc10e4c3f857630fa302c125018d0a0614088ad0c0a0aba640c42308c232a2633c475119d17a62f4899c98bb0e641e24c5788ca17545c74c53816e2fa2623c46b0729310e1238be8981702041ce8c0a985300cc2124c19992a027400a44cb899612fc5824187830e013a5d4c5250a5a07e2110c0810441141e04e8ba8854f0a9c2e644cd8a0e1332606caab044a2bba03ec07d006d302653483fd15d1301617689869807148c5fcc2ed12a51af61b585250d792f062338bc0923b114448e461d88d61872384c4530e112e7e28884b0871f02545d241839772001a031c18300c50e361c785cb071924de2c3893696d707bc0f4807296a311541fd48b580622f0c05d4611841608722d2c8b50b491466277851881e7115c05583d50c2203ca51ac1cd1221281e621855e932f01b403785428f7f265c4f887bf1411270e5b18b510666281a4bac53d0ac5247e2b98575014d135e24e82e509710a4626b8582825304a414848f38b3a138a001c1630005235e08b80ee917b13043b14841842203ba21fc9751081095e1b5800683fb00540738c948043059c0fe4003917a10fc201800318be00cc010815f016e01065b783ee8043000c21f8403117a01040108b9f18be148c019849b0f82095c44782fd11ae339400382b9025a0a340ec8994852b) (ReplayFast.packedGroup 6 0x23cc18782050b1e1674523858317ba022e350866b0179009e2ce85770942133c1ac8351184a017c013803b0a4a022c2b485c90ada0e420edcd670b3a08142c781230b4210e452e84f909be158c0ed83170a9633cc13a864d0396303c1518161007625041ad80a9179e0b34384858517ba1a8c35686610bee0f64374829b08f61444419454b8a96106406081610c71152e06284c518250c5e2ce84df0afa158c1028d6305162d4426280e90d150a4626984d106b230945de8562851330cc18b8ca8825302cc647412785120a2c039409181221cc2091c4f90a960a44091806109163472091c291040a359c2a5853d0a7616740918129048a049c2404123852208146b3854b0a76048c24042919ace13e42a582051a362afc14880610806175429d853d091a308c402899317aa19c2402ccd3000e0d5402f86bc8ce3175429d853d025a30d45d6884310090a4626881730baa14ec29e812d040a16742dd82910ce2172c0f08d73045a087404c8a4c9ae722b40ce8a988ce308143388c6f045a2efc0528a4c957f359c2a5853b0a7a16746b982051846091455f8ba5186a304a6b9cd6709f2152c1028d1b080614ec29e812d0b7634944434d7192f61bca68dc53d0a76346c4ce814710aa01846794d1d86b230943af803a933b346c4784843908626722a5cd670baa158c68485cb0a4e1674687841902ca152a67dc205045e33ec0624887910e2674351877f0eea198468e454b840a2454046854b027209144bd892f018935be2be84a11aca0fba338cc6f0ce135b6003822d01c1359605c8d6494f717540358a7a96bb09c436c44f989f21da25a8c28b098a013a27cc4f90f19210e61985850d461a94421876b0dd22d42421c45310862d726b5c5d51a1d346e2ea808d1a3612421a1c34307e5221e4438b4b0e2d35a629d831109c1357e007820f047a357c1204c53848e314a6b3c78d09ea1e5a6b2c0b1002902f62ce857d0b0223cc1228307017a10026b1c20d04c625ec1224d6182e623ca6afc287018932d604a8240908709c465a46f9812e02ea181c6f90606210a5ffc11b17fe04ea414c0b71a9a2d12405c8670fcb20dc3f2859110b61ff620b84408df7114c22b86fa8fbf202c3ef880b10521ff2405c80b04ee1f92491c5871245357634e804e8def117437b4d5b80662dba5e3c40f178d356605389b50029355e1f98d55879a0f2c0b08d5382b60052511c4070439288664b88f4935b0464063499180d601bc09c48d788da0fbc1e6810686ef0ddc3b6c76d06ea0dcc510476d95ee0de451146298eda26441b9837913590dde5128b0906ee2be2083c8d7020d080e13b86290405354641b8b189a9f08046494d4d816e160420640e9982603a26a5c13700e535262c786f6899309c42644bc788ea2f1a37cc46108be1be26a3c22f0c0935161028d2e9a8716446544d418b221bda3b1c4eb0ec503d602180f4828314a40a04bf3822e03dc09c424385c205520a2c2430289298e1528a62816702cc5f94d098baa157a66ac1730fc126ae04a80c4813f027c062476d8eda26aa663c529037533162eb8934917f149445f4c0d88160f4a5e4cbc9085e15cc5a246958a661a52254c0b719411256332851709d212542544b8f981a29ba5a7c0b71276332a586c5990b6927ce2328b8e8f23119424845558a1e14cc2aa46df84d609b436f478b8ece1e2c276879089cb27cc50284e5169d101e2bf85750af6160427184071a1127ee01986b093e72c344f989fa91bf0bb421885b10b8e172446f4ca188da0fd2634c5710ae610c44614c5588c202ac1ea48598a9a154c571485788ca0f3a41bc857106e21643c448578f2a215c3b34841908209840774c358a4e078260bc42d150f11941fa4a1996de0fca163c42707e50a56163829481470c3c0518014928315f461a42d392820b4c50c8379150d2d7636c847a8eaf337410e472f8f2a1cbc0ee875687930e7c2a883c89693025462a80c4968304742484a4187c62e82438ca4113991c46388870508ba21c237bc585198d1bbe37b86ee958b2d24562850516810c0e231845f0df5009e013830295bb1adc58c44cb963e132c5574a5f96ba153c56e4743851a32440e8420b84162e921b0c73b0e86106c39c40878baa119c2b48391010e0d8251cc5750afe137a1b0c39114be0e2a06ec0dd06c118ae1d8896684bb09dc315825c936726cc0678a388def305c37b4c3b84ee18c261ac0a70c711c4622d84630e21097613b825c982f09dc3714be38afe084466a41bd838206f454d4be188d61a022cbc5970ff51a5628d869497af114c5eb483989e220e20a2c1b5028927ce19589f284430e7c11041a383462f82303c46b0c0d2f6661d8bd891c711ac4714bc1802e33125aac5d11781182e080860a8b1b15bc2bb853f09c60ed45dc8cab000d14662c68518923708445aa44458a221112426c91b10992cee1078c68967313e460b4a1185720b0c1f949f786c60e424fac5d718891afe04286be870302145084343805e2f8a19ac197194100b601682bb07020bfa0e9c1d3103d0ca629d831118690c8619a832106620ca419189ee866b27dc1a1833d066a27d21a1cb39068627aa4fbc9f7167534fe05a80af0c71305629482e9071519e62ea867883ab07540be469d8a4e1a7245dc52905e6135c4c3857d093e332c45d8c149513))))) (q (q (q (ReplayFast.packedGroup 6 0x35b214ac00f02c6003c2d0843d082e081414a8b5302be059c15a8b6f0c5d0a5610284170b4210f4007859d010e2d4c0b382b50c5e0a5425b86210d22290462185db170e04f214ac00f093616840b38205082e10f45a982b50c5e021c68180ff00d6016414a824712e50a5615a8be917420c4c14a832f06870ddc3ad427f8972170c2e5834281ff16746a280fe8253126c17c81f681ff26544be80f382ea150a043c00f02c6003c29180ff03c21754622808717a903763bf86d701e61d2a043c00f0a4603fc0438d090a62320c621815f0dd20254056809704fe04a41ed8d3519121dd43c986d70e96126406e41299886148c641815f0dd2025469e859d0652022c1438128810f003c0b180ff0baa003c2918c450ad2021c26b84d117a9171600482f90855127e6b283f28857135c25c857d0aee15c41a14087810e058c00740878b42003c00180ff010e23e21edc5230baa127c34585710afe0f6c12283050baa0a84215408798be00cc043801105c60af415d894b10e6334416440878936175429185c51ad62eb4043853b18ee1af2164c2c9000d0f660578cca81ff003c29183d90c76301424f82ed0afa135c6b280fe8c7718ec00783d90b421b9421c87608ec733441ad476192e6334431e47158dae09c43ac46e58a4634f4641815f08721b94374c94d117212e2372c5d7002223c436ccd130abd1a2e0bc8b7918d918ee2d0800f07b218ec291895318060b344348a5d0d131dfc5c883d28c7734d424e857105d230043728b8d02ce058c31d867100be19b41ad88bb087119c61c688a102ca1c52336c05518ee2fd231dc247188602541ed45c58cda261a2a5c3dd0b0513ae090863a89a3310c267c0b117190f661ec88f8886b2284624838c881f127c6b2440588ea22521edc24117ee08fa1ecc5a1001e0f64001813c87b3317c019849b0b3a148c1ec84d718a205cc66881f708ee339466982b7062a08e413e83fd04a90f661ec8c5f0066148c4648bc3086a101466882b510e50f6662f80330936167417982e3086a1014628817319a2005415a809918850ee613782710db90d5e22f8ca8862f16ec69242a38baa35ac2928c21010d0a6e668835685231eac135880085171b645ae826d04e61e82144c013001a05a2007c00f04cb1e34275879284af21fc275883c81832ce43b18b390ec1003e0078d67146e0302094c20519b5035e67d8240818316741238c83191a357c0b4408b8bae2f4c2b0807280c314ec26e40358b3a08f411f8175018201ca007c00f1ace11dc0ca80710a7629ea007cd6709f2003c030808b0252167410280b9016218e405b803500760d545dc861d04ad00d66b3859d001e081404580b9016218e427c8061025202a432685bb0b060f7c1ad8035082e163c5ee86ab0c12035a12bc05700760d6c1ef82c90b0504a62ce8205017202c431c82dd05ce0f8c638858318f2170c2e0864d0ad200ec1e8408b8252022c27c800f040a359c0308c570b3a03fc2bc826504ae18745dc856d09b90996102828b1aaa184c0278b7484af193412b831700760d6a12bc0ff0b1e100c1ed8d57051104a604584f9001e08146b3806118ae167417782e70252095c1e68b6f19aa14f4148828b02b6052c02782648523056c2c784170511095e2c185c507dd04a6102834911e608b410e408b89f2003c6b3859d0afa03fc1738129011503fe16383f08117359c102806109f2003c177808b0516315c67d894101b203fc3c2408b8c9a022c2b1853d0d12303c4a0408b99d233ac092894080c3081400784f90b3a359c045825700c20f7c1f483e70b06170c672800717720a8c1b54061801e13e46b380610a4a11ac30e82e7072a017c05ecbb906a901862ce800f040a095c27c808b0806359c094836b000e160c1ed83dd1aae0a442b180bd19a201841aa42918b3a08141b580070832027c679823f02ea245a12bc00f094612846b28d6709f2315c102859d052205d426884d30ac60874119808f04ae25041aa816905ce07cc0948bba852308142ce8245001e25ec14d813c84af0bbc0128354811713e40078291040a16746b3808b0172095c1f18b6f06b605cc5a4824484af2fbc2c1812904ad022e2ce800f040a13e41488d6718ae32ec094836b000e160c18b808b16dd0c5e177802506b50a46102800f09f216746b384a3052235bc6b482450b9617242a5856885130a243ac408b82e6022a164c3d117b1022e2c78785081e022c53f42a386aa017c1ca428998c60a2214dc46d1a7e324a0fbcb6f0899076e177835b00460fd20a1ccd106a904a629d831102520b2426e41298a760c441dc4123861e0f3c26d4039881232ca007c12309f216746b385a10872003c29d83111ad20a4426e400f8246168421c8d6709f2003c0ba8173052204a46b3859d09f20814671856309ba0c3c01c85270abe17240f98161007600541ad814306de335c1c8403983ee00e40b4412980c2009e6688358801f08146b381230b4210e452e84f903b614f401380bd1846359c09185a114ba076c27c8439040a009c05e82750b1e0a2c5ee86ad0bee04a42628d67024616742d08a5d03b613e421c8205004e02f42dd8583051623cc187800e82531d644828730801f16ec2d08a5d0ada0f3c00780a5177e099c0d185270ad217241c88129110d00e60058009007223d41ad40bd89f2) (q (ReplayFast.packedGroup 6 0x14f42ea8d09140e0ed41db86d7133a100c1b0408b81160484099813108060484045806104ae1c1c20c427f8772200c37a42578a4a11ac173861d072a0eb463d41318a46301426b840f1a3d04b620483f2811700e404580610242099436b878508ba09fc20c408b825a04c42eb85bb00c2048412b893508e2175c69e8523175a27d42af808b100a2212096c061025a1bfc20cc6d706c31ccc644800f12550ca636282730e3d04c601c813100c20484099832904ff09fc1a8c02b0cd904c601c813081c72ebc071413180c204c4194c6ff001e32c45ee86a30b0a1b5c6448d2b08f607d613987a882670184132413180c204b62eb81210a4a2eb42af8a0707620994045c2e918ee0e32030c12100c2022c236812d0baa315c2168b41026610b44788311090104b6007812100c2022c23685a1009e04b42018351016e07d41f781311a9907d6650877711ad07b61278159816e2d3c10e82ef05ba2f42096c08b00c204842c78c03025a30cc027827b0f0a32a422d8774825b0184045852502420b9c5f58c650c3a00ec05e408b825a022c03081ed126104b633a808b80c2022c2ea812102b2148c1948c450259056620b80610116003c2d08159049e07b461981f5083225d426a41f58b1e07d20f6c5d50a4a35ac622853b025905660308135011502ce0598bd10439022e01c808b03da01840278121001e16840ac8c5f05be1eb20accc3303b605642c881f584f632a2045c061024204c40fa8523065204ac04541f580c2013c13d81f4851f158c66184e084f71cc4135874a83eb07b461986e283db07b4030804f0122018402781ed024230040ed815903ea1e120acc585085619540ac826b0ad60d820fac77f083619c20f6c52500c2048400785d713ea343c5d6853b170e07b46608a4700260c3c0bb827a83db023c070406183da0a3c227812103ea11843838c3900c1118629282e70c3a0e5463980bc83eb0a3c36b84610efd07b6090828f089e1c242b0870700c210b40f681f50e560c444784709851e14f42eb8d0f175a14ec5e9812f0e111c9e2ea81e1188a2f52338c5911952144433844d5840e0d6647e87270c25076e007880680c310b4232806103c2158c0ed8cdd0162170c1ac835b09aa2d7c1f18ac2883310643db802f15fe23dc45646fd8dfa08721b0c00f0b4210ac28a836119510a3e36b828f0e6709cc39846fd982621f2147c83d0dfa0a3a395c5d71682352a37ec591082e32a2371c28f0d9b164401c8ca88cf7333c5b94655801e1cca2b0c5d70a4a2eb4687846b05ce18740fa853b06de0e540068054851f003c3a240618baa315c2328b411a22065414785730afa018229ec75508c21b3227cc82d08c61bd2215c00f0e3d0d4617383510c39048609088f888271cac3b7873f0ea6148447f4409816210aa1edc46d016e25bc65383ee824304843b443bb8d46214c37e8cff0f690dfe296867a8243048442140ff893603fa090c81902410df64d1898b134227aa145c7af13aa0ccc5804261812e0742090c409024213e400785d508ca148c62f815f0b9a15842b783da8243104c13084f90812317c17c852309ae003c1458c9106fe0c541be81210a7a207a145c4f90b420984204849b01fe000c145858f19121c1c654437f8a761952130c5d709f2102462f82f90a46135c1bf8c910abe14ec29e881f04c20a0c5e980c886ff0dfc2c884f90812126c07f85a10006322436b87850e961cc4135894486ff13e42048c5f059a126c07f85a10006003c2c287e90fe61b8c3cf83bb06fd1c0e22a8702900709cc3d547ad849e0082204c4090ed11e963d6826904de1e923d6c7ad04d6200a204c409108713ec3cb47b38a1e14543d9470588c2117c38244098efe102427c8c5f059a1684001858f17ba1a8c33083d308c21b5a090c8ad0c260484257472184e609c4390483d8a2a1cc240cc16309f12016036828311f91f4621d832e8f9f0bf43d0c2b9065d1586661856102ed1de6136826b0d851dae2ea8bac8d1309a413787a28ce320ec3e78819030306045b645e98c72137a2a5c3f1113a28622a1c4b50a9514ae1718d0289a3026405d4295852a13bc2a143db893625f4189c2b918a10a5628783da84ff34d4174849d0ce104a6172812881ff0bcc68140dd893a0f2c5e240878a561f6a007c087001e09fc06e80ff052a08ae46682ed085a048e66e835a81ff003c06e80ff0b86081464e862e81ff003c24d859d17f2135c25c8b5318a20bcc0b983130251037634485e9040a003c043827f0b42170c2e385cb01fe13440b984b70286058c294812302ce028c4978613082e037207fc59d087603fc24883b3045517a63bf800f082e126c25c82cd0bd2282a1a8cbb906a11d863bc84ef0ef5134624d859d12fa137c18884d08eab1dac23186ce8d9b117c36646e5910213bc43f468b8d161d5235ec06d00ce07ea345c4ef0ea509fe13f8689810e13ca31dc63b09de1e0422c87788c771e0c22c877a8a87145439644f38f2613bc3cb43db8a2a1f4214ac2950b421d9214ac4fb09e61e3a13fccd1001e021c14a83db17f2170c24d82ed0b3a0d54188830f0a86137c2688581042209fa2a1c295001e0f6c1768355061e126c5fc85c302e6059c0fb44d18b3a265c655809f19e50f6e007829507b6300401c82cd10d21a221edc2950b4210e43b1431386da) (ReplayFast.packedGroup 6 0xa74262818503c225c40988039111e34942868d4102660604045845f0f75078626280390b22168c35186610f6e1f1418b80a90a1a078447f898f0f85061601c804f030a09dc3a4429d87b200e42d084b1053a0ca4127828d0fea2bca194c5a1049e05843db815b015a0ca44c48425120d0ca62d0824f0a4e1f042c885a30d4619843db80ad0152168421c80c314de156419483d4853b00e42c885a10b461ab42fb86ab0bca1a8c342824f016e20c45a7815902c21edc2bd8bd1059a0b843b487f50a820f5c14e44c5816e27ec5a744b190760f6601c83d889030d3c070446191da15e407083f3125a321213bc18104ee2ec43e3445d880229ca22cc9ad1519112e28a8cfe83db16040f644458b421f92220c5bb1ab9080e1348202818303043c543c981020f22215c58f0b2d0cd603b83348847128c66a441f893a14aa20cc3cb0c0d104e13485a4800306d4000440f8baa33f2206c45f088910260f28d4e8803079430880c287b3164422043d784d22e7c40b841f10190ee629388ec84e31c5c138883a86c3297458c435782c216fa194c55908be02fc3f3430784362862175c0cb15190b6e22b8716852b086c63084b084f7115c37041ed841235944da8bd082430bbc16e8d6516de3442048c0391a9101961f683f50796359201cc1ed02c600e42798091024204d40328121009e09ea115c26b0e610486007812103da01941948591052a08ac16d841717ba1a8c3308c550dad0a56032812103da0a5416d8417001e0ca45b886a30d4219843358c5519be1b4216dc6cf04e61c920fac77903ea1b1a14ac16705da2fe42e5815f14320a546b2409183da058c01c8065051e003c2d0824f03da0484048802105b61a2c137872c85b70b7c14a40918b42003c0908065051e093c0f685bd09de105c04887b702ce008405688b905be14ac2098295861e050a147c7210d8609bc364426d90b2297a132c2650dd609cc3d1426584d609b436e40d581aa1bac138880083db00e46b34185809e04c206ac26904da1bd2032c00f01aa0194277873f001e048403280d503da143c0c2822b04ca300439c873708be07ca132c4230e7106160f6812100ca13bc28780d5001e161439d873f085230040c2873681ab03540f6c06509ea1e3206ac1ed024203541768c0100ca143c13281671946057c5b7828f08061c1c0f941ed82420354600826510d2019428782650d99035603284ef024200e428782650f02164421480d519520bb422e8ca303d9099613281210456105c0908d43052a30044984295807213ca06ac63b0dca32a2032c039001e1fe416d806501aa11b401c8121016e0a5443a844b05ce355a14ac039052a105c3c1845119510b6e03280d502420a8e1768ca2852b03540328121001e16840edc42d026a20a206ac06500720a543bd81db0b22108c06a878308b22e2c1518ca90a1a112c02988b6854700e40ed859110ea0d5c3b840d58072108c0ed812100ca2dc435586090d4219ac35186610b221684656800f017e10041838407026a093c10e80a907ae2e1406a4295801e00e43fc8121052a30041328417195221e422f888c852b00e43b081db0846164413282950c7632a214ac03903b6164421180650242003c2d082651952117c3b882e91a0614a42bb849d03761eb2148c0a502462e32096c30f06a9048e00982c316e50196091806500720484176815f02ce2dbc496812d001e0a3c3fc840304ca32a2096c44f0e2214a4096428f85da0fc4461849d1ac9019609182650072048400787f9051e1c340f6842318020194654428f801e00e43fc812304ca0a3c6408760851f048c13281211802105c01c8065001e1fe465442658072048413281630529099660081630f79048e01c86d504ca0a3c01c81210b0a2ddc3518d0102461dc2147c03903b616443c1845d085232a428888a284cb00e436a877b0072076c2c885a683e716143ee41ed8daa13bc3694123885a0b9c0918cba83d7115c38140658e0a01920edc00f0e81061e53480cf1399019643684630e1900e6030826500720184090800f0b4228dc0f6800f0242018401c8187146e14ec0f5855d03e6076c146806504af119409e406580ca264a0f9c20706c107ae0308a37186a04f20c3ca37001e1684671856303d6061c0ad828f061e359420641878b0215d40a98a38807300e409082a300c2262417582db146e003c2d0815b030d00e6030803904c9012e4568815052500e6090800f07720184151800f0b4228dc01c828d03b6012c2a0824f12c9061e12780b28097018451b82570073018451b84bb054603c429381930a92048418f800f0b421f041b58187007201a403a81f300960a4412784391622289c5858ad115562ed45a64187801e0584103815b01ca046c25781d1061e039c00a40e58de622b4072818700e509960b18264877314ec6b48cc30ac50d86262819d10290a8e36b8b4b0efd095e00785a1049e00e421c82568523056c0bb4257801e076c69941e188a6115443541339026117c40641318d120a42045c7eb0f86267c419406180c2022c099852303c20484045813304ae04c464488690a461f14030800f007209ec49542578a4611b460282ed0b8a15f41ec88b883c334240f08135033504c6099808b0242003c2d0846f1a6a15dc24e8cc50f59022e090808b0266148c46e80610546))) (q (ReplayFast.packedGroup 6 0x87417086be878305840ad816300c20c4c1c988370782310c10e8b5f080d0f06111839302c2056c0b1821905c20d5c17f859d05720cbc22289ed07810b861708d648aff24ec1f943eb82c2056c2628d5716de08641f685830b3210f21eac3d70ed10e4e2e98b0c8627018421e85d30b320abc2d38baf02361f640d78c3d07aa316a0bbc15b02c601840f881a903d231dc4a38837044623ac21e839307d6310c10e81770aea15fc189840687d706a40b0816307d60e4417f82b918990e4e0308947087a20dc63b839306ee211c2ffc4150bd516fe49d83f0872711ac1c940cf9556033c53045a59a2e194403b8a24897b12f425f84c1160d12f655284bd156114d658a8afd06f228aa27acaa5065a2aa2069c0d3141113466a38d7088c330c42af4459968e2d0c1a289f0819300c4268409b80620c02030cb530136118427a80610552158c064828907c330c4626406188c213d404d80610b96148c37e820902d21da40068459065d01862d2846109ea0d9442682b50136175c2b4855f054a14d40b383e104762e3c2df832f0fc6018458c45bf9862243415c8c5e8a6b1bf410481690ed20034618832e89eb026c21d8437049a24f4246856f0aea31f437e4461946e026a22cc31509ea2eba112caf114e2089455640d381a6295a1ddc53506010bf66618bfd055d026e5a9809a81a7032c22c409b8b7e057c06985a1109a00e421d8a09056a058c04d84b505fa0eec2308cc7151a22d42ff43bb8b1e1684426843b007218245648607077518262d3818a8c0f0cbc1b18b590a0a0ae46188b668b8b14145b342fd81a6168421d884d056a00e412382fd0a7e22245b3832f0991026e2df816701a6168442680390876282404d85c508c22a3458c821b0bff032c52b45c581a616fc2c781630b42213401c843b0bd60eea04dc0d30b4210ec42682b50072310c10280bb0022026c31785c48bef004400680ba8b7f034c2d0884d087600e42df8c83006617ac22245bf81a61684426843b007216fc12384450bd61e8418045eb94122d1c19c8b5a8b7f16fc06945c58a7e0c645b387bf099116fe2d0884d087616f601c8b18877700e41dd4171938a27044dc817113c9169e034806d02750eee3d985850776168a2d2c401040a0f622cbc4a109c22f941654287833a242a06bc2050b3a08f414382050b3a035a2b5c13b00da07ea2b0c69b0029157661482bb02be0c02272c47510a50df61be84e48ab3156419c8345145d1566518833f145915464ff89c70a0a283a29ec8cb0cba0cba29dc57d0ae619ea299c0d3064a1e62295c21b07e628442b9857d06320c54628807117f513e61968b6089eb0ecc46543d787ae13d41a28337139d13d64ed833915f913ce45584f7114913be1f4818585c2061223fcb171612141455d426d84da2d9c570855116b50c96277832508fd1326430886488ff13bc12689470a7e219443085d3049a13241578baf08fe023418d8b1d02762c1c08c83fd14e91326264824d080229d45d7847f163a0c6c1fe8b0689df10bc1b24325849a2e741268797128e174c1268325055e2ebc046831b007a0a2e14589db162a0cb458243258a7e0934264840109de1edc5a983e9064a2ebc18d44ef89922ffa1eac2070f6e13141ea44d588ea225a264c24d040a166c14282870d2e035a262c57f0942128c258cd650439034e48c80d28783100441787e281a70f04069879888c304bc06342fd988629342ce809881a7093412580d305fa251c49e853f10c215d458f821d005e02ec0088319160e05ec45e8ab085fb034c126824b0802251c5ce893d0a7e15bc2ba821d16a600bc05d801106320c9417e8cc71a0d0c964a483250a66115e05f87f6864b29cc535832514d9034e38d824b111a250c05586690bd6034c05f874087830f0412687988783115c433846108ae10dc4248b1107822262240c52d143d11864558457886e2e72227c6b7163d104e0388c8a87b308740178b9883fb0bb40b38bf90b96086c0fe43d7962a275419f8af887ab0f7c2c14365849a2e72194c5d5168222ca0aec2f308d614a44b78395005628640ae805500d60dbc5e5431786ca19e214ec3ad071507f60af8a18815307f4054801484ff115c38742138426062413bc267102a19fa0f6c41f171906160f6821c8117105c3a2803901161d640c285910b461ab42fb829f0e61022e0458796830b058c0c241e1969e0b94010418587b21e320acca7301962912099c46f00a605845218989120e056c21240f582be081c3db8133177d022e04581630a461c9c07a813c8267059c37c413185ca2f4207ac08b0b42000c04585230b42093c01c80f512e2223a07ac5a1049e056401c8439163102be05a80af117102a6073811b0e85022e2d0824f00720f640458131030a02a441d84130e9102a613f80390b22168c35185ff040e1edc18b8613005e02a406c8aff115a09d44af827f0dea1eac27c80f5105904c604580390b2216841ec85a30d4619841278527026606142ea813103c2035413b844f08ce3504289883484ef149c2e6828d0fea25920f0c5850f6e0c5c0b080a90176025c3798275131e1c2c62c84c910d50616045813c83032ff40a888ac8267149c2c885a10b461a8c330824f0dea04f40988bd7106504c623288ed08c212044b6408b807216442d083d90b461a8c316824f0962) (q (ReplayFast.packedGroup 6 0x356c1f7414982920184254884d048e05040b888668293052403084a9109a018c0c781350802008420f814101c716f4071418f82920184254884d056a058c0b3815f031e11bc0df418f80c2086c254884d0282018c09a89ad02ef034c01c80e38fc6038c5444171801e2c620a4c0610952213403188370bd61da20a0c45902820cdc19c8a088283280419f8b5a81c7218c42283bf10a1018e03085d70292038c12680630a46078449e8cf50ade234a031c06300c20524071814102aa093405b84ef043a178c2bd88da82930d940a4415588da11bc17d414980c6175c0308155000605c405b814907dd05c6030800300c6175c42682fb056a1a020aac06300c211b4237800305f5018e031806101c609345a78141826a10da071c061012304d421e406387aa018403183650006175c14b82470436328442682b51326304c14480c30ed21efc2f58319062a04d422c8141097601ac027833f05420724484817080c701842368469086e018403183650005018e51b806108da11a442485cb0bae0a2423087bf0ed101865a9806300c202442eb81550436085c0bb83e507ba063c17980e3126a31c407680071a8e029a0c7c063049a05dc21e8155012228dc2f182a90ed505de0aa803300c6086c04885d700c205dc1f7857907962f8449a82fe82ef018c03081550122175c12685cb08ca11ac0bb82e502c611844a5832f031d05de51b85e282ab02440318061043605dc23283f3079605543b4417780c6086c04885d7049a091c030843d12f20fc41fa857d0b96261c230853b03e105561548140829315e41e58033026f2f8417f40918ed2018403181370026057c10d814f02920554323846b01220fbc2b98c5107d50246030813702be0554323846b00c6093441b822302b6082420183dd02ee053428685330b16168c3518685052a052c4b1826505b602420aac063049a04dc0af8837043601840aa83f50bd6119420a415580c2018c126824702a904de09b8768831f105423b84e514661d6c39180430d9504de0308063026e063c019821b16de07641f7846b0c660cba0ecc06100c604dc0198b6f07ca09340c78837044605dc286821702d214b41ab858b080614cc2d186a30d0a0a543c6418f831e00e4299418f826e018403182e505f2359425b8b6f049a091c1118177168a1054069417780c60934030843d07ca1f6a0a2ca8b06722a1209bc063049a018410d8137001200340b38837028a0fc41fa885702ed0516031824d00c2086c09b8167048e10f4232852b0289055621e84650a560df209bcb6f0a95018e5a9806281bb24f45ce857507d2087206bc4f5137d018e09b806300c2037423285d907aa00cc0aa84b10066178c3588c0701ad05561f48407043a15ec49a414186fa30c42b140d78a4a0c5a031c06100c600cc258813701ae018406e80630066050423285090a7a202a06bc06300c2310c05880d701c70b945c640d780c204dc06e8063006605042ec8be7191a035c444853f065e038a0a0c46507d208742bd8bd109de1f6c172852e80c7018406e8465026e15fc0588c0700c623a41e58b8d11d215cc2ec85b508ca05544748573079615f42bc84650afe086405880b91766052400a406380c2018c06e84650afe0f7c21781370bb2301c10c82fd02aa057c0a083d70eca088c3ed84b31319050609b80dd0bb2063c030846502aa05041eb828106862f940e681d9055d0a064aa8ac108fe1db401c8844831f062c0c7806900da01c41404155906e088c3ed852f071a0d8c0a2c37d1015018e03080dd08ca15fc1ef842f026e17646038219052e087c0aa815f02820c4c29f832506da0c6c1b1807100d6062c0fd834300c618a42a880390ee5018e35c855900c600e419f8345197a2cfa031cac506722b7c55b8ac700c605121b6c53f06fa13243b28b1e864b2fdc49082ae8627126c31785c3097105562178289191a035c18c853f06fa038e264844e81bb055403085d701c610f420a82b517c204dc06e80330962178a06ec15500c2175c071843d026e16fc06e80b918be03f40b48289029e31442b983ed0b960f842af40e3973a05544a385d7026e018449e85750ae2087405c83e907ce261c1448aff06260abc07185628627251c18c837d127a15bc694855b08ee0db427289a682ab0c94030831302aa037401984b1082a2b7206ec5bf03e202e40af80dd078105560308325072610540aa803309620e4c6a84415882a27b20aac32500c216fc05c815502be126c2224155872620dc0aa8415163112c60af82e5078111165b78bc4880f00cc1f486b087d722241974325887a0c4e1928060826f04dc1ea888905161da2170c37d0ed107c61b280c102ef17fc0aac9ed09ca11dc5b1413780c205dc1b181550bb20b840f885271a4230bc09b885515390b860b0815b0782004415d8b6f11d210bc2ec8163106e088c4758873035226c417e895503b2165a0aac17700c205540f882e082ab01840ad816107820aec5b781550626170c2e583ea82ab05545d7836a87832f4425842e183d213141b18be509ba13842ce8cc282ef28dc0bb816102b6058c03083d505c2170c2e3852d1362325c17f8b6f10e60ae417e83c1080e13840ec8ce10f21101e1f48a22878305dc1ea82e102c2058c29682ff05723134686843c85c3056c03083c10bb223ac157857b187a) (ReplayFast.packedGroup 6 0x2d41dd81690ed2053c170832e816b085c019815b016a16bc2d68d0b144102d60aa8171016a342c2d5816c832b01841278b53042e06543b442e393ae01b40e8414d8512304c1e7814c830b061406680d11375065607185ad03290b862d785ad07ba193a155c47d065d0aa62e88b7e80c7002403141ff86460cba025c04b000a018412781ff05f600cc6278217077618842d58b7f027907fe030824f04362f2409e404b80c2093c02585ad16a6085c48e82e0832b24741be413190721e1c3c7404b800a0184127821b0096174409e404b80c2093c5a9821701c601740ca813d16fe05ec02580610dce1f7c146884b09062644341831b03a221d409841d1811a07fa025c06103a22d4c4c886830096068c1b584ee832b2d4c0308c130512030c18c832113221a0c1548545051a1f7c2648a4914fa032c4f4413186060aac318893880bb0fc41fa85730b9216c2002c061049e00142e7816300c20172002c00500c2093c09881950b5e16b44ee8357196e2f0c635419582c604c41ed8005111211f4030824f096e234c027884905c504c6002819500c2093c2d785ad026210dc0b3821709e61a42098c1310a8506560b1821b000a222423e8061049e065410b891905520b8e197828d0a7e0b8a154c0610841065629f888908fa2f2423b832f099213945068a5901a22d92002c061049e086c0b18005194606542d785ad086e2d4c4ee88d308d2059c0af8217135a0bbc259891d0c9e307c1be8381108d0656030824f09f2001410d821716a614fc03081631946093c07184c9032a174427a419596a6058c0308195051a1f7c59a8a4901a227a20cac04f06b211a424880710329001610d816300c2093c15485af0b5a2d4c10b800500bb30dc0cd8304800b24741be815f02ce13ec21b8483099214fc030816303f224740bd805d051a1f7c59b8b31156a2b640028b2a80bb058c279805d02be01840e8835900e2142424e836909dd14261b6864e89f7109c50c42a980c2093c15484f98b9e23444c342a996a6038c15440ab851a02aa154c53f00c2086c0b1816702be25dc10b84c905521086341835885530a3427c40ab85521bbc40e87ed061202ac2108a5089f31f7c48c8b3489eb013c424828d0fbe2cd2279c52916f90e061c080d289df034c3ad42038e6a1d34101874687530eac1d48b0285eb15cc17a42a18a7e11dc14082a0874f2a941d38aac89af11dc29f84c909ca2c720eec72903ba1e22254c59b095102be17680af097110962cd85d10b650ad615a87b0872310941c844d5995a1cbc0fc853f1a6e2b92254c20509aa2fa40ad84a889ab081460984b193362fdc34b823f00da0312254c4a90f9632d44cd44a9847e08f469189aa847708ec252c957195d0bd62be8581176502d612188c705ea02d41fa447f8ca60bfc1f8446188d60e2a1afcd250ed60d7c111445982e6266a229c5d70a4a0b9c2ee429b88a60a6c52d44538216043c538444f97ca241a222c57d1a3110561278346880f00e42c787fc87d70b9c4f9892d182e294c603838c879717645c0892c824b04941f541cb985a072a121c3cb0485084663488de806b084401a4401883235621f7c40b11810fae67d86048397072c531420f841e2f8a12dc2d504b50f1e0dc83c687cf01c45f840af8afa02bc665423b823208ea1f0c7df061220721e0cc1301df0bbc083802b01dd0e4e310814c86db2efc0c58b7486c3081c133881501d105360a684a485df21ec65f42dd816e355c17782dd1aa50d5e0f083db1946085c2a1425d84d209721a3c16102b60f021a1c27f178e1fba19ec15f11721b6a13fc45104fd0c5e18b833c822f24a431e40eb822e03aa1a0c62113f90cfe692843906c10cf6448851b0f8d0cee2ea842d08ca0be2169c52504c70b9c623418b80da062c40a41d184020744092826281a7034c31480cb05a50c8e1f48322864f279c5938339165d0c9605f87fa864717dc04d43178a3e145c3e442f9968204e2154c2f9062e0aa217ccb2113be0cc4592413185f204c218bc33d06462782189c33f068a2c8a077c10700b2019c07742fd88a6222a175c07118210b8e3ef84c916690ad65018345130a27e2155cb3315ae2acc59680051651061e0c38aee855327941938b28854334dc58e4287850e135214dc113152d0a56187862105350a0e14186f2850f11d444a84e911250a0623a88988433056c0b080b2841321c453441f18dbe1e9c37641d996ae13e450741bf971a135c2e5896e81eb03d437e418f906e088a0c2ca5705d628220bbcb590b8a2b220a4c2871159051601983ba82830cbc32480e38bfe05041a3833b068227ba06ec1451375034e509890114950246288850f0f11018e008830080c32d4c030813500c202441268063086e03745a7409180c20244031c36500c2052407180d300c60b8c01040638292018407180d302ee04d420a803306020ae40318b190ed211dc4e184f309f613520bbc0b70309034e03081350436091c03080e300c6105415a80d305562772069c415106e034a071c14900c2018c0b883db109a2f0c15a8033096e23243e780e310e601844a8847709ca1d945b140e382ee01840a4817107b6018c019884d056a12dc4a887cf1786030c071417780c205240b883db00c600cc42682b5096e25443e78bc3048e086c061817682e3055417d8647016e)))) (q (q (ReplayFast.packedGroup 6 0x19c00f8aa302d626fc00b8a9f00f6032c51d8031155e0d1401b85ed18fe23ec19a8aa715360aec024c14b0165010e54f8321155e019c00f8aa302d626fc54f8a1d00f601241a28bc10d9621942f885f30c4e140c0448199155a0e7466c83c50906010c09e829703cd022630b80390ecd012618f8a9f003e2a8c50e8067137e005c01b80490be606641a48503074e3364241813b0212046c2d281b7154101264df8aab019e03441c78a3a808f005c01b85ed18fe01ec02382d701e2036a00fc067003e0c7c19c803d137d007e50e8089032e01d44df837900f6072c550801f032601242fd8c7f0a06130c1e284830a920b8c04e8443021233dc0ce81bc813b0ab40c980490bea2a8403a893302562dac04e81bd038a068455885cd146a0ec407d810d955a2a9c2238a90813b2a8403d85fd02220434193401f83962a8403a837900f6019c08f80f1003e17d42fd8503078a15240fd86bd0362071c2fe8111021a2984548809d1082080208fc1cb154201d44df837900f6019c0dc86570a06074c08f81fb036217f408a8111021a2ab453085071521047e03a807b1266088455881c50bfa04440868a61023e2a42110ca350ab6123401341d39872072c550844319ce042427e81bd050632e20dcc4c3078a120c2a4856a832f02244df8a9f143a0c8c1bc85f90cb61c641108193032e074c5584089804a01a203ac39f073a2ac451a8aac80d300ec033c313011201ac03a80691222019a044c07515520dc41ba8aa706f230fc551407580ea11d45564067953e0bdc033806900d61f6450e8089137e0b8438c83230bf101d65548aad073a0b840428a1d011226fc00b8075154e0dd416b4075811226fc0468a9f03722aa41ce82e100ea0cdc1e1865918fe0b1c38c4337955201ac1b8837912ce2a8a190c553155d06e6558832115520e74170807503720f2432b85fd0c32044c193ca9112f62982191c5ef17810c860468a9e8627021450e430381a228ea17bc193032e207c54d42e195522abc1a28089137d0b1e0c9819703a7074c54d42a98b9e24fa148c5d3049a238449e425d84ba0734227425d9a62253a12dc2491736038212cc9910d062eec0a380a6815f02bc0014257887e101c3fa421795e22ba41fb8aee828316642d8402782821da42ea84910b96009c2b441418baa1e4433c831f02822d4c10b4141863e17543c8867916a6059c0a04217863e0bec0714027811a19e42ea8791004e023409788f1076a2f4a013c68702c61d8c62e82b9004d045e219811716a9080e1ee830083bb2d4c11141d7893616646288bfb00e2075c18a8bcc832b092400241818b3220fc2e780050b6505560ee8750829f148c2ea855f076225744b3898682470dcc30182b309fd03f62e3890e81df013c0c640d993a6276422389bc816b1b641aa40a9885a32ea02ec02b0c9605a2026c64b05dd012e5f98676800b018412780050b32012c2dd8577051a001c1b1860f09c60ec40eb8d2d06dd012e030824f000a166410d804b009a126c10b815501de160c2e485d11a0a0a44647404d84360184127804b000a01342cc821700ba00cc05a816901fa053c077405d999601742be85af02a90136030824f009600142cc8217009a060407784a3094215f403080a902c2062c1ac80711a5e12bc17b84e0809b018412780050b32085c4818b530096086c02684370b62038c2e4840902450136030828d049e00142cc821712062d4c10d804b0ba205542be804d01b2201c0a6404d8186013406340d980c215f42348599032a0aa4320887b01b21cd43a6825d0e8d065603087df051a06520abc1a903f10536193831313c60cdc4ef404b80c2093c0028599029a16bc0aa857d09361284025815700660bfc1bf864082af086c030824f000a05342d781550afa126c163804a82ab085c2cc864f01de14ec5fd80711a5d012e10b8061049e00142cc8903042e018412780050b32012c4c88d2e80970014030824f029a16bc0ab804b0302138435989970271012e0b88061086e1b9c42587df0df605540254157886e34940ab817196a60df20abc40310b6213c0b8815682ab12344588630829b018412780050b3216c42e880ea82470a343ef825a81df160c0918c50815701c412c404b904a209c41186f10a2e0fba002c061000a2d4c2dd828d000e0d7411383e107450016030824f000a012c2e7821b0156220c0a6869d08da178c60983f5085e1104077414d8156085c025800500c2093c0aa85ad029a10da0aac04b00c2093c0558883000a0bec5a980e3040613440258061049e02ac441800505f605520a6c5410299080e0258061049e02ac44180050436080c12b84368407012c030824f0156220c00282fb16a6038c030820284af11a42a083c081d7018409e40ab8156085c025806113221a0c33b8bbb011a2fd2055c04b00c2093c055806101d610bc09e40eb886e173c03089910d0612344c98c3916f502ae030824f0096173c00280ab01d634a42f18257132503ae17d8d25027902ae10d806101562a1c09e40ab80c204f410d8061049e012c2e780ab135a16c4075891e815701840258b53043602ac692800501860552055c0ab13220c6a12dc96b1366034406689b6832b1cd416880bf14ed05c642d825b108d05563ae873505a202fc2058a8280970014030824f0096065423e88890066) (q (ReplayFast.packedGroup 6 0x2c6c02d8113054a2b4c0da8c0b1629016e00b85d3034e0aba022c0170ba624f42b78136802f174c4a3824b19a204c400c81a513b626b45398365146e064c14b8a2b002e01dc03e81ef03d20a9457981c1022201845cb805b01e204ac02282150bea0e5c64f405b945606645d78b1b0a8a01a458f8349075614d402d407d93b601dc00b801915a61e5c0da81df0c4a188c2f78c7f00fa1c641de8b14834b251c125873f017e11720d0c1a515fd067658d84c1160503ee1ee843a811303ec0588c99011103ee176816702be28642138976811302c404480b911722e340ce82ed061e03ec165419d85da24b410d82a0832f15bc2bb82230b1a00e426f8d3706a50636247813c8307143c23d417b8436086206dc0db06c905be0088347182505ae007866e82a7081c5db414f880e1e320a3c40b0ef9032e51e8a650196272209cc0c103b903d602780f4826f06b44ac413183aa2da41574087891a021a066c26b019903de04b80f710f904861348c3a81031e6c203879c80f31ae40408079135d0196232812100c904be6208182824b1dd423186d7023f02dc5e4411799a2045a06bc21101ad010e12484a8806f317c01b8042822f1ee408b411d857a080a08cc31f0261043e23682dc81f3115407c4027804e103a086c4a31ac104262c0836c81f72ee40a140f98a260dea077c167067903ae019855c81b710cc03040d7832a0782021c52301ae317c0eb82e50085035e20f81d681a3256c49283731245033e179846b16de127a066c51b098d02ee17383eb180e03f205ac0dd0196295419c8a4e813b299c4e580cb147d026e2dd8c9718d5024e124859b040a11f4070890280af173c1748c0100ad023e15b88be811302c405c833c81072cec6b240758a461754041848d0ad2311403a808f17aa31bc2e68c230111023e03a85d50a46020c2b4848d054a1a3c044c14f000d01d62ea85230106157c6228569091a058c5ea81350d1e31dc03a84aa8107148c2ea8cf90a461754013855e80eb30b400383b119a501a625e84ca80cf0e5402a8c1b08c1015e182808f0a46261c24282c5016901366b385a8809304dc627404782f60062021c9531a7200cc3244037869234e201ac44d02a500a66648af2803f097c62d40199552007c00c805f137d00660148019003e019c01a813b091a119c5558057060500d60148019003e046c08c803714c204f4065816f0d2628ea014c067003200a401b8035027100de00f805f0232298400f8933137e033c065848f1476182c5bf8c06806b00a400c801f00ce24cc0978035137e00dc6038c4b1476002406580c514c100de499801f00521764325403581061204639402980522a94033801902760464530811d07fa2ab200cc029154a0e6c00f80671266040407c810514762a4401a89bf01ae032c068801914c22aac08c8037027e011c0218125018e0bd411d83f30871011e08784771559010e4df893300860a9c3478aa1153e06dc68b404380ce187a01bc01f01f22a440808a3b006a26fc0688aab09162ab424780891266007c08285cd020203e41c2804c806b017c00f4029803e017c00f8067126626fc01b80351476182c0808c070a5a00a402380cf00860e0c2e6848f01d5011e0308a808053007c01a8a3b180e00a4080860b137e00dc033804702322a045cc83cb0275011e00f80351476182c603852d032604044df803700fe019c4998a61019e06645568aaf073a044c0218383143e046c5508c77153e06dc3314043980e040430581b318ee185201ac9bf019629845d2897b00222a4401a868d075a027201ac9bf0196298408c80c704162e940218aaf001e24cc17a8067062200d434f8147024e245455882850c02158c2a684250f29010e4bd8a9106c60c2c55383b3088e2ab201bc01f00ce24cc01b8a3b019603445308aab06922e4c4bd8363021900de15c860b0202301c1c38389143e0464067834907d2058c04d401f803e2a8c021803700de011c4df80cf0d8200dc08e8aad154a010c1fe8a60808f007c551806702d500de0218a61003e2a8c01b8aab019e03344df8a3b190a0d2c1fc8aa4806f007c55180370086298450e807b00ce24cc1a789bf019628ec01881cb1542011c09c89d717e603c4081848b091e2a442e68aad01260e742238699154e2a6c15d81c7034232540c64047803e2a8c01b804314c20d3c4df80cb14760fa40188933008e123409a868f017612dc0d48c12808f00dc156804314c2019c00f8aa3069e26fc0658a3b03962a840888a1d00f624cc09d80f101ee1ffc5488093008e2ab41ce86991536071c0d080ee808f01ec0338b93154a0e6c34c8a9b038e2e8c1d78ab1154e071463a88fa808700dc03489bf01b6012406b8a1d023201d40638067155e003c0238aa700862ac425e84e10a9a217c473885c80d30464062800900d1036e18f8049143a00dc08c8075018e019c557800f008e2a9c02184bd09c222a45cb86af0949011e1ba804680930e3c51d897b1522007c55180db06920d2c0248aaa81b719741b1809d955a02262238aa6809303444df4043839a0ec40a3403780ce007c551816b137e00dc1a28aae806f010c0788a1d00ce007c551816b137e2a7c0198037154e0aec5e085ed18fe0cd40248a9a806f00dc5308119143a019c00f8aa302d626fc1ba8399008d00de02180f1143a) (ReplayFast.packedGroup 6 0x179c60e85f30002155a00fc49b1802167426f899506220c3c20b8b190692073c54c8369158100763cb8d270e61004e05684b08007000c3b440098b3a23cc07984dc8007000c004817080070074004847d00061674009801f046625f200fc49b0b3a0814070862f17d2081431083e300420322009c0030b3a11f40048205021a004c07088f502de240a009c02d0006004c004801d046623cc2bb82bf008e007a016c00908fa0cbc0018009003a081423e810d002620dc2ce818f0c4200b411984e111e608bc03080310066240c17f8c1904ba06341bf40318afa142a016cb0513b60cc458c8d070439004e2ce847d040a092404985b701c20f742628582800700c40218205000600c423e81190446007402482350c42004c03080090066240c17f846b005a056c1bf8041091e176a016c03308fa0464111802c80932fa4009c0030062046423e800900922c144ed833100262b72024c01d000600c423e81190446002410282350c42341c1974031800611f400e8031009a08cc0cb82350012081425a858301f60cba018c00904920a2a001c003006211f400e8009040a20fc02480c1044601e405b816d05f608d419f407988fa002441f81ff009301d469d832e80070124030883f000601d409e4049803a2fa411a883f0012081423e832f08fa03041118621008f10f42ea80330091007e23e8009065d007623e8009065e013412480610012086c00e856f0b3a08c400f80470182162c23e82cd080610ec1f2843d00f2123c24588e1172a0ad42868ba909aa2e0c0aa8ada80f3325c2f1840300c20304019847d059a123c0cf864b0a1a068429f88ad03b2041c69b8b8303d6228c43b82710a32227a023c0c1055610ec21e835f0772178a00fc4b7009a092400e847d00120cbc21d83e5087a123c470401d88fa013400e8249003e011c00487d0808f12dc0af84b5006608141728047048a1a5c0388b6f1135011e0af821b0492081411681bf16de029c2c180ed015e065a00fc01d009a092409c803308fa002400f802d8c820474197401f840a04e4481815b008e0e4a00ec033009a092423e8009040a018403c801d00c60c0417d814502da03ac15e8c2b0a5a170413e8255000e0b240c7864d034e159433383fd056d007603c804d0066086c124800908fa0814043819302b6011c03e8c29005a0aec64b80a708fe0dc42968ba7087a007c679819f04a6291c1138251053233341cb83b1074a266403d801c803f14b40238061003e021467681ae810f00cc086816880fb013403c803304360024102806102b601f404d8c9711ea18e4003822d0c9a0f9c42a84e680fb0814023800900c2100403e822d010a16ec2bb84eb09cd02161248653087a14b40cf407d8492194c21e852d000e067a03cc04d001212d40af88f309ba08b403c80ff0c56001c094407980120134124847d0fa1013623e80090515004e1f4843a8013004c042804d00120ae403c847d00fa2cf410280330ac1002615c807908fa01f459e82cd040a0184004880f11120d8c618806b07ce091411f84d3049202640fb8301109a10ec0b18cb9039205dc2b1826d001e1f4c17e87a511aa222a03ecb3d040a0184070812f010e0912026c01300f20ae459e820500c2013403e80a1101e0d8c2c183e7000d01362bb84930afa004c042807905722cf4166820500c2203c4448c3112f601f403883e709b6126c0c88009012a22bc0318c9708fe0924201843d1ad602ac41b8c13129e027402686a30d0a12b406a82db0122236204ec2490f310216042801280fb203c03780c480f316ec15c8b3d040a01f4042807903162efc05280e70b0612d40744085901e0ed415c8423063101f615c807d057216ec59e820500c20214133809d043a056c63580a501ce096204ec20504ce0ae401880971aa5021615c8b3d031201e400482b902c6068c0d0806305fe11ac4fb40798b76081447a401380f2004c0088205058600341608085000e183418d807102f201bc657806b007a1a6c2cd80e3087610f42328306810b01e4006806117560f5c1608011040a08c4117869b0b76095461383d10c9a0f9c1148279021621542f0407980f201f6035831480f301e404e8127076a021403e822d04922cf418c843b087a31442118d650889027603c8061010f0f9c18a40799436038c18a806f06c6001c03e8249167a10ec21e8079013e26ac222407980fa092421e848308760c541cb8363000e286c18c8c31167a0814030824509b605cc0a68b6f07be011c0b381650ac620dc06e81110056027403c80b501a628141e38a0e810b2d4c071407d96a60f5a03bc149055d011e0b08b6e808b09346868046802f005c4a38a37008a1e5c29f805a808b28dc2e9894706ca24f42b7807d03521a3c246804519ea0f941eb84d6808b174c49e8365002e01f40d4856f0d1e123423b824b135a251c51b853f026201142ba816306ca10c418f848d0032174c10e87ff0bee03dc5d7829b063a0a1c5148b1d13b201dc1d481c280fb24f42ba875680b7016c56a8553162d016e2a6854f159d011602f8a37128e24f42b780170f2e01142ba824b0ba626b402d811b055e1a4c10e405b810a04ec08289590202260c0d580cb0a7e11dc143854f151d01161b28433010e1e1a00bc24b06ca251c2e98193052e26b453981310032005c04280450332))) (q (q (ReplayFast.packedGroup 6 0x1240078195000a274201cc00f032a001401c803b16010016002803c809f013c09e403d801e081c3db802f00c2000c0a980670b320c6c444806b007a0f52033c5bb0d3624746978c3100de09842f44065801e11b423283650279018e1d7805f80da2f7a029c4cd0aa90126029803900922752029c05313b501765848b13088e2a5202bc73f0f2e13a439e405580f61e5a029c0471629014618f82d8809b0c7c1e2404986561da2023c32d0ed1010619c876880770d143b4403986661da201bc3090ed100ce27b8768804f13a4023400f801e1e62011c473004d00562768768801f00dc0078483002a013c01c85850e621b5c28a844b04e61bdc351859102d61d1200ac14f002a003c241804102c6008c005803903ea1c1c39887750a4210a446c4015880e1e343a581630456058c00784830cea1dfc398841b0a2a07ca007c0330f0a022c0a7875900ea1e5c0b1800f002a1e4a007c16b0d52179c00786950e6100ce0198784806f101c01ac1630f1900ce0208033085a053c0af80648067105c01c85a90d4619843bf8943026a1b5a016c2cf0ed100ae57d8af7088e2a4a012c2fb0066018c233852d0721008e15180408017002c218836500462d5447180b70279008e00588e3016e10c41b2846b08ee1d7c2e882f88017008c016803b080e00ac00582e708d6163c01a8049082e09fc0128bdd0d4619cc01b852d07160d7422440378b1e105c5ee86a10cd61a9435188a304fe1614132803708f6337c18b404982be059c20f80ce806b00ac01a816300ad00d6169805f005a11dc011803b080e00ac2358035004a023a01dc02d0056002c173846b0e2602241408899082200ec286852d03e201242c388a4807721bc404402d805a171c29683ea805b0b9c4968579085a090c01181bb082a0132015c02303b60a8c23582e7016e0fcc1e683f50806008c0058477004a00ac229810700a600b444c8451085622ac45283250fae20841ff85870bbe0332016c407142a1aac2f288cf112500ae146802a804b0094140402b849e095c5784025880e33ba005c00b004a0b9c489846b072a014c02740258016008c0ed400b85ce002c21680a9009a090c296803a801700ac294800b080e163c20b803919de00b42d1400b805614b4294850d0e260a044528587004a0124201800b1975012623d867d11322fb438e400b805614a4173852d08d60fb42c0810904ee002c0d0402b88d600ac17380511aae01241b04051840e00ac13b80498346098a01dc0b908d635941098066805700ac044403580920d0a015c58f080e105c01c85a3005633bc016c6ab0bca105c4498bed0e2d00ae17385bb004630040ae859f099e081c2b38460804b1c7413987d68047008c296826300be0b9c04080230a5a098c028805f08d60b9c6ab80251aaa0fb2012c0b1040a0f7c493860c804700ec2358023004a30541b7806b00560a8c02a4023805a0b9c05e803b00460b9c235838b006a170c2e38085010611ac02e81730afa1f82041c2e70106285a042c2e7007600b40268355063a01ac037813b18a604fa01dc419180e00b417380bd071900b6173846b00be00941c68c9b05120dba011c02d010a008c02f803b05a61aca042c02d05ce0d545dc8c07006900b6173846b07e610642b985790afa16042b6861d006a017c1aa8d1306221364655802d135102061aa82e708d60a7203ec0b70862043c1e6874e80f713c43b440058006001203cc3bd0ed1015e2918c0105d2107c1a880fd0869013605d80a88093087c0454047892e0342020c0610006022a01fc49507a500de370808104f60fea01ac2e70719008601b8523007e093407782910022008401a403f80c200de41f803f02c600dc0cd8c36807f148c2e78568806f00dc1d0403580ea084402b8470806300fc4e6402d89be265c04f4015802a000c0fe8000802b00b424d859d001e1684001820502be059c000821b0872297452b89a5052a00543808cd1030900b603a81630006000412381f9180205ac351800f0b0a00744b08931005a0a3c3de847a805b081431780030002086c600849b0b3a11a417780a5171a0d041618142804b14a455e401f876e1a9a000c49b004a073c0168cb90972171c49f85c3130e00040078c010b3a00c40a18311061e0d9c26c8035008208dc00f8b8c808326c435e80de806b1cbc0ab8ab9159a141456a40318936009425c85c30b3a246c4be830f171900b624d8025130e073c2ce81e3005a08e44be84df062232aa016c49b004a12e42ce81cf041a184c2e1824102e6087401780a30285009601282df05e22e242ce849b021a334407084b7003e1ba2012c59d19a2038416f82f1171218bc24d834900622e32000c02d000230041b38b0f162a126c012834909722bf42e38373127e1dca012c02500020bb458c85b7028d009601a84d9061e0c4424d859d130e0d6c0128b89195608f201ac49b0b3a137c4ca842302ea0c3c24d84df18020d9c0208349069600d2020c49b039e2a6456040358936137c4b8835b05e200d44a68031814202644084001800200b60a18cd113b612dc10782ed12e2126c2ce862f068225c4050809902b1007e04c821c8003007c298849b18020c4418784d900322c5420b831f094e087c58c8349069a12e457e89db0a1a0da400d807f161e048c15983730b520b6435486450a02) (ReplayFast.packedGroup 5 0x9400f8009097605f42a283b50032009453c819c802f003c00484310a8e003c4728575004a0bac209801701e900a62a48029075a0d241a68aeb15ce00c45764043801212ec0be801a8083046c149401b8032001c00d802b95ea12fc579401b8032006c25f8b150396158c29c8ad280372c7c0e5856300b61e5a008c061000a0a32006cae9008e2bb2004c009004a29e2004c74500da01c40128479135a02fc5384007801e00940048d0d0ba609d4009800706ba0abc0468063001a004468a83ad033a0112008c8090fe1003600780250012174c13a82af011a001c0318013135a34340988a790449001e007800900c20d9401280070b4e0104218800d18ce2f6c007801700110036007800900ae0872003c00f001a0024012800700be174c13a82af039a071c0098d0d026201a420289a6801b003c00485d304ea0abc0468025000e01c4072805f039a07a40d88d0d002601841b289ad06920d3418e893d0022003415882890aea07b402c84a7043a18d435d837701b200ac02e801b00a201fc31f8643022a206c58e4007801e00242e98275025601841b282af011a01cc1cb8077000e0ecc1a4830d069a24f410c89090aea07ec10e85490c6a040400780090ba6018400989ad04ea1aec6868131037a0ddc06c805d00fe13f4281804c800f003c02080090ba609d400382af011a018402181fb110626042ba8cd106aa1ad410e4043801e09d400380090086015e2ba893c8087003c00485d304ea0abc10e81a9020623ba020c00f0012174c13a82af011a00844bf40138496003a004c00f04ea01042cd8205107e000c11e823f002605fc0b98431118a0f6401789ab015a02cc31c806f061e0022009c00f0082081413a859b047e003c021800f000608142cd80010422231400983d880830104403404b804a04f2020c00f04ea1bcc3db8005008210c407b4041801e1edc0178275115a052c3798097000a01044a688b9194a16e2020c275115a05443798201008233c43a24041801e09d437982010b6e22b430b8151004a015c5c787970f1a13a42088894804b003c5cb8025008200ec0028806804b0104012404992d21e4a020c0db001d009601d8025051a229c3db8207009500f6573804115d90096012803b8f9a003a012c00f0ba2009401c81e5007610cc5a980e1091a173425b83d4804b009401cc21d190e0122012c00f007a056c2e881e5007610bc2198b5301c22dfc3058025007100f660980c3007a01266688208807b003c1448c13018600ec2198d07001e10cc5a983d4807733740c3403985a22b9a002c00f032a1edc642800f032a001401c8049160900e600781950072)) (q (ReplayFast.packedGroup 4 0x1dd4008878d0a3a161c3dc879300261dfc00b811f00121c543cb8049004d004e007803b0e8a1ee43c98595001a00443c680130eea117c16a840b017e303401f865f0f2e19ac01183fe8023003c00180130ba200840a08793002a08443bf853f12d2058c2058010802b003c006877500421e5c2e8801302821e4c03c80550b2600dc00a4017801e003409240158f2e25a424c80528027003c217877f0866100c006877500261e34206801500661e4c0c087968027003c0068775085e1dfc22f8433005a3034332853700421e5c03c80f8802300740fc8ae2801b003400781950001002e007800100160652006c117001d0026007800308620e84032833b06522fd2003c00f04920002001c00f049a00060078007040a00245f4802f04b602b4001859b096211640008bdb19a205ec47a812c8013001c009804a800f001c00680090082003c6868792800f001c01c801103ca29a2008c011001a115a008c00f000e0024154879715e634340e88acb0aa62bb2006c007002e004425d800902fa0064015800716a6273425d800d0c3600f2006c00716a600344e64017801e12ec0048007002e0d9430b80430a8a0bac1db83b5042d005e00484bb02fa006c00484bb02fa001c00b801f0a8a01bc1db83b5018e3024578401f897600a200bc4bb002e) (ReplayFast.packedGroup 3 0x4800300021e1423784870ee9000e001800f0eb20004002878d00421e5c003873104de0a7c31b800901ae1dfc33a85890305001e01a800580061d6400080070e8a161c0028775001619d400680090a220484099874a801b003c0018001000a1dd400586750b0e1d6400387450e62147c090874b0b761f543cb829f126e18da002c0030b0e1d640008785000e1d1422d851d02421d2c0278003001e1d64000878508b6001c3a285870a3a04843a580050b76236c3cb83bf001201f43bf841d091220ac33e4009800604f4000c00f000206540078003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24018 : (runProg 6 (evenMask 217) (s24018,get4 s24018 0) p24018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h107 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u43 := (R (R (R (R (R Z5164 u20 20) u63 63) u84 84) u107 107) u127 127)
  have u45 := (R (R (R (R (R Z5171 u20 20) u63 63) u84 84) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s24018 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1234 u84 84),(R Z6874 u104 104),(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u43 (R Z2213 u41 41) 43),Z3385⟩,⟨⟨(R u7 Z344 7),Z5771,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1581,(R Z7267 u104 104),Z1581,Z1581⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z3762⟩,⟨⟨(R u80 Z689 80),Z6172,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1762,(R (R Z7749 u28 28) u104 104),Z1762,Z1762⟩,(R u53 Z2731 53),Z5005⟩,⟨⟨(R u53 Z1032 53),Z6604,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1957,(R u121 Z2963 121),(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5586 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1352,(R Z6993 u28 28),Z1352,Z1352⟩,(R u12 Z2257 12),Z3545⟩,⟨⟨(R u65 Z428 65),Z5860,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1637,(R Z7588 u28 28),Z1637,Z1637⟩,(R u121 Z2547 121),Z3858⟩,⟨⟨(R u71 Z745 71),Z6260,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,Z7769,Z1819,Z1819⟩,(R u62 Z2792 62),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1106,(R Z6688 u104 104),Z1106,Z1106⟩,(R u7 Z1990 7),Z3071,Z5222⟩⟩,⟨⟨⟨Z247,(R (R Z5652 u63 63) u127 127),Z247,Z247⟩,⟨Z1391,(R Z7128 u28 28),Z1391,Z1391⟩,(R u45 Z2297 45),Z3633⟩,⟨⟨Z531,Z5984,Z531,Z531⟩,⟨(R u65 Z1698 65),(R (R Z7650 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z3881⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z6448,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1835,(R Z7806 u116 116),Z1835,Z1835⟩,(R (R Z2873 u117 117) u127 127),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),Z6814,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2047,(R u126 Z3195 126),Z5270⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5701 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1495 u94 94),(R Z7217 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u62 Z2367 62),Z3708⟩,⟨⟨(R Z620 u5 5),(R Z6064 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1743,(R Z7728 u116 116),Z1743,Z1743⟩,(R Z2662 u116 116),Z4960⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z6528 u116 116),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z7848 u104 104) u116 116),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R Z2926 u116 116),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R Z1205 u20 20),Z6849,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2167,Z3322,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6879 u116 116),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u43 Z2245 43),Z3437⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5782 u63 63) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1590,(R Z7283 u104 104),Z1590,Z1590⟩,(R (R Z2480 u16 16) u64 64),Z3780⟩,⟨⟨Z705,(R Z6196 u28 28),Z705,Z705⟩,⟨(R u43 Z1773 43),(R (R Z7754 u28 28) u104 104),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R u53 Z2740 53) u61 61),Z5014⟩,⟨⟨Z1054,Z6628,Z1054,Z1054⟩,Z1969,(R u62 (R u57 Z2971 57) 62),(R (R Z5180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5597 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,(R Z6998 u28 28),Z1360,Z1360⟩,(R u12 Z2261 12),Z3572⟩,⟨⟨Z440,(R (R Z5868 u63 63) u127 127),Z440,Z440⟩,⟨(R u80 Z1649 80),(R (R Z7592 u28 28) u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2581,Z3862⟩,⟨⟨(R u71 Z751 71),(R Z6276 u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z7778,Z1823,Z1823⟩,(R u126 Z2815 126),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u82 Z1115 82),(R Z6712 u116 116),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u7 Z1996 7),(R (R Z3097 u28 28) u64 64),(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5665,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u90 Z1424 90),Z7144,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R (R u45 (R Z2316 u41 41) 45) u61 61),Z3642⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6004,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1704 65),(R Z7683 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2631,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z6468,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1846,(R Z7817 u116 116),Z1846,Z1846⟩,Z2878,(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),(R Z6829 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2055,(R u126 Z3202 126),Z5295⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5710,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1504 62),(R Z7248 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u126 Z2390 126),Z3715⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z6100,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1750,(R Z7734 u28 28),Z1750,Z1750⟩,Z2667,Z4969⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z6548 u28 28),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,(R (R Z1920 u69 69) u117 117),(R (R Z2930 u104 104) u116 116),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1210,Z6855,Z1210,Z1210⟩,Z2177,Z3337,(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5544,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),Z6893,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u43 (R u12 Z2249 12) 43),Z3454⟩,⟨⟨(R u1 Z392 1),Z5840,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1603 u127 127),(R Z7322 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2501 u104 104),Z3823⟩,⟨⟨(R u7 Z722 7),Z6212,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,(R (R Z7759 u28 28) u104 104),Z1797,Z1797⟩,(R u62 (R u53 Z2777 53) 62),Z5039⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z6648 u116 116),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R Z1974 u104 104),(R u57 Z3022 57),(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5610,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1374,(R (R Z7029 u104 104) u116 116),Z1374,Z1374⟩,Z2282,Z3610⟩,⟨⟨(R u90 Z476 90),Z5918,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1659,(R Z7596 u28 28),Z1659,Z1659⟩,(R Z2586 u18 18),Z3868⟩,⟨⟨(R u80 Z798 80),Z6408,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1827,(R Z7790 u104 104),Z1827,Z1827⟩,Z2825,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1129,(R Z6738 u28 28),Z1129,Z1129⟩,(R u71 Z2019 71),(R (R Z3118 u116 116) u122 122),Z5251⟩⟩,⟨⟨⟨Z292,Z5691,Z292,Z292⟩,⟨Z1450,Z7154,Z1450,Z1450⟩,(R u62 (R u45 Z2351 45) 62),Z3651⟩,⟨⟨(R u12 Z561 12),Z6020,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1724,(R Z7693 u28 28),Z1724,Z1724⟩,Z2652,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z6488 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1865 u104 104) u116 116),Z7827,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z2888,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),(R Z6841 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2136,(R u126 Z3302 126),Z5304⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5735,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1516 62),(R Z7254 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2396 u109 109),Z3733⟩,⟨⟨Z652,Z6128,Z652,Z652⟩,⟨Z1754,(R Z7738 u28 28),Z1754,Z1754⟩,Z2672,Z4979⟩,⟨⟨(R Z943 u3 3),(R (R Z6564 u28 28) u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,Z1924,(R u121 Z2955 121),(R (R Z5145 u20 20) u84 84)⟩,⟨⟨Z1223,Z6859,Z1223,Z1223⟩,(R Z2186 u122 122),Z3357,Z5489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5576 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6911,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,Z2253,Z3519⟩,⟨⟨(R u65 Z421 65),(R (R Z5852 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1608,Z7367,Z1608,Z1608⟩,(R u57 (R u53 Z2518 53) 57),Z3830⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6244,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z7764 u28 28) u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u62 Z2786 62),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1080,(R Z6668 u116 116),Z1080,Z1080⟩,(R u7 Z1981 7),(R u121 Z3046 121),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z180,(R (R Z5637 u63 63) u127 127),Z180,Z180⟩,⟨Z1384,Z7044,Z1384,Z1384⟩,(R (R Z2291 u76 76) u107 107),Z3616⟩,⟨⟨(R u90 Z486 90),Z5960,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1689 65),(R Z7633 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2607 u116 116) u122 122),Z3876⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z6424,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1831,(R Z7798 u104 104),Z1831,Z1831⟩,(R Z2850 u63 63),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u7 Z1139 7),Z6760,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2024 u104 104),(R (R Z3123 u116 116) u122 122),Z5261⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5696,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1464,Z7171,Z1464,Z1464⟩,(R u62 Z2360 62),Z3690⟩,⟨⟨Z599,Z6040,Z599,Z599⟩,⟨Z1735,Z7704,Z1735,Z1735⟩,Z2658,Z4923⟩,⟨⟨(R u65 Z856 65),Z6508,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z7838 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R Z2904 u64 64),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R Z6845 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2162,(R u126 Z3306 126),Z5420⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5751 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1577 u63 63),Z7261,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R Z2449 u107 107) u109 109),Z3739⟩,⟨⟨(R u80 Z680 80),Z6148,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1758,(R (R Z7743 u28 28) u104 104),Z1758,Z1758⟩,Z2680,Z4991⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6580,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1937,(R u121 Z2959 121),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R Z1230 u84 84),Z6866,(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u43 Z2198 43),Z3375,(R (R Z5507 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5518,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1248 57),(R Z6875 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2242,Z3386⟩,⟨⟨(R u71 Z361 71),Z5772,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1582,Z7268,Z1582,Z1582⟩,Z2454,Z3763⟩,⟨⟨(R u80 Z691 80),Z6184,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1763,(R Z7751 u28 28),Z1763,Z1763⟩,(R u53 Z2732 53),Z5006⟩,⟨⟨(R u53 Z1038 53),(R Z6612 u104 104),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1959,(R (R u121 Z2964 121) u122 122),(R (R Z5175 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5588,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,(R Z6995 u28 28),Z1353,Z1353⟩,(R u12 Z2258 12),Z3546⟩,⟨⟨(R u65 Z430 65),(R (R Z5861 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u80 Z1638 80),(R Z7589 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u121 Z2548 121),Z3859⟩,⟨⟨(R u71 Z746 71),Z6264,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,(R Z7771 u104 104),Z1820,Z1820⟩,(R u126 Z2809 126),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u82 Z1108 82),Z6692,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u7 Z1992 7),(R Z3092 u64 64),Z5229⟩⟩,⟨⟨⟨Z267,Z5653,Z267,Z267⟩,⟨Z1392,(R Z7133 u28 28),Z1392,Z1392⟩,(R u45 Z2299 45),Z3635⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5988,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1700 65),Z7654,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2625,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z811,Z6452,Z811,Z811⟩,⟨Z1836,(R Z7808 u104 104),Z1836,Z1836⟩,(R (R Z2875 u117 117) u127 127),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),Z6818,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2052,(R u126 Z3197 126),Z5271⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5705,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1496 u94 94),Z7232,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u62 Z2368 62),Z3710⟩,⟨⟨Z626,Z6080,Z626,Z626⟩,⟨Z1744,Z7729,Z1744,Z1744⟩,(R Z2663 u116 116),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z6532,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z7849 u116 116),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R (R Z2927 u104 104) u116 116),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨Z1206,(R Z6851 u104 104),Z1206,Z1206⟩,Z2171,Z3326,Z5452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5531 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6881 u116 116),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u43 (R u12 Z2246 12) 43),Z3439⟩,⟨⟨(R u71 Z366 71),Z5786,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1591,(R (R Z7285 u104 104) u116 116),Z1591,Z1591⟩,(R u80 Z2487 80),Z3782⟩,⟨⟨(R u7 Z716 7),Z6200,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1788 u3 3),(R Z7755 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R u53 Z2744 53) u61 61),Z5015⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6632,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R Z1971 u104 104),Z3018,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5601,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1364 u28 28),(R (R Z6999 u28 28) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u12 Z2262 12),Z3589⟩,⟨⟨(R u12 Z453 12),(R (R Z5872 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u80 Z1651 80),(R Z7593 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2582 u18 18),Z3863⟩,⟨⟨(R u80 Z787 80),Z6284,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1824,Z7781,Z1824,Z1824⟩,(R u126 Z2816 126),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z1118,Z6723,Z1118,Z1118⟩,(R u7 Z1997 7),Z3104,Z5241⟩⟩,⟨⟨⟨Z287,Z5666,Z287,Z287⟩,⟨Z1427,Z7146,Z1427,Z1427⟩,(R (R u45 (R Z2318 u41 41) 45) u61 61),Z3644⟩,⟨⟨(R u12 Z548 12),Z6008,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1706,(R Z7688 u28 28),Z1706,Z1706⟩,Z2632,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z6472,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1848,(R Z7823 u104 104),Z1848,Z1848⟩,Z2882,(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1163 71),(R Z6837 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2117 121),(R u126 Z3207 126),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5711,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1509 62),(R Z7249 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2391 126),Z3716⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z6104,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1751,(R Z7735 u28 28),Z1751,Z1751⟩,Z2668,Z4973⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z6552 u28 28) u104 104),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R u57 Z2941 57),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨Z1212,Z6856,Z1212,Z1212⟩,Z2180,Z3351,Z5467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),Z6895,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u43 Z2250 43),Z3498⟩,⟨⟨(R u1 Z398 1),(R (R Z5842 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1604 u127 127),(R Z7354 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2507,Z3824⟩,⟨⟨(R u7 Z723 7),(R Z6216 u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1803,(R (R Z7760 u28 28) u104 104),Z1803,Z1803⟩,(R u62 (R u53 Z2780 53) 62),Z5040⟩,⟨⟨Z1076,Z6652,Z1076,Z1076⟩,Z1975,(R u57 (R u43 Z3032 43) 57),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5611,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1375,Z7031,Z1375,Z1375⟩,Z2285,Z3613⟩,⟨⟨(R u90 Z483 90),Z5930,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1666 1),Z7601,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u82 Z2593 82),Z3873⟩,⟨⟨(R u80 Z799 80),(R Z6412 u28 28),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1828,(R Z7792 u116 116),Z1828,Z1828⟩,(R u53 Z2826 53),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6739,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u71 Z2021 71),(R (R Z3119 u116 116) u122 122),Z5255⟩⟩,⟨⟨⟨Z293,(R (R Z5692 u63 63) u127 127),Z293,Z293⟩,⟨Z1455,(R Z7158 u104 104),Z1455,Z1455⟩,(R u62 (R u45 Z2354 45) 62),Z3672⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z6024 u116 116),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1726,(R (R Z7695 u28 28) u116 116),Z1726,Z1726⟩,Z2655,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z6492,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u104 104),(R Z7828 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2897,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u71 Z1171 71),(R Z6842 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2157 u41 41),(R u126 Z3303 126),Z5310⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5737 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u62 Z1520 62),(R (R Z7255 u28 28) u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2401,Z3735⟩,⟨⟨(R Z675 u16 16),(R Z6132 u28 28),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1755,(R (R Z7739 u28 28) u116 116),Z1755,Z1755⟩,Z2674,Z4981⟩,⟨⟨Z958,(R Z6568 u28 28),Z958,Z958⟩,Z1925,(R u121 Z2956 121),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z1224,(R Z6861 u116 116),Z1224,Z1224⟩,(R Z2187 u122 122),Z3359,(R (R Z5493 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z6912 u104 104),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,Z2254,Z3521⟩,⟨⟨(R u65 Z422 65),Z5854,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7568 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u121 Z2535 121),Z3833⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6248,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z7766 u28 28) u116 116),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u62 Z2787 62),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R Z1098 u18 18),Z6672,(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R u7 Z1984 7),(R u121 Z3048 121),Z5216⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5642 u63 63) u127 127),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1388,(R Z7097 u28 28),Z1388,Z1388⟩,(R (R Z2292 u76 76) u107 107),Z3619⟩,⟨⟨(R Z488 u76 76),Z5964,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1692 65),(R (R Z7647 u28 28) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,Z3877⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z6428,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1832,Z7799,Z1832,Z1832⟩,Z2857,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z6762 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2041,(R u126 (R u121 Z3157 121) 126),Z5262⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5697 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1469 u61 61),(R Z7178 u28 28),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u62 Z2362 62),Z3691⟩,⟨⟨(R u45 Z606 45),Z6052,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1739,(R Z7716 u116 116),Z1739,Z1739⟩,Z2659,Z4924⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z6512,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z7844 u104 104) u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z2908,(R (R Z5127 u20 20) u84 84)⟩,⟨⟨Z1182,(R (R Z6846 u28 28) u116 116),Z1182,Z1182⟩,Z2163,(R Z3315 u127 127),Z5426⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5752 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1578 u63 63),Z7262,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3756⟩,⟨⟨(R u80 Z682 80),(R Z6152 u104 104),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1759,(R Z7745 u28 28),Z1759,Z1759⟩,Z2683,Z4992⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6584 u104 104),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1945,(R u121 Z2960 121),(R (R Z5154 u20 20) u84 84)⟩,⟨⟨(R Z1231 u84 84),(R Z6867 u116 116),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u43 Z2206 43),Z3380,(R (R Z5508 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5520 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z6876 u104 104) u116 116),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u43 Z2243 43),Z3388⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5773 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1584,(R Z7270 u116 116),Z1584,Z1584⟩,(R Z2475 u64 64),Z3776⟩,⟨⟨(R u80 Z693 80),Z6188,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1764,(R (R Z7752 u28 28) u116 116),Z1764,Z1764⟩,(R u53 Z2735 53),Z5009⟩,⟨⟨(R Z1044 u5 5),Z6616,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z1960,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5592,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1358,(R (R Z6996 u28 28) u104 104),Z1358,Z1358⟩,Z2259,Z3547⟩,⟨⟨(R u65 Z431 65),(R (R Z5862 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u80 Z1640 80),(R Z7590 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2556 u117 117),Z3860⟩,⟨⟨(R u71 Z748 71),Z6268,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,Z7772,Z1821,Z1821⟩,(R u126 Z2812 126),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u82 Z1109 82),(R Z6696 u116 116),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u7 Z1993 7),(R (R Z3093 u28 28) u64 64),Z5232⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5661,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1393,(R (R Z7135 u28 28) u116 116),Z1393,Z1393⟩,(R u45 Z2304 45),Z3639⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z5992 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1701 65),(R Z7665 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2626,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6456 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,(R (R Z7810 u104 104) u116 116),Z1837,Z1837⟩,(R Z2876 u127 127),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1149 7),Z6825,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2053,(R u126 Z3198 126),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5706 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1497 u94 94),(R Z7238 u28 28),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u126 Z2386 126),Z3712⟩,⟨⟨Z628,(R Z6084 u104 104),Z628,Z628⟩,⟨Z1746,(R Z7732 u116 116),Z1746,Z1746⟩,(R Z2664 u116 116),Z4966⟩,⟨⟨(R u82 Z909 82),(R Z6536 u28 28),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1898,Z7850,Z1898,Z1898⟩,(R Z2928 u104 104),(R (R Z5135 u20 20) u84 84)⟩,⟨⟨(R Z1207 u20 20),Z6852,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2173,Z3328,(R (R Z5453 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1274 121),Z6882,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u43 Z2247 43),Z3443⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5787 u63 63) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1601 u127 127),(R Z7288 u116 116),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u80 Z2493 80),Z3784⟩,⟨⟨(R u7 Z719 7),Z6204,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1792,(R Z7756 u28 28),Z1792,Z1792⟩,Z2772,Z5018⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z6636 u104 104),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z1972 u104 104),(R u57 Z3020 57),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5602,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1372,(R Z7011 u104 104),Z1372,Z1372⟩,Z2279,Z3591⟩,⟨⟨(R u90 Z472 90),Z5890,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u80 Z1652 80),(R Z7594 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R Z2584 u18 18),Z3864⟩,⟨⟨(R u80 Z788 80),Z6292,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1825,(R Z7787 u104 104),Z1825,Z1825⟩,(R u126 Z2818 126),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R u82 Z1121 82),Z6725,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u71 Z2016 71),Z3107,Z5244⟩⟩,⟨⟨⟨Z288,Z5670,Z288,Z288⟩,⟨(R u90 Z1433 90),(R Z7147 u104 104),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R (R u45 (R Z2320 u41 41) 45) u61 61),Z3645⟩,⟨⟨(R u12 Z550 12),(R Z6012 u104 104),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1712,(R Z7691 u28 28),Z1712,Z1712⟩,Z2634,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z6476 u104 104),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1853,(R Z7824 u104 104),Z1853,Z1853⟩,Z2884,(R (R Z5115 u20 20) u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z6839 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2119 121),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5300⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5714,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1510 62),(R Z7250 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2393 126),Z3719⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6120,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1752,(R (R Z7736 u28 28) u104 104),Z1752,Z1752⟩,Z2669,Z4977⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6556 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R u57 (R Z2948 u41 41) 57) u61 61),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨Z1217,Z6857,Z1217,Z1217⟩,(R Z2183 u122 122),Z3352,(R (R Z5472 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5550 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1280 121),(R Z6896 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u43 (R u12 Z2251 12) 43),Z3501⟩,⟨⟨(R u65 Z415 65),(R (R Z5846 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1605 u127 127),(R (R Z7357 u28 28) u104 104),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z2509 57),Z3826⟩,⟨⟨(R u7 Z725 7),Z6224,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1078,(R Z6656 u104 104),Z1078,Z1078⟩,(R Z1976 u104 104),(R u57 Z3033 57),(R (R Z5190 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5616 u63 63) u127 127),Z141,Z141⟩,⟨Z1377,(R Z7032 u116 116),Z1377,Z1377⟩,(R Z2289 u107 107),Z3614⟩,⟨⟨Z484,Z5942,Z484,Z484⟩,⟨(R u1 Z1672 1),Z7604,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u82 Z2596 82),Z3874⟩,⟨⟨(R u80 Z800 80),Z6416,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1829,Z7793,Z1829,Z1829⟩,(R u53 Z2828 53),(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z6754 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u71 Z2022 71),(R Z3120 u122 122),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5693,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1459,(R (R Z7165 u104 104) u116 116),Z1459,Z1459⟩,(R u62 (R u45 Z2356 45) 62),Z3675⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z6028,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1729,(R Z7696 u28 28),Z1729,Z1729⟩,Z2656,(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6496 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7830 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z2899 u64 64),(R (R Z5124 u20 20) u84 84)⟩,⟨⟨(R u71 Z1172 71),(R (R Z6843 u28 28) u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2159 u41 41),(R u126 Z3304 126),(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨Z334,Z5740,Z334,Z334⟩,⟨Z1553,(R Z7256 u28 28),Z1553,Z1553⟩,(R u45 (R u43 Z2402 43) 45),Z3737⟩,⟨⟨Z677,Z6136,Z677,Z677⟩,⟨Z1756,(R Z7740 u28 28),Z1756,Z1756⟩,Z2677,Z4985⟩,⟨⟨Z961,Z6572,Z961,Z961⟩,Z1928,(R u121 Z2957 121),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1228,(R Z6864 u104 104),Z1228,Z1228⟩,(R Z2188 u122 122),Z3372,(R (R Z5498 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5580 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z6961 u28 28),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u12 Z2255 12),Z3530⟩,⟨⟨(R u65 Z424 65),Z5855,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z7572,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u121 Z2541 121),Z3839⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6252,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7767 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u62 Z2789 62),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u82 Z1103 82),(R Z6680 u104 104),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u7 Z1986 7),(R u121 Z3059 121),Z5220⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5646 u63 63) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1389,(R Z7118 u28 28),Z1389,Z1389⟩,(R (R Z2293 u76 76) u107 107),Z3620⟩,⟨⟨Z493,Z5968,Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z7648 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2619,Z3878⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z6432 u104 104),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1833,(R Z7801 u116 116),Z1833,Z1833⟩,Z2858,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z6769 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2042,(R u62 Z3193 62),Z5265⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5699,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1470 u61 61),Z7179,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u62 Z2364 62),Z3696⟩,⟨⟨(R u45 Z609 45),Z6056,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1740,(R Z7723 u104 104),Z1740,Z1740⟩,(R Z2660 u116 116),Z4931⟩,⟨⟨(R u82 Z897 82),(R Z6516 u104 104),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1871,(R Z7845 u104 104),Z1871,Z1871⟩,Z2913,(R (R Z5128 u20 20) u84 84)⟩,⟨⟨Z1197,(R Z6847 u28 28),Z1197,Z1197⟩,Z2164,Z3318,(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5768,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1579 u63 63),Z7264,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2451 u109 109) u127 127),Z3759⟩,⟨⟨Z683,Z6160,Z683,Z683⟩,⟨Z1760,(R (R Z7746 u28 28) u116 116),Z1760,Z1760⟩,(R u53 Z2723 53),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6592,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z1949,(R u121 Z2961 121),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨Z1232,(R Z6869 u104 104),Z1232,Z1232⟩,(R u43 Z2207 43),Z3382,Z5509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5522,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6878,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u43 Z2244 43),Z3390⟩,⟨⟨(R u71 Z363 71),(R (R Z5778 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1585,(R Z7278 u104 104),Z1585,Z1585⟩,(R (R Z2477 u16 16) u64 64),Z3778⟩,⟨⟨(R Z703 u94 94),Z6192,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R Z7753 u28 28),Z1765,Z1765⟩,(R u53 Z2738 53),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z1051,Z6620,Z1051,Z1051⟩,Z1968,(R u62 (R u57 Z2970 57) 62),(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1359,(R Z6997 u28 28),Z1359,Z1359⟩,(R u12 Z2260 12),Z3550⟩,⟨⟨Z436,Z5866,Z436,Z436⟩,⟨(R u80 Z1642 80),(R Z7591 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2560,Z3861⟩,⟨⟨(R u71 Z749 71),Z6272,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R Z7774 u116 116),Z1822,Z1822⟩,(R u126 Z2813 126),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u82 Z1114 82),Z6708,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u7 Z1995 7),(R (R Z3094 u28 28) u64 64),Z5233⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5662 u63 63) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u90 Z1421 90),Z7141,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u45 Z2310 45),Z3641⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5996,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R (R Z7680 u104 104) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2630,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R u1 Z827 1),Z6460,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1838,(R Z7813 u116 116),Z1838,Z1838⟩,(R (R Z2877 u117 117) u127 127),(R (R Z5103 u20 20) u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z6827 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2054,(R u126 Z3201 126),Z5292⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5707 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1498 u94 94),(R Z7246 u116 116),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u126 Z2388 126),Z3713⟩,⟨⟨Z631,Z6092,Z631,Z631⟩,⟨Z1749,(R Z7733 u28 28),Z1749,Z1749⟩,Z2665,Z4967⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z6544 u28 28),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z7851 u116 116),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R (R Z2929 u104 104) u116 116),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R Z1208 u20 20),(R Z6854 u116 116),(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2175,Z3335,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5541 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),(R Z6883 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u43 Z2248 43),Z3452⟩,⟨⟨Z387,(R (R Z5788 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1602 u127 127),Z7291,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u80 Z2499 80),Z3806⟩,⟨⟨(R u7 Z720 7),Z6208,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,(R (R Z7757 u28 28) u116 116),Z1794,Z1794⟩,(R u62 (R u53 Z2774 53) 62),Z5036⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6644,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z1973 u104 104),(R u57 (R u43 Z3021 43) 57),(R (R Z5184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5607 u63 63) u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1373,(R Z7014 u116 116),Z1373,Z1373⟩,Z2280,Z3609⟩,⟨⟨Z473,Z5906,Z473,Z473⟩,⟨(R Z1654 u94 94),(R (R Z7595 u28 28) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2585 u18 18),Z3866⟩,⟨⟨(R u80 Z794 80),Z6404,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1826,(R (R Z7789 u104 104) u116 116),Z1826,Z1826⟩,(R Z2821 u117 117),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z6726 u104 104),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u71 Z2018 71),Z3116,Z5248⟩⟩,⟨⟨⟨Z291,(R (R Z5671 u63 63) u127 127),Z291,Z291⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7150 u116 116),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2348,Z3649⟩,⟨⟨(R u12 Z555 12),Z6016,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1723,(R (R Z7692 u28 28) u104 104),Z1723,Z1723⟩,Z2651,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z6484,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1859,(R (R Z7825 u104 104) u116 116),Z1859,Z1859⟩,Z2885,(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R u71 Z1167 71),(R Z6840 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2131 u107 107) u109 109),(R u126 Z3301 126),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5716 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1515 62),(R Z7253 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u126 Z2394 126),Z3722⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z6124,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1753,(R Z7737 u28 28),Z1753,Z1753⟩,Z2671,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6560 u28 28),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R u121 Z2954 121),(R (R Z5143 u20 20) u84 84)⟩,⟨⟨Z1222,(R Z6858 u104 104),Z1222,Z1222⟩,(R Z2185 u122 122),Z3353,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6909,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u43 (R u12 Z2252 12) 43),Z3505⟩,⟨⟨(R u65 Z418 65),(R (R Z5851 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R Z7359 u28 28),Z1606,Z1606⟩,(R u57 (R u53 Z2512 53) 57),Z3829⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6232,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1814 u67 67),(R (R Z7762 u28 28) u104 104),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u62 Z2783 62),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1079,Z6664,Z1079,Z1079⟩,Z1977,(R u57 (R u43 Z3034 43) 57),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5635,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1378,(R Z7043 u28 28),Z1378,Z1378⟩,(R (R Z2290 u76 76) u107 107),Z3615⟩,⟨⟨(R u90 Z485 90),Z5956,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1675 1),(R (R Z7625 u104 104) u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u82 Z2605 82),Z3875⟩,⟨⟨(R u80 Z804 80),Z6420,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1830,(R Z7796 u116 116),Z1830,Z1830⟩,(R u53 Z2837 53),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),Z6755,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u71 Z2023 71),(R (R Z3121 u116 116) u122 122),Z5258⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5695,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1461,(R Z7168 u116 116),Z1461,Z1461⟩,(R u62 (R u45 Z2358 45) 62),Z3689⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z6036,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1734,Z7701,Z1734,Z1734⟩,Z2657,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z854 65),Z6500,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u116 116),(R Z7832 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z2900 u64 64),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u71 Z1174 71),(R Z6844 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2160 u41 41),(R u126 Z3305 126),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5742 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,Z7257,Z1554,Z1554⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3738⟩,⟨⟨(R u80 Z679 80),Z6144,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1757,(R Z7742 u28 28),Z1757,Z1757⟩,Z2678,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6576,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1931,(R u121 Z2958 121),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R Z1229 u84 84),Z6865,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u43 Z2194 43),Z3373,(R (R Z5502 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5585 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R Z6987 u104 104),Z1341,Z1341⟩,Z2256,Z3531⟩,⟨⟨(R u65 Z427 65),(R (R Z5856 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z7578 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u121 Z2542 121),Z3854⟩,⟨⟨(R u71 Z742 71),(R Z6256 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R (R Z7768 u28 28) u116 116),Z1818,Z1818⟩,(R u62 Z2790 62),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z1105,(R (R Z6684 u104 104) u116 116),Z1105,Z1105⟩,(R u7 Z1987 7),(R (R Z3069 u107 107) u127 127),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5651 u63 63) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1390,(R Z7126 u116 116),Z1390,Z1390⟩,(R Z2294 u76 76),Z3632⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5980,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u65 Z1695 65),(R Z7649 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2620,Z3879⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z6440,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1834,(R Z7803 u104 104),Z1834,Z1834⟩,(R (R Z2872 u117 117) u127 127),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u7 Z1145 7),(R Z6808 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2044,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5700,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1487,Z7185,Z1487,Z1487⟩,(R u62 Z2365 62),Z3707⟩,⟨⟨(R u45 Z615 45),Z6060,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1741,(R (R Z7725 u104 104) u116 116),Z1741,Z1741⟩,(R Z2661 u116 116),Z4935⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z6524,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u45 Z1876 45),(R (R Z7846 u104 104) u116 116),(R u45 Z1876 45),(R u45 Z1876 45)⟩,(R (R Z2925 u104 104) u116 116),(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R Z1203 u20 20),Z6848,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2166,Z3319,Z5431⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5769,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1580,Z7266,Z1580,Z1580⟩,(R (R Z2452 u107 107) u127 127),Z3760⟩,⟨⟨Z685,Z6168,Z685,Z685⟩,⟨Z1761,(R Z7747 u28 28),Z1761,Z1761⟩,(R u53 Z2729 53),Z5002⟩,⟨⟨Z1023,Z6600,Z1023,Z1023⟩,Z1950,(R u121 Z2962 121),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1233 u84 84),(R Z6872 u116 116),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u43 (R Z2212 u41 41) 43),Z3384,Z5511⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24018 ok24018)
