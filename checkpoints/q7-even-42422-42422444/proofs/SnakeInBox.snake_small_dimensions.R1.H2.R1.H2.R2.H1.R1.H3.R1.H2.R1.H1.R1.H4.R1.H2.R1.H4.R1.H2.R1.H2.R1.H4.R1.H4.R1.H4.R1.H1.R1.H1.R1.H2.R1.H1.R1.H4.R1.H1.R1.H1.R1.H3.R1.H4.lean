import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s28599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 128653329760284) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 1117024663613931610) (lf 125905692565637) (lf 125905692565637)) (node (lf 123159329751184) (lf 8191102047635353419796) (lf 123159329751184) (lf 123159329751184)) (lf 7986798647)) (node (node (lf 221195) (lf 136355548954664) (lf 221195) (lf 221195)) (node (lf 1369121227842846736) (lf 138001461329958) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 66526963769431) (lf 7453250302382673575962) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 14161207443) (lf 1053959972763385910) (lf 14161207443) (lf 14161207443)) (node (lf 172627285327898) (lf 828743704423596040) (lf 172627285327898) (lf 172627285327898)) (node (lf 193520556818520) (lf 8191327237512327004198) (lf 193520556818520) (lf 193520556818520)) (lf 3162443)) (node (node (lf 981871590588432522) (lf 1117021363334217792) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1035941177349128326) (lf 7453376393276635529224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880548) (lf 1071975470918910040) (lf 136355549880548) (lf 136355549880548)) (lf 126453166161960))) (node (node (node (lf 1204359) (lf 116559775957032) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 1130496974085505032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134467) (lf 7305793440084505690132) (lf 14430134467) (lf 14430134467)) (lf 1153058410315186360)) (node (node (lf 253969) (lf 981890283426496576) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 138004279935018) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 7969741127546529169444) (lf 16711885013) (lf 16711885013)) (lf 3293467)) (node (node (lf 1220741) (lf 117653516124218) (lf 1220741) (lf 1220741)) (node (lf 17248559295) (lf 7674521149379438624776) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 972878686393663536) (lf 17248821457) (lf 17248821457)) (lf 3539291)) (node (node (lf 1302683) (lf 128657490919496) (lf 1302683) (lf 1302683)) (node (lf 6107521091) (lf 1044957168468213768) (lf 6107521091) (lf 6107521091)) (node (lf 132507192058063) (lf 127556906369098) (lf 132507192058063) (lf 132507192058063)) (lf 1116992772206690358))) (node (node (node (lf 2483134469) (lf 125357210992680) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 1130512367516958732) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 990910679573217428) (lf 8191327227616722354196) (lf 990910679573217428) (lf 990910679573217428)) (lf 17248952545)) (node (node (lf 1695879) (lf 1117009267364134996) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 138003608961118) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 7969885242734605287460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260715)) (node (node (lf 7896026205551422750854) (lf 16108044346) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 7231871349203642138632) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603460) (lf 7969930285327948841008) (lf 127558718603460) (lf 127558718603460)) (lf 3539315)) (node (node (lf 1843357) (lf 136355548954696) (lf 1843357) (lf 1843357)) (node (lf 5436383245) (lf 8781316788803793485836) (lf 5436383245) (lf 5436383245)) (node (lf 141303419314385) (lf 7969930297422576746566) (lf 141303419314385) (lf 141303419314385)) (lf 123154631229512))) (node (node (node (lf 319495) (lf 1035945568885194792) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1130496975293464602) (lf 7449468971) (lf 7449468971)) (node (lf 118211661586583) (lf 972878684648833046) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 1187977) (lf 136355549380728) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 1130522267282505802) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087639) (lf 999900283486847014) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 14564139145) (lf 1053958873922830400) (lf 14564139145) (lf 14564139145)) (node (lf 125358554259588) (lf 972878683709308936) (lf 125358554259588) (lf 125358554259588)) (node (lf 127008828350631) (lf 1071964475802632260) (lf 127008828350631) (lf 127008828350631)) (lf 3506559)) (node (node (lf 15235063971) (lf 9150593984532266614870) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 909831587729326092) (lf 14966989007) (lf 14966989007)) (lf 2056419) (lf 1035945571099918422)))) (node (node (node (node (lf 548869) (lf 954848888547131420) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 1117021365481701472) (lf 30239724216359) (lf 30239724216359)) (node (lf 131956429430928) (lf 7453277320681902964756) (lf 131956429430928) (lf 131956429430928)) (lf 16577781975)) (node (node (lf 1269899) (lf 131953610555446) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 1130517866820010022) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 936849887898239002) (lf 66526426865737) (lf 66526426865737)) (lf 3227925)) (node (node (lf 1220629) (lf 1080983769550897206) (lf 1220629) (lf 1220629)) (node (lf 105565935550622) (lf 7674512142180183867400) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321437) (lf 936849888971980842) (lf 15101321437) (lf 15101321437)) (lf 3244369)) (node (node (lf 10537361557) (lf 125358553333832) (lf 10537361557) (lf 10537361557)) (node (lf 44535120453701) (lf 1044943974328483848) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 909834889619652676) (lf 129207851638955) (lf 129207851638955)) (lf 136348502523944))) (node (node (node (lf 1335435) (lf 15704883240) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 1130512367248523272) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043744303020015894674) (lf 8191237155624174780436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056427)) (node (node (lf 647215) (lf 1116998272247857216) (lf 647215) (lf 647215)) (node (lf 1466515) (lf 1130511270421233712) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 7453277329477995986980) (lf 52232909840411) (lf 52232909840411)) (lf 3227941)) (node (node (lf 14295474325) (lf 16106717242) (lf 14295474325) (lf 14295474325)) (node (lf 1153027620231119024) (lf 6125012661583527231496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772459235) (lf 7674728336952530599984) (lf 15772459235) (lf 15772459235)) (lf 3408225)) (node (node (lf 10671579287) (lf 128657893621832) (lf 10671579287) (lf 10671579287)) (node (lf 129207314768067) (lf 6124985642184786214924) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796814) (lf 127557845893208) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 123154631229498))) (node (node (node (lf 10000343173) (lf 117653516124200) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 1130500273425743892) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 855768601662275606) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 7600842271574581133446) (lf 125358956707930) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1396180759362289686) (lf 138001998397510) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832853205) (lf 7453250308979743342630) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 14563860629) (lf 963875879145504832) (lf 14563860629) (lf 14563860629)) (node (lf 15235375299) (lf 7969741112153366380552) (lf 15235375299) (lf 15235375299)) (node (lf 127558718357668) (lf 108864403341382) (lf 127558718357668) (lf 127558718357668)) (lf 3424633)) (node (node (lf 1843345) (lf 9150548947436481200212) (lf 1843345) (lf 1843345)) (node (lf 5436465227) (lf 7453232280287582666764) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011731804368) (lf 1044953874094030918) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 16107233352))) (node (node (node (lf 1368199) (lf 128657490919464) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 1130517866014703642) (lf 12819243183) (lf 12819243183)) (node (lf 135804116066455) (lf 909831588400414742) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 1712273) (lf 8043645207327418089526) (lf 1712273) (lf 1712273)) (node (lf 1515703) (lf 138004280246352) (lf 1515703) (lf 1515703)) (node (lf 123710025195735) (lf 972881984257458214) (lf 123710025195735) (lf 123710025195735)) (lf 3506497)) (node (node (lf 50029725442067) (lf 1053959973434474560) (lf 50029725442067) (lf 50029725442067)) (node (lf 47834057990211) (lf 882809989696618504) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266394278) (lf 999907981276201030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 117656804573195)) (node (node (lf 12013887651) (lf 131957100560470) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 7453376395475658784780) (lf 16040714443) (lf 16040714443)) (lf 1859763) (lf 128657491320922)))) (node (node (node (node (lf 548883) (lf 1026937273742688284) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 136355147186296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5704933443) (lf 936849887495585812) (lf 5704933443) (lf 5704933443)) (lf 2039929)) (node (node (lf 9887580933094851559428) (lf 119858310889530) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132504104607917) (lf 1130500274902138922) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900407449987498056) (lf 891817190159335450) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3227927)) (node (node (lf 1243039678521843716) (lf 128658162761782) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1581121) (lf 8781316786604770230280) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 8191264189316566958122) (lf 15101321425) (lf 15101321425)) (lf 3424597)) (node (node (lf 14832345237) (lf 1008923970718318664) (lf 14832345237) (lf 14832345237)) (node (lf 44535120453641) (lf 8781559980984648679432) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126029114627145898) (lf 909835989131280454) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 15704883339))) (node (node (node (lf 1597603) (lf 1116992771199516712) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1130525561388253192) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 7969885233938512265236) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2105565)) (node (node (lf 1302673) (lf 15302230088) (lf 1302673) (lf 1302673)) (node (lf 12416606357) (lf 1130522265537675312) (lf 12416606357) (lf 12416606357)) (node (lf 122610379350219) (lf 909828290805055524) (lf 122610379350219) (lf 122610379350219)) (lf 3227943)) (node (node (lf 10256777031044682629126) (lf 125358956036154) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 7453178234893030866952) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 7969885249331675054128) (lf 15504007363) (lf 15504007363)) (lf 3162479)) (node (node (lf 14966579351) (lf 15705342024) (lf 14966579351) (lf 14966579351)) (node (lf 1053962173398212746) (lf 855765302456254476) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1080995317645164718) (lf 1044943978355015748) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 105562176553024))) (node (node (node (lf 11074117765) (lf 16106717224) (lf 11074117765) (lf 11074117765)) (node (lf 96768634470540) (lf 1130500273559961622) (lf 96768634470540) (lf 96768634470540)) (node (lf 65426780905495) (lf 7453250300183650320406) (lf 65426780905495) (lf 65426780905495)) (lf 3252619)) (node (node (lf 5435957261) (lf 131956429127776) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 138003609010270) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 7969786164642314584102) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 14564139159) (lf 1035933474257174592) (lf 14564139159) (lf 14564139159)) (node (lf 5704851525) (lf 7453277314084833198088) (lf 5704851525) (lf 5704851525)) (node (lf 128108608643271) (lf 122058542874718) (lf 128108608643271) (lf 128108608643271)) (lf 3539321)) (node (node (lf 1335331) (lf 128658163007572) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 7453277316283856453644) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011328954544) (lf 1044953874765119568) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 963886877550231636))) (node (node (node (lf 9740061023700435124228) (lf 128657893621800) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 138001058660388) (lf 16040452267) (lf 16040452267)) (node (lf 9076770979996205891734) (lf 7969930271034297679894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178765)) (node (node (lf 1812111379) (lf 963870381587365942) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 828739306377019400) (lf 16711622839) (lf 16711622839)) (node (lf 8265145767599913156766) (lf 7969876236634862157862) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195205)) (node (node (lf 85232590831888008332066826) (lf 1053965470992695360) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 972881982244192264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 972888582535184458) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 963856091224653852)) (node (node (lf 1315073083908046852) (lf 9150593986731289870426) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8781650092566125297862) (lf 7453178241490100633620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 991351) (lf 131956428824672)))) (node (node (node (node (lf 1138821) (lf 9150620974244193681436) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 1117024664419237990) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698586323) (lf 891817189756682260) (lf 14698586323) (lf 14698586323)) (lf 25233924184)) (node (node (lf 702640716170477700) (lf 16107536442) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1080969475564880044) (lf 1130514568553513002) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101272279) (lf 999903581216423962) (lf 15101272279) (lf 15101272279)) (lf 3162395)) (node (node (lf 117108525670547) (lf 1117021362663129142) (lf 117108525670547) (lf 117108525670547)) (node (lf 21475369008) (lf 855766401699463176) (lf 21475369008) (lf 21475369008)) (node (lf 15101305041) (lf 882806693846089776) (lf 15101305041) (lf 15101305041)) (lf 3178841)) (node (node (lf 1302559) (lf 131955757334600) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 8781587002582412951560) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648378493358686254) (lf 127556637933638) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 954863185621057590))) (node (node (node (lf 1409359877) (lf 105557948629032) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 1130496974353940492) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510599237829) (lf 7969903248337021779988) (lf 121510599237829) (lf 121510599237829)) (lf 25636552798)) (node (node (lf 1433739) (lf 136350985551944) (lf 1433739) (lf 1433739)) (node (lf 12349489300) (lf 16845881528) (lf 12349489300) (lf 12349489300)) (node (lf 122610245066955) (lf 972881984123240484) (lf 122610245066955) (lf 122610245066955)) (lf 3457321)) (node (node (lf 14429642899) (lf 15705342010) (lf 14429642899) (lf 14429642899)) (node (lf 13356277955) (lf 855774098280972296) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 7969903263730184568880) (lf 128108474425541) (lf 128108474425541)) (lf 3342703)) (node (node (lf 1581215) (lf 131956831207496) (lf 1581215) (lf 1581215)) (node (lf 663627) (lf 7674512144379207122956) (lf 663627) (lf 663627)) (node (lf 132507192074417) (lf 8191327254005001420868) (lf 132507192074417) (lf 132507192074417)) (lf 117656804573256))) (node (node (node (lf 13221798021) (lf 128657088217128) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 1130517865746268182) (lf 3288719403) (lf 3288719403)) (node (lf 135804653084887) (lf 882806692101259286) (lf 135804653084887) (lf 135804653084887)) (lf 3318163)) (node (node (lf 9731940489) (lf 136354744074360) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 1130517868967493702) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 891813892429758502) (lf 6510338139) (lf 6510338139)) (lf 3359035)) (node (node (lf 14564139157) (lf 7896161332227578953792) (lf 14564139157) (lf 14564139157)) (node (lf 125358554259650) (lf 882806691161735176) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407277777063) (lf 909834889216999492) (lf 131407277777063) (lf 131407277777063)) (lf 3359103)) (node (node (lf 3422904355) (lf 1053962173934157910) (lf 3422904355) (lf 3422904355)) (node (lf 7449731143) (lf 909828289194442764) (lf 7449731143) (lf 7449731143)) (lf 2056439) (lf 131955623518292))) (node (node (node (lf 9740205152083120300038) (lf 16107995176) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8781505959783715651750) (lf 1130525563267301412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 7231871359099246788634) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 12013707411) (lf 131953609736246) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 7674476113383164837896) (lf 16711688377) (lf 16711688377)) (node (lf 1004422578034032798) (lf 1044943976341749798) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260743)) (node (node (lf 711654513434574986) (lf 1117018064799334464) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 118211393151171) (lf 7674728314962298044424) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803301) (lf 999913478834339920) (lf 136905372803301) (lf 136905372803301)) (lf 9060286504)) (node (node (lf 125905692565667) (lf 1080990369036681306) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396644407632502259728) (lf 828753600833699860) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974951) (lf 131956831477862))))) (node (node (node (node (node (lf 90117) (lf 131951864643612) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 128658163105888) (lf 15369281669) (lf 15369281669)) (node (lf 131955422773392) (lf 7453250299084138692628) (lf 131955422773392) (lf 131955422773392)) (lf 16712130791)) (node (node (lf 352267) (lf 864791195556511798) (lf 352267) (lf 352267)) (node (lf 1369129474381430800) (lf 1130511269750145062) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526426882121) (lf 7453277323980437848090) (lf 66526426882121) (lf 66526426882121)) (lf 3326223)) (node (node (lf 12013756563) (lf 9150548930943806783542) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372719) (lf 7231790284410349322248) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 1044953871946547238) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195211)) (node (node (lf 1286173) (lf 1117024661869101120) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 7674737322161552801800) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411962059) (lf 127558248497246) (lf 131407411962059) (lf 131407411962059)) (lf 15704580136))) (node (node (node (lf 1335431) (lf 117659287601192) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 1130500272620437512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134419) (lf 7453367392674450538516) (lf 14430134419) (lf 14430134419)) (lf 1153058410315055288)) (node (node (lf 647185) (lf 1035933478955040832) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 1130534359763107882) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 7453250307880231714852) (lf 16711950553) (lf 16711950553)) (lf 3490077)) (node (node (lf 14295408773) (lf 119852807815226) (lf 14295408773) (lf 14295408773)) (node (lf 12953526449) (lf 7969669054559328321544) (lf 12953526449) (lf 12953526449)) (node (lf 9445746397716005191888) (lf 127555698294832) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211615)) (node (node (lf 1302679) (lf 131956025802824) (lf 1302679) (lf 1302679)) (node (lf 12175256455500754599946) (lf 5534689831825006821388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192058031) (lf 1071967774740168778) (lf 132507192058031) (lf 132507192058031)) (lf 1116992772475125814))) (node (node (node (lf 2483200005) (lf 131954280759336) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 1130514566540247052) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 972894631594852500) (lf 1044953870738587668) (lf 972894631594852500) (lf 972894631594852500)) (lf 17248952513)) (node (node (lf 1433759) (lf 125358688272470) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 16846225592) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224362949183415074970) (lf 7969930278730879074340) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309867)) (node (node (lf 1237141) (lf 136355146301498) (lf 1237141) (lf 1237141)) (node (lf 14161600707) (lf 7305658325498614562824) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 8191327243009885143088) (lf 127558718603428) (lf 127558718603428)) (lf 3252619)) (node (node (lf 12953297041) (lf 8265105231896812109908) (lf 12953297041) (lf 12953297041)) (node (lf 663565) (lf 7453178237092054122508) (lf 663565) (lf 663565)) (node (lf 141303419314353) (lf 8191291226307494019142) (lf 141303419314353) (lf 141303419314353)) (lf 15301926984))) (node (node (node (lf 581639) (lf 128657222451240) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 1130500273828397082) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 999900282413105174) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 11879456905) (lf 125356539854902) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 1130525565817438282) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087631) (lf 127555698212902) (lf 6376087631) (lf 6376087631)) (lf 3375425)) (node (node (lf 972878684649324680) (lf 1080980471687053376) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1630279) (lf 999900281473581064) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 909835988728627270) (lf 131407143297191) (lf 131407143297191)) (lf 3539327)) (node (node (lf 11476983971) (lf 1035953272982913110) (lf 11476983971) (lf 11476983971)) (node (lf 16040730831) (lf 972881982512627724) (lf 16040730831) (lf 16040730831)) (lf 2056403) (lf 1035945571368353878)))) (node (node (node (node (lf 155659) (lf 864776895194464284) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1117024664016584800) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 104465953882132) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 1400971) (lf 1116992774689718326) (lf 1400971) (lf 1400971)) (node (lf 132503030849709) (lf 1130522264866586662) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 972878684917268506) (lf 66526963769417) (lf 66526963769417)) (lf 3277077)) (node (node (lf 1243008891726479364) (lf 9150566945342316298294) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105565935485086) (lf 7969660047360073564168) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025179345) (lf 909831589742592042) (lf 123710025179345) (lf 123710025179345)) (lf 3342673)) (node (node (lf 10537361549) (lf 128657088217160) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964805) (lf 7674755336560062316552) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126030764498763978) (lf 936856487383924804) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 11543830600))) (node (node (node (lf 1597579) (lf 16107536424) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 1130514566271811592) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 1044942875622146068) (lf 1744981) (lf 1744981)) (lf 2056411)) (node (node (lf 81605370723245044590002182) (lf 116559775957064) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 1130512369932877872) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 7969786163542802956324) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309861)) (node (node (lf 14295408773) (lf 136347495497786) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 828747002958528520) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 7969876242132420296752) (lf 15369789635) (lf 15369789635)) (lf 3440993)) (node (node (lf 12819095707) (lf 131956428505160) (lf 12819095707) (lf 12819095707)) (node (lf 1053962173398212802) (lf 6272559594774731063308) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080995317913796782) (lf 7674737355146901635140) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15704612922))) (node (node (node (lf 11074084997) (lf 15301410856) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 1130488178931875862) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 828753600967917590) (lf 52232775720983) (lf 52232775720983)) (lf 3187075)) (node (node (lf 1187857) (lf 131956026474586) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 138002266832970) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853149) (lf 828759099599880230) (lf 14832853149) (lf 14832853149)) (lf 3244337)) (node (node (lf 1237129) (lf 981890277923422272) (lf 1237129) (lf 1237129)) (node (lf 8338874188302428700867) (lf 7453250292487068925960) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 111063426596938) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 1843393) (lf 1026943874570649684) (lf 1843393) (lf 1843393)) (node (lf 5436465223) (lf 8191102043237306908684) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731804336) (lf 1044957172628963398) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 16107266120))) (node (node (node (lf 1630343) (lf 131956025802792) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1130525562596212762) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571270) (lf 972881983183716374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681)) (node (node (lf 14027202705) (lf 8265006136212335362102) (lf 14027202705) (lf 14027202705)) (node (lf 16711622839) (lf 138004280361054) (lf 16711622839) (lf 16711622839)) (node (lf 122610245099727) (lf 127556100866086) (lf 122610245099727) (lf 122610245099727)) (lf 3522881)) (node (node (lf 50031738724379) (lf 1026940574693539904) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630151012419) (lf 891817188951375880) (lf 56630151012419) (lf 56630151012419)) (node (lf 8781695141208057757862) (lf 127556637884486) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 819740903416971292)) (node (node (lf 15235113123) (lf 1117021364810612822) (lf 15235113123) (lf 15235113123)) (node (lf 14966972615) (lf 7674755338759085572108) (lf 14966972615) (lf 14966972615)) (lf 1728691) (lf 1117012563684425818)))) (node (node (node (node (lf 548899) (lf 9150539909450900865052) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 136355549839480) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107619411) (lf 972878684514615316) (lf 6107619411) (lf 6107619411)) (lf 206716307161176)) (node (node (lf 95118293082253) (lf 123156845822010) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 138001058709546) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509781) (lf 909831588668850202) (lf 123709622509781) (lf 123709622509781)) (lf 3277079)) (node (node (lf 1220755) (lf 1117018064128245814) (lf 1220755) (lf 1220755)) (node (lf 21475369008) (lf 5682272789415183171592) (lf 21475369008) (lf 21475369008)) (node (lf 17248821471) (lf 1044946175633473578) (lf 17248821471) (lf 17248821471)) (lf 3490133)) (node (node (lf 14832345229) (lf 125358687567944) (lf 14832345229) (lf 14832345229)) (node (lf 48933166964745) (lf 7969930263337716285448) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444022773874507946) (lf 936857586895552582) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 136350985707640))) (node (node (node (lf 7158066364012550996100) (lf 4832313384) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342097980609806346) (lf 1130484879725854732) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1531272257522401300) (lf 8191246162823429537812) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 17181917404)) (node (node (lf 1433745) (lf 126455380754504) (lf 1433745) (lf 1433745)) (node (lf 12013838485) (lf 1130525564072607792) (lf 12013838485) (lf 12013838485)) (node (lf 122610379350171) (lf 936849888569327652) (lf 122610379350171) (lf 122610379350171)) (lf 3260711)) (node (node (lf 10256777044238822162438) (lf 128657490919482) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5570650179) (lf 7674539163777948139528) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 8191246178216592326704) (lf 15504007331) (lf 15504007331)) (lf 3244399)) (node (node (lf 14966841503) (lf 16107995208) (lf 14966841503) (lf 14966841503)) (node (lf 1053962173196812426) (lf 7231790286609372577804) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1076488969238724782) (lf 7969903274725300846660) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 963875882433953856))) (node (node (node (lf 13221601413) (lf 136347495497768) (lf 13221601413) (lf 13221601413)) (node (lf 95119165653132) (lf 138001058545686) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511432038939215151174) (lf 7305703369191469744150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675)) (node (node (lf 3288473609) (lf 1117015864433901664) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 16846225598) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008927827197329564) (lf 8191147093527231856678) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3408183)) (node (node (lf 1220745) (lf 128655745941568) (lf 1220745) (lf 1220745)) (node (lf 11953868501719538221060) (lf 7674638242969750470664) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608643239) (lf 15570813112) (lf 128108608643239) (lf 128108608643239)) (lf 3187075)) (node (node (lf 2617548835) (lf 1117018066141511764) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 104465953816588) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 8781623070961850581072) (lf 974899) (lf 974899)) (lf 981901276059746388))) (node (node (node (lf 9740205138888510980100) (lf 131956428505128) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 138001461313572) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061472918) (lf 1044953870872805398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195149)) (node (node (lf 1812127763) (lf 125356539969590) (lf 1812127763) (lf 1812127763)) (node (lf 1581241) (lf 7231754255613330292744) (lf 1581241) (lf 1581241)) (node (lf 1008928926708973726) (lf 7674737338654227218470) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162439)) (node (node (lf 120407194837147) (lf 9150593972437638709312) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217821732469624815622) (lf 127556100620296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 999910180299456586) (lf 132506789404901) (lf 132506789404901)) (lf 1116978478823964700)) (node (node (lf 1315073083908046852) (lf 1035953273251348570) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1712209) (lf 7305649324896429572116) (lf 1712209) (lf 1712209)) (lf 8121147495) (lf 1117015861950873696)))) (node (node (node (node (lf 1204357) (lf 11543199784) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 136355549888632) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916739) (lf 909831588266197012) (lf 14295916739) (lf 14295916739)) (lf 141303956185305)) (node (node (lf 774698310208405636) (lf 136350985551930) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961229026328720) (lf 1130517867088445482) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885015) (lf 828753601907441700) (lf 16711885015) (lf 16711885015)) (lf 3195163)) (node (node (lf 14295408787) (lf 1117024661198012470) (lf 14295408787) (lf 14295408787)) (node (lf 106115691389105) (lf 7231799291609604079624) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 891813893100847152) (lf 141302345441489) (lf 141302345441489)) (lf 3277145)) (node (node (lf 2080595991) (lf 1117010363385823304) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 8191327221019652587528) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090855) (lf 936859785918808138) (lf 132507192090855) (lf 132507192090855)) (lf 963870384875814966))) (node (node (node (lf 2483101701) (lf 954868679756480552) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 1130500272888872972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307415701) (lf 7969930269934786052116) (lf 119311307415701) (lf 119311307415701)) (lf 17249018097)) (node (node (lf 1695883) (lf 963886880033259604) (lf 1695883) (lf 1695883)) (node (lf 101167016476820) (lf 138001998348358) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610245001371) (lf 127556100849700) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 14429708439) (lf 136354743648314) (lf 14429708439) (lf 14429708439)) (node (lf 13624713411) (lf 7453223270889304653832) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 8191264192615101841456) (lf 128108474425509) (lf 128108474425509)) (lf 3482023)) (node (node (lf 1843359) (lf 1117019159478976584) (lf 1843359) (lf 1843359)) (node (lf 5436432397) (lf 7969660049559096819724) (lf 5436432397) (lf 5436432397)) (node (lf 141303419363537) (lf 1044953873959813188) (lf 141303419363537) (lf 141303419363537)) (lf 119855827861576))) (node (node (node (lf 1105927) (lf 131955623100456) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 1130525562327777302) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415303) (lf 891813891356016662) (lf 135804250415303) (lf 135804250415303)) (lf 3350935)) (node (node (lf 1187981) (lf 1117019162968784998) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 1130525565549002822) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338135) (lf 909828290939273254) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 1515657) (lf 8265096213702441074752) (lf 1515657) (lf 1515657)) (node (lf 116561454579844) (lf 891813890416492552) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805324288199) (lf 936856486981271620) (lf 135805324288199) (lf 135805324288199)) (lf 3383707)) (node (node (lf 11208532131) (lf 9150566962934502342742) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 936849886958714892) (lf 7449862223) (lf 7449862223)) (lf 2023651) (lf 1117009264881107028))) (node (node (node (lf 79174032212100) (lf 136354743648296) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 1130496976098770982) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 7305658335394219212826) (lf 48934106603593) (lf 48934106603593)) (lf 3211535)) (node (node (lf 14161191059) (lf 1116992771199664182) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 7969624018563054534664) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 7969903258232626429990) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 8043492070650799079562) (lf 1053968769527627840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127008023044291) (lf 7969876220142187741192) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957033582820) (lf 127557308973136) (lf 131957033582820) (lf 131957033582820)) (lf 117656804573224)) (node (node (lf 15369281699) (lf 9150621008329054142554) (lf 15369281699) (lf 15369281699)) (node (lf 132506252353743) (lf 7305658332095684329492) (lf 132506252353743) (lf 132506252353743)) (lf 974935) (lf 1117019160754192486))))) (node (node (node (node (node (lf 155653) (lf 1116987276057837596) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 9150621011627589025888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1080987069898670224) (lf 828759098391920660) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130775)) (node (node (lf 614411) (lf 125356540788790) (lf 614411) (lf 614411)) (node (lf 11215908654132681310224) (lf 1130512369261789222) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287332425) (lf 104465953931290) (lf 53332287332425) (lf 53332287332425)) (lf 3178773)) (node (node (lf 14161240211) (lf 1026940574022451254) (lf 14161240211) (lf 14161240211)) (node (lf 864796144030826654) (lf 7305577260705321746440) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556769360) (lf 7453277332776530870314) (lf 193520556769360) (lf 193520556769360)) (lf 3244363)) (node (node (lf 15944730714125) (lf 963886874261880904) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865442438) (lf 7969885227341442498568) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962027) (lf 1071978769453793374) (lf 131407411962027) (lf 131407411962027)) (lf 15704612904))) (node (node (node (lf 1597575) (lf 119858310889512) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 138001058430984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 7674728321559367811092) (lf 14698569923) (lf 14698569923)) (lf 1121531562716496056)) (node (node (lf 385055) (lf 128655746760768) (lf 385055) (lf 385055)) (node (lf 1499315) (lf 138001058758704) (lf 1499315) (lf 1499315)) (node (lf 1117015867454570708) (lf 828759099465662500) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3178789)) (node (node (lf 1745045) (lf 15301410874) (lf 1745045) (lf 1745045)) (node (lf 141300197695665) (lf 8191029983444245594120) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 909831590145245232) (lf 6913024067) (lf 6913024067)) (lf 3318163)) (node (node (lf 1564831) (lf 1117012562409111624) (lf 1564831) (lf 1564831)) (node (lf 129206509461699) (lf 5682263784414951669772) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994831) (lf 972891881472720976) (lf 131407411994831) (lf 131407411994831)) (lf 9060286522))) (node (node (node (lf 4630683653) (lf 1116998268757737512) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1130517865075179532) (lf 97318390292645) (lf 97318390292645)) (node (lf 990909030104334484) (lf 1044957169273520148) (lf 990909030104334484) (lf 990909030104334484)) (lf 17248821441)) (node (node (lf 1695903) (lf 1035945573582946390) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 138004682702958) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956382669815962) (lf 8191327236412815376420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326251)) (node (node (lf 10134659209) (lf 136355548954682) (lf 10134659209) (lf 10134659209)) (node (lf 15235342531) (lf 7453232278088559411208) (lf 15235342531) (lf 15235342531)) (node (lf 1044961022799544484) (lf 1044953872617635888) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375481)) (node (node (lf 15101075613) (lf 1026938377012428884) (lf 15101075613) (lf 15101075613)) (node (lf 565261) (lf 7453223273088327909388) (lf 565261) (lf 565261)) (node (lf 132506789224625) (lf 1044949476047454278) (lf 132506789224625) (lf 132506789224625)) (lf 126452897726536))) (node (node (node (lf 1122439) (lf 131955757334568) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 138001058578458) (lf 11879702699) (lf 11879702699)) (node (lf 122609976533143) (lf 127555698081814) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 14026940553) (lf 864791188845625398) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 1130534361910591562) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087583) (lf 1071957877524906022) (lf 6376087583) (lf 6376087583)) (lf 3408193)) (node (node (lf 1269787) (lf 9150539929242110165056) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 127555697967112) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 936857586492899398) (lf 135805189808295) (lf 135805189808295)) (lf 9060024331)) (node (node (lf 12013854883) (lf 128658163023958) (lf 12013854883) (lf 12013854883)) (node (lf 13893198023) (lf 7453367388276404027404) (lf 13893198023) (lf 13893198023)) (lf 2056371) (lf 131955757736022)))) (node (node (node (node (lf 286731) (lf 125354795139100) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 1117019166726881382) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839167571) (lf 891813891221798932) (lf 5839167571) (lf 5839167571)) (lf 16577650871)) (node (node (lf 1663115) (lf 11543314490) (lf 1663115) (lf 1663115)) (node (lf 132504104607919) (lf 1130525563401519142) (lf 132504104607919) (lf 132504104607919)) (node (lf 12691792317210438565960) (lf 999900282681540634) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3162391)) (node (node (lf 10182981046450943836164) (lf 1053965470321606710) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144030826654) (lf 8191020976244990836744) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321433) (lf 7453376411968333201450) (lf 15101321433) (lf 15101321433)) (lf 3375445)) (node (node (lf 14832345243) (lf 1117009263874179144) (lf 14832345243) (lf 14832345243)) (node (lf 40136939708425) (lf 7969903241739952013320) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126030764498763946) (lf 972885284402954308) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 11543863368))) (node (node (node (lf 1335443) (lf 136350985551912) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1130517864806744072) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972254741) (lf 7453376399873705295892) (lf 48933972254741) (lf 48933972254741)) (lf 2105595)) (node (node (lf 1187979) (lf 117659287601224) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 1130514568956166192) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 104465954013220) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162407)) (node (node (lf 1237015) (lf 125358687567930) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 855768600722751496) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 7453376415266868084784) (lf 15369789603) (lf 15369789603)) (lf 3490145)) (node (node (lf 14966579355) (lf 1117015860944044104) (lf 14966579355) (lf 14966579355)) (node (lf 981897982089117834) (lf 6493920523659648335884) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 7969885260326791331908) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 16107266106))) (node (node (node (lf 13221568645) (lf 126450682888232) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 1130494776001740822) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 7305658333195195957270) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 1140957193) (lf 1117012565899018330) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 138002669486160) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 7305703377987562766374) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 1515671) (lf 1008911876090298432) (lf 1515671) (lf 1515671)) (node (lf 1613893) (lf 828759097586614280) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 114361961480272) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 15101075601) (lf 1053965472334872660) (lf 15101075601) (lf 15101075601)) (node (lf 6376005711) (lf 7453250294686092181516) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367650955440) (lf 8191327257303536304202) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 136348502523976))) (node (node (node (lf 1122313) (lf 1117012562409111592) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1130494776941264932) (lf 11745452199) (lf 11745452199)) (node (lf 8191327264458147414166) (lf 999903580947988502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449)) (node (node (lf 1204243) (lf 1026926280371077174) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1130534363252768862) (lf 12953526455) (lf 12953526455)) (node (lf 122610245099679) (lf 7453367402570055188518) (lf 122610245099679) (lf 122610245099679)) (lf 3547567)) (node (node (lf 50031738740763) (lf 1053962172457762880) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687883331) (lf 909831587460890632) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076843046387410583718) (lf 1071965575314260038) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85771235573788)) (node (node (lf 8338730055520019054755) (lf 1053965472737525850) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714439) (lf 1044946173620207628) (lf 16040714439) (lf 16040714439)) (lf 1126035161941164210) (lf 125359359058016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043744272225569259548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 131957100691558) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107586627) (lf 127555698065428) (lf 6107586627) (lf 6107586627)) (lf 25233924214)) (node (node (lf 95118293049477) (lf 15302230074) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607889) (lf 138001461362730) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384981) (lf 936853186433122330) (lf 14564384981) (lf 14564384981)) (lf 3293463)) (node (node (lf 14295408787) (lf 9150620988537844842550) (lf 14295408787) (lf 14295408787)) (node (lf 21475369008) (lf 6124994647185017716744) (lf 21475369008) (lf 21475369008)) (node (lf 123709890961617) (lf 8781559999676346351658) (lf 123709890961617) (lf 123709890961617)) (lf 3359063)) (node (node (lf 121506572181645) (lf 1035945568885194824) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852101) (lf 8191291192222633558024) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 972886383914582086) (lf 1957999) (lf 1957999)) (lf 100064886734902))) (node (node (node (lf 1089541) (lf 15703949352) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 1130493675819008012) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311307530437) (lf 1044943975133790228) (lf 119311307530437) (lf 119311307530437)) (lf 210014640652382)) (node (node (lf 1695889) (lf 15704883272) (lf 1695889) (lf 1695889)) (node (lf 12416491669) (lf 138004279984176) (lf 12416491669) (lf 12416491669)) (node (lf 121510733439179) (lf 127555698196516) (lf 121510733439179) (lf 121510733439179)) (lf 3309863)) (node (node (lf 84023517546408279781031942) (lf 125359358738490) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6644392003) (lf 7969687068957837836296) (lf 6644392003) (lf 6644392003)) (node (lf 15772442819) (lf 1044943977012838448) (lf 15772442819) (lf 15772442819)) (lf 3285391)) (node (node (lf 1302685) (lf 136354743648328) (lf 1302685) (lf 1302685)) (node (lf 8634058124478159274122) (lf 7305577262904345001996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419363561) (lf 7969930296323065118788) (lf 141303419363561) (lf 141303419363561)) (lf 1008911878707740736))) (node (node (node (lf 11074183301) (lf 125358553333800) (lf 11074183301) (lf 11074183301)) (node (lf 96768634421388) (lf 138001461198870) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311441748167) (lf 7453277321781414592534) (lf 119311441748167) (lf 119311441748167)) (lf 3285391)) (node (node (lf 5435957257) (lf 15705342124) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 138004682752110) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 104465954029606) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 1515669) (lf 131954280824896) (lf 1515669) (lf 1515669)) (node (lf 125908377182403) (lf 7969786148149640167432) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726957799) (lf 130854635896942) (lf 135805726957799) (lf 135805726957799)) (lf 3219847)) (node (node (lf 2885984291) (lf 9150621005030519259220) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 882806691430170636) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1044957173836922968) (lf 679987) (lf 679987)) (lf 1008922873824018516))) (node (node (node (lf 79791760605864921497911300) (lf 1117015860944044072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 1130512369127571492) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 7453223280784909303834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301)) (node (node (lf 10134659219) (lf 1035927976699035702) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 7305541231908302716936) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 7969885243834116915238) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211591)) (node (node (lf 120407060603027) (lf 1035953271506518080) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821735768226848774) (lf 7305793433487435923464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 127556906319946) (lf 136904835916005) (lf 136904835916005)) (lf 11543052295)) (node (node (lf 160531180961796) (lf 128658163056730) (lf 160531180961796) (lf 160531180961796)) (node (lf 5436465225) (lf 7453223277486374420500) (lf 5436465225) (lf 5436465225)) (lf 8121147479) (lf 126459139121254)))) (node (node (node (node (lf 1335429) (lf 105564659515432) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 1130485978969063432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 936853186030469140) (lf 14295916691) (lf 14295916691)) (lf 136904835801273)) (node (node (lf 774704907479523466) (lf 105564659580992) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1080969475564880016) (lf 1130522265135022122) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136904298930389) (lf 7305658340891777351716) (lf 136904298930389) (lf 136904298930389)) (lf 3244315)) (node (node (lf 1286293) (lf 105557948629050) (lf 1286293) (lf 1286293)) (node (lf 12953575609) (lf 7305586267904576503816) (lf 12953575609) (lf 12953575609)) (node (lf 15101272273) (lf 909828291610361904) (lf 15101272273) (lf 15101272273)) (lf 3391835)) (node (node (lf 6375596059) (lf 1008926169741606984) (lf 6375596059) (lf 6375596059)) (node (lf 12101460473106039095364) (lf 1044953869933281288) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507192090831) (lf 972888582937837642) (lf 132507192090831) (lf 132507192090831)) (lf 1008906381149601846))) (node (node (node (lf 4630585349) (lf 981890277923356712) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 138001058463756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330671253) (lf 8191291198819703324692) (lf 121510330671253) (lf 121510330671253)) (lf 17249018081)) (node (node (lf 1302663) (lf 1008922876307046484) (lf 1302663) (lf 1302663)) (node (lf 11946721428) (lf 138002266783818) (lf 11946721428) (lf 11946721428)) (node (lf 120410684874907) (lf 7969876235535350530084) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 14429905047) (lf 131956831207482) (lf 14429905047) (lf 14429905047)) (node (lf 14161584323) (lf 7674584199774221926408) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1044946176036126768) (lf 125909316706469) (lf 125909316706469)) (lf 3391859)) (node (node (lf 1286289) (lf 16108044360) (lf 1286289) (lf 1286289)) (node (lf 5033730061) (lf 8191020978444014092300) (lf 5033730061) (lf 5033730061)) (node (lf 141303419363505) (lf 1044957172494745668) (lf 141303419363505) (lf 141303419363505)) (lf 119856096297032))) (node (node (node (lf 73735) (lf 1117009263874179112) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 138004279771158) (lf 7449485359) (lf 7449485359)) (node (lf 119311441649815) (lf 909828289865531414) (lf 119311441649815) (lf 119311441649815)) (lf 3449251)) (node (node (lf 11879456909) (lf 16108044460) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 1130534361642156102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001951) (lf 936849888703545382) (lf 53332690001951) (lf 53332690001951)) (lf 3440955)) (node (node (lf 1777801) (lf 1026937276158607424) (lf 1777801) (lf 1777801)) (node (lf 125357547602052) (lf 909828288926007304) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805324288167) (lf 972885284000301124) (lf 135805324288167) (lf 135805324288167)) (lf 3408255)) (node (node (lf 11476967587) (lf 1026943874704867414) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 972878683977744396) (lf 14027448523) (lf 14027448523)) (lf 2023635) (lf 981902375571374166))) (node (node (node (lf 1138699) (lf 128658296324136) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 1130500274633703462) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882133) (lf 7453232287984164061210) (lf 66526426882133) (lf 66526426882133)) (lf 3244303)) (node (node (lf 10403111059) (lf 1053958873251741750) (lf 10403111059) (lf 10403111059)) (node (lf 172627285393450) (lf 5534689829625983565832) (lf 172627285393450) (lf 172627285393450)) (node (lf 53332690018385) (lf 1044946175365038118) (lf 53332690018385) (lf 53332690018385)) (lf 3342663)) (node (node (lf 981871590655615114) (lf 9150620994035402981440) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 127008023109831) (lf 8191237149027105013768) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 999917876880851032) (lf 136355080093924) (lf 136355080093924)) (lf 123154362794024)) (node (node (lf 11611185285) (lf 131957100593242) (lf 11611185285) (lf 11611185285)) (node (lf 132506252353681) (lf 7453232284685629177876) (lf 132506252353681) (lf 132506252353681)) (lf 974903) (lf 136355146457208))))) (node (node (node (node (node (lf 286725) (lf 7822239228152575868956) (lf 286725) (lf 286725)) (node (lf 30239321546787) (lf 131957100642400) (lf 30239321546787) (lf 30239321546787)) (node (lf 1080987069898670224) (lf 7305703368091958116372) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130743)) (node (node (lf 1155211) (lf 128655075672118) (lf 1155211) (lf 1155211)) (node (lf 1369129474381381648) (lf 1130514568285077542) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 66526963769429) (lf 909828290133966874) (lf 66526963769429) (lf 66526963769429)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 1053962171786674230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565935550638) (lf 7453151213295266594824) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025212113) (lf 909828291207708714) (lf 123710025212113) (lf 123710025212113)) (lf 3178833)) (node (node (lf 156132597514260) (lf 1008922871206674504) (lf 156132597514260) (lf 156132597514260)) (node (lf 8486466157489704943750) (lf 8191246156226359771144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 891820491110137924) (lf 131407411765419) (lf 131407411765419)) (lf 16107233320))) (node (node (node (lf 1204363) (lf 15302230056) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 138001461084168) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 7969876226739257507860) (lf 14698569875) (lf 14698569875)) (lf 1153058409375531192)) (node (node (lf 647199) (lf 131954281644096) (lf 647199) (lf 647199)) (node (lf 1466531) (lf 138001461411888) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 7305703376888051138596) (lf 1794139) (lf 1794139)) (lf 3195173)) (node (node (lf 10537312389) (lf 15704064058) (lf 10537312389) (lf 10537312389)) (node (lf 17248559281) (lf 1044917586049024008) (lf 17248559281) (lf 17248559281)) (node (lf 15504023779) (lf 7453367408067613327408) (lf 15504023779) (lf 15504023779)) (lf 3342687)) (node (node (lf 1826975) (lf 125359358738504) (lf 1826975) (lf 1826975)) (node (lf 129207314800843) (lf 6051198665889813790732) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994799) (lf 999917877283504216) (lf 131407411994799) (lf 131407411994799)) (lf 9328721978))) (node (node (node (lf 9463472261) (lf 116553870278696) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 1130525561656688652) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 828747003898052630) (lf 1761367) (lf 1761367)) (lf 1157561459784024256)) (node (node (lf 1695919) (lf 1117010366875762774) (lf 1695919) (lf 1695919)) (node (lf 1396180759362289702) (lf 138001864179780) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101305051) (lf 828755801064947750) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 12416376981) (lf 954868679756546112) (lf 12416376981) (lf 12416376981)) (node (lf 14161633475) (lf 7674593206973476683784) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 107764891713604) (lf 125909249589412) (lf 125909249589412)) (lf 3408249)) (node (node (lf 1581201) (lf 1053959974776651860) (lf 1581201) (lf 1581201)) (node (lf 1695823) (lf 828753600296828940) (lf 1695823) (lf 1695823)) (node (lf 141303419117745) (lf 8191327255104513048646) (lf 141303419117745) (lf 141303419117745)) (lf 15704612936))) (node (node (node (lf 1237127) (lf 125358956036136) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 138001461231642) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068439) (lf 891817189890899990) (lf 135804653068439) (lf 135804653068439)) (lf 3211529)) (node (node (lf 1450129) (lf 7822284278442500816950) (lf 1450129) (lf 1450129)) (node (lf 12953526455) (lf 1130525566220091472) (lf 12953526455) (lf 12953526455)) (node (lf 105784551419033653416149022) (lf 909831589474156582) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440961)) (node (node (lf 32437673631771) (lf 8043744292016778559552) (lf 32437673631771) (lf 32437673631771)) (node (lf 56630687899719) (lf 1071957875511640072) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 972886383511928902) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9060286475)) (node (node (lf 15235080355) (lf 9150621006130030886998) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 7969876222341210996748) (lf 14966972619) (lf 14966972619)) (lf 1859795) (lf 1117010364392734806)))) (node (node (node (node (lf 548875) (lf 1116978477548503068) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 16108044516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107603027) (lf 909828289731313684) (lf 6107603027) (lf 6107603027)) (lf 1117028512710705334)) (node (node (lf 1155085) (lf 117659287601210) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 138004279902246) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900403601495457864) (lf 127555698114586) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3211543)) (node (node (lf 1243039678052057092) (lf 9150593966940080570422) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015575691422) (lf 1044916486537379848) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490641) (lf 7674755355251759988778) (lf 141302345490641) (lf 141302345490641)) (lf 3391829)) (node (node (lf 10537312397) (lf 981902372551442504) (lf 10537312397) (lf 10537312397)) (node (lf 48933703852103) (lf 8191264170624869285896) (lf 48933703852103) (lf 48933703852103)) (node (lf 1126030764498567338) (lf 127556503715908) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 15302230155))) (node (node (node (lf 1597587) (lf 128655074705448) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508196) (lf 1130522262853320712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531272257522516036) (lf 7674737328758622568468) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2056413)) (node (node (lf 1187975) (lf 123156845822024) (lf 1187975) (lf 1187975)) (node (lf 12416606373) (lf 1130517867491098672) (lf 12416606373) (lf 12416606373)) (node (lf 12765570287405265141786) (lf 891813892295540772) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211559)) (node (node (lf 10256632915856606773254) (lf 128657222451258) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 7305604282303086018568) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 7674737344151785357360) (lf 15772475619) (lf 15772475619)) (lf 3514795)) (node (node (lf 12819095703) (lf 126459138850888) (lf 12819095703) (lf 12819095703)) (node (lf 1053955576127045770) (lf 828743704692031500) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913600174) (lf 8191246189211708604484) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 136348770959418))) (node (node (node (lf 10000375941) (lf 15704064040) (lf 10000375941) (lf 10000375941)) (node (lf 96768634470564) (lf 1130496975025029142) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232641372183) (lf 7453232285785140805654) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 3288473613) (lf 128657894244448) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 138003206357080) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 7453277330577507614758) (lf 15101304989) (lf 15101304989)) (lf 3326257)) (node (node (lf 1777815) (lf 125357211058240) (lf 1777815) (lf 1777815)) (node (lf 5704818755) (lf 7231916385199915925512) (lf 5704818755) (lf 5704818755)) (node (lf 131407277777123) (lf 118760007991384) (lf 131407277777123) (lf 131407277777123)) (lf 3506553)) (node (node (lf 1008911880251736208) (lf 9150593983432754987092) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 7449747535) (lf 828759097855049740) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731607728) (lf 8191327260602071187536) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 136348770959432))) (node (node (node (lf 40134926016521) (lf 1035951066443415592) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226795) (lf 1130500274499485732) (lf 12819226795) (lf 12819226795)) (node (lf 9076798002144061571222) (lf 1044943975268007958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 1543675923) (lf 1053947878135300150) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 5460866824533992112136) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926708973774) (lf 7674728331454972461094) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457347)) (node (node (lf 85231410240267290920763402) (lf 9150566950839874437184) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98530627489893313900199942) (lf 936853185225162760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 936859785516154954) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 85771235688476)) (node (node (lf 1351717) (lf 1080987070501748826) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 828744804740546580) (lf 16040845519) (lf 16040845519)) (lf 2023543) (lf 1035951068658057312)))) (node (node (node (node (lf 1106053) (lf 8265105201110486532124) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 1117021365884354662) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430150867) (lf 882809990501924884) (lf 14430150867) (lf 14430150867)) (lf 206716307161176)) (node (node (lf 6346382602072256233604) (lf 126455380754490) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 1130512369530224682) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930391) (lf 972881983452151834) (lf 136904298930391) (lf 136904298930391)) (lf 3326231)) (node (node (lf 10537312403) (lf 131957100298294) (lf 10537312403) (lf 10537312403)) (node (lf 2621505) (lf 828744803935240200) (lf 2621505) (lf 2621505)) (node (lf 15101305049) (lf 104465954111536) (lf 15101305049) (lf 15101305049)) (lf 3490135)) (node (node (lf 990878240020267148) (lf 128657222451272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120437257) (lf 1044949471886704648) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927759) (lf 999907981678854214) (lf 7449927759) (lf 7449927759)) (lf 100064618414134))) (node (node (node (lf 872488965) (lf 16106602536) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 1130494775330652172) (lf 129204361732267) (lf 129204361732267)) (node (lf 117112149942421) (lf 7674755343157132083220) (lf 117112149942421) (lf 117112149942421)) (lf 25636552814)) (node (node (lf 1302667) (lf 16107536456) (lf 1302667) (lf 1302667)) (node (lf 12349489316) (lf 1130534360165761072) (lf 12349489316) (lf 12349489316)) (node (lf 121510733373595) (lf 909831589339938852) (lf 121510733373595) (lf 121510733373595)) (lf 3326247)) (node (node (lf 12282159251) (lf 128657893621818) (lf 12282159251) (lf 12282159251)) (node (lf 97322144410151951708749891) (lf 828752500516749320) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442787) (lf 7674755358550294872112) (lf 15772442787) (lf 15772442787)) (lf 3309935)) (node (node (lf 15100797085) (lf 128658296324168) (lf 15100797085) (lf 15100797085)) (node (lf 5436432453) (lf 7453151215494289850380) (lf 5436432453) (lf 5436432453)) (node (lf 132507192074449) (lf 1044949475913236548) (lf 132507192074449) (lf 132507192074449)) (lf 116557292929096))) (node (node (node (lf 13221666949) (lf 1035944469373550632) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 1130514567211335702) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 104465953898518) (lf 122610110881991) (lf 122610110881991)) (lf 3293443)) (node (node (lf 5436219409) (lf 16107995308) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 1130514570432561222) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 882806693175001126) (lf 53332690034775) (lf 53332690034775)) (lf 3522871)) (node (node (lf 1777813) (lf 1116998268757803072) (lf 1777813) (lf 1777813)) (node (lf 125908377182341) (lf 104465953783816) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 891820490707484740) (lf 131407277777095) (lf 131407277777095)) (lf 3416479)) (node (node (lf 2886000675) (lf 131957100544084) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 891813890684928012) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 8781650096957661364312) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035944471588290644))) (node (node (node (lf 9740205152082650513412) (lf 126459138850856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583343) (lf 1130514568150859812) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 828753601236353050) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 10403094675) (lf 128655074852918) (lf 10403094675) (lf 10403094675)) (node (lf 2039993) (lf 7453115184498247565320) (lf 2039993) (lf 2039993)) (node (lf 1008928926440472734) (lf 8191246172719034187814) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227975)) (node (node (lf 120407194820755) (lf 128658162843712) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821735768159698950) (lf 7453367386077380771848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 972891881070067792) (lf 136905372803303) (lf 136905372803303)) (lf 11543863336)) (node (node (lf 11611185315) (lf 1053968771272458330) (lf 11611185315) (lf 11611185315)) (node (lf 6510223433) (lf 7674584206371291693076) (lf 6510223433) (lf 6510223433)) (lf 8121147447) (lf 16107995275)))) (node (node (node (node (lf 1597573) (lf 11543314472) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 1130494775062216712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 972881983049498644) (lf 14698602707) (lf 14698602707)) (lf 1153058410315186392)) (node (node (lf 774704907278172292) (lf 954868685662224448) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1080969475564863632) (lf 1130525563669954602) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 7453232293481722200100) (lf 15101272277) (lf 15101272277)) (lf 3277083)) (node (node (lf 14295474325) (lf 125357210992698) (lf 14295474325) (lf 14295474325)) (node (lf 12953575601) (lf 7453160220494521352200) (lf 12953575601) (lf 12953575601)) (node (lf 17248821465) (lf 936849889374634032) (lf 17248821465) (lf 17248821465)) (lf 3490139)) (node (node (lf 6375596055) (lf 125358956036168) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 8781623031379431981064) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 999910180702109770) (lf 132507192090799) (lf 132507192090799)) (lf 131953610252342))) (node (node (node (lf 1409392645) (lf 1008911876090232872) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 138001461116940) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 990910679573217476) (lf 1044949472692011028) (lf 990910679573217476) (lf 990910679573217476)) (lf 17249018049)) (node (node (lf 1433735) (lf 125358554054740) (lf 1433735) (lf 1433735)) (node (lf 12349374612) (lf 138002669437008) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956933029675210) (lf 7674737337554715590692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244331)) (node (node (lf 118209782145171) (lf 1117019159478976570) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 828753600028393480) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 8781560002974881234992) (lf 128108474179749) (lf 128108474179749)) (lf 3473779)) (node (node (lf 1581213) (lf 136355146301512) (lf 1581213) (lf 1581213)) (node (lf 614413) (lf 1044916486805815308) (lf 614413) (lf 614413)) (node (lf 132507191877809) (lf 1044946177512521798) (lf 132507191877809) (lf 132507191877809)) (lf 123154362794056))) (node (node (node (lf 188423) (lf 1008923970718318632) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1130494776270176282) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631495) (lf 936849887629803542) (lf 122609976631495) (lf 122609976631495)) (lf 3514795)) (node (node (lf 14026940557) (lf 136355146727544) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1130517869235929162) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338127) (lf 972878685722574886) (lf 6510338127) (lf 6510338127)) (lf 3522875)) (node (node (lf 1777849) (lf 8486457142587358347328) (lf 1777849) (lf 1777849)) (node (lf 1026937276495052932) (lf 936849886690279432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608413863) (lf 127556503666756) (lf 128108608413863) (lf 128108608413863)) (lf 3441023)) (node (node (lf 12013838499) (lf 1053965472469090390) (lf 12013838499) (lf 12013838499)) (node (lf 14027448519) (lf 127555697999884) (lf 14027448519) (lf 14027448519)) (lf 2023603) (lf 1008923973335646294))) (node (node (node (lf 106507) (lf 16108044328) (lf 106507) (lf 106507)) (node (lf 11215908654132681310224) (lf 138001058676774) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348809) (lf 8191102050933888303130) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 12013723795) (lf 8265105215404137693238) (lf 12013723795) (lf 12013723795)) (node (lf 172627285393434) (lf 6124985639985762959368) (lf 172627285393434) (lf 172627285393434)) (node (lf 1585320401457315920) (lf 7969930279830390702118) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457353)) (node (node (lf 981870491076804746) (lf 131957100380224) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 963883583311200390) (lf 1044942874816839688) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880550) (lf 127557845844056) (lf 136355549880550) (lf 136355549880550)) (lf 126452897726504)) (node (node (lf 15369347237) (lf 1117021365079048282) (lf 15369347237) (lf 15369347237)) (node (lf 131956429430990) (lf 7674593213570546450452) (lf 131956429430990) (lf 131956429430990)) (lf 7986798679) (lf 94568469299228))))))
set_option maxRecDepth 524288 in
private def p28599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c7e543854d15ad19ce3aa86729e3b3a6c1404f1b95b23bfc5734f1980a2025a78bc08300c2075c78282330d5e3c563aa86bc9da73b4c3584f1380c23c1277fc3eb1dfd3c4633c87530ce13c0e1ee8f029ddb0f541ec8ad68cb702ac32d86828cb31ab435a864b0cb2199437d8eec94c31944516c67d01552886516825d0c563bac5308a9714420f644fc893d02da3c3e05586790cfa192c32886650dee3bb677680749e1b1d0c37b4f09835e0604185830f06220b0414286c70c9619e435680ab04263c22785c6ad1e0928563148a149e1305b452f4f079d4e2b02782c1d704213c0e043862b0c520ec2780c331089e0dda77fc62b1df539fe73f826f005a090a77ec0610c52083c74f81d1152209bc1214ef785823bdc1834efb88ca13e277bc31d15493bce315862907aa0f645568e3d15553a3619884a90745060604481809bff38f456d48d19bfe3b347548e8d11a22a4a51ec0ed01e63adc53048d19de62b146ff8e8d1d9a09cc0d2830b061e0b644688a3c9d83012c70648d194a601a4760819b00be033c188826101063bdc46880c91df30f1c14148d18c5a18ac05a80e9039a173c27a8ac1119613644684ef78c521e42760c5e514ca3b040c482b88d931d543644ef39d1a2a92771c08d07ba0322746c2731d7137fe13980691d1a076c77181a51bfd195632a80aa9de31d0c3484edf8d223b4e3a1867c8cab195433f4dff84e6036c74681db010e3b7c0348ac506160c3c064831105b23b54775821f1de229945528ac304ba0f1c2af8ed314a6017c6ff80d3050537fe02f83c70c5618a42f185d914523bcc1ee83e11bfe11d45188ef5889e2762779c25d145a0a0e055868105061b3632c86cc9de3294c0cd8a6494973bbc535819f14953bbe0cd819d14b53bb600483709dd702040418a60945b035c0698a2c94c7298c0cd8a509d2f021c0c78e969dc31d4c3464e8d9d1a09cc03485e51dc20872774c0711d3302ac74c86649dcf113c09a4ee584e601a4771c2cf04391a7e39a869e9d1b17947468ee1859e0ada746c01d04e6021c76f824f1d1a026a76fc62903c6090a76ec54b06ed3b6e18d82cf060d195632a8693025d3b6612d806101563a7433e83110ca20c1c35882c1041d3ac675886ac9daf066c0974ed583163b02769c5e502a60ae2768c27f1c6e083a767c7530d591a6e3aa869a9d9b18a41288255011609bc765c1dd04853b263a986f29d8f1d5433d4ec5834a09a4761c31f06153b063158ebf811205f2748c5e50bb2019c03482e31d213af605882969d77192c33280709d73069418e830a9d6f06ac73f4eb58d261cd43594eb38d1a3ac63a986649d5f1d543434ac59d5e0bcc5624eaf860e0ba45624ea98c52022c7544ead8cb21ad2755c6b50156196434041818c560602754c26f047d3a9e1688ea5863a0c1a751c6750ca21a240854ea18112060274fc1d7041d060607e81809d3b09fc74dc0ab0d8e3a663a986789d2f013c04b4e958c5618a41eb83d31d272b7471e8ae49d2302f405f830e9d1f12642374e8d816202cc1874e8b80d209cc744c1db04393a1e17586209d0b01a413981db043d3a0e2f88de58c6e37943094e81809a37e273fc62b1bcf02240c043098be2379a183c30901860c1a73ec62904ee16cc36bc0c50615198633086d69cf707940f385ec8cbf197c3a74e79827a0b8a0c3c16b030d39de2f886389c9f393c36c465d8e92197437383148bff17fc1b384529ceb0a9415c4e738c0e0bac3114e718c0e18fc17786229cdf1cb432f86e98dd20c5a726c63b1c9939b60f080328cc7198c3714e6b8a0210343958711086139a62fe86389ccf1b8c368c75b0da1399606384f69cc70bdc15c4e6189fe397e38787570e51397620b84951cb7134408f84409cb3031c1864e5785e6049415c4e558c0a126c729c63f1ca30bd431147118e961c42727c75b0e8939362bb861e8e2b039c14b470d8e1a1d6c38a428d852a0a340644e4b84de08ea724c6131c8f13fc204c7490e961caa1ffc3ff016a1022722c5fd058d390e23d8e41881a10ba71fc01b005e0d6a11ec08b03ba09bc11e4e058682381271ec08d07ca0d041da4e3b8c7a189a71cc2811c6f1ab43a986c69c6b0e3c5c4400580d60e04304837e80030024002800107960e3c226836f026238ce37c8e318e6a1a4a717c3811c5b15442ad85ec9c57069c27a4e298176030401941e183be07842f6446d8c1211b403583e50701389e03583e506fd38962e485d104d6388e1f780c89c43176c2f3846e9c3f0f8470ec1a709e1386e31f86269bff129c6fb8dfe9c3302bc05e81ce9c2f144470ac3e1080d384e14e8e118186073a707c06501c601ea706c06500f5382e07383230539382608981f70065381e13585b09c0b02341f283ac9bfb17642378dfc88e711cc2ee846c9c07148428c86329c03143c28386329bff28ac2548a309bfb18a44974df5811a0cec6fa4dfb87be13ce0358339070113be27980c509dd37e603280e500f537de0d3851107c213d26fac3dd075937ce1ef837e9be3108421185eb056e37be10181fb006537b6138823e9bd7078c11d44af89c612bc1ea86349bd317c42b885951bcf185431b8de58e8a378e3ad87589bc318f41788ddf8946188a6eec5f70c2d376e20d841d0065376615182fc8957135c20984aa873b11fc1fb83670739) (q (ReplayFast.packedGroup 6 0x68406181a71eb63d7c5338081006a08ac1148ab9154e0c8c161403583423d7c5338f57103604b406181a71eb600d402e8ab90cae0cd456a8681154e034c1994681818a18a406185af0b6618ac2f085d90b721a042b643358342299c40d805d0c5618a413186a104221ad439286fb066a2b2c254896c8d4318ac314854d15921a0671e8acb095220f232bc1a114ce020440d819900ba0c8c55380d304b60ccc56a83db1d390cce12d80c5018618a42d9854b04220b1671b8284806b04b40d080c3034e00d47908a66806b02041888f57025a030c7ad8035045608a479082c3833202c4061805d10362a9c5398ad3053a3a5c53585b9152a28fc56a825f019a0f6c7634035818604b47ad8f57018a02dc31586291ebe3d8c7ae8ab9058a0b0c40d80f300ba0ccc10886b50e4a1bec19a8acb07a612a401a4335818a02dc31586291c7a0ed4564832b089e0f5c1bb4333818a030c05e86290a9616cc56a854d15921d6c1c243138252111201ac0810332017434086570d4202ac0b880d3030600d418980150dca0ccc19a87570e7a175a7aec81b033201747b28f5d041d3d9606280c3016e18ac3148f6384b6097c1318aa7152a2b541218f190b5e00c451f85bf076a2b347b0c3bb15953d7e09680c31e413d7635a87250d2a1b627adcf2115a13d662e2829c9eaf04b40618f2115013d5602e8229007601c27a9ca5f0d953d4674c8078806b02c405b8035006e026451f481b818602dc31481d103ae206a7a7c33906fd3d362a585b29e9709645534f4985d20b827a3c0c5018618a41e883d515b62bb47a2c5630b653cb631586291e593b7606280c3017a02dc3158629159638f41da8ac900620cac2278edd04493d0e1c683709e83152c10f4f3f818a030c31485590b653a561ed8e949e7b0ec45654ecb9de21a72361c7250d8529be3148a6f1522022c765461785a2185a79dc26b0b653a5e0ee8e969e7316e47054f378dc21bf278cc0870c52091c11f4f119e2202aa784c67b01553be613585c89dcb07340854eb781162462754c0dd052d3a5e314808b048a0902747c1db1dc9250e02e80cd012201cc52f86748db303cc09746b980d21b62117c269061506064c0822f0d721d320bec9430112060431585e5034205f40c482e905713a26314825504a637f61328242923318a448c46db8eae1b6a538c6c30e4a19da535c0dd04960a5a4a1c18105d2299249bc08701ba092c78c493394d21b9a32dc65b0e1524660f1826d048523be133821c8d731cec35c475b8bb2178c0a6815f08dd1d6623a814f08d51d262df85ae8cbf197c38946d984ce3a22204c4090a0106060c086d88c2f0c6c18341818c5618a430b89330bc619440c0812d05ee250c4c087450eb61d6473b84d509c213644978dfd093224da30bc6290c2e24643a488ee930317c430a49198c2e1d241838ab9030204b42fe862905ee260448c84d51cee29c43ac49198c5618a44b685d90bc62b4427084d912d23a3c4b8407d80fa29f2480c2f3056d20963ae871d8eae1c723a4c2f30db317944128ab88c2f0c441838181025a2ae430b82a305fe1b6436f875b0dda1d143b1874905ee39a4314862b13fe17642f184d509c213644f58e8f14111d262fb86148c2f18a4315890706220c1c0c0812d0bb2178c53589190be20c5c37386eb0e961bb43a487630c2e39dc23b84d509c211bc4804e919de21afa538c75b0e8a1852535c311060e0bdc55c4a698e961d22529c68101550606533818114a91c3e3ab870e9053047415c482585723be4532481b84862a52331c3150cc61b623ffc5fb09b618e23bbcacb07aa2b520c0c1a903011dd615182fe8d0f036c74b44e38c5209dc1f185b70b5d0a0e3ad87591ced073634387550ccd070e314882904f6070c46886511d2229fc113822b14e22894070804b00f5070e32885e50bb209dc0d2830f05060b8c0e18a7f0456052c51241c39d5206942ec85e504ee0c3c328828305c606047758ee706160c44748862b0c52206c41287770eea294c2d980c90a96032c0e181cd1e121ffc27a84e302d629aa529c3c707d20f8c1f78a4b1d3a035c5738adf095229a2525c16d09ca29aa141c277034a0c3c3288e911d5218a416c8f370b66087c1e383e307de00b475b8eeb14960c3c16c830b0622294c02f8a93157e096406b82829e6f15645614f358c5618b43148df707de17442d74f3187c60322773c25904b629ea51ec05f153e2a5c51e819f1dcd3cb61eb83d31e613c8e0d782d1061d3be607b8eb69db318a477c85b29c7309dc12d80610c52075c76c83c70b66152c71c8f049d8f08cc0558ec70d791aee3a986ba8ca30ba4752464b80c20974055867d0ca21ac433c864b0d8e3a7c160830706220a1276ac08b04de18a412181d11db13b4e7698e9e9d4f1d0c3584a5f8e8619a250fc06104563c8a03ecea711a201f450f862d0c5618a45268f2d0332066c0cf8a5f151a3b546fb8ecd1cff173c46e407d8c5201f4040808314be29ec0d58e7e9e5b23445268f2d00be2b14799825d015619f43288691063a0c1c160812e9e6718ac31483d507b23cc65438e3d15093cbe02f80ab1dbe04d250fc0d302b6287a796c0ed01e63adc52f4f2b818a0c3a794c62b0c523c9e04683b08d931af436482809e4b112c4ec4f23807201c2790c5e50bb2069475c82e3061d) (ReplayFast.packedGroup 6 0x3ae436c833315d609840468e95033a020402e862b0c5202ac33e87430dee2a0c4688e8d14c23dd45664a839d723a54040819d0e7a1b641998aeb04c20174055867d0e861bdc01a826715463d8c5668edb157d28ee05a829c86671b64572833301a6033406a81b104d228ea199ceb90db21cf45728aeb011a18ac31480c7076a0cec19582571c7a3a540ce808100ba02ac33e87430dee0ccc1348f691506153403e43339d722bac02e8e8d15020ccc5634ae58db22b9406980cd01aa06c47628a3a95cb1cf475c8aeb04c218a431586d91c7a3a540ce808100ba02ac33e87431d8e2b947b4407d80fa29fa572c6b10dee0234315862914c22b947bac3dd07613da65758ac9150a3de45554ec79d723a54040819d0e7a2bac130805d015619f43a186b10dee18a431586d91c7a00d45518ec71ec718a43158e3d006a2984791cac906163c0e18d8aba9d8f2b9456c4aa3811a18ac3148aa295cb098401a805d15122b340eb854d061e0b0410a4aa387ba03ac7b483b494c301741c8808d0c5618a4270836f06560eca39eceb90e7a3adc54a8a459d8a234239eceb915d61b640468e95033a02043158629148a1cf4063825704de09941da8e8d15022a9c19d854d01a608ac7638ac68e7b291436c862b0c52023439e4a458c5218ac36c8e3d1d723a540ce808100ba2a8c53d8a9504c629140cc8a6115c9291636c808d0c5618a45224ae58d2200d418782c1147a293c7918a92948b031c1d84a3b94763c0c5574199811a00d431480cb01a6033406a81990486008c06483dd155e3c64522473d848600c41d946d989523ae474a819d01022b9436c8f6315322b2c13982690e7a3dea7b1c6d909523dda39ec0d31ec51b6675c84a915ca1cf454c82611d2a0674040805d0db202ac0698aad14873b1456546d99d7212a4572873d153209840ce803500ba19f43a186910d622b2c187830b05822af436c8a868e7b3ae42548ae51d2a06740408a430e7a3dd2521c0d3019a2ab478c8a429ef72a1c5568f798456192a7bbc26f15953dd602e8629011624641218a87004600c40e881dd04c629dc11482c30a960e0478f4abd80ba3a7c1158abd06362ab239ec0bb1d7212a45728e95033a020402e86291232090c54381dd04c629dc055822900761cf27b9ca5f0d7d3dc61f48f289edf08ac1624aa9879201741988aa89edb0174554c39106e10b161628e9e94b70c6c56046d985b21b6452d4a8380ba0f5c5308a829477034c0668a3a9507017437b86b106e20e345418aa903ae08ac1084a47948e02aa763c38d1d8d3dae11582c29ec73b145564eeb8c52022c12180230c52022c11f8243019207747b14eb99dd63ae413b8ad09d732b4475c8ac09ed300940644eeb8c5618a477584a9159609dc75c8abc9ecf3c9c5654f6587c617842ec862904ee138c18785b305b215b27b1c0df04a93cfe045862904e2090c018862b07d20ed2792c3e30bc21764314808b123209c42d785b30b6e15b2775c08d07d20ec2523c67d14be01d201ac17d034a069c5688a47034e06940d1862b0bb218a42f18a55006a11bc7928ace806b0694062803501aa3bac5664ef58c5216bc7878aab0b7e2b62775c0b11d7714742004eab9dea2952523c1a7034a00d406a80cd03611d6e5238f0315cd06c65688acd147e12a43ad4199953e28e454d84a91e062a6201ac17d03623aac0d080351d6e3bac0cc80c50186017479f81a5034e2b5475d80ab0cf61d5435e87030c5218ac5648e3d152a3b7676e8aca9ebf38f43bb4f5b801201ca7a3cedb15253d0634180aa9e7f06c40d281a71d19296e52d84a914ad2b566ff826115923c3c56a4ebb818a030c31586291e7e3a5456d8f471d753cfe31485af1e1e16fc56d83cd15b13a4e31586291d253a36315862915922b4471e84a9159506c60be81b106c618ac2ec86290bc606940d38f5b1e82295423a844f159612a44ec4a5d952a098456a41b19e7e29740d080351d6e3bac0cc805d025a06bc0d88a9515aa0984055867b0eaa1c0c7a08e8d15953d060d080351d6e3bac79f819900ba297456a8a9504c202ac06280c3017a02dc3158629076a3d0419d8ac69ebb01740984f43889e295a7a0c67d0e861bdc195803100ba0e347a083709e7f29741ec8aeb958a2b5252eceab018a030c05b862b0c5216bc2df8a5d07a20f2c1d88ade94cb111c079813094bb3aac01a81a114ba299c76d8a6494bb3aac0628629018616bc2df85b30a9600d479f819915a62ba40d781b3072229747a18aea9eb7069c0d28ad09eaf3b6c5604f4381e63d0a7a2ca5f0e113d0e02e844f026238cc1ba4f0f8c523d12776cf2915ad3b1e02e8f0e9d573aac01a8f3f034a2b4a755c1a1006a3adc775819900ba23443ab81a714ce2b5454a8ad103463b1c52a80ab01e619ec755875509521af43818edd8746004c1194ec787aa18ac31483db07b2069c19a4ebb9c7a2b8a755c1990d4202ac33e87430dee18ac3148acb1dba38f41608ac91c6f113c7974add9dda2b741e88ae4836306c45684dff9d6e2a5240dc67901551d6e7818aca8eaf3d2c54a473d9d7619e235acab50aae2aaa350c62b0c520f4c1eb8acb0d0338f4564465795aa098c54043359bfe2b8a199c54d1e8500d60d1803485873aac1084035806a030c7908a54836306c452a4213858a084a01acf57025a))) (q (q (ReplayFast.packedGroup 6 0x2b24553822b1dfe115c52a8acf03360e6c7a8427f8c5209ac2d785b91d8a2b4a0b4c19900da28540b4827f076a23441d5468380e600241b743b586c618ac0cc803509ea13e42ec862d0c52178c13a85af0b6615642e8850b08e23d94569427f82d22854036819901020174315827f15d60f643ad8a210dee1d0c33e80ab02da37dc2ec83630bc215c43168a890b9e153449e43ab8c560eaa13fc169142a0d8c3158199006a01b427a868304fe0f441da8f2914b50ed60368363142a05a4341827f07a20664315803509f2111c31483b5017209dc79e43b586c61a0c01a805d0bc2176431485af0b66152c2b685b7159a2a2455783b5061608ac1b983110d9d1a0e2f085d90c52095c2d785b30ada16dc544825b155d09fe0b48a1506c60664315803500da13e422384f500ba17842ec862904fe0e4c3418277061616bc2d983110a9615b42db83b515122abc1bb822b0d9f1bf414286e10d9d0ed61958331076a2b7a341cacd0a162b3a13fc169142a0d8c0cc862b006a01b427c84470102017413f80ab0cf219f43a987430cca1bdc1b7832b00120cc41da8075155a08ac543427f833218ac0b68a7704fe09dc1d5cdf7159909fe2f085d90c5216bc2d9856d0b6e20cc1158a8882d328543158199006a01b427a84fb09f2111c040805d07960e440b48eb704fe2bac4688a9504c20fe438586e10d0628e4055427f84ea28d20b4c391079628543158199006a01b427a84fb09f2111c040805d15262bac510827f02da02ac0b483aa95270e441e5805d146a09dc493836f06560cc41da8aca942b066450a8a8295170b641874a4389260d6a50ac06d1e52290c02e806d033218ac01a84f9088e13d427d83910796285251ac3cb0c5216cc2a58a34950718ac6fb8ec515991d6e1ec83630c5600d427c844709ea01743ad832b06620ed478f8a5b06e90ed63158629011a0ed23adc3d90c5600d427c844709ea01741b78377072615343ad4a35924e0dd21d5c3d906c618ac314867d0e861bdc1b7837506560eac78f4a1586620dbc493c6f30ea60cce38383f880db0664316862907c20fac1f7806d15920ccc55585cf11a22a1443ec22b10fd0cce01a80c703320fac791806d83320fbc57583eb07c217842ec862900da2b341998aaf11a22a242b8854d045621f2199c035018e06641f0806d159a0c2c18d8abe80db06641f783e7066601b446883b987722b2a036c19907de0f8431683330b9e2bac036826107ce0fac1e3808100ba17842ec86290ae2249c0b480ab02da2502493cf1f142905a633e87430dee19e43a98707072201740b4433386660e443148926866706641f38a43078e02040cc83ef15d601b4130805d02da02ac33e87430dee19e43a98707072205a63158331146901b60cc83ef02d201b475b88d1152901b60cc83ef07c218b40b485cf07222bac1f383eb078e05942f085d90ae201b41998a3982da09fa199ca21010201741998aad150e28de1158f1c944309741318a7c80db01740368a9114f608ac2a68a2082d305a475b8f47152905a60cc83ef15d60f9c1f580c7017600d42f085d90ae205a451b83bb14721cf47628a9494733b1451f4a378c522a6478f8acb047e0c2c148893c82d3031c01a816d15060eec0b4873d152a0c2c18d8a9282d306641f78aeb07ce0f1c51c8169146d2a0e0cc83ef15d60f9c1e38a99150e05a6131816894f301a413380c894ef18ac6fb8aae948317842ec8629148129d6316862907e60f3c7498a4584ea29142d74a6584ea3c3a530cf1b14b116fe31485af0b7e16e45744a5b87260e44570850b15bd292e02e8f5a948b16cc2ac85d0948309ac2d785b30b7215b21d8c08d0c5618a41f383b0946b0dbc22384ef09f60fe236cc03500ba18ac5428eff07d6293453284f88667020402e80ab0cfa1d0c37b80350c560cc41998a7d0db2031c27c84f5088e0dbc1c983910eb72a2c2858a888db3022c33c87530d4a18a412181d103ba29b401d822d03e10cce198808b00ba02ac33e87430dee00d431586290a9a2aa41bb844709f2031c1f08243155e07447b541698116020402e80ab033200d431482651d2e1cf4121802303a205a436c833315ad1b661f5867181ce0322199c67b0eaa193433c87530ce2020402e8a75148200ec199416981020174055867b0eaa193433c87530ce21b6401d875b150e28dc19881688eb701742a6822905851b6633d87550c9a19e43a986710102017453b8a35066200dc0b4c16901211ab61f084f887430e8456b8a9707923c9456c43a186c60f441e58a991e4a2b7a0d8c62d0c5209c42d785b30aae3bac2e841998c5618a475c81b10d5a38f456d81990eb62b441d08f071ddd0e8657686d904c20f64040805d03ae0e842a68a4505851d6e06680d50eb509fe316862907e6173c4a041999d7206c45768a9f033209fc568419983622a7c35680d3033209945594a4584562aca356c1b10d5a034c5598ec515a11cf61328f188d5b3ae40d88aed15c60f5456886ad0db32a347ab88d08d5b3ae40d88aed04fe2a7c04081650c520e84559822b0c96292c41a43a1806a09a452d830a84ff00d402e8629011624641378a8d04860c3c185826303a20774160831114f208a410786ad0ea61b1c13f8ec515650cce04883a102d305a400a41b19d720ccc36c80cd01aa29140d846d98e7a) (ReplayFast.packedGroup 6 0x19e43a9870707f22b4433e87430dee0e4402e8acb0662136c1b743b59bfe02961f9819900da18b405282c58b9e0a1e315862913f902960638199006a01741f78287014a06743418a8d15660c2c187822b06220b041da82c5153d0ed606380bb0c52090c0e88ed0850f0fbc0638199010200d402e83b5061e0b041438a8d156608ac12d80ab1da61b62143c199050e08c43588ee70d97097c53e46b1850e00d406383b5061e0b0418583e901020174055867d0e861ac42df8abd150d16fe040805d015619ec3aa870300da20ca143c0c7006a0ed4185831107d202ec1c881990102017431485bf048607440ee86d90de6096c536803b045a01d433487430d960a1a379c0c70332020402e8a7d155a29bc198803b045201d433287530de619241b78015089e11240788a511562052452446d9818e00d4185831107d20174055867d0e861bdc35886d91db23a742a5822b15522a1a36cc035018e0c3c16080bb14fa29bc1148efc8b7f01745488a7b04b608ac74e43b5818e02ec1c881990102017431483b5152a090c0ee8a81154e29cc12d822b0076291a1dac199010201747a58a81146e2a9a0ccc06d006a18ac314827b033201a413383b5078e16fc36c8ef515d60f543a480eb0fd2032236cc5bf078e099c1b183d10e922a8c36c8adc8e933ca456f45bf878e0f2c1e783c91d26299477643b5876a16fc7628a830d0516fe76285bf076a0664133806900da00d449e8acd01d61d24064493d959a0f7c564487d87c60fb456c45bf9d8a0ed40cc82671d6e01b4040803500ba24f42df887c93ef0fbc1f18ae6927b0ed40cc82671d6e01b4040803500ba24f443eca5d015619ec3aa8703159a2a8c43e493d87c62b321dacec5076a06641338069006a039c0648087011a3d8451f43b59d8a0ed23bbc3ed15751b3e1b78011066204d452b43b993da136c4ec43b5876a18ac3148ac91c7a0ee21dac19900da020401a805d07220ed40cd868314aa0f9c565833107461c143a186f70d9d0ed60cc8eb7076a2974036808100ba02ac3bb867b0eaa1c0c56883e710fb2b2c419c33107451dde1c8819900da020401a805d015619f43a186f70eee1b3e3678ab88eef13541b1862b0bb218a42f184751d551b3e133806905aa23bc111802d0a96050422383748d07067456843b5957202d40cc826706460ed414e46818cfa1d0c37b8aa91595066676281988caf097c74f419980da18ac3148199159a195c1e386d90eee1a0c34046578332195c1d58ad08caf066456680eb150201b4040803500ba067436786d90cae02ac33d87550d7a1a0c564806b0e9203241328a9503ae08ca3a4c62b0c521fa2341caeb0d062a0236cc62904d61d22367c199159a2a04036862b0bc2176431483df07c61b64564427f8c560f1c3148f2715b906660cc83c707960f3c1e4827f1d250666540819900da020401a805d0c5620cc27c827f088e195c57586cf0d0718ac2f085d90c520d8c341483380da02041f583ef07ce2b245758acb0a9a0cc455483a30e7b1bd43aa8702865f022c13280c8833301b4040805d0c5618a40cc873d066a2b445408ac9033a01ac71e8acb1066195c05586790cf619f43a987550e861994381869107460cac008832f07360dfc567844708ba04c452a48338c5209ac1da85ae866b18ac31483cd07920cd23adc29301911cf60cc806d010201743158629078e2b44564819d1c7a0fb45658657015619ec3aa86bd0e060e8c009873d04662a5239ec3bb0e7a28fa197c6290c5638f4565805d065600241978075158e08a45698a730c9714fc02c835c833301b431585e10bb218a41b18199148215c4540864b15d506661b1806d0c5617842ec862915a22a040ce81990db32bac341c5710c9715344fb4199818e0f2c040805d0c520fa456581991552152c2d583b58b722b4a0ccc6f70e8619f405583bb04be28fc39e8a9482d30174341406d833201b406980d507563b1453b406d833218a40368169076a1b6413988d10b66156479a43b5876a2a0c0cc4169876a05a4315819909aa20cc3ad887d1bee020401a862b0c522a245578ad914c208ac71e819b15be0f543258ed5153521f63ad862b033200d403684f90bca1764134830b061e0c6c73c475b906616540b4862b0c522b247af875a90670ed40b4819900da2bac54186d90dfa2a24557825b04251bf63158df68db306641d583b582d201b41da86d915d60f3c41988d1154e097437e4833876a099c762806d02d20ed436c8aeb079e2b5437e46d987e600d4316862904ea29942d785b3159215641858f030ba10ed61f981690c56066401a806d09ea13ec27c84470c5a0ed457583cf0eb63b142e78a2110663bfc22b8f2104de21f436c819b02da293411588368db30f3c040805d015619e433e87530e861c1c34883f90db20e6c115864b153921f6040816514c629440798ef71e5d20ce1f9862d0b9e18a4542887d15551d6e32b86fd82d20664315803500da13e4223808100ba1b3e5648eff14aa03cc0cd86b581563b7c09843b587e605a4036862d0c5209fc1da82570b5e16cc2e885570d6a096c54243b580da09fc1f981690c5618a41098ac9076a38f41e48aca842700d402e862d0c5209dc185830f0b5e16cc18882c10ba2152c2ab86b5150a08ac10943b582d20664315803500da13e4040805d1502)) (q (ReplayFast.packedGroup 6 0x4be02f812e846b020c11a43a3810a0e8a36ac74b0da9193e3a1864e8d531d0c35446898e861a22396c753103519263a986488e031d4c39846ed8ea61c02375c6ed0dd51b7e37686de8e4f1cbc396471f8e5e1c7a38bc72f0e2d1c4e39787128d471cbc35143378e760cda37fc73b0dfd1b8637087388e4b1b84393470b8dc21c2a38dc7250e6d1aae39286aa8de31cd438d464d8eaa1932377c7550de11a9e3aa86a68baf1d042eb46538e7e175a19bc6ef066d005632980148c9f193c00a464d8c9a0052324c6490029195e0308656943b03cc02f8ed691df01a44774a158116392a4fbc06b1be527660748e16875b02341d6409f810e027a04dc08701350876034821c875f02341d743b3811a0eca2c6c6290b1908960348224844301a4110421f80d2087a111c0690445090e04582428477022c11d423f811608fa49ec08b1bd509060458240898318ac26045918c521642261c62b098512fe31584be870301ac1c0414180ce050204cc0870131025e0438096813b021c04e458f8c52163a2c9c6290b25162e314858a82f702240bd4179811205e20bfc08902fd131631584c4870701ac1c1438580d60e121bfc06b06fd0eae04583aa9233180c726487d8682389a025c04b1c1d1fa60728ec08eef00d45184757806a28ba3a4c03514551c1e01a8a288e0700d451146fd806a2872334c6bf0e8619a436546f7960e061457b46f38a6a00ca36cc0d31dca287a367c2b518e91b2e0698a1e8d7b181430f467b8d4219ea358c04701b23832350c15b1a951a660ad8d068d27056c64346918a22387a346c53f06b90e1e030868d070e19942a587531e151a36038803d1e9e3622345c51d080d1a0e28b851f0c651a060aa8bfc8cff34b433ec06b070d19ee6738d251926342c5b6825b0102075c11580d30d9208ca33cc6310651194668e822b16b916fe0a282b8876b3b140e843b18ea61a620e8cab9006a0742054c089035a02a21d5c6291bf90e8601a8a24866b021c0df8098858b068c064428783b6081213fc08b1bd907460ad8a26836309c42d940ab8cfe02aa0ccc023003a01ea0bec0eb07be0322054c0eb014b0f84064407d806a289a037c7350d1500d601a817c80db3b24332403580da18ac314886900da00d4315862900de268201ac06d033201f413f8035158a23441d58f33045619ea01ac27f00fa02940cc803504ee0c2c1878311058206c40e884e31ee21a0c05486fd050e19447968a8c850f2ab41e98ab283a30664052807d04fe06c41e380a701022abc33c8a89045638e20d8c3c7006a0a1c0d881d11ee22a641e986fd153d09fe03e82c50c5618a413f42c580fa0f1c1628a651ee22b241e88aca858b0cd41da82c500fa029c05483c7006a017431583a10d422a045688ac9045613e4232844714aa03cc7ae868d0d261d4c39a86650d6601c4782803d0a9616fa1d0c07d078e18ac31483d11ecd0b1603e862b0c520e8413fcaeb07aa0b1413f43ab9de62ada1d0c07d033200d454a81b1878e3cfc0d883a0850f2abc54882711dd501f60cc806d050e0eac1d888d100fa19ee315862910d1074654d826f03a10ec61d58287014a066401a8277061e0ec412c867b0cfa138c3408683859e2b0a340c3ab04ee06640528035061e0a1c1d882590cf619f42718a8e8cfb0b040408a8905b219e452c887d13ee03cc0cd8e368cf70a1c1d88259006a0eac13b830f05820c2c188865180ba3dba1d8c035075609dc14380a5033207441f184e304262a820e8c035061e0b04185831100ba18a454d808b1232090c54481d10456096c76843ab814a0664036808100ba18ac31483ab07623adc3ab80ab0cf61d5435e87030ca219f45648e3d1db919f605283ab010201740cc83b11d6e1d5c055867b0eaa1c0c036862b0c522b344198acb011a3dd2328cdff076116fe6fd8ac6876302942df83ab87561a0a19ac0a515990a1e0cc83b50ca22a92109c26f1dd502960cc862b0c520fcc05283c701520f2c1e783c91d2629d41098287058b38f4565428787960f2419a83b115ad01f6115807c814b01b414380a507e6066401a82c504ee0c3c33e8679059e1dda33ec1990cfa00d434082131dce096c0d88a848d0300d413b830f0582020402e83ef07da2a1456d822b04b6067476a80ab1da62a5a33ec03515560fb40d88a6504261b2c54842c5814a0fcc0cc867d058a19e233ec0a5006a18ac16285bf03361a0c5648efb14a916fe1da808100ba2a04115825b1e390b161f68ac8850f066416240a587e6066431680a50b9e01b414340a5814a0e441f9819900da18ac31686290b7e09dc2d785b30ba215cc4cf45bf83320fcc0528679006a18ac2df868309f213d422384fb152519e63168629148916fe1c88199010201742df8f4b015619e43a98665076a2a0411580788b7f0ed42df825b150116fe052808100ba18a40558a951e7e09c47a68680876b066455340a580da066405282c587e618b416240a5814a031c01a83ef076a1a0c5458eee876b0fa41f780a51d6e031c1c88363033201b401a805d0c56176431485e3076a0c3c16082cf05b211d435885bf04b21b644ec45bf8722020402e80ab0cfa1d0c37b86910d9e2b042df8f428db32acc2278a508d630d8c54f8a99149e0cc451e844f0d2e3cdc1b743b587d20fbc1c88199010201741da8f4b0156) (ReplayFast.packedGroup 6 0x1642520c32d06dd0b2e2ce80c880ef01dc68e80770596341a4ecca2706bd194e1f78676866f0cdc329475584ee388a328c5290b210b4e297856c859701dc3288c8680ef01dc16582d3199d19fe1d8817085a734146418bd102b62d44169815518110b4e12f81d7030a03c401b80cd010201845568d3d029a057c62a8d3903360b4c33f8a2d1a6e0f1c07487499c06100237bca57021519fe1cd867e85a7297c3448ef105a601ca33ac037019a19d2348c18501e200dc06687548cd303c408542cb8596096c03b866919022f0c0eb80cf04661afc52f815b166208ac33dc03700e119a616580770ca22f340ad8b4b0456033c334814d18a119a601b80710cce3abc07986f7030a042a165cc7d0596332203bc67b0d621d243348ccf00ee2d4233fc0730cca3b84396864902620f1c1e583cf0656111c6968d3f0aae19f203bcc830102341412f81d7034a036c18e814d02aa3154604819b01e600e43488077045232a469e80510132064c4a18a4913b2031c1ef83e31a760c146968d3f089e0b042a6821582623ad410a42e5826238c400a40778102066c34880f3063a069412f81d700c20b941608d3d148201dc3328ee11d9e293432481311e26031c195844706da152c33f4a41863a069452081931cb22922520ca4102be014c52d4a499286292252dcd390732349a52ac3df0801292606d840292871704319469181b6097c03080871a6e035434880730cca1cb44a183cb00d634b2348cd370736057c69c46698d6219ec3348cc916961a4437bc15518051a4637b8d0f01be00e464080f101a608ac040825b00c2069418e814d18a2066c51286cb0582199477083b10e5a04c42238a211a2a0f6c68885110d2229240e7481b816602c418546f781a63204040825b00c2021c06d86f7029a31440cd881a8def1bdc1e5806b1a19065606f8195013128f619c835a8d9f00c41ae466994aa1ac4334822b0ca22cc2354c39b00f119a652a86b10cd22cc451e8bf10d521b3a51ec1d704b228f252cc13114af3b843424a55859631f24a1c3cd128606cc69d4a51889e04d24a1c3c7079e032413b8d3e8def0f3437b81b31a211bde1e383cf019209dc68a469f885a043233bc2770b611946165867b0cd21a7c115822703ae19dc0a98b3b056a1942360c3390cf919de12c867717b2303c0678185007e19d233bc25904661b0c33b86f701ae033c3608af70fd22f1237bc15b0ded1b060ad8b8a8d3f1a7c06d8651008e383234fc22b03ae1b040aa869e8d83036c12c80a10146035c11986bf0d8a3bc4370815b029a2e2c58f8943143a152c160859914a22e4234fc31d01b60694115822703ae01840ad814d16762c7c028809903821a7c17483048d3f036c028809903062c1c07882590106031c13b8b910466066c35f86c11e2a3bc434f8f09026205c41ed8447094e38745c74a5184ee0c74527c1a5060929360eb8ecf1473083c364c2c1060919a633486c901a60b2c0eb8259147205545ec8681806e1a0251cc6c914720b2a524c4a7030605c2334c6c90cd20b2a523c3ed09e519a63348051147229160c78a4181b6026251cca3903ae09646078a3d947a1b2a51cc1d704b205540af8a390d5e28fe78a82329473075c12c8f130a9628e451ec6650d7608ca51cc0d30d9601e451c8c3907360e4c61b8dfb185919a63548cb102aa19a251cc0d30d9601c401e8c228cd3034c0eb82590e9608cc3348bf48d931b2433d82cb1472035c5c580a10196075c12c87310466152c35f8ef116ba250e0d2831d02aa2c1c078814d02be2c7c5c68131088e112c2268b8f170214441f08691039e19f426589429473054c06b82cb1472056c3f48d6e9473075c12c82330d7e3bc4398854b01ae02840308083029605740ad8c0f18ba35bc6588d7101e2010c098844b089a193c2238d731ac60cac1f0867c8def2bdc37b8b07007e0242364c2cb03ae09643648232946f011c51ac0db013528c629f835e945f1a140854a2b9d460242514ca5f00f1288e06f809a943f0ce41af474b83aa00ec340c2331ee601c233ac09114e208ca165c2cb1792033c50f8b45006e336c0a6815502be313c5fe8cfb033603cc0c280910e7219d43448ef105a7043423d8130859719ec51186810e962ff466d8a29193e01441608a8705a20b4c165815b189e2d140698039143a33f4718866b00e6057c67d839919da289c3464a29845a336c0ad8b44944f0cfc19e85ec944b01c47598a1c944719ec7528cda8d031a0466d4a2184ee0c32340ca1f168a034c3548681193e014406d8a2103060262510c03901e21d52354c2590076075411986bf0d5207c250fc15b19b5250e21284c2906703a4200481b9d321b2a3aacee500e11d4e15a8c028d431a845b642e58cae1acc7188a1c85bb0b742ef82e48e97055466d42c380c20b0a3a1c06b1c5d1966031865888db11b423747418242382239fc08510651cee1e98f008e7301fc4a1473781ce384a03dc06b00f505f6035817c8e6b0f2c7b6473184be3c5a397c39b1c6901d602e807480e30174038407780ba01da039c05d00e501e602e807882df02040b7420f80c2083a119c083046505c6040817086e7018c1b9437180c60dc2048c07f01210dbe031836e86ef018c1bb437580c60dd210ac061042908460308210826b017c09a413180be04c2099c05f0265)))) (q (q (q (ReplayFast.packedGroup 6 0x9c0a0814d189e31543d780870112072c0a187a918a230da62ac605093618fc3114c5189161e9a627c0b701720c14624c0870112050c61ccc8517a606146054c379826322c0c28bdc985b09b40f1821e9847039c60d81db11de182c1338297063e0a9415c814305c1306e1338c08981f014c04d41e983d207ac2f64c0983b6087a39ec3d106620ddc39e83a29807143427b4bfd81d610125fac3d5066215341bb4bf18a9a0dd25f6c0f30d692fae04283d30e592fa609082be97cb17e431b4be181ce2f460d280c8979b039c5e4c1a701912f166ae83971aed2f0e1f68384972317141ef8402971f09941228b8d83ba08ea141c2830e892d2e0338b4a96bb0eec1db8bb2904b20942564b51875a164a5a5c06b08e52d1607480db17711b1637086c4967709a414b4b3184d20c32583c51108012bb606a83c90d691a7e022869e95d7022c13780c8839b0e642168073039a043235ac05f0d6905be0778185033605bc765813095d314c4573c60b0bd92b9612c81d50465066606380b50332087a571c1a901fa0502565c3e515950a7e06e809a85330a7c0598298952f2a5c6ee4ae19bc618d256fc20b19a92b76206847908611c46206871095b71c9c3b0471188f21ffc21887110ebd20a617b882895b313343194ad7899a10fa56ac6070af218ec3104ad1883e1302567c0f702f12b362ef8e6295970d041c043618c7618ca1acc359003e0d82564c053158f0cec1ad4ac58af22a2a560c5e90a8d2afe31e8632957b1d8431c4abb899210642204ab98c5218ca55bc1ff05792ace17982be956307fc2a14aaf827a183423a4aad8c1a0b82555c41708852a9e3148a9e954b105c2204aa3854a0aea550c60d027a0b8254fc6410c652a26294858a8e531c3c26d872909fd1cae544872a953b1c4c54dc74f0c252a662f88613152f1d146f18638952b09bc1854a938c8618ca548c52d0a5600ca547c419097d1d6e145875a951b24cc18b4a8b8a52150a544ca690c252a1e1f083fd01912a16322863294ef018437d8f0d1d5a28b4006821094d702141ea872c94c7021c06d80c894b70ce41bf4a4f80a60262522ca4f03362912527cc49033e3262522c19d18d928fe1b8806d00e902960d380e9014904d602f844f0e7638cc09a4a258a5e162a3a9c03d071a0dc403680728e970e341c98d2a8e6f09a418d83688def06a407e81788de7040c0bc46a19c3638ec0e7469981c61a4e0268e0c8d23107c26384e9097d1a0607b81a1031205e232bc205054e0ae230dc1b309ed14de29b86f28c2f021c0cb416789a218ca04ac345068617b203bc07702ce025430b8b4b01aa343c6858269063e0da46894617812a1a622e3c193013102560b38693019a035403b809517d62f8418f826906d22fb2292c04f1489025603b8ec501291046513835a812b059c3498077012a352a1fac19308220c9e1938632812b03546cd8323006a032c1fa8da10b8a1cdc04a829e87eb032c1fa8411832618cc70185c7053a031c20243f581960262192c3df07010826192863282cf298c03b81670a4a10441048d0686cb09a407383648413195c1148ca30ea6082430b8c508413195c1148ca31a260c6c1348a6b179a0da46878c81030a03c430d808100c2066c50e820907e919d61348a4e8caf0c6c1348c810cea300c0a38c510d022f3401b86568d03300c0a38c51063609a45358ca30076195a33acc8100720c6c134814d18a2195e51281a50d910fd601b873901220fd4788461b806e1bda300c0dd14b5175e0e98f551d62083a292c1670d322d2a20ac2a5056d1046685816780ee3b140b3436981d63d621b2c31f052d0d3e03381af0191059e649807701ce059a19bc66f0e160fe20b3c69314c6059c114825f03ae01dc3488cb71a962f843a581850ce90bee2e1863282cf1a4c531825f03ae01dc1b4812d066e059c3408be082cf097c0eb808300c21a843438c1b01e200e403886650cce3b3c35d86491d5e195c78982350a4a180417d8167021a10442eb866105910cde03b8a630d260da412f81d7010601841a78365046a0bec5f0803700e219943338ecf0e5a3abc32b8f130c020cdc0a18c1a866f0ec419b436584be020c03086bf1e2a297c7538f0900e201e478983c7007a00dc1b2854b17ca13cc5f4434f80ee298c349834f06d10e1e2e1861b0b010d3e12f86a1069d0dae7338314869f021c033825f03ae020c03081a30d0e306c078803900e21994767872d0c923c4c1e3832b06d603246c8826b070e368c23283db1b3d0cde07881850c9205c4086852506d610541a7833686d30da4634469194b632da1b4ca771a9603cc1b48cb714b62f84348874b856a306a1b4c25f03ae020c030803b1eaa19947708ecf0e5a19240988f13078e0cac22383690a9619f46c846a184961d2c65b469394c601dc3508a3f0d262cc253ec31b060928fe53e8a3f163e185c5ae4a838a52150253ec14b14f928e612f81d7010601845168ea7147129f651f815b18b928fe0d2831f04d2097c0eb83050582287451f868e94f709ac2dc829a858b019c1624a77833631a253ac047013129ce19c8557070129c62e2840294df171c3194a6d852e299606384008e93039c3a44a5b80a2296a531c0771d8a339a39bc5c51c061cda530c04f013129762c885e90571296e125809a8eab06cc3aa4a578a5e) (ReplayFast.packedGroup 6 0x330c11585c51955385e2b7820d1c2e122c24281250fb5385e70f83f7041a0304057806b00d2370467a84070b8a34c41158e169c3f0fdc70f80c1015e01ac2008dc49c3f0e4c6fb856f02b2030405783f7080237422b7c3f7018202bc70f8401187d15ae2b785db0ad5387e1fb80c1015e01ac70f8401185d387e1fb8025002e0e341c98da1184a0d740348bff041a14fc5fb82291c2f1e24709ce470c3137de1fb80c1015e37dc2008c109bef055c1fb80c1015e37dc2008d769bef01ac1fb80c1015e0e4c2008d649be735fc1c98d6a9bdb357c1c68d6a9bd735946d1c38d1ab5366e1158d189463009400b8a309ac332946b04d6380d636846b24d398eca1cb25f6c5730c1234e256ec5f10c6928fe22384f68ff312ec27a47f5892a13da3ecc49506b51e661868b7086271344189478783362fb23b4c025002e0d6a30ec4c90c650db635a84950ed108363fa8799041a0db430e87d9094202fc057806b00d2019401280170ff22d6c66c8c7d06be15e43c3829d1a4d1fe605f80af00d20194012801707220e2459f8b5906be15e43c3853f053a358a3f8cc7d16b51f661b687c90af21f0a3b3c06516c91c3672f84328bff004c0038a3e86db08343cc80c1017e02f417b8d9b061a126c27b8d50841b0bd43cc84a10c7e08343108df31b05083610681570f310836106879908ee1fd4012801706da35f41af85750af2126c3ec87f10ff21f9420685ff0e1a2b721b6c20d0f3211dc3df87b7093639ac3dc420d9b461fd40358025002e08342bb857506be31f43e4420d8f32368c01c8deb00ce126c3fa80d500d6016c6f68d6918c60e44077876700e61ee43e2866506da19241068ccd0f2d37b606080bd09ed37ae3cc849b018202f403484f719c1368e3cc80c1017a019424d8da29afb01ac6be8391072e30826bec06b00ca2c141c48b029a771f942bb8dec98fb0e441cb8d568f3f1e7c3c342ef8c0e0bbc63e4c9d80d601945cd83911b8d1e666f587988f0f15e43c347998f320bdc6be479980d6019c3cc877d1bd611cc3bd847f0ef11e6669d82f50c7e188c30185df0f52333472b8c9d1bda37dc23c87989a77019c03282f702c6047470c4ccd8c0e0bac69d4c9d80d237ac670479f8aea15e43cf820b0ff11d4e1968752968701ac0348065168632741168ccc9c1301ac0348065071e0e6c5a14dff80d601945cf854d170937f67a982809ba702f40358dc10a9a36945108dd28faf01ac033841708e11e663eb820b0f3137de3ce820b0fdd37ce06080bd0c0a13da3bfc54d044e1dfa6eacdd506d2350a3fac2f70fea01946f58b630fea37ac033806b08e635f46b48c63072611343dc4ded8fc21e6c105877a9bd7030405e806b00ce13dc27a8605083e11c26d1c4f716c536860608d85815e10023fac49b1b42187406080bd00d213dc6708da10fea02f406084f70c3a01ac6bc87eb1ad215346c247f59b42187406080bd093613dc06080af1af2101c2bb85790fe9368617b8d9b017a030424d84f7017e367c1868d509b3f31f42ef81571cc5366e05f80bd00d2019c16e860718fa0c2a6c8c3151b131bac3b14d7389a20d6a6b8c245052d35b626586329ac72cdc1138b4c9ac301a40328b3f199608b464d4ca5845608a46524d3f83fe34f656082b69a7701a403382a505c534e603580691a6f149c2b64d2d80d601945ad8229195d349e035806516b608ac68d47eb818202bc3f54d25803a08720b4c66b0df20e440b44d1d84b60b0a32cc65904213456196838b06dd344e0e98d1184c60842687ce29070134361f683809a17157c6044d07816a02cc2d94d0586760eb267ec0f1030a05c267dc25d019e28b2676ce7b0439339e02f819f14a5333e1a485ec9993129c0c1816b1d7e2cca65bc2c1061e2dba2c1c3e90b060d241d74cb180d2087c01480c89953105c651c60d0bd9327e1748e74993306945754ac78a86150402c8ac6992714a411b858c99170aa408d82bc990f014c04f4a57811a022c52b47f78fee1e3a5b3cd6116ce0e346b64c83967e335c1c68cd88fef1dcc3b587f69903082c6714c7d8c7e18823d6c78f0ed61eb263ac63f0942188a62ec3b719ad3156046808b0bb61642624c5430bd20ada61cc6030c411fae2db84068f47125c3d447918b36172a3c7c08d01161e3c32887908ee7021c0458c388ed7021c045829104a1124e266849315490efe207843085430a8405c80b7077e1dac1878027016e05040a68c5518921dca150c76b077e0a8401380b7028202e418287a3029a1faa2a7c54f0bd91fae63a8773054602dc056808d18fa1b7c17f816b18ba1faa63ec0890ec631f43f5816b190931f60468089083e131426a8e6898eb02dc056849b18e91e8e01380b7028202b43d1849b029a31d63d4863d039d31a605c80ad053930e60ff82528ed70efc150812d18721dac2fb82a305921ebc30a4c39816e02e41878143029a021c0448c3898bb1a440e74c4f8bee313a5f1cc1f030a2f8a628c6db0da5313e16486130f5f19843a847ab83ae19223cac4d909590efe05b80b9011a021c0df814d060a2f4c1df8d4a8edb197c21842a185421db408e814d0f2a0ae23d4c6050c451e56046808b0bd216443d542a18f2a009c05b8141025a05346278c550f5e17dc3d484770292184c3a286d105920a8415c4c37817202b414d47a9816e)) (q (ReplayFast.packedGroup 6 0x316c66c8d270fcb112c3bd47e180ca1f841d087ed16c91f860aa836709aa2d2c035806700ca2c1457e8b0b089e0e2c5878b030fca01940348aff00d62c1401280170b6e0d7458885730fc133ce3ef848b0fce33061788d3a986b030405f80af00ca0ed46608c3b186a2c3c2e28369150a101a61accc118760ed405f8c350726310c6d08a8506d130d661d80bf00d6303461a832306d130ee0358cf3187630c41cd8c2e98770e4c1c88c3a99e701ac0328dd316091f862a687e099830ed406080af02aa1ddc5378e03080d1dde035877719820e4c1c88d769983359c3d0c39b1ac915be032850f0ade0e3c5cb46459b620e646e445d9871a0e4c6dd450f8726143a2b7c0651739143e1c88dd086cf1e841b3856f0bb219141c8838d0726143c5ca8db90a0e36d2287c5d906ce15bc2874cbf83ae0b0a322c7a10ade17640358645197e0e6c0aa8d64997f01ac0aa8d669957097c78946458bb20d9c3d0856f0c8a141c287c50f17fd328665080351285328606080af080530f6241847b0fb530a613d822b1685301e1188dd897ff00d43194645806a0304057806b1b8e0e641cd8daf1b96370c5ca874a8a1f02fc03586450c822ffc6038c290a1e34cc1b48dca985301ac5c58d2f073634c2603c6410c8a02fc1c88393180e143c5c58d40980f37546e74bff8c8203040578bff07220e4c28984031b9d2ffe035806917fe33dc2878bfa97ff08ac31e8bfe8bb315bc3d085d902aa1dda5ffc78905070a0c4c0477780d601945ad8b61071e2d7a2ecc3670f4215bc3bb85d91c012e865c4838b16fd2df61138d1c8bb3030405e806b00ce178c2ec862b08e213e23bbc06b00ca2e6c5c3838b16fa1ddc5cac025002e10f41ad477780ca01ac5c38b9b17420e3c5ca87770fdb0304057874a8adf0d9c3d080650ade1fb4285815916c52e2e05f80af05391fb63d083670ade1fb40328b8b0712056424f876916b12e2e2b7806519561e823f7cb8b077a2be23f6c56f180e1e822b7c3670f4215bc1c68397069a01ac3f7850b0fd91fbe0358c3c8adf0d9c3d0806b0ade142c0ac849f0ed231f46ad456f80d615bc3f6c1591ad115be1c8856f0a2a127c01a80c1015e1da46de874b9286100a2b7c1591af10d9e2b7820d0fe62ffc3a584770fda1fbc1b385f30fbe184c3a3870f18520e3423b849508661f52614c74b0f4205642b7820d0fe61fb43f7874b08ee17cc30987451bc62ffc0348065167e153431a47ed8e9611dc5ff856f041a1fcc3d0806b00d2009400b8c290fda10ec252835f0c1214e4622c57117db165474147ed8ade1e845ff874b18522fb406080af00ca31145ac838916be101c2b987ec988b1e840ac874a98532fb4032815916c92fb610680c1015e01ac0128017072230a40ac8ded1af610ec20384a517da0d7a614c391018202bc0348025002e30a40ac843b06be28c42b984070efa337461fc229196530a61c68391018202bc0358c29080e30f60ac8dea985301ac034877d02b237ac66b85c51b351d2e614874a95c3184c57087448e972ffc2b7820d0fe60304057806900ca1f54244874b16921da45bd838917262e743f684070fd615cc6ff87ee8e9715bc10687f30faa12245ff8025002e0d6c3a54c339c3e330a3a5c38d0722030405780691b7636d467884070b8a2fdc3a54bff8ade08343f987a1018202bc035806900ca2ffc61487d5091230cc5c28cf51b5a0e5c6e08dc9080e17145fb8d30986701ac032815916b631f46b14c0780d601940ac8b5a97ff15bc3d08bff18520fcc10687f300d601943ea84891866301c5fd4c3380d601a40ac8cd91ad628c4696877c97ff15bc10687f30f4230a43ea848917fe05646b14bff818202bc5ff840700d601945c28d671b9201a415a8ca10ef930a609287a097ff01ac03480651aca33cc5c1815917fd301e5c28d6717ff0ad470f8bf297f701ac0348cf51c1233ca5f9ccc1073632fa3facdc5073637223d0c56f00d601a40328025002e1e845fd8b050fea30bc6be8c3517fe0d7429f8e1f17e52ffe3d0806b00ca2c143fa8c2f073630c46fb8d7c8feb01ac3d08c330a2215bc3d087f500ca01ac582806917f6030405784070b8a2fdc60347f580d630d23d0c0c1015e1e841c883930fea310c61f8c450a1610023fac7a1072215bc6148da10fea30f25fbc22b0ef91fd61c683930722309461d80c1017a2ffc5fb87f514612ffe0348bff1c3f08a43be4c298f420e341c98391185214442868c3a98832aec27c4c29988230a46fbc025002e2c3624f835a8f430194587856f00ca2c343d08df71602387c584838f02be2c2a6fbc0651bed387e032806915fe01ac03387eb162215340af87ef0c1215c42f384709c2f009400b849306b537de28685111ba72c2c1c78b088f430194586806715fa2c042b7815f16160e3c2268b090a221f7a2b7c0c1015e019427d83f70ade1e842008b088f4313ec3d04cb78a4e150a3ebc5e70bb611c23d0c56f1b420fdc10680bf017a01946e98b930916121423f87db0fce1f5c3068cb70f41374e03283f7195705645af456f9bee15bc0ac83f71c2e0e4c7098caa99a308441608dd29957385c1c9856f1bee0fdc10680c1015e01a4655840719fe0ad466182290f1132ae70b83931c3e15bc6fb83f7041a01a415a878919433284114822d19fe17146684ca19942) (ReplayFast.packedGroup 6 0x2bfa383c19f089e04c228fc36707220e341c98d5d1ab614741b3838d00d2335c1c88d5b0cda1b3406080af00d6019420387eb0b8a2d9c68c825d04560a021b3c0c1015e01ac1b387490ef6147c63e87068a3f01ac3a4851f1ad51c1e75d8d648a3f01ac3bd87830a3e145c03287070c651e0e1b3874900d606540338c5b0ef62c3c6b280d500d2336402d87831ad2067c1e6879f1a362a6c12d86cb1a7219923cfc749032a019c0358c5b01de1dec3c18d69033e1ed40348cd900ca1c1c05f80bd015e0c7c0e781830fca04c4097844705821e7c21c86330b860a723cfc025002e0d7c3cf84a48fcb0d9c3a4806b032a00e40338c5b0ef62c3c6b280d501de01a466c868f1c623abc335810d1eaa10ac5188cae8f6b01ac6a447838e9201ac3bd8b0f1aca11dc26a820d07ee1fcc3c1806b1a36352418f87b5063224cc30c478386ce01ac3a4877b161e35941fb806917ee33623bdc19500ce1d24032810902c51d261b3819502120304057806b00ce009400b87491612057c3c18d3118a60e6c6978d3508020d6c1ae8511092614fc699877b0fc91e0e0af8b09032a1e0c1b34a49815e009400b809906b6060c57a47839492034c08480c1015e01ac034805b0f061fd45c08cf91b7e096c3658665160e2c746e54b81804a005c5a1cdf5165f2aec1ad4783949203bc3a4803900d61e0c5fd822b0d96199c75786a7021e2fcc0e981f28f07042406080af004a005c201835b06ba16dc55d853f0a7237d43bd858b0f052c760cf8bea821f28c4215810e9493034c01c806b00d2019c626822b00e219b4366806700d601a4626825b0501171e06080af002e171c5244b0986ce01ac58e815f16112c7606080af080201ac03287071c052c466d883971b891d2603580650e0e04240608b1102be1d243fa4b11864602fc79c836902be03040358025002e2fec584835b06ba2aec29f8539075a2fcc2c582290f052c26584839b073236aa584cdad072e370257ac42b02192a6e03580691a4e336252cc4530e2e2a6a3bdcc2900d62d0c1148ca686cf01ac032819516b60d9c3bd464d8106075c326477b80d601943bd806500d6009400b8a59085610b41ad8b7494b301940358109017a00843e98a5915ea2c24597818b02f52c26032806b02121f4c52c8af5015e005c04c806500d6019c58e80ef033604c43478eaf0d36296457a80c1030604340b8804516ea34145c084a9170e01940358707018202f40c986330a2613d252cc06500d6019c58e80ef16122cbc0cd8a590d392c2605e80211bcd1f4e23b806b00ce2aec3e8847309aa13a410687d509161f6a1b3c19500ca01ac0338b1d088e0d9c5c187d3170a112c1ca8b8716122dd234ec03f030a0432344c6890d392c2608480c1017a31043b447e1804a005c266835a8fa70194035815f16b50d9e1b3806500d6019c58e85110a3a2e1c2258b8486cf01940358b5b00ce2c741b3877b82be2e121b3c44b056b11fc241820d0fe5065615a815f01822c4405787e1080e1dec3e9836700d601a4033806500b6005c1d08b0116b62cfc58b8b5907ae2d940cf844f065a1fac2e28b67169a15341bb8f37172a2bc40ca89428fc31dec3e9806b00ca1f845ad8b5907122d7a3f0c7d30ef61f845844b11856a057c5884b9580fe096c0678f4096231dec3e982b500d601945ad8b59071214745af4b0b80d601a4304856c961301946be8b088ef70ad43bd8b0b0a3614545ff4b0b818236143bdcb0b072e1dec15a806b1aca05646174b0f8a3a3682585c77b0fa60ad40358d5702b23082582c5270a812bf627387250d2d1dee15a87d3071a0e4457e8b0502b22c2c57e8391071a1f4c1b380c1015e01ac03480671bd6316466b84030ef6171468c4b0b95fa0e441c687d3056a0304057806b160a056424c84011bd52c1601a80c1015e30946d084030b822bfe28a863295fb0e343e982b500d637b40ac8c2a8fdb082417d8b8a8fa71f4c0af82b48fc3056415a47d3804a005c1ad87d300ca0ad41b380c1015e01ac034806708762c046068bef17f2305428e84070b8a12543bd8c048fa70ad403580650ed210ec5808c0d072230423a5c025002e10e41ad47138bd6177c23a42b5818202bc01280170e961f8415a87130fa60d6c26684008fa701ac032879b8f362d6c1cc8d568f370e4c1c58b588e270ad43a5806b00ca304c5b08d67172a0e346ae42b58e960d9c26a8b4b15fa131c2668aff05ee0ba43cd82b509c21f4a15ac36709aa2d2c3a58afd098e1334012801706b62bfc3f682f705d21e6c15a806900ca103421887130e9e2c0c3c4835116f633c41148cbc960717d4309479b8fa21f743f3879b081e37741a8865f085d2bfe17b8c3d0fa212243f34afd9b421f823f6c06b00ca2c2c618838d184d1d2e3a587e18eee055461d474b818202bc03387e1006a1fb41c98afd0e9631ca57ec367186a1f8401a87ed07262bf426a8b4b15fe1dec6a24aff99421f8257ec0c1015e01a43a58d028fdb1f8401a80c1015e01ac03487ed0e9633e23f6c7e1006a0304057806b00ce1fb43a58c6e8fdb30d43f08035018202bc03587ed0c6634d42e084028fdb1f8411583670fda13545a587e500d6055461847ed8fc201ac61a836709aa2d2c03480670fda359c6308cdf1a421dee227822b0ef51fb6035836709aa2d2c03480670726))) (q (q (ReplayFast.packedGroup 6 0x29d62f385db08d529c60748406946315d42938a3094d315d45824a4981d60a72518c6030acd2616240848b1309288621185ec927b2f145b04023804602fc12149338ffe2b6c28047f986fe15c23fac48508f2265a3f6ca8d1bb91fae148851e8fcf121424389b48fcb099414e47e180061eda3efc47f138d1f760f1826d04851f56242848708f2266a3e9c1a1039d1ece2fe8a9682d303540b447a380fe33ea392c0d7050904d60cf81348d3b039c39245d787e6175a326c0f10d391916030864c8bb31764322479f87b22fc23cec0eb17211e661348be08f13069c601473f87a21cfa39dc0630e751ce601b87388b8f01642e34503835a140a02dc1ad00b50e1e249838685f30be463a4783836628823bfc62b1d7e06ac0e8477d817e019c0348f2103a106562a981948ef718f43d14777823a327a3b8c26d12791da62a685fe8ecf09c4064474b83b60872397c26704451c9619181ce8dfb076c11046598bd60b8a1b9c32d06e516b61f482710b0e16b22ffc5ff0cb11b665f18c968d931334220468d8c1a182c1c145d787222c42287c50f172e1cbc5ce450f8a1e1fd206cc0d914e9171e122853f0b57077410245a988321302299c533006515be2f88ae08a430ce44fb451f8c86173a28ac5571a19140e1f387f889e318ec228c2f70c410d9e2678a9e856b16a406385aa832b176c2f085e71cf6099c10f410d821a1f5424087d0821b121c23e87de804b15346884003818202bc033819506ce04340018025056a0e4c1c88c71080200940018367032a043415a839300ce0e4463880650dfa380a15ac06700ca1bf4084806916462c541c7838b16422c6c5938b81163e0ad43f0845116962c9422484f1157e1f9a278c06700ca2c8c05e802109121f4c3ee84a9038205ec589445180ce019437e8e00856b147c679844905690db60c5809882df103c217410f83a62df202dc4bb02f500d623a84a48007000c012c15f0219005e21485ec80070654077810d06ce01a4001839300720e341c88017004a15bc67f8db50fc2072c01a8d4101a61b2c115825b0cca199c7678eaf021e330c2eb81d319a100d601a87ec804b005c28c852117fe000a00bc367021a05bc00b84d5089e2d2c02d401786ce05bc0018393071a06541c88039006a03bc08680bd015e01a41068da10ade33fc6da8025039e005c0c187ed0db23502012c06919fe0c8c6a0822b0f11005e05e80af004a005c6b981ce82df03040578401032a000c1b38391071a0e4c084806b00ce15bc6da816f08e613541c38e1306d90e1e033806b08e6030405e851486db01a467f8a31186505be1b3800307220e4c1c68db500d233fc2b781950212030405e816f089e11446e7861309e21d3c55d87271462330c11485030ef905be001836707220e4c3ef86190e9e1c9c282400386ce0654084806500060e3c1c5844d06da2de40b7851f0fbe122c1c3451f818202f40358067004a005c239835b0a2b2aec27a438780b604320b7c36700060e2c1c7806506da2de40348b470ade0654226810d021205bc1c38cc100d201945a380c1017e009400b849314620d7c59e85790aea382c2d88b530efe2e621c3c1091c2e1f9a0b7c36700060e3c1b68195089a0424035806709121f4c0b7847309aa0a0a0b7c0bd015e019401080170fba07043b8817b19922ccc0b7809915f10db60018367089a04346d0851103962d2c3d982f70fce0cd618b86e7025f29a44c0405b85ee1f9a001c10d06ce0654032836d0ade2e4c1c483cb16f6145428f87e1070e171c19a80ef00ca016c09786550d1e01fc0018eaf14922bea2e3c0650eae035c3f68b54866b01941b3836d17260e245bd851f0fc2065408480c1017a067c19a8c9c870f01940868387017e02f416087988a3f02f4032810d16e20e1c05f86c9021a0db40328b9307ee0ba43ce451580d201945a480bf04b6098c5aa8f39173d0e1e032831d16e10db606080af032a0d9c20080ef017a02bc0328021002e13ec2888b4b1736067c1eb844f0e0e1a5c0e087250ee2139c253817b166a061404c8afa866b1da455d8aa509f104360328335032a019c58b80ef0ef61ddc5af836707960e245ac8387033e113c1b68b4d0a2a1a3c75787670742009400b835b06ba10ac21c853f064e2cdc021810d0306127c70c436d80ca019c58b8069167e009400b825b01ae0db41ad4387866a01943bd8b5f070e1dda28ac33500ca0d9c3bd8b5f0eee06540338b1701de1c1c1c3cb630a1a0fdc10682830fe50cd61b380c1015e01ac1c88783070e034c0668367072201941d083351a3e171c5e74335818202bc5388367072201941d0806b0eee37ac3a582fb06ce0e441c380cd17b602fc0578017066a0a721c3c3670722065403283a100d601a428f85150eee37ac66e8d7b1eaa1b2c6598d1f146214fc21c83870c6514560ca851f06ce0e341c980650742030405f80af00d601a43468ded1aba335c3658d190b8a0da4203851515091a360ca80390a3e01c401280170f3e1f943468d608fcb03040578a708f3f0304057806b004a005c6f98b0d0801147e1b38391018202bc035851f0f0737cc75d8d7a8a3f199c28f877b032a0d9c1c8806718be03bc7578039017a0094010801706b629242158bdb021a1a740c1817919111dee06080af1d7601940ca81090e93019c0b1451b8a36) (ReplayFast.packedGroup 6 0x15cc58a84a50c122c2c12580dd052e168c13385689617024c25286090a4e15cc5858b1500a6021c0ff81fb0eee288c18385cd03a2168c10e856d0672115452285ec987b174459e8ea89737045c15c4b37867229124e1c241111a2a2214fcb9b166e329464d41b185c604042f6409380a6024c14f81b0912f183451041b18126288c0298087036217342e88631112e2b2419d83e9181e160c68280af0a8604a46f781751385225e0d88093144617340298087189a1d340fd853d111a341c04d488d8b22167c11d474d8a8617a4295852d057a1bfe08b8032873b22bc24388aa8363024c02980870a7e06c45648c0f015e310219ec7470e9a1b6c37f8301111a225c449839d111d06c60d8853f0126014c0438c4d18820cf2522c2a7055200ca19eca2300a6303c0588d070b9e18c4522835b1c7e0cf463a8de71879291626a828311bd0aae1558a4498b701a405f8c5a818316d406086329447014c5114ca79172234c24288c0836314e40498629151216442da859f0361324e46984d9119906c611d803100a606c25cdccf319792a6e1f18400948b0ab401949db87c21002049c1ff012505ce0018778818339f40e8409380a6021c0b9809315920cec5f880c117350bee17d854282cf0fdc282411f89b6276a049c05302ce024c0438a45049e0a2c64984d106aa047c72e83b50c6629bc2e185430bce14b422083670706329c26a83f118ea2a6c00187bb09b22c1a653cca705062be2653c033194e13bc0ba84c2994f057c6c14c93948a093c029835b0a56150c2e183b5194d29160b98053010e008c52280c7048600c45cd835a948b05cc0118053010e2914620c3551737047c576cc8b057a0a9c0194a45985a091c0b9805302ce024c358835b1c7e00c419c833d0486030c12b826f03a20d9c20085cf0c6229140c584c28bf339a42fc8638948b379c27a811d057e057c0a68473148a11fc5cd8d9d1b2a36946358c1f15da2dc25cdcdd7198a350c6e68dc71a022e6c6e783d50a9a089c0698c4082e7014c0b386290a522a242c68c9306ce2b2419d823902e6322c7144cf3845a089c59f41739592024c0438d0502e62b2472e800315f21ee43df8cd189b60a0a0b9c41909a203240b981a70981059e4b98167049e16e42de85430bc214ac0d8cd730c65059e13881b104860314018875f152a07441ad85b502cd31665b28d230456338a08cc4d11bb600cc08c844092e714a462c8ab092df25bc4b941b5832e06d46f34cc389aa04ba62ccc590b72330c667c1ff04a933263068e78998718a462c85b5194d330608e82be995f17ac16f4c6f955e12924c2c98512ae25942428972930b26142448487129918de56d86370bf317e448a496f92de31ba62ccc59046e14a40ff8543195e15d42d880b5053a09540c782f7057d32f66658ca5169932ce30785ec995f31640ff8caf196525be4b784d912e532ce11b825501ce0a72657c6290382191c653c1930c6503e607c80fb0bd9240e2f88902837b06f47064ca1834e13da64ec1bd1535325e0d2830a98eb132c25f4c598a5231645584c718546082c7224c5983fe093c2dc8c5898df25bc4b289e112ad318643a820b1409316e03380bd06160b7262cc253049e024c56ec26b053925660ff8546825f04bc56e48bb9176122423e88ac917722ec24188aa928f251c241895898a718242b44c4d80061e2a620c3910bfd259e19c8382881f103c2068966987b04744e149038bf617f448148259b1218da31ac5fb09c2104c4128634987702d427c49c58902271261ac6090bda14ce2988532945f00c410244ad8baa12b2324c649145d30ce21085310dd130c62108ae8985f1db430c4c2b81ae097478e4c298bf6104c27088250c712c9e31d860705d62c9a5f0c4d917c1309e0188428984b11bc23883eb09e92f9e1a88db51b660eec5f34c2184ea33b2609c11d057930360628400980b10846f74c03818a10125ffc4210bd92fee75786f497ef0bac73a4ae7824e080c15e4729890a1ca472149e186a20fdc2428e6102dd0bc61788624939f0f9c1d749c98a4e15124e1ca35032d264600e803106b5261e2938ae68f2b103c3ca498592b6122c4a347d587ce13da23fc9870faa261423f4987930e26444e449879386273c2418986932311f42448990939326b423d89e088ff272423f898c8c2f022430b4aed889e03bc0428aec97e7031c05a829a97e30cec1d749a387ee268a5f7c3f713792f8e2ba862497c3136c4b34bcf9b2218da5e2c52d0a4e343a5cfc56d0ad22e661f6837e972b0d242a04b9186760eca5c3c4e109b2278227fc3f709fd2e0629385730a811ba630485ec8d471a8c3744b7d862e36247344b6787d217225b1c01d11dd2cf677c85d0966b3cec2e84b338c160b8a35ec49b0d7924ce26d8932964f15dc31045f38be61852592c051013d2c8e1a38cce964318ec2bc85c893bb11f424389dc963f0d6c2a34b1d80061e5a58dc05101312c5e13d824e962b149c2b9854296270f741f485ce96230f741d74b0f8c12159a586c34107ca0eba584cda51b2a0e246c64b0780061efa582c2770b9d2bfe0a1847295f7180c2b8480d82d62032395c72b0a012be600187cc8f63000c3d84af584ca090a570c4210065197632e861295b717f431b4a9b836a032254bc349067615023afc1eb03ba150a097c12f0ebd)) (q (ReplayFast.packedGroup 6 0x35a62af84f29ac7067c2258c929a2b0f5c68a4d618796113468a4d57811609b4064423f87a20cc41b741eb847e08ec0f5858a9aab03f402d41cd807207326a2c3210c6529460cf8a509a87039428589da9a77037c1ee8099003e0eb269cc5290b1916a626485a89a6b034c03a4d339b120c5a698cd550a9a3522697c0030f7134b61c68db69a3b000c680c4db0f7133ee243872a99f333642278ce098eb01a403385e90bb60b8a3b6c40d0eda184a620c2a3058d1fce32182910b951f6e3a3870f1c810436223810d0fb611e43f94c2583d2090a0b4c3cb02d11c9612e8724892f181424b4117898e045a5ffc6071bc1195602f865487eb037c1fa4a5d848a2972526c25f14991ace1cb803d00e5187e359866b00e2001c108428f851e0a240644497892e187a5f0c05706b52f360a082a905712e1e0748f308d93127c3644a8d951a185259ac26b17992c3e59a85c893e309541298289048525ce26c8e68928f16343b88570912f17645ce440f827e0b8a17dc2ab112d0a2e1be85a1161d065e2ee85df020d05d629583550a81047e2a485430a560d6a060c529032d024e1ee84008047024c06081ff04aa094c3b9828b023e0bec4a3802306ae310208fc4d1099e03040ff8b15012609540ba85b9051614e467c861715122b2c2658d0507ce2c7c15f81bf018a053463a897302be094c54a833b04f6103c08f8da6881f18643a3874f0ea21c3c39386eb0632103a4c2c52d03f2150a2d1c59b0b46090a08fcb87023e27c24b9c15f029a11ca4adccd504522d5a17dc6290a520bea4a3c2530516251c2a1875f0a52185a4a3c2530116095429c85c319f23a2431948b58a5a33e2145c25304aa151c145852d0a52090a3dfc60d17fd185e12982550516090a207c34d06b60074100825304aa0a2c121897315122b2c1d683e702be0534239861712b6103c217461797c214020c0c203116904a60ed8cc882330a9457440c1818211dc0c0861702522a9422085e306ce046457c80030f7e12043dc47038fc2000c24387be8c2f030430b81c1194d185e0e080c1037e0cd44c2441d8b3e233c2e741bd928e11f42448948822f13a456840c1818215cc5c081170c8206fc1b381bd03a21d5c59d851d0ba1030608b8181037e0d9c06081d110362cec760833d83861c0a060c3670bc2151c2a18641018230941b3833d0b9d045e08b8c4d023306040948617083a106c08c441d888a179c20e411986ae31040fd88b502be046220ec41b088a151c20e8dee88370d5420d8444998b166c2c64ca38ba618e2612c5c3167628860e886328c6f18245104117822e18dc46f417582ea14ac2a14637822e18dc2948b150ae6166c61e858d0ee215aa31bc529105a1ddc46d889b111631c436986610db61d8c6ec86370462331258fc54700ae2c7a19ece811819045e08b81bf0c321d4437583171149045e29481170ae6166c0f741b5811a34b208bc529022e065e2a18ac71879045e29481810c5218cc2da858d01162a2430c8093032e07ec11d80bf018e045c1d6802f023a06d208bc11711d637ba0cbcacb0462151c58f834d00ae2b9c15f81970bd6177c0b2850302be11ac19e4b1f9a022c7a606c7030386074227bc3e109ed05d62a185490bd22b9c1ad4117822e05d40cb456b8ad6314c43e4a6d883e328a4f0c0c71a65233e132826b0b191c562948b150b362e3c2c641ef958e2a220c8c2650475060626884cf030206fc4c28335194d06060c084cf09a2132c4f088d2830318c42678181181a34720c0c4cf181a06440df84d1099618c413d8a6d0bde1c5459e85730c321ddc3a882830dd6233c0f783190301233e30c87510dd60af415f85eb0bbe057c0a688cf184a0c5c5f04c0d899e13442658631037e14a46978d3119f607ec6938c0c99f714a467d8d110a8d06f602681bc981b173c2c68401016608ea4b7c0b1181923a6683883c8f2315cc3c845ef81863af20c0c96f11d217bc0c0820b114534be6978d349677206c59d4a6d81d629b269ac5290a8e150c2dc8a890b1a0cec13283ad1a6702d414b4d318b3a2c4c5444d2f971e14a461e858d0b722b1a696c33b0065347630c874f0e4e3474693c595061134762e783f30a0a233a688c33b16260eb2681c3b30a56340619d854699f72a24294888d19f300740188b1e99ef031c11d4c9381de04c2049c1bf0125278646688c11926278267ac347075930165cd8897180927864f088b899e72d84690822b19bd30ee0588c3a998b16542c64cbd827a33245568a9b84e6087a3eac7d5098528d61f583808f0f113c3c340938126014454d8a3498eb11dc239847e8127024c2a385e9182530f62948a890b2207744464b9b854a328a475c3a9151123a647484d911d52a6e54d85e903fe304a585c3251a1a173254dc09312b1288e4e784c290eb15343a9483f80060a7c3bc483d8ba22a6c2e5462d90a60fdc43a45ef907e136441e409381262c542b985ef0c8207fc5118c3c8bdf024c58a8053010e17bc63a862d06aa303c05781fb023122d66f78a45173518b656485ef18ea024c2938b1503f6270c3288a230ae6014c358835b0672143c45a45ef8126149c2b98053010e11dc5858355086a31d45118c0f015e03742e685d10b2a166c3168a450bda17bc6f288de98eb31d40494ca58c160aac2f64c7583fe2c52585c0930a4e) (ReplayFast.packedGroup 6 0xc3c1688bae8e6f2ebc39b8bbe8d2300840138f0101963c5c06483e31771196e2b085650bd9118e2318257005a087416784639752096c5d68bb104ae35e20f3c19f1b69079653e8a3308c62ef40f281e708b62eec0f18031003a0e045e08bab04c2020c78b80b507ca164c2728e0d15dd139627e83cf00ba0e6c4d4869113420fe4272865a94fb00c41c14a4b845634d2493cf0114f90dd61348bb0815709ac798400d87220f64006819f17622e8c055854b06e902ae1c883d901560dd678b814f1776112427e892706e902ae2a68ba905b21cba006c3911e2e0f640318261010602ac3968f411c62199479b8f1f149615345d48c1b0e5e2e9c160803b00ea00345d1844f1d522942525c08304c20f640318f171e823cdc39686650722292a78fc0631e2e3d0479b872d0cca0e442a58a4b94961cd278ec26104653c6e6f98ba89e3311745d14f1781aa3af2789c38115960ce4788cb5d176d3c3e1c48a409e17199403c4f09976e3c1e2c382429e0b034c75e4dd581a63752781c55f043d3c060d28bb0859f2ebc1678bb09dff0c6c5d8437386e62eca77ecdd5174d3b9e160821c9c871cb40038e429be7157c5df4215889a057c5dd400d84ce306c1118ee7174d002e005800d0429372e1398ec317512d467608aee8e872f0406380b3079e0f641ed83d517722ed45de8bb706f62c3429786a716a213a420347319746066c5d2854b176209a45d68609018e02fc05c8a3308e20dec3988ba703c200cc081826d8e862efa108c54b1776095c026805915de2e9c06a839b1be619947678211175609b45d482291b9508465d3854b046208445d48267175a0934116881e8423075412f822904211e0e18d87829daf111c2278ed69df7067c5d1814b1dbf3b7c5774ef985823bde53e8bae9deb3b045d34ef38abe06641c04eef815a3832776c2c105b228745d1450b87220e4c5dc850b17753bae1a089f69dcf08a45d782d517513ae65d782d51745378612d80d707de0fa45de8bb7010a0f2c031864b1d723c34516819f1bc13b7e3258bad01ae08b401d80750cda1b343328ec91db62f041f783e9177a2edc11f844f08922e8c76ec14f17753b6e5d6822d01ae0974140437186e20fe276cc31b175d3b5e0a08ba29d7308fc6f0844d1d713b5606a80748c970e441c78eb915dd13761398bb086e30e441ec873515520dd43258bb709ba0dc45de4d259a4a38325b1cb631c191b1613082330d8a1662769c265052e17ac12282bc9da30b3c5d74cbf810632fa765c22704562e9c5778ec79d861fa45dc4ec39d6e3af65778ebb82b62eba75ccbbb02c22eba75bc0d704c608ac71ec3910ed11cc611387309bc3052c5d14733897638f21b8c3cb1d6e1ccc7868371065a37845d94eb784ba0f2c2cc4de19bc212ec5d2819b1b6b2e8c0a68bae8c970cb45d9800f06562efc12e80d70796018c7a08a530dc21b0c2cc854b0a9a2ea43258ba715ca30b45d54b938a9a0cb41ec83768a9f15542a74b7b97262dec1c88db497270e241c68b9288b7116c22a85ec88c7117c2318e7a9d6b0f041db8bb69d67007c1c04eb181aa0e6c1fc8f4500e53aae6168c1b04a536862cd8da09d5300441b74ea7996a338c1148b649d4b233c2cf85ca8c6b05ac31a4e878c0e3a1a751c39107122dfa74fcac706b13a762588de08dd3105c3744aa385d22a8a74dc40d08fa10c2727cddd1c9e376274cc64115b1159e2ef85e90acd3a5e043808b04a102de05c80b706150d76015801906b93a5620f84c49d2702ec05c85af123216ca746c5df056d3a26045808d0ca139e61298e6b81ba0262412c825062d399e3b5878e9cc3072c2524e5f81de067c0984e1d8976387272ccf530509393676487189c9701b411f4e4981be391e1ee84029c8b096c1084e438cca01c2202c4fb080938e606a86b29c6f17dc5464e35934e1f9c4c44e2f966a1722392c0d70e49389e297858c95ab0bac56a4b179bb20c541188b1695f721f457d4e23843a079415b4e1f88ae21f270cc27319d9385e258863281f303e40194e138bda15c473d8e128d9f00743674e1384e60b5c10e4e0b854e0ada695c1ff196d33161cb8d2a85f70bec0194b3587de2cd23d7c5f7198a1ebc4c04e09883e33d2662c20b188130361278c0c8c3b18ac30e46af8bea135c72446a78a5e33120f8c6af0d4e07c2700c4d1088937fe2cd8a24970f022c1388b86995f1774657476987b21da26fbc3df0709198e3318dd885a716bc16985b09bab00ec6ea4df3807601ca6f6c22b0c3d024601b80909bd703cc0984de581e605c20f4c1e9047537861f38d04867f0cfc1ae4dd78aa617b26eac22d00e1374e226848c9b9f00dc0394dcd816203142014bf187ba2fc2392c25d1d361c92615c3cf1855372e0e982109b93149c2ba85429b8f078c136821c9b87038c133829c9b7f0f941a0867c9b7b0a1c161c2a505ce015415c4013801e004c1614db984d628ec7034db384ea088a280c4d70a01125e31e84969b6329140198113057130be206847d185d04a617482a5025232f21a4c5e70982130c1a489ce9b5f0f9c1d647238bd6177c23744e789ce05c434d87229b4314bc2b44d9d962616742c54d9b85ce39d26c8c2e70829361602c81b4997b0ba465e47db88fa1f6c30c4d7d834205e26bcc1a51d8535ce73d82208c4f38ec313863b080d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b60878bbb01d23c141f1806d00f22eac33286bb01fa2ea413a80aa821f03a42db83e30d1501e675d8aef07c601e41cc8393176629cc5da40fd9e022ec413b831d149901b675d8aef01d216dc1f18f01011609c45c382c500d6000c5d18bb502be2eec226807900da08fc5db85ad0b0e152c5f8837281573c0403485591aae30245d58ae5174d02a619c8514814b112476e407b82be2eba03ac6bb0b2a3c04139807b175601d45da855f1a162e9c5728bad043e00a40f2817d177101ee2ca839f185a28943ee407584e60cc403186ed1d921aec1ea80850e7e01d47828ae50e5a2e9c6048e8b0a960b641bb8ba3033630a203ac3d50dda1cfc2538701175a01d42a5859880eb3b840058f010e5e379c7768ba4804b03ac05540218e6e2ec2009c00b00520064015808d176e2efc1e88bb50aae343a007c2cd175d002e0178075176a00945d2800b078e0f5c1e880131779002e01080271e02002c5de80fd014a2f041f780c9168a02a407e800b177a003c03a8bb51d76192c577807b02033cdc337807880f701d45da864b014a2f040058bbd00f60fbc0128ba5005e08fc009c013176d02a60528bc102022ea40058bbd0042009c75d8b3515de08ac5d640a581fa002c5de8021004a2e940528bad01522ee403d81011752118c03a8bb50a9a192c3cf86fb01ff1c6c2cc40a580ea2ed40808ba900162ef407e8021004e3aec0528aef1d6e2ee207ec07b02022ea403a8bb501fe03f45e0854d176209a41378bad17563b2c6e58cab17721adc79b8bf517262edc6fa8bb281ff03fc0128ba500162ef425d8bb7094e01ec0808ba900ea2ed42a6873c80f701d45da807b174608545d740ed87ce387202fc3e7002712ec1d6400f8042009c78080cb1e2e03241f08bb8801700b40058ba9176209cc773800b17522ec4139807b1746067c03a8bb5089e00945d281050206118c076802d1466294434b8f3700263cbc0418085001e2eac5db83770a961f74112858905b617b2009c02d021e152c10f400b801604cc5d8400b80262eb403a8bb500be2f042a6837500f62e8c0cf844f08c603b4087800b1e5d04ce0098bad06ea3c0477c405f80262eb403d8ba3033e01d45da844f08c603b413586910d6a00b404180851e122eaa009c07b1746067c03a8bb5089e118c0768f0500262f0435a802d00bd004e782807b1746067c03a8bb5089e118c2a68ecb0025017e041808517562edc1388f06802729dc0098376804b04cc0128bc100f62e8c0cd808100ea2ed423180ed0042009c780826b0d22017c06480eb17720f2c5d787870caa2ef416087831761017e0128bc100f62e8c0cd808100ea2ed402f8463078e0fa41f783e31e822edc5de8bb91e6e0cc4227864b06dd04ce09a8bb1058204cc1684135826601d45da8021004e3c0409a83c707962d140644135975a3c140128bc100f62e8c0cd808100ea2ed423180ed1e5e111c227844d177a2eec1f78788826703fc012c101175201ec5d1819b010201d45da84630a9a0f640128133175a29f4577826d176104ce1ba80259e0204cc0128f05175a3bdc5d8402580ea2ed41ec8101175201ec5d1819b0102017c2318a531d5a04d45d68ecb14fa00947218aee826b2ebc5d88927026701d45da83d902022ea42a6807b1746066c040846301da0b0432a810f80ea2ed403d8ba301da00840138f0101963c5c0648bb907c20f745de8135176d04060168bb104e63b4410e407580f62e8c0178a3300ea067c0cd8bbd174a0fac0804075841e2ea42318133021e152c75d8aef176209b403a82c105a33c04187426d84d209bc5d68bab1e0a08ac65f420f9be6043a099cebd0266043c5df855f0aae2ea45e0822b079e2ec45d68737177104ce05180a7078e043c2a5807b1746118c076802f06fe111c0988e310c3e3c6a087c02f070201ec5d1846301da0f1c1f583e507be2ef45db8bb9033e021478b86b5005e111c1c1407580ea0fac5de807b17460f1c0cf83df17723c5c076846307ca2edc042865480eb006c03a8bb9021e37e4577410f821e2eb4782802f0702152c1bf8463026638c46f68f1a80eb3aec5778075021e2eb203ac02f06fe09b45de84571776118c09986951c623ab41cd866b00ea083c5d4426d9e2e00bc1c0854b06fe108c223807b1746118c0768a33033e0f34797808100162e945d481030cb501d678286b3176635a45df4007800e01d2107c22b1496001e003820e826701ec5d180ed088e04ca087c3750042009c78086708203040c082826c80f70b4403d80ff978203f613b8bb080f70b4403d8375175901ee03d8ba9005a03fc0808a33177e2ebc16a82210aba375a03dc2d10166006c07e822b1d962bbc03d8bb481fb3c143cc82d1018e03f45d28081005e19f45de83db13422bbc53e8bb5021e152c1c0410f9e0a02cc0878ef494fb3c142a6810f1d8e2e9a4d0c79900c203f45d2808108c6294c75689a1176a390c01249a185a2031c017813906fd19f6017867d079e0f645dc8bb508ca27da33ec0611e0a1e6416880fd174a020408080ff08c600bc5298ead1762031c1378bab03ae009433e8bb48f330b4406380b301fa2e9408080ff08c600bc0108027014206745de8bb10eaa3aec3cc827317822bbc5d68ba9045619f45da87691d6e142c4ed8bb88cfb28cc2328bbf1c5a19f2168cbb11e02) (q (ReplayFast.packedGroup 6 0x2ed2005c00b1756001c5da806b1e0200845758bb080433aec577805d001a3c140048ba904b6001c5da83e5176e08ac1f58bbd17d61b1c142831100162eac7808a951761002e0078bb90016001c5da800d00122ea412d8ebb15de08ac782805d1e02020c65f8a2d0a96297c0098bb3067234341c08bc1018e1c941888a391761004e01e83971da9003e0038bb51466380c52a400b800e2ed40058bb9001e004c5e083d501f9002e0058bbd1762001c5da806b079e0f245e08bb7011a1d52009cf01000e2ed4035800f17820f545db8ee3078e2ec4575874310f9003e0058bbd1762001c5da806b00261d52005cbb1000e2ed40358f01079a0f6c1e98bb917822edc13b8ee2800f003c75d8aef001a00245d4822b04b6001c5dc800b1e0a17fc1c9807b1775002e2a6800a801f0f5c5de800717720f8475d8aef001e142c200400f800e2ee400680091752096c75d8aef04563c143b4800b80da2f02003c363001a00245d4825b1d762bbc1158f051e023adc003839107962f042ff854b177e00845d5808b04e203240338ba300161d94007400b80162ec2010c00917523aec577800d0456096c1e58f05072217fc5df854b1d6e2f041b1800703ae2ec413b802100162e8c1a78089011a2e945db8331021e1afc382823502da0e8a005c00b1e0228cc0cd819f174a2ef432985b50c660634259817a804300245d4808307963aec5778391001a096c1158f05001f01747a8400989ba01a40068ebb15de3c040048bb91dc62edc0108bb500f2003a010c009177201a478083df019200ac5df855f0649003e0048bb900d23c041cf800f177a0f846ab80c900da163c3c2400f80122ee40068ebb15de003c1c9806d17762f04136825d06620f440428f051d762bbc02e800b1e0228b478680210e7604041bb402184ba3c1475d8aef00ba29ac332854b18123bf2007c009177200347828bbf00da2f0412e8ebb15de2ec403a8f0a80132efc0068ebb15de003c5da80210a9615645e0825d0076002403cc22d174e2ebc7478bb080133c1475d8aef041e002439a86fb0d9a0a0201dc3cb1d762bbc1c88f050cca19bc764870b06e100860078bb5001a09ec75d8aef1e0230245d3803b045a083c33686cd1db6087c0be8cb0801f157c09a855f1e020fb4658400d975a2efc006800f1752157c099400f801e2ee45d6800d00d63c040ca8021079e0f245e08bb704d602340644021975e2eb45df802117820bcc10a4021975a078c0108bab04be003c5dc8f171d762bbc02e807900422eac0eb8baf175a078c5df80a717620c6c10a86c5178106560108bab04be3aec5778baf001e2ee478b8bad001a078c02e83c707d60fb45de8bc100f205340cf8ba280f3020c7a086e10b31008675d8aef00422ebc1148ba7175a3bfc1044021801e2ee478b8bad001a01ac0f18f01175e01e41978021078e0fac1f283ed174e2ef45db8bc1010a344c1318ead032901e65d7800f17723c5c5d6800d00d6078c5df8f011756020c12f8cab1d5a0dd403c80c9078e0fac5de8195829a339c5d14079811a1e042a885570b261e12010c00f17722eb4006806b177e3c0419785c707ca3c42007cbad177e1e74006c021001e2ed45df8ebb15de3c045dc800d176e01e45d5808b14f22ea40f282250b722f045ae8263059a171c1148ba680f30794118800d176e2ed475d8aef17720e440078bbf1e0209645d4819500f229e42c987c684b3078c75d8aef15521bd478a8bbf03ae085478e8bc0801b00340f28375053908967808b8b065d00360078f01011a29e45d48bb5175e3bfc5df85b917822ee42e18a330c663aec5778263059a08a45d38209175600345de83cb1e2e078c74e8753176508261328d70801f2ed40f18bbf1d762bbc51980c7078e082411281e5042a0da414e8bc117720b3c5d481951d5609642ae857305a22edc1f38bbd001a2eac769800f0bd90b4675d8aef07223c5c7808aa91e1a1c241fc83b709f62ecc1ac84d1039d0b3e1e38ebb15de098c1668229174e09145d581d70d890b3675d8aef1e2e38f212ccdc70d72094a112c1e513c108260638bbf146618cc2e1829d04122eba107c3911da9078e0f18ba9177e079410a8bc10a9a2ed41078bbf03ca08545e081e3175215345da854b15962edc1ea808500d6098c75d8aef00ba3c0478b822504ca0cbc14b83eb048a2ef45d38229007609645dd8ee904db067c0a78ba284b30e6c27e83371da9089678b8bbf03ca08545e081e3175215345da854b15962edc1ea808504c63aec5778bab03ae3ad45d98339070628d45de858f1e3a13943618bbb19ce3c6210ac5b915b9083e3ce8bb883e708a40e9803b1daa07cc355866c83cb3b645d841e38a9604ca0ccce7b043d040675c8ed6814b38340cc8eb2800f2ed45d48007174e078c7618bc0800f096c0318f17078e02d40058f011d862f041f483ef176e2ef404283310c960294529872d145a3ab43328f0d06de3b5c160800716a102960cf8ba31d7602945778101047d078e13d8de11dbd05f613d8bc107d22edc1f78bbd0c960cc404280631e2e0f1c0058f0103b6078c5d38bab04b23bec5168f0d06de3b5c2278eb8826b07947814133859e1cba087c22b1e0a28a207ecacb176d02ae294854680db00845d68bbf175e0f8c7808ebb01d22bbc036822b175201e613a85591961) (ReplayFast.packedGroup 6 0x44200ac2b9057e1acc73a82a100161bdc64480671822353404b81fd1d16291466e832b00de0054069811182962d7a037c00b182200fc5ed86751635005603080f101021adc5ed82491a12075c32280150cce01bc365810b02222d7a35bc0f1030a28aa04bc6b3057e304400586f7191203c404b8bdb007e061435b46bb81b62c6a359c00b0d66036c58d82be8d6f033c51546b38d66347c7628d4c8d672f6c608800b0d6606146448d7d02060ae2359c0cf182200fc62f80ef1455025e00580510cea025a355ce75060d002e065800a8ceb02cc0588e75061e3532088c18301b1032e0708ec1057d002e5af80cb182200e415c82a9057e077c73a818300ce0a840058ae30316053c2238bdb1aee1acc2fc86650cce3b2475781111ab6361402c826d0d6e35ba065cc1116be00e415f8e750306317c07781bf021601bc33586ab19ba1b2c6a686751a3d002e73a82a100ce304464480f1010200e402e82b905520afc0ef818302161a1435d80cb019a034c5ed8d1f00a2092c0058b8f00663374684832b0f551aee608803903063224078810b00de19ac73a82a105720afc03986b3029e35da359c3990d6601646ad46b7847e3592359c393073235941368d5a8d573a2c6a646a98892112c63346a38b7234e234ac23903d91a4612c857086d70dac638468b8eea314463841878d46061a344c0e11d810b0e26c82c28ca71c8438f86df0ec2194a33ec00316fa1e5a134c30b04d22c12083c5e90bce04fc083467b946a1f5a2d3c5a714490b0e0b582c28ce301e413983f88cdb016429f8a1e8cb3033433d465399460bfa236c41f08da12fa325c4d5153111b620f8ad10dee11b227fc5df0bca17ac612426584ca130a229c10302fd048e24a887d173217a42c58123093e1254250847706c613fc229847709b22a62209c5f50826135c52c445393d6135c20985fb08a61c5c55e44ff941211dc1b189df0bea104c2708a588247192c24a837f10fa0fac27184a108ee048c54c89a4824712541bf887d07d6138c1c1849f024613fc6ff89ee89ff138c4f64123892a21f41bf83eb0942192c1c181231bfe194c23b86190e9e1c9c27f465389c627fa091c87d1732048c43e837f07d6138c4fe464b892a0dfc43e83eb09c62e6424f83b9024717a42c54115822a048c01941f181d207c21b9c4cd06e50d3e31f834e8c3f0f2c78745ff81c62d8a19ececd067917e60668dce8b8f0a4412745ad88923452271c4c9151d08260c48208835306a475041c3834a03a4271877d03e23b1455a8087170e09440e1459f81be293a2c4ce770bf106c615681b08adf180c3fc455d8c5629b2285c52b1789137619c83430889118e268843908c62da458c84dd16d6113c4c7838916de2dcc4b780e907fe073c2e2867889bb38145b684e5076e2dba231c43908c6305c26e838d072e30642728c1c88c7134421c850b0856118a272c3df0639118e6a38bd308c632140d0817b005e139405a80e9075a35341db8d4a8a17036c272cd4709ba0e341cb8d4914aa353226ec98f09b62672259cafd1925118e0ce8462895b162c2c883ed0ecd127606d8a4e88c733f4344864c86db036c1b6445f80aa39b2204c19b1bd50fe62ee865880db01b45bd8393071e0e2c5bc406d80da0fe41cc839517050fe66d5839b16e901b60368dac879f1fc46b241e78bb617a42f081e685b718fc16d403b824a00ea1d1c40916050dde3018a311a6e32dc13a874a86eb17ec18a8d890c710dce24e844086e334cc56d434f8c0639420f8c3e3001901b60368dc080eb190c03a4041844e074c02081f0867f0ba46d881211ce90cde71785d0863b147441942e18af2150a0ccc2e105c609cc0cc431b8c760b3a173c2eb08290b6e17a82b70bbe188a16cc2a518090b560948d9085a311e449942cf89361ea2166c48116050b2e2de8632859315646d942c39cee0a163ae82818db61c7425682fe84db01ac59b426582f205fc0d684be84b72de41dd8b7684b302541bf423590aa0d44425422980ae2762112c0db0139028e37a866706de028c0394111885a0442108c0f1039903ee07d8ae0841f2a444ac420981ee05fa0f3c095070507960ff80218042078e56082bc832b29140e885ec831b15c42ca856e82fb16440b6c3e91a0904d632182910ba104ce2cf82ca821f0b0c6c84101854a0ba409082ba81fb0a941748aa0814f0ba420a4089854a0ba46644083854a3644173832918460b7a03dc08d07ce2f2203cc5dd0bd60b8203ac291065101b65bd8397170900f6544833f0b1500ee24a8aa480430d541ab843d15d9004e164844b1cd1003e0fe812b0579003613b8bd08017099c35c8d9b052d001e5d88007063a2eba003cbb1000e02cc780830a801314340764007800e2ed4005800907d6079c5de4009800e2ed475d8aef001a00245d4822b17623c04035800f17722bac5d58021002619947678cab0a9636fc3608f10802700840078bb9000e2ed475d8aef001a00245d4822b0026296c5d94021801e2ee40038bb500d63aec577800d00122ea41158f051e022ec45758bab0042152c6558ecf0cca00ec22e86a9177500ee75d8aef001a00245d4822b001e2ee47808007176a01ac5d88aeb175600842a58cab1d9e19940098bb300162e8c0cd819f174a2ef4044845f08ae032410887308043003c5dc80071e26))) (q (q (ReplayFast.packedGroup 6 0xbe414d80bf15f20ad43f042f9824a1b243bb81ce856b31d4033806907f2000c3be8b9b0fb61ee205fc0030f8602fc001879700ce01940b1812505362be42fb87b1056a1974169c2d31696135433e42b584f6000c15a81ff0f1502fe001829b15f21e5c2fb84770c261d146f180bf093e125458387ff0f7102fe14d8af900061e5c2fb84770c261d1c38787e1017e39043dc40bf85362be400187970bee1ec423b86130ea21bac3a78727017e02f4034806509322c1c1868e830a0a1ed45ab8cd51d6e0c62177c313039d0b4e169848909061f42169c7b908fa1eda14dcccd017e02f414d830d163a0b4c2bb800300d21f1456f877885a7000c3e442b580d2019441f429b817e02f41868d528513133429142718d9631aa071c125070d032e0f488d4815b09c43fb8e57055217ac065812515660bcc056844500b200cc20d8656815b038c13880ad024a395c2f585df0bd217940658ab3099210e42a08205003e23540f483ad07d2031c11d858c82ff0bbc5cb8d2d1b89038e1388e570bd604941798ab302fe038c222417f80b214fc32b40e385e604940718e751cae3b140658271142a17ac36485e90c62071c0dc830f018e09dc200858d1cfd038e0568495024a395c2f586c901c6177c17c82a905e6032c559829b00960a246c284451c0213240bf814f099213bc2648d51190a118c27084d902d6205a144c0cb024a0bcc73a8ab31cae17ac2ef82f9053623bc3fb82a90bd20a2415a85810afa16e42b842b58a7e0d2c6f7429b8cf20ca422286430a7e1602144c0ad092a049472b85eb0d920aa41798ab3024613740df84c90cf205fc277804b029e352c6428d510952118a138c7f71cae177c17c82a90196049455982f303fa07fc019827109ba0d04268829b00ea1604144429b8bd22acc76281c703722c6c256832b04a10a261798d5284e3395c2f581250fee2acc17981ff0bbe0be42f485e5053609c418f8d5284e30bcc72b85eb0bca177c2f482f90fee049455981ff053609c43f982a9019607f40e382890cf21b346c2858b141d0a2601985e90512162c2c683a519310a263f98a0e84e3071c138812505e639d45598e570bd617942ef85e905f202b43fb81ff053611dc3648ec1051206e4187428985761bf42ef807505a60ad41f783e914ba138c62c88810c3217c43a7872710e61cac28284d9134509c609287f701962acc0fe82f301660a2413883a304a21b340df8a4e857717a42ef85e50bd615b46108566853716042be8075038e0a6c70940ad824a0bcc73a8ab306c60aec05682a11d82058a1b1c0650e910aee0928ab31cae17ac221805908820bcc72d82a90d92177c17c8e7501963614019835505760d8a209c0590cad0e8e063826b0c8907a62c5859104e207a21b1c0590bd208142c083630b1629742c886450cf209bc79543639aa60cac18f849d04a10cae13784fe857701641028075057606e441982d7818e0c3a15dc49d0655038e0e58e570bd6049416b84450992110c24a847701c60bcc3d685df05f20aa40658ab30746080c69f82bb1136224444785f50c261d1c38e85e90bd6104c2558363073e0d2a1d1ce570bd6049416b84450992110c24a847701c6177c17c83a307e624ec49886af12590e8e1798e570bd6049416b84450992110c24a847701c6177c17c893b0ac2248449184d70745158609283f700150bbe2eb8ea317110b5e0928e570bbe0be455982d703fe0bbc49d432b852204d43f582510b4615f2177c12515660b5c0ff892501c60bcc0928ab31cea0b5c0ff848b11c617dc309874f0e4e059a16bc125156601643d68e570552032c16b82bb8066000c15d42d786aa225215dc7a500650a6e2d0800c81c7032c07181251566395c1548b070f5a016401983551269038e17988931a7e24d2065c2a71cad02960ad80e3014a0394065821d80923832065c15b0195029605285630b9a17fc07cc6890829038e10e821b01f2038c6e1829b1c1a0064024815d02b6019415d81b9051d0aee05286ed06fa0bbc0a5831f039601e4221847f1b5103e62b1832b11a2087416b821902b615842b2868901f20aea195c21d0d120cac1bf80b50e1304047064705894a1bd623f8d7e865703f410e40f980923bbc07c421d814a056c195821d04e6354a195c0a50dda056c382837f0ac617fc37a86b10aca39ec20f8e0506551c1606380b51a491bee1f28e0910f91bd646881d08ddb0134370c0e11c1912e625c83e719e91b7e30684710fae178c2f582fa8d9b376c22242fb8f7e0bea365c6cb089e112c6ca46cb9b2e11346d346c78c161b02361c11508851b061528f48884f051464f4353885a01141a94119811a046419f44258c5617b42138425006504661a381188d6f0534237425f87fa173a0ebc1d704be08ca052cef30abe00c405280b3043d1ace7108c528cf7112c204467583561bca324c0b11805191633c81c700190cae6ba8bdf077a357a124cacb0b1d077e33d8e208223122424388ae81f3019402480f8812f107c237406f8bb61632030c87d0ae1005601f80cf0d6d002e608800b0d661bdc64480f100ce39d415f82b90542077c15480151a3e24dc5c786b917b6342466e803f030a075c030806f012e2d7c088832b006601646ad832d1aca068c0a0845d039a35da088c0f10102192204bc2bf002a012c68f406f819a) (ReplayFast.packedGroup 6 0x1c9419d84c283c72ba428084d083af0efc0eb841b13021d1c3878887122e11140ff872111fa241c0f188f68837075c48683bf110e111447e84870c321d3c393816711ed0efe0eb8910841f075c48b81d70c22008c48841d79c6e075c45241e38912078a0ebce3703ae25dc10781ff088a25841df8969093219d44b6897f162a254c4bd84890be6197c0f143bf8bee11f454e841a841f25dc0eb85f712e207fc2228961090e184c3a3870f041e2adc2f482a70a8e25fc3818a4f0c2d075e0e081d7077e17dc30a87470ea21bac36d861103fe2c5c011894083af280c2198e5d088e17dc30a87450da21d1c36d89d1090e24e415187751bb23104627856b03ad10ce37984330bee18543a3870f0e62277c23e841a8e630efc24385f70c2a1d4437587470e1e1b6c0ff841b162e24ba379c5f70c2a1d146f18433088a27343ff89c6886717dc30a87451bc627943ff8a02877f25fc308802312ed083e08481210226083c21941e3877e05bc084834d03c51b2e37986ca8ceb131c27486748e53184423f4445824a079220dc1ff0e52390214dc41b05360d5c222472b8d621a6412a47299d360d3408487290a8d083e1a6820e8e5317a455b41e583ca1dcc0ff84e7156e106c1ab84628e4b106451185a88e4318ac2638a9e8e3f118c15b471b83f6304a38bc25315ea0952389c35508c51c2e1158d168e0702cc14984ff89fe093a2fdc31504f6333a240c7730a8617a4573848089cf322c10785470bd2003a0efc52703bd097e320825e8123033404843ab84aa0eac12940138bf6004a0bec17d0b19122e0ce84e686ef15d41bb439d854a32f2088c111194d07963b981e4841f1dcc10741818302049a088c39d0222122c45e45378bba14da37fcd9916e60e346c746f78c1217a437b84628bff03dc1d780c5159e17fa21bc5ed144e10dc5f046f786f615c236fc1250579197632e85c68d9b044c15e45a393ba168a33ac41f15a212fc37b8b0d08e506ae33a81ab0d972b3c15c4127856e0afc093846280d701ac15e46c980d6118c15c46c38272077a357c65d049d01be308806e8d23037c58d424990e220d4400824910d10a36321832903720a3210fcc2d043d19f610c82de8cf30bb433c421f843e099c1274679822a1b2208fc5490a86047c2f48057156d16762ce8d048cbb2c6c128433f8e5221820f8c1fb067d04d63f9813503e201d20efc52b03bd192e05a80c5039d1916018801f040917fe2d483e701ed09960f5858e81ef1064264826501ee130a2ebc62b083217b219ec3b50679168e4e289ca8acb18c42e5447583660322166c42109c50a1603789b4849325cc26c816b050901be2d180ad0b4601bc0e58e3480df23cc2d182cd136618643a387451bc6249415187b31d06313c26a812d0bae1b6c6ec82310eea16544d385650ffe264c4d8841f0d4e01bc12484748baf18643a386db0eea159431584c71509168e19a894e8ad73a4420442cd837e0b340e08335129a334472e8948859b23cc0e08989129e0b343f645679b8e15aa2b2c80d133d0d2e1ac834a80c30184512456385d2049473a45618166384214ec29d0ac20eec1db8bd48ac335641e08bd880cf019c3f783b707822bda14ecbdb1ade0ef46ad40dd81ba0a72209c2af082514de2f385eb0d21000e00186de884b000c21242fb80060bea08cc003023114ce00186c28a0b000c32240ad800602b222fc00308bd0456001811483e3000c0f8433f80060cfa19bc003066d079600181e4841f000c107407b800601ea07dc00301f51406001853289c7000c61a4021800600820cac003032904ce001813289bb000c77144d780063612012c00300490036001800c89a3000c65244ad80062a42147c003051d12ae0018db08907000c64e448180061d320dac00303690606001818085b3000c16c446380062912222c00315d90aae00182aa8873000c64c432f80060cba218c00315d5102e001875a8747000c531438780062a1a1b1c0030ea90a36001828c8633000c712431380061d0217cc0031bdd0bbe0018df08193000c0644033800600ca176c0031bb50b363f389a684b714bc4a3420d805a309a04fc09f190e014405541739c2e2a22086c57f158d038e0018536815f39bc282406b8006049c37f406981ce1f92033c25b15e5000e00182ef015e3954001820d1a3a2c1a032c1ff1891000e0b98af905de038c057806700ca2c1c0018447021a129416687e10e8e1034387843102120bcc0b140039a5e038c057806b00d2019c001870305f21e5c17683f90c962aba17ccb070e0602bc1798ddd0e8a1b443a3870f0bee1f8417c84310816175432585f7000601ac03384750c121f14186c20b058d0be63f0810919f6135417c82b881c70c34697849501c50c361778447160e12040018d0115310a6e14d82bc85f301ac033871285df072c05742d3898e2a9a15ac4a707590a6e2f58444815f02bc17480af00060a6c17b87cc8537313400187970bee1ec430a87470ea21b6c375829b162e1e9214dc00303fe1f0a05fc6cb18d902f60508072815f316c057829b15f2000c3d887970fda11dc16940af817e0d3414d8af9000602f43cb812506c611dc24f84951bba2c1c3dc80af0e9e106439385010f7502f605f834d00d2019c1fc80af093e2b5a057c0bd015e0bba05fc0bd015e01a403380bf07f2)) (q (ReplayFast.packedGroup 6 0x134c54942958c2e09b20d5c003052a0bcc006896f077210044ed83dd015a134c3658e948007190c179800d065202b40d58d911b36043c1528089027a183418181570822000c74b82d5170236f20d5c64305e60ca40d2830f05ae09dc41985ce802b00540d540038c1a0b8c0ed800301f6342c04a865b161508f611e843307320e6c694443396a60e545a7423d847a2d52218cab703fe17a42a1441397c20af21dcca6f07fd0ea62878a3d06550e962ec889686bf18a429782cd8c6e0b34019434f8afa0ffc0bf806f13810d1e314852f0dd10cae195834707320e545cb434796fe0e6c6db429b80420a6a19fc3f710e50cbe0378852801b06fc006432b9b7637441cb8b9c801b02b400643238b3637fc2b386a684b7166c12d431387fe0f3a014c87d00510b266e382c91a710c4631a89a4836706cc59f424982fe26f20f7c4630ad507761e78284826b1e6c243409387822f7a03ac0ab036a1942014cbc30b25005600a8b47073233ba00ac39b072a2d02006c00d002a054c55940158d12003600680750626003403a8249022604841798015038e06e409a8093026600a4744820481270bd404585ab01c607ba03ac2f3002a00343218ab900ea240455985e9054e048473384ab038e072c0dc81330b160ea4269407580ea0bcc32181c7039606e4730831100aa044c0ee8329012615f4744853b026616346ce84308127166c0498dfe83bb0bcc14885b905ea022c0ee85ab065e12ac1d28a8880eb01d40e582f30c86071c0dc832b02ae188c2ed8c550645024e049851e8657398c73385e9064704cc2c5858d01262e3c28f400d801a0bcc55983230cbe0c8c0068ab30242240415382a9002a16042bf8e89015606d454485a70b4a071c0dc80c88647003403ac075156506ce66c839119b9003600681b30c350bd62c6858f011a038a0d9c2f509a10036179800d1cc2160429f820303fe07ec00a8e890afe0c8c31481b9039612ac188847f02120acc379832b0ee233cc1ff81b2865718a43288d39068e153a006c323002a0bd431f8329034a003473886230bb6180c16b830f0cee09bc2c6400d8c7e0c8c17a8329002a18a40068e8903f607fc29d8a151a8a16342c883e90a09003619180150af614bc31f82f50652071c0ab8d9b05ae10e40064323802a039c5c7832b06461602195c1ff067d0c8e073832303720cac0ab834f0e0615ec19fca7b1a710cae6cd8e630d7217a41958a7b1a72164c57d857a865707fc52e858d0af602342d2828e836701b40d9423d998a350200ac2f3047a0052189c2f3056e09242ef84f10cbd005621980150626092617982b90bbe13c4124431385e600540e3815703721a8432c41358ed604d216dc86f067e215a00ac2f3002a08f63448618835706ac5a4401585e610cc321801505b6364415b82bf0bd617942ef8109047a072c194847f094a38641958cf30b8e20b441188210bea1db216dc01505e6072c25281b905b60c4673a84fe85b701542198015047a0bcc0e584a508fe1d5c3218329038e0b6c18980770d0e33cc42782f3062224f467985b708f50c4e159811300aa190c17981c70652072c3b581ff03ee1cc4189857d0b422c4c298856f0fd61cd42b842db83b609cc54d82430ae61974102423d802a0bcc11e82499cea072c25281b909fd08f600a82f303960c7c0ab847f1a9d06ce4248847185e214a0d5ccf1072e33fa03bc53f06bd00561798015057e01d60ab82da802b10cc2bc8075116210cc2bb857900ea0bcc0e584790e76190c19487050cae007c1c1805117ee19d473184130bd608f41c4864305e60ca40d58b110366131400a80770e4a08ac3934077849220ba00ac71100ee06cc26283b900291c4663d8c79071a2ca2382c10900aa055c1438cf310b2218c388887080eb10cc38280748e7710cc2bc857705e60a442e2873b1cc6195c209801f07060e24458473b88660a442bc857700aa08141af8031070622c42e2815700d91cde115806686970ef466d40759ca6177c73185db0bba0bcc32185790aee072c148876b00ea0c4c0e3873116261cd43f58bc306951cd62ed85dd14aa0d2a398c291087310e435740159802334c63f801517951c9e5808b2b002a2bc2392cd1b1a320e345a6470585e610cc1488075038e055c731832b0cb910ce21988dc89ff2f340b1443385e610cc3818725039613fc2c0870489ff240415385df0bca0bcc27f8d3e8e4b10cc38181ff0b02186a381c2f305b6386c1a781ff0af510ce2198e6086bf28bc1af46f585e60f3a1dcc4a907711bce15981130add19d635c8e8b065113fe4f88053149e39ac20880b309fd197e0e581570de919660e586f48c37072c252847f05e635fa30cc153057d15be2ad8259812a38a412c403789ae0cec0fd835e801b3a2c32b878f003e0b5c006856e800f00e401b80068c2f015c02c82be8bb317645d043cf9af62d941cb8d5e87130f3c1c48da316bd17de2fb8b5f071e2d6a2fbc3930f4117ce5b28d7b072235aa2b5c1150571121e2438d5c88f736045b08d2119be2f7413180d31cb219621c4cc7d07122d6216bc0c71e5506ce0d982d70c3511e60568e55039611ec4cb898b08f226a223dc56b0fea11ec4ef456b8fbe2732268cd9f1c35130e0ab82b8890f2d841c68d668867128c179815707fe002c5f78a06883718ac6b643bf8832) (ReplayFast.packedGroup 6 0x21f412d402983ae17c411080290c2a1d44375857d060e038c65d8ceb044e0c541bc40e38afa366467583090a9a21da030c003002e04ac15482a70bd2177c2f285eb03ae02ac54582c903d2038c693806081c704340eb83090506165426a8d3901ee0bbc1d380b3018605e42608631098e038a0f5c95b195904ae19f80ad03ad005e366801680eb067c2594017802e01d446c8b1511c101d636f82bd002e0484280890103ae042409080750be222fc124832e80eb18a40558a8b0592264421b8075036a15542d381ea81ef34e4544823b018e3412071c4010839005e07b88d5057a183c00b80e301ee235c46c85f102120b4c19e40f78c1e005c15e80e3116a04841dc40e38c5604ac2eb80e301ed046e44588a90576226a00bc901002e0af430786df11ae04840f6862901c6046a00bc901057a183c092801703ae237a00bc629002d046e2f68429041a2c8c08d40178a52005a036c3a50b6e01b210bc0b9042e0d3a1dcc4ad08490d263188348872b3a2417c80aa86fb1254555437991da082c4ba434f822604840194347854e1c6a0f7c2210dfa382a007c00f056e07dc0f7433f9d120a3c055433d917e168c197c6130e8e1c3c74d88c281d703ac20042ef971a22d411d416f85de39040b7881486531c04352431382d61a2a00bc0170a8d07760ee89b481ef17fc59180f6861f08e411a43038b1a163c29a83ac81eb00cc07d80f508dd0bbe4038e4f10110b561aa8114802f289c00b4249849222c2161cd0704bd07b60eb88d880eb14a40f6807485770c5c41286e50b2a1b6c6038d3885672b2c523858a85232f0c6fb85c8851b13742c741279596049c126c0310499043e148828d021d0a466c38b6907263632147c3570e250a361cc838b16d5099658482651b160e3c6c3426587160e546c9424d8a6a046a120c5870481092646c8489117d08d673c824e83bb0d444e941c789d211b20dfc4a1088218c431141b9898a2c445b383ae8357038c2cd8cb2831b281426d89e6804b167c6e6802504a905fe6d28b7107223652093c3811a1a2b2c0638264823722342c5410f96e20e346ca4029870a33dc01440e7833e3232045c7d50981000e1798002810f1ac415f82550092383a001c0030d1218640014065824e07dc0fe86c8800706fc0014037948e143a001c1cb05e60e84001400d867a0742005c53f0af9000e0068e55001a002c6c88129001a0bcc00183ff001636446cd810f006e0194152860d012a022408981db0cb600cc20f8455010e157c1d440878f9e1e9c3b787c105861ef2032c2a50c1a025420b8ca90236078422f850b1a1e0d742c083470cb62ccc22e832b0f8d00de0058d91001a04a4006800b0c1a0a940878d9b1b22000c1ff8c31015a0224089841103b600cc01b817f0f9500de00582a5001a30c40878d9105e6000c6cd808903b6044c019860d015a10441ff85811d120e243e3400b801a3954005800305e602b4073857f0e5e021c15f82b90fee2e3c154803715960a5403281ff0ca2071c2bf831280cb0bcc3fb82b9057e003403281fd0372118a01bcb8f0e5e15fc045820303fe06ac01b8651031a071e40f89b7190223da043c00b01ce000c2bf80ad07fe0bcc006808700aa0acc0e38acb0226077461b8bf300ca12b422d8e0707522a244de41dd801a07dc687802b03730de40dc828e838f0154089808b03fe2fcc70381c7006e2a240c689bc838f022c0d5c57f07fe2a0c124408b86b20d3a043c57f07fe0bcc15b80870fee17a4045854510a2185c13685f281cf002c00182f3001a18240d582bf05721ae42f481c70ad20aec1f6826b01ce06e40648a570b5d071e17982bf0572003435c8581040607fc61b86f7038e29ea0d5c00b000600340d5852703ba015415981fb03fe30dc16641dd801a0bcc15b81ab015a04840ee837b17c2118c69f878e83bb00341798609056e17ac14641ab815a000c2c0828506b2000c1ff86f4810f0adc75382a711dd01965f986450701002e00183ff05e6019415f80870afe1bf462c800b10a106362bf824c810f0bcc03282b9057e02b4001800d010e07fc101878f08c606ac0c682c911b9063600682f300ca0ae42f482bf000602b42ef8087040607fc3c7846306f606ac03b83ff03ba0e2411a8477060613540c689c0846b044467941dd87fe0e24428408787fe16041ac81dc80cb02b400182f3010e15fc09082350dfa316404580650f1e000c056808705e6048411a857f0dfa316404582b302260ffc00684ad10a20ea422d85f2849b0ffc2f942358afe0bcc00682b70fee17ac2ef85e908c635cc62c808b0a8a0ce4146408b87fe0d641428235067e36da043c0ad00060ffc179800d0226048404382b301161e3c0ff8581050a055c1d4408b8c12140427182cd05de076c2c08c590ada0cbc22a83a8810f048415b82a7052212ac0458087049a1e3a148c2b70bd60034304837b051b055c0a1847080170cfc00541ab86f60aea041c17505f1000e0068e550c86003400182910356183418f80828357000c14882f3001a1e3c0d580ad051a0b541be83eb06f20c3c15f82b905520a5417c857d03b90c3e0a181570242044c5f087231c520adc0fd857d06560a1216ac28d05e602b4006830309d60b52181c303057217ac2ef87588607050c0ab8472851b000c17982910f1e0a3418f800285ab)))) (q (q (q (ReplayFast.packedGroup 6 0x21244ca88f105ee266c3d78920832b180c2bb84f082ef264c0bb8573133105de69588ac826717ac73141158722001a01dc08d02ee2a5c01d83b3075a2a0c54580c7016a03141f48151026617341228643052d00ee0bb803b0b9a160c2a1854100b22a5c1f483af0b36174431d808d03f2080419e84190b5207ec0ca82f9022a183c2338196867b2a5c0bb803b0b9a160c2a1854100b20d6a100c177007617342c18543011a2a5c0f841f982ee00ec2e68a970b06150c0fc808d03e107e616a817700761744318863b0046173454b83e9075e166c31585830a86150425e81e10c1e2b1c281849508d9064610081f90065001e003807280772a5c01d8b8f0c56064425b82cb1a720ebc319864303fe27820dcc99b135a255c26d8374807702342a1854903720d5c01d41b98a862a5c2f484130a9106460dc8543032206e654b85e70a52273c1a481b8832306442de861d158d06462a08b8f1a72064456342d582ee19042e483e90b0615043908d0482ef02341ee833d0a522a0c54582d51a0a0cec19f864107fa3a7c75285a909ba05dc17c433f87ba20ca0f0c5ed03c2040c26b433d96222fc45ca42d595062a2c02c808d067614a419e833f09ee12e416a845903290cfe3208ea5070d0b561ee8a831a0a14a474f8abb150614a474f86291d3a0cfc541808d0a5216343af82d4867b2a0c74e8629067a0cfe2dd8632867b030c54585290b1a0cbe0ff8b8c846b08d42a38e810d32173a11ac7e90096173a0e9c063010a0f44516404183a601041138e4481ef08d407b432993f6242c105886c8647343419285c885e705ac53342ef8c0a1892164c55717850b1e7708ec9089e0f5c7548706817f1aa405f42c596d60e3c5b742b1818e28ea155cb23075a0aa616983ae850702cc53240c9956e07fc560407981920b140d2807884ff0f8c2d8426d99b20f5c67040879cea01540fd808705b108be54a822f04a1038e6fb83851786038a131c1ff0829096e73a82070829021e2f385e10a56183415580870065092629681f90a8d083e306820e8483133424f867905da0d5421f423584fe161412089c28443182c0f94133826617220e4c4d9039205ac32942178c161a9c3b88da0840f181c31d8b270c46052415282070d81083e156840e841b282c1fb89c0840f3a1417141f5818603142d941f3818e09dc3fc41ed8a5e0c8a0f4c1e10065039e0f480e7188d07a60cd819d18c501a603485ce839305ac3ca41bd971e172a009cde30da2004a0dac335014e000c00b88ed0043247c0108840809f013c38b41ab824a0df20c8c4c9077d05f60ff84e6818316dc060416f8a4e1b0a09fc0e51079021e09f8198809f013c0434161882e125429941598b8618720a8c5290b22167469c412f818e1b5a095c9d708fa27a208dc96717220fc2086c33b151101ae6568cd5044e345a034c1bb039204ca021c1630346050200bc003004a1ddc0128611002e1dcc0358023182612042bf85df041e0b240218647083637a42ab8e051511010e26786110bca0432012c0170ee6009458a80690bd6177c2f482a50a8e000c14781d70566010c00181d708ee260418482830ea2165426a86eb151211ac56485fb0379010e03482a5002e1dcc2f48547051e000c0eb8043163e2fb45444043802e01a42f280250ee617a42a18547051e0a9400181d7025e18cc58a82b30c220c1c2f585df1ae60afc08d84d3025600d460f8ce91972365418481d304c6010c1ec854d03ea0ca42cc403582a200d2095c4d5096204aa097c5b50b862a2456482548237005c15f8025162a01a415285f10c261d1c38787730bd2151c00181d705660a3c2f585df0e422a9c229817d0462057c08d846b09aa3a74095c12f0b2a2a2208dc307069a05bc24e86d880d3000c15b811b002e009415e82b7162a1dcc30886290a5202ac0348437163e015c1598e3f0bba2a24053814702b216540d58cc308e5046e17481d6810f08d453080b3048501a605580570ee60c3c16a4025802e1dcc01285470bd214ac296834f057900960018017014e075c545852902360b243b9830700d2058409580570bbe0ac413680870ae200945ab8cd51a9a32b42fb81f282c301a402b80170a86046c3b981d7059204ac2ef826d188904ae314811300ae150c3b98695069e06d45138555151101a655180170a86075c1648ab70bbe046c3b98de90aae09b4713805300d2333a08dc5430c2215fa00bc611002e1ddc08e8cc105e61e3c15e81d7068e01ac2f585e50bbe02ac545802303d215fc08684cb01ee1694682410d8c660704323406b8bd214ac296806a802f029c00b40e393c2173a065c08901fa085c64b403b991612b2014c5b71bea2a2200bc78f0c22005c4138895110a00864c087450da21d1c36d830905060f6c2f887af0546376416382070d89005e0018017004200ec0eb85f10c2a0c2414187470b2a135436d8d39005208c46ec88888077075c18482830b2a135444c80299a7202ac29488b505de03dc71f80b30186031c20f8179022e130420086310839008600b8125004200ea00bc029002e2362014c003005101860c886a28053005c481811b11bd005e00180170bd2018401485eb0bca177c0eb83070196038c6df8359050a15f412486ff1aa605846d4402980c2005c15385e90bbe17942f580ad03ae00a4071c8d70196) (ReplayFast.packedGroup 6 0x63e0d28cdd031e335c21d818f19ae06de03f80db149e2f8412f8bc6834b1474088418f82ae01fe03f818f178d06267408b3e82631a4c59f407f874a0e7466b8057030604440c481b7038a31dc03f81f481e7337459f839b0366117466f407f833601fc288851d19c2337c33d868f0d36379425384a91bea336a03fc0f303362cfc066805d00fe33741dc8ee1060a04c41e583c9088e069466c43b999ba2cfc33283bb0bf2336c1cd81b30676337c521887c860b066c770872d143a095c160830519a90e961ce83a519ad0ece672825d19950e76088839d19be0f0428e8cdc873b07d41ce8447089a33641e083bd19ba3bac66d439d82220e7437c83b30782336466e83bd19b62c3470283df0222036c1698402873b38c4204839c876735842d68cdd0753144467043a787c228fa1b8cec91dc20dbc00881308693054c59f42f3978e036c530415781b60f045308bc68223055c08841cf8b02338a088ccdf039e0bcc66b8371167e0e640888285024a073c66f808908fd044609282f3039e337c69f8110839f0bcc66b8349039e0ea466e83b719b60f9c65041cf86920bcc66b80db088e1ea431d863f1c2a33741b88b3f1c7219947648ee10c3e33642328c4b034e10240e7839d831231da1a4c61101b633841ce87a90c0a18ec1a4821d843a2cfa1a4cce119be0d2427e83ff19b90d2666f844705e6335c1cc849102861c6462580971dc20d221ceccdf05e6335c0a98143167e312c1cc844b03f10cae1db8a5519b90bce06d8057073a33641d3815719be0cac670844905e50cae0ab83a719be0e7466c83a919ba0e3c19581f887530f8465043a782ae0e9a11cc57f0afa171411c43a7888e337c1d28b3f073a33640928be10676336c1688525178d0e9602b80db1c190bce0fc839305e50e7602b812514790dc606d821c869310241048c7686030c04195c44d03e90c060b482d11c621bc466d848d09fa338402f8c770286102462542ff9c9a123a179ce0d167d0b461c982c285930e4c22682c39c9617e2144ca7f1a8a3352140cb3f00ba332c03f80a90cda339414f8c2a84e3053c625425f867606a206dc0db01d20f0c66e423d8782335a0a2c44d028a312a11cc53f053d07d60a18c4a83b30eec5e340db81b62f1a0d4c3bb19b5069643e8cda81ff03fc673418d86722f820b2c4bb0351056e31d8c38823f264412440b185f2009203ec93f11b602c440c800312fa1fec50c807d140a0c5c12286e50dc6279c36d8de302b627ec08f84d509d613b42c486390816174c17e82310252093a08fc00312fa01f4502818d02ca0c5c372815b13f609144f38ad10c62047c1838a0d054a15742948a16831b0c5c3718de30dca1b6c17f83010ba60764412863909be1b120adc4d902d60a02058c0b11431047e08f862b00fa056c0c6841f000625f450b8a0d0a522e6c48a85fd057624fa0adc61d13aa2814001897d1aa22df41688915029a057c4f3860d012d047e03e8a05000625f44fd84d9127e02c440c816b062e0a0437240b18046283203ec64100fa000c0588e7d06ce24fc00180b104ee25f440c8721060e206c18589fb02b607d40b5827b18521abc4f38239073902c6320823d103202c44ea84cd127e1c84319825f13f502c621589bb047a20640d2872113f628340ff811f0b7216dc0c38ccf01620b0c06c8ebf015624fc523816b192232541c88b2c823f07fc08f425f8efe0bca11ec0230afa2b4c1b341a58c8201f603e85cb04be061e2be8023199e298452780c880fb24fc320800312fa09ec39089fb030e03141fd82690b9201f41b3815b103101f632085e100fa08d42be41878c82069440c84cf030e28820d2c93f000625f413d872102b627ea0c3c7fb034a102a0adc3150dc6378c372871d0db605ac18082ff0baa174c0ec8bcf095e1b1200ac5950c82148c00a815b123239cc00184cf098e061c4a588391016254448e831311c9061e18b86e31bc62b6c5f288f482b7000c00a8d270b2a255c0ad837111f5056e3208d27002a000c4ab8523099e203c26389a505d239d40848187125500563208289002a056c01bc689006d056e1ac8271065500de0a9815b057d005600a8b15059208f401b854885930384349815b1a7908f611e80a904ea0b1600182a5060e05fe0bf8349058909d615b8155057908f62a3806d0a56145200acd270c82148c26782890d761a240ff820305920ea403b8275075201b42638e050b7208f400a873710590cae1d2835906550e961ac857d0aae01b213ac55904ea3022164c91904e20d64523853f0a1d09c619582c900d902fe05f827085930b2428a87a90c0a108435b4387856a05c21bcc0c508020d9c6e6434d87c211d21a4c39b0726364a1a3c4a709dd0cfe5e38bd715e221d45ea433d80060c1a177c49b05dd06fe0928133037d065e31e8dde8027004c4e08003066a2552035c4e103f1004e4d9801305ee098c45b401385ee23e449482a300060c1c0cb81f900d61b8c6f180130ffe353c25189aa80d721440018955060e0bdc18a827b00d5065e4288003060e23e417b860509362f8c0cb89b880d722dc0ff8dc903de01aa14bc5270aea180c5cf874b018e09d41bf8a30848b34cc3ff420183fe005a0fcc1771325065e10581ef19a905de0cb8003109205dc4ca88ad04c607bc478820b060e33520cbc2e902ee)) (q (ReplayFast.packedGroup 6 0x16c5e38cdf01b6024466b8051013a026c51b8183003e2cfc34f8211075a1a1405084a70cfd014603f8bf90122335c022805f18ee03c4040805b178e036c045801f008e01444e78b3f1936017403d8257046e331c0ea82330d7e297c3278e39065a33740e78cd88117024466b83e700fe2fe402f8c7701e2016c5e38cdf01b602640c1869f0d0a0ec40c9808b1e4e129c0b880a103360734625814b167d022e25c83e7011a01fc06d8ab900f6069c289823719aa0d8c190858d05ea0c0c0458107060d024602d804d178d017e0488ce1097606b402f81831d7d017e02f8cdd19be024467083e70976341466b807f17f2025c62580ef0d3e1a147648d610319025e048816519c1024602d8bc70316016c5e3839f00be337406c8075967e0354038405f80b62f1c1cf80db14fe017c6708075096e02440c180d9167e01c40698ccb064e380c3e9409180ea12dc03f8abb14fe036c02d8bc700be33841ee8cdf073e2fe404880d90b3e2c6c59f807119ae06d4069842d1026332c55f836117f9024602d818b178d01d602d8bc7031634ea02fc4bb035a017c0178de680b7337c02d8b3f00ea33641c985f90122016c59f8cdf00ea33641c985f90cce1bbc1cf81d919c201fc5fc84bb012e37d466b832d06a5025e1cf805b03b2338425d8b3f19be01d466c839307ce033466e803f030635547158209189501d61cf805b03b2338459f8cdf00fe01d463b8097007e060c6aa8162812f144428140758682033403f8bf9030a0844091807519ad016e06d8189038a06da002c34107ca21f4002810300b6025c0bd410386820f940028acb10fa0234016801b020a040c237835f0e65062666f807f19b20f1466b818919ba0e3c0fa420d9ac638cc2d641f599b2337c03f8bf919ba00fc0688183030a31dc0a58c4b0412140c67084fd03e9082627d81f519c212ec02d802f1b5d07d61e582c70665076659f80cd00e107161a083e51c0a071420141cf81b638141a083e51c920716154840080e3337c66d807f17f22cfc01c807119ba13f41e68eb080e3036c1ee840109f6337c03f8bf9167e00e40e280710cca19ac76486f103b2335c1cc842d039d076603f8df517e22aec0ec81311d3e14a41ac41d981b6391a0e2cb3f00fe036c0ec8df51576071472341d989f6337c03f8bf90072335c1cc842d00e619943358ec90de2073e2d6848d19b2111c77541c582623a7c1ac853d1d4d05a6725807282632cfc0988c9b0b8a16dc665829f19ca034c12e8dfd1ba904c606d8a7f0a7e05a41fd8641026218ca0b4c53f00b201fc1ac835d0d9e0bb41b981ce826310042668358822b19a463b403f836e2cfc03f8bf9007e03bc6258cdd0e720e6c047c14f19bd00fe0988cdd00fe2fe401f808f19be04540b481b7167e3b942fc41b7822e04c20d4c33b165e38120b4c38f00ea336208ac1a919b9023e66e81a902ba2cfc0988cdd01a201fc5fc803f011e004443e8cd91dca0452098c23d19b9048e2fc805f0121045e06d86928123024463b40f38672129421a81230bd9019603f8bf9088e117472f8c4a809b036c527808d0676019460740118676111c03f8bf9002201d470f845d19c2312c0cf8c931c6219ac2fc804d167d004600881a519b900460088b3f092a045a008c4470676336407980d100fe2fe401f807307961994764836f002209c40b48e3108121c1c63b805f19c1045e19d81c481e70cec1f98cd9071e06cc66f804d809a1f6203ac0db00ea06dc098407581b6338403a8693022d01d619d83e5000a2b2c43e807f01b629fc7028b0d0df6129c25b852f03c201d466e8e4708022c54249835880eb111c03f8bf907e60f340798c4b07ee01d2079c07f08ba03cc55281c5809a0d6a08bcb3f036e2b2c19d83e510fa0ebc29780db1c0a045c2d48a5506b60d6466e80591b922b1c00b8573041906de43e80db1c3e337c1cd8cdd1bea12ec08b89da8123199c3398090834b0f7418e409180fe2fe40c28090831f036c52a89db19f106367028cd883130cec0268b4282af01fc5fc80f107ae112424584a71bea335c0a9c5ad17f61a7a0a2c5d10096150a088c3bb06b6014c5e340e782ba2cfa03fc1f501ce335c0c78cdf01b601fc1cc821c80ff039c66b807f02220514670851102ae33720a2c68118ee063c66f867b1c6219ac1a4807f04bd050e1db8cdc81cf063c66f807f022213ec06d8145149e131c5e3818d19b206240a98cdb1bea3a7466e8ce104da034422482090286039c6258371066506260c68cd9031e337c1c78393031233720c6c145087a06320a9c34900fe036c0a28a4f178e063c66f811105a2112467081a50a0e33720a2c18f19be01fc08881c519b2051466e859f178e06dc66d8153167e0b4422483a8836f051466e81c519b2063c66f8e81167e0e4c0a28cdd1d022cfc19d807f0b3e2f1c0e28cd90bf219ac37881b708562f820dbc18f19be044427d8dd303e905160e28145036d06960d281d884bf17e4179414580fe036c0a2833b19b6293c0ec41458856336412f8145167e063c66f838f034a0c045e3414599b2063c66f838f028a07e212fc42b19b2063c66f838f022213ec223848d0e323b2411f8cdb15fe13a46d741c5838a33741ef811101b629fc54f8402838b06945e38339031e01fc08883bb19b60f9470281c706fd069606d807f14c1) (ReplayFast.packedGroup 6 0x19042e883fd0a52150455384cf098e13345278d1100af0d6c667824c80a3014402185290c52190402d85c50b7221f411a805d003a006c00f839500ae01843198721156e3a7468282a5018a0b5c0a08683058a02fc0bb405d80b616e469c862900a214a43208b8f0a8e0cec56c835a80b7014429485410c52190456c8e9e80a314a42c88a890b722e3c54540438c52010c0ff85291d120b6461e8003060e0b540fd8061154e190428c8068809b1c2c5ab40438932029c29485470a8618a41b380430b6e00a426388eb038d010e29486410086151c159804d002e01f4314836705a63a6413a8151116a03dc39582c5134a24ac40788fb0626214a026c579092d011e0de8d3880871c543c8403f85b6213201cc60705e100b631d87a8804f07bc000400994d237241bb80591479001e0ff82988003002459f8001000e336c042807f17f2036c0138cd7005a111c01c8ce107a600fc1cc839719c6337c66e845d07be1474625840701de067c02885c50d6a034c665403f80723384016802719ae002459f8001007e0194718866b1c72139466e403f805a009c66b80090002001c66d807f17f2036c66f8aab085a058c23483bd178e0cac0cb81c1131a1aec0da4039805a0024000807f08ca115c0b1402d80723374000802d06fe007c0138cd7000e336c06d8a7f077a01745e34039800e336c0138c5c805b009c66b8001000e336c1ef8142804f01fc5fc8009167e00e40008339004e111c290837f19ba0f1c1f58ce1005a337c27e8eb0805b000419c8027088e0dfc5cc8967009a053c00083eb19c2002459f84470a42337406a8ce5078e152c0038cdb010a312c0cf803f005a332c12e865519aa0b0416b403f80122cfc06a8ce5000e336c0428cc704c203fa016ccd5018a0c7c1b28247045d009e016802719ba001c66d80010672010c72e8110805b00b40138cdd0002338c19c8009167e29fc4b3837f03f2156c2a883eb0736338466f80f30aee15d42508a1f029e014c6258bc7033e0a04158831f19a900b60048b3f004e33740038cdb0002338c0548ce507aa01fc5fc803909f63ac466f8339093e0442013cce30012000406d83df14aa04c42014009822e335c02d803e800300040a5800119b22cfc0048393011d002603f8bf90072009c0c18009000e336c66c83310586028c5e38eaf03160452013c009000233640038cdb00fe2fe40138cdd02962cfc0d9803901aa05a2013c0090002001c66d8cd900fe2fe406d814b167e053c66f82d107262f1c11f859f0df2335c378842d091e2c6c0da40098002068c66c8447005a337c2248ce1008e00240138042808f33640168cdf08923384013851119ba010e0038cdb076e335c1dd849d178d00b60a78000804f00040a78047088e01fc013801b00be010a013c4470002068c02f8141005a009c01786c880bf01fc73a404782960002004c4f719b9000603f8bf9189603bc0038cdb19b20f440008cdd00be335c1de8bc7008e2cfc641800919c2069c28883a7008a290437c8f371c6219bc05e8c92808f01fc5fc80ef000e336c1e8804701b20db40ae818318ee337c0cd838b089a1a7c1b8868480bf312c0008cdd19b2036c02f8bc700e22cfc0398ce1033e018c0678699199501ce28889da80c701c459f815d19be113403f8bf901de001c66d83d100c6021406d8c930d6a3bc4671869900a2332c20187a307c63392038c00719b601c41648cde80e3033403f8bf901de001c66d83d1010a036c28e83ff13b6063c670819f0d6a0144671405f9896000466e800719b633641e8807f17f229fc2cf818b032631dc0cd805f19963a0459f803901a601c466f851d07fe250c67140718726113403983710cc9017e1fa859e800301fc5fc80ef000e336c66c833100c6021406d83bb076e2f1c66b8053093a303c1b68183032631dc0cd805f01aa035c59f8ccb02ba091c1258cdf198e326c226800103aa0b9202fc19b00fe2fe40778cd9000e336c02f868f1de21a6c0e9817104ae12a467081a707460fbc672825d04c2332c1238cc680bf066c1f9807f17f203bc0038cdb19b20f44031808519261c1c2268ce119be069c0ae8b3f036600e40398289060a199202ec3df14aa100c1b3809880b7001c1a540518b8a16dc1d9403f8d622f1a008c57702b5001e02881a519ba0044003887d19b1001e028827107960144008804d000e335c01f8b3f1c7219947708a5f01aa017406d870719c21434076807b18ee095c040819b1459013603f8bf901de09c201fc15d00a100460038cd700a200443328e3901cd0046223800719ae01447648ee10c3e336422b806519c10026383844f0d2e3cdc520400780a201fc5fc804d178e004443e8cd900b6337401f80d1030a31dc0ae8b3f0366001c332814f18960b1c0048ce080b70694028c07f00b62f1c038804700ea01440d48cd680a3022c0c1807506820f9402f8c7700a233840ce807f17f203c466f869f0d0a0ec41c3408b80b62f1c038804701b6026203ac05b178e01c402380db013201446708cdf19b201fc5fc805f18ee03c402d8bc70306054c0268cd680e30144670805f18ee016c5e38cdf073e036c53f8b3f00e201d40698cdd19960f740e7860119b20e4c04581830326055c53784048117112403f8bf90b3e06d466b842d05fe16b2028c3e700fe2fe402f8c7701e2))) (q (q (ReplayFast.packedGroup 6 0xce400f83390d1a000c09786c0803f0e041bf82190111006600c8345003e0a94015803100fe074417d802f0686078c1c280b5014637dc04a860700060ba41e780930afa01ec04f80e280ff00641a28343003e00bc0158031054a000c174809d05f6078c097838480330ba400c4079859a149c10240198d1a000c03f89f7064a021c1d080191036026c346832513ee021c1d08019000602dc1ef82a5043601e432d409b8d1a0c944fb80870742006400180b701360a9459984610142117c15b40a180061aaa043c0e5014501fe03f80e1014500661528aad00320b7a03fc2a500060e841e7807f010e38b42a8855f195e0fe40d7846104420c2a043c0a1054a15f41c183810176021a050c68d054a18ec5938e730706117422a819880ff0f3c1d080a1014a15ec1c18381017601fc17340a5879e0e8434682a5000638b42a8855f195e2ccc0d7846103e60c2a050c3cf07421a3415280030afe160429389870abe01ec0d88caf016e060405888e08127181c2ad857e80bb1d2c711404f853231a46dc805d009e043469f404f809207fc66082bf023e013a02ec05d0e3e07dc255405d83fa2fa2024c05d024a2b32020c4d909c223fa016c63b0af2028200ec49b05de00b42bd401b84160bdc013400581c2001200cc4610cb5001670686930092357c60a801b1b0600146b58041041a052c63240058036360c70680490d261ac40ae80191abe30546bf842d17be052c6328d630d1e3abc3268c8f03420014054401980363834760801f00321ac405e838106fe029400e804182ba35fa00eccb517be152c00080411a4611dc241814b04d61aca00dce0d00923b0400d86b10126330400e4093982a2f7c0c18185034e05e4647401d9c1a012460a86931abe3b0400f8019003a02fc0498d6b06fe115c51a81611afe2724216881081271a4c6af80931af602fc76080c51a8635fa062c4770716189c0da880e817f0f840498d7a817b1a4c6af86b117be024c6bd83dd01530ef46ba40938d26357c358809281473b0438440a19d1a1882019ce8903220c3c019409f9a8e2d5c1cb8d4d0b82354a04ec6e10741026e21182ad041e0e8432d40999b8e1cbc12740978b6e09fa047c08f012e11f404889d0812f2794048c091001a04aa048c729011f04940568c9f03ad01ae03589a4811b30fc5af407b83fe0ada023cc731afe051c621403b808e2a243218307007500960128873002601ec084812510b612140b383510e1901ee03d888105ee0afc41581ff10f1021e15b807f810e149c16c402580fe009441b407381d201ca045c7730f1d02162fe82ba8103178c29b407780b201da012c02510d60704401816b05ee1dec6148864804b0704040888110f200940ff882a8103131c3158abe80ff220403dc9810ea21bac0018317108501d624d8d4e80af01d40098057109e2b14033407580ce07fc40f4071802e019a02bc06710a6080440f40098aea2e0402b8355001101b64d6824512ad019e4928003129e019c4d981950006253c458806d060e23cc4d9863b109626bc638836b04161b4c33086d504f61b6c3b186e71bb22f9458b82310b2a1bf412885cf04f226c454080df0d220de4146406d936601a6175825a80cf0cd44da4047808e2a2a032cc61121d018e2b981ec80c315d4695405f85ee330202ec2f7037d015e14b8cb6808700342014029919e037200ac015017613e200acc3b0d5a0c62006c0030086015c29f8641001a146428b8509002a173c01484cf099a131c02e805f0d761a240ff836513c23c9c17481d7137e23040338be706a20e6c6c5405f8006010c02b853f0c82003428c85170a1200542e78029099e1aec26381ff13c23c9c14e400d80ae07fc02b805d00462c94344800d153d010e32080430a3a145c59e805f0c66325c0e8405f8c82010c28e85d10a2e0c7c0e883268087190402185110a1217442e483b50595010e02f86411c06010c0e183b50b95017e32080150b9101762bc805d0a3a0bdc71d405d8af200a43208b210ba20ed402e8e93066e005202ec51706c1015e02b82e10af2190402dc5db08a1015e0e581bb0052190402b84c70a32145c2848015006e005c58a8269137e0174030814d02aa0af4391805b0709015e02b815d02be0e8434140578c822c5400b81cb037600a402f852304d226fc03083eb00ad018613286ed02fd017e32081bb07f6017c3b986330816010c01b82131819017e014801711bd01766a68b571a9e0e6c4df405b9a060fc408d81e70a8d015e51a84f3068a151a028c52b0a8d010e3208519144100a6021820300a2190474480690a52151c2a182d30051010e370805100b615e402b805f0c520d9c00186410f22207c74485291b3a01842db8d3900860e1404f8c2d1172005c4c087470ea21bac44e88b302ee14fc0fd830900c609f42cb870f1512090445d88ab081a10bc1e2833f055e0ba402e406380060c5444e406180b6190402885cf0b2a15e402b805f061222e202fc05700b615e432080510f22017c1fe818680bf016c0ff864100a2173c2ca862906ce010c0bb8579002e203c49587210621015e02b8517154d015e3208ab900a219043c880430a5236741c284c700ae34e45448d11021e09bc294832f0a8d017630782aa80af133426384cf00a219043c880430a5236741c2806d02da127402b405b80a2) (ReplayFast.packedGroup 6 0x18402480790a7a006401183230066058c2398073034e1a742e84033824a124c0ba8357154a18c4030804900f2008c09c807b056a01f40198c3c80fb18c4587828301d616cc2b2407b8176020a03ccb150a860c8c296816f03be29d4714813b00c901de0d3806480270e3400940718722004a037c393002501b61cb801280d70e6400940698736004a033c4a70851019625384f480131304004406389960022030c4c90011016e20f8008809718ac004401f8ee6018200dc03b0096014c00f805a800b001400d4061800a1e4a02dc005142101660028a1280af00144704055800a2362029c005143501460028982809f0014402404b800a1ff2023c0051181010e00288d2807b0014454403b800a237a01cc005113500d60028944805f0014445402d800a246a015c005118d00a6127802904a5008625f80088037006c0018978803724ec18b86e70daa1b9436d887b1426284401082fd04621a9c03e8c7100350086151801b8016244a002c00b0009005e09c846903d1001600d801703f600bc2948629011608043088021000a14fc0158063001a049c01685b71a720a0c11d402d840607ec1768013024a110c1be860f0bda0abc0ae83888057006c00185f10c2a1d4437583170402229a002c01b005e080400285f10c2a1d1c3a286db1bc6222456d85951a7208c46ec88988043006c1008003066a229c00980030036080419a802b005e17c40318883091226043a286d10e8e1c3c1a8842f0baa207418688a28037000c01085f1151a23b2004c009000625ac005890510ce0c5c37286e70dc61b6c36a8de315b624c46ec8c71007227ca004c0350ee600b4004801f1401002600580350012018401289f90036242201ac8cb005a0024466402d806a00b446440398462165471389f4806b0804005890500060082016c00313021d443758201062e2282010ce370041004e033802d0012004a017c0030016075a016c02f005a002c037402f805a000c100889d066a00b2002c003000900b600987cf1172002c142801f802a26140ff84310a8614ac1a74005800a075c18485950075002600180690012007c2bc85ef16620bdc6a94009803e15e431d85cb1d0e1af400485d1001a012406088e8803f18ec00a805b156200560ff800b0af2007c0118445116a00542da85c3049e333c0298a4f159202cc01e8242802b00342bc8003005a008c22288b5003e00bc1498a4f075618cc26985c5042a09ec3958539002e15cc38b830715120acc0b98b1f096a0af42ef803508d605fc00a402f803e15e4011849d199d00b62b98099003e1cac00680170af215cc00f802d00020194017800100fa082c11c88fb07ee0232017c017001a15e42b980650006015c41888450c5a2df426c80af0652121412a815910b900b600f85790046127200fc5470a5609243b9834f0191003e46289e30fc607fc100807d005a05f400f828f05ee003a016c9e3118a080403e886103fe000c08f821f05ee34fc016804f0e560a7a015c963113e00ac4b2820112b900ae015895f107601a400d88e6805706544ae89650402227a00fc35500a100662a1800d009604fc0a240158006255c0fc81b906ea1c84035400b85d20a9415b800b00aa39d2005c005001600bc0fc8015000600642be801f03fe01b44c087510dd600e200cc0190016001401582870ae6004a017c019002a00141528003005e098c20a857d03ee07f4344855307420bec05b80fc805f39d400c800b054a1e3407e841500aa076c742809d00f1006604482a5000a0054017801f1666182c16f81af000604bc40d830b014609dc1d08081130e0062017ce750016000c0fc80150eee00bc038806c80730c5c44e402f805e00540028125094a01dc23f8d5d044a0f145ee402f801600ae1318066802b002c0338ad5002900660058066800b0a9417482b7000a00560058012800b002c002812903f200bc01c82e90ac635fc23f800d0c8206ec4d8829105a635ac00a84491b0500162b182e9054a0ae4305802f0072000c5618d7f000a07dc0ff8119045237fc6af80191866032a00cc08f03b9001601782e91afe001456182a50572044c02a85630072182c0058057054a000c00c8217050e26fc29380910a8230cc015402f85d20a94261401998b22cec16f400b85d200bc005801901f204d41c483a1082a327c02181490226049402a82a5017202cc0638671080e078c10381290949010e0a4812500aa000c02180b710360d341858649040e31bc25283f903b603ea021c2dd0d8e3022017c00b003203e409a83a10a360e2200fc57d001a15fa005c0a700160ba400f812d00320a9402c84270742327c084812502922764303860b0afa011a005c01f05d20a942df801f05d204b400c82a500060e84021802f144e181c15c80a70212052400580479ad62d941c98046805f000c0174043854a182c513802e805714fc01582f8805f0ba405381f10a7e00ae05b8d52803f0064152800305d2007c303860b0056206c09780a3056e158c00585f306b2010c200402b85d2007c3058607054a0adc00582e91aa5007e36082e9054a0b8c1398003192d0066152800300320ce4346801f05d21b041718273192d007e00f80190dda0ce434682a505d204f409b83a104b20164080401f8032007c19c868d054a000c174813d14b6259c097867c803f)) (q (ReplayFast.packedGroup 5 0x1419e803716ae001c6a48015002e351c0358074802f001419e803716ae001c6a480151bf6003e6a6806900e9001e00280090446000419e803716ae000c003801900de004c0388d4f1a9a354c1b4804d09360014024803e800f00242a58223000200dc19e8b57000e00540078d30802b259c6fb80151a8d001e19e8037000600242a582230002005c6988acb1aa6006c2bd8a8910fe07ac003804c80370c6c0024017800a152c00783ed063616c2007c03716ae152c6a48d5300e2025c6a64009867a0022006c0711a91002600180190ac2001400c80091aa2006c167849b0c76353c06380b3003200dc2038b5700d23532004c005105217a42ef85eb001a018c660804b018e02cc00c84d5004200240f08d47001e004401b840716ae00560368d4c801f0474605804509aa060c0078ae31b7e315c077810b1d5e35243478706801f001441485df0bd6126c565846a801b001406380c3016602e400c8065002e003419e8d51002a003c302849b1a9e007408e8cc1105204cc23582950051007600c80030ac10056013800d800a000c02480c7016600640088037001a101c1838b571a9a01b40388d47003e354a007c0150416003a00bc005003a395430280170186031c00c806501660bbc24d83071a9e008c08e8cc1026611ac33680299d82351c0358b568047001400c8e550ac1007606180c700320194020833d1aa10066002800300321dec25181970c0600dc183801c803f19b46a4401d96ae353c037806b1a92259c6a3401997fe0012006c005057e0484005800d0c0a126c15b85eb0bd20a9c00c846f08d60a8414a80f50a8e0dec00e4019800a017c001864b00ed003600282bf0226012401b80030742002c1838347001a354400ac4e109b2217a006c00503d60034477872f04ce00c4301806719d900365ab8cad045a345a002c015000a11140028057001a005400580170032007c01e8b7d005d007e056801480330064021401b8186399200cc4db0055005600a805700aa00ec0068023003200ac00180390c5214a401e801f010a016c5cd802e8033003402180030065005600a805900a6000c028803500320c1c01685fd0a5200940ff802901561cac1188dd90cc61b7436a801b1881006600c80588037089c1158b38802b001400d81ff002a2a2a019c2450079007e023803900860724027400f89c2003a00cc1ff014d005e0248005024a07940248057024a012400b81ab0a7e007c14d4017824a0df424a835702ea04942498aa50c62018403c853d003218241458077024a124c0ba8aa50c62018403c862f082e158c237846b0542005a00cc125154a18c4249817506ae) (ReplayFast.packedGroup 2 0x505ee002c004805d000a003c0038011067a00dc5ab8003001200040098d47002a013452482b11a9a296c0064013800a001c008833d006e2d5c00c801300da35246a683df14e1005600280110049003e002833d006e2d5c0078005000e004400c83fe800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28599 : (runProg 6 (evenMask 217) (s28599,get4 s28599 0) p28599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h54 h63 h64 h76 h80 h84 h90 h93 h94 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u53 := (R u62 (R u54 (R u38 Z2780 38) 54) 62)
  have u56 := (R u62 (R u54 (R u38 Z2786 38) 54) 62)
  have u50 := (R u62 (R u54 (R u38 Z2789 38) 54) 62)
  have u22 := (R u62 (R u54 (R u38 Z2792 38) 54) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s28599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4917 u53 53) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R Z5835 u56 56),Z909,Z909⟩,⟨(R (R Z2078 u100 100) u102 102),Z7104,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5190 u56 56) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z6416 u31 31),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2248,Z7337,Z2248,Z2248⟩,Z3388⟩,⟨⟨(R u65 Z428 65),(R Z5477 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z6738 u28 28),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7627,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R Z651 u93 93),(R Z5648 u53 53),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1814 u100 100),Z6863,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7765 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5063 u22 22) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z5984,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2123 121),Z7145,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z304 7),(R Z5239 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z6488 u52 52),Z1235,Z1235⟩,⟨(R u76 Z2284 76),Z7497,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3447⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z5523 u93 93) u100 100),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u80 Z1642 80),Z6759,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2500 80),(R Z7693 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3741⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5683 u53 53) u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u38 Z1876 38),(R Z6881 u52 52),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2857,(R (R Z7785 u31 31) u52 52),Z2857,Z2857⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5121 u50 50) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u93 93),Z6076,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2185 u122 122),Z7167,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z329 71),(R Z5275 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z6560 u28 28),Z1341,Z1341⟩,⟨Z2344,Z7548,Z2344,Z2344⟩,Z3522⟩,⟨⟨Z545,(R (R (R Z5581 u53 53) u56 56) u93 93),Z545,Z545⟩,⟨(R u65 Z1698 65),Z6810,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7723,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3841⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5705 u56 56) u100 100),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u38 Z1937 38),Z6900,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2921,Z7823,Z2921,Z2921⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5160 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z6248,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2230,(R Z7253 u28 28),Z2230,Z2230⟩,Z3339⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5310 u22 22) u56 56),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1390,Z6660,Z1390,Z1390⟩,⟨(R u63 Z2413 63),(R Z7594 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3613⟩,⟨⟨(R u76 Z592 76),(R Z5613 u53 53),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6844 u28 28),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2655,(R Z7747 u28 28),Z2655,Z2655⟩,Z3885⟩,⟨⟨(R u65 Z847 65),Z5800,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2012 71),(R Z7003 u31 31),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2958 121),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4969 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R Z5848 u53 53),Z922,Z922⟩,⟨(R (R Z2082 u100 100) u102 102),Z7122,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5219 u22 22) u56 56),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,Z6432,Z1210,Z1210⟩,⟨Z2256,(R Z7357 u28 28),Z2256,Z2256⟩,Z3415⟩,⟨⟨Z440,(R Z5485 u56 56),Z440,Z440⟩,⟨(R (R Z1602 u93 93) u127 127),Z6743,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u80 Z2484 80),(R Z7647 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3691⟩,⟨⟨(R u80 Z679 80),(R (R Z5666 u50 50) u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1819,(R Z6867 u52 52),Z1819,Z1819⟩,⟨Z2764,(R Z7770 u31 31),Z2764,Z2764⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,Z6004,Z973,Z973⟩,⟨Z2131,Z7149,Z2131,Z2131⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z316 7),(R Z5245 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6504,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2310,Z7516,Z2310,Z2310⟩,Z3491⟩,⟨⟨(R u90 Z485 90),(R (R (R Z5529 u56 56) u93 93) u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1654 u94 94),Z6766,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2538 121),Z7707,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3759⟩,⟨⟨(R u71 Z742 71),(R (R Z5689 u53 53) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1914,Z6888,Z1914,Z1914⟩,⟨(R Z2872 u127 127),(R (R Z7792 u31 31) u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5129 u84 84) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z6128,Z1108,Z1108⟩,⟨Z2194,(R Z7179 u31 31),Z2194,Z2194⟩,Z3317⟩,⟨⟨(R u71 Z333 71),(R (R Z5286 u22 22) u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6576 u31 31),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2380 126),Z7572,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨(R u76 Z576 76),(R Z5589 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1704 65),Z6814,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7734 u28 28) u31 31),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3860⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5759,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u7 Z1981 7),Z6965,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2925 u118 118),(R Z7828 u52 52),(R Z2925 u118 118),(R Z2925 u118 118)⟩,(R (R Z4502 u56 56) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5168 u53 53) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z6276,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2235,(R Z7259 u31 31),Z2235,Z2235⟩,Z3353⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5435,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z6684 u52 52),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2428,(R Z7601 u31 31),Z2428,Z2428⟩,Z3618⟩,⟨⟨Z606,(R Z5621 u53 53),Z606,Z606⟩,⟨Z1776,(R Z6848 u31 31),Z1776,Z1776⟩,⟨Z2661,(R Z7751 u28 28),Z2661,Z2661⟩,Z3939⟩,⟨⟨(R u65 Z854 65),(R (R Z5811 u53 53) u56 56),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),Z7016,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2962 121),(R Z4636 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5015 u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5858 u50 50) u53 53),Z940,Z940⟩,⟨(R u57 Z2091 57),(R Z7132 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3071⟩,⟨⟨(R Z268 u22 22),(R (R Z5227 u22 22) u93 93),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1223,Z6452,Z1223,Z1223⟩,⟨(R Z2267 u12 12),(R Z7363 u31 31),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3425⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z5495 u50 50) u53 53),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1606,Z6747,Z1606,Z1606⟩,⟨(R u80 Z2489 80),Z7675,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3710⟩,⟨⟨(R u80 Z691 80),(R Z5673 u100 100),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1825,Z6873,Z1825,Z1825⟩,⟨(R Z2770 u118 118),(R Z7776 u31 31),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R (R Z4240 u22 22) u53 53)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5100 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z6020,Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),Z7154,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5252 u22 22) u50 50) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1317 90),Z6520,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2323,(R Z7525 u28 28),Z2323,Z2323⟩,Z3501⟩,⟨⟨(R Z515 u12 12),(R (R Z5560 u50 50) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1672 1),Z6773,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z7714,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3818⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5694 u50 50) u53 53) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1921 u102 102),(R Z6892 u31 31),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2876 u127 127),(R Z7801 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5135 u56 56) u84 84) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6192,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2209,Z7232,Z2209,Z2209⟩,Z3322⟩,⟨⟨(R u7 Z338 7),(R (R Z5295 u22 22) u56 56),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R Z6592 u31 31),Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z7584,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3572⟩,⟨⟨(R u76 Z582 76),(R Z5593 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u38 Z1723 38),Z6833,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2642,(R (R Z7738 u28 28) u31 31),Z2642,Z2642⟩,Z3864⟩,⟨⟨Z811,(R (R Z5775 u50 50) u53 53),Z811,Z811⟩,⟨(R u7 Z1990 7),Z6986,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2930 u118 118),(R Z7844 u52 52),(R Z2930 u118 118),(R Z2930 u118 118)⟩,Z4554⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5174 u53 53) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1171 71),(R Z6364 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2239,Z7283,Z2239,Z2239⟩,Z3372⟩,⟨⟨(R u1 Z392 1),(R Z5445 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),(R Z6721 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2449,Z7608,Z2449,Z2449⟩,Z3633⟩,⟨⟨Z621,(R Z5634 u53 53),Z621,Z621⟩,⟨Z1788,(R Z6852 u31 31),Z1788,Z1788⟩,⟨Z2665,(R Z7755 u28 28),Z2665,Z2665⟩,Z4086⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5821,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2024,Z7062,Z2024,Z2024⟩,(R u63 (R u57 Z3019 57) 63),(R Z4662 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5049,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R Z5866 u56 56),Z958,Z958⟩,⟨(R u121 Z2115 121),(R Z7138 u31 31),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5232 u22 22) u56 56) u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1230 u84 84),Z6472,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2275 76),(R Z7367 u31 31),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3441⟩,⟨⟨Z473,(R Z5504 u53 53),Z473,Z473⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R Z6755 u31 31),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u80 Z2495 80),(R Z7689 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3725⟩,⟨⟨Z705,(R (R Z5677 u56 56) u100 100),Z705,Z705⟩,⟨Z1833,Z6877,Z1833,Z1833⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7780 u31 31) u52 52),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5115 u84 84) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,Z6056,Z1056,Z1056⟩,⟨Z2173,Z7159,Z2173,Z2173⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z5256 u22 22) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z6536 u28 28) u31 31),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2332,(R Z7535 u31 31),Z2332,Z2332⟩,Z3512⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5573 u50 50) u53 53) u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1689 65),(R Z6797 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,Z7719,Z2589,Z2589⟩,Z3825⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5699 u56 56) u100 100),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u54 (R u38 Z1927 38) 54),Z6896,(R u54 (R u38 Z1927 38) 54),(R u54 (R u38 Z1927 38) 54)⟩,⟨Z2911,Z7812,Z2911,Z2911⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5153 u53 53) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z6216,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2221,(R Z7249 u28 28),Z2221,Z2221⟩,Z3326⟩,⟨⟨(R u71 Z361 71),(R (R Z5301 u22 22) u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,Z6636,Z1384,Z1384⟩,⟨(R u63 Z2404 63),(R Z7590 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3589⟩,⟨⟨(R u76 Z588 76),Z5608,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6840 u28 28),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2646,(R Z7742 u28 28),Z2646,Z2646⟩,Z3880⟩,⟨⟨(R u1 Z828 1),(R Z5792 u53 53),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1996 7),(R Z6995 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2954 121),(R Z4578 u56 56)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5180 u50 50) u56 56) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1177,Z6392,Z1177,Z1177⟩,⟨Z2243,Z7324,Z2243,Z2243⟩,Z3382⟩,⟨⟨(R u65 Z421 65),(R (R Z5451 u56 56) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),Z6726,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2453 u127 127),(R Z7616 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3647⟩,⟨⟨(R Z646 u93 93),(R Z5641 u50 50),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1802,Z6858,Z1802,Z1802⟩,⟨Z2703,(R Z7760 u28 28),Z2703,Z2703⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z897,(R Z5829 u56 56),Z897,Z897⟩,⟨(R Z2055 u56 56),(R Z7097 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4698 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4918 u56 56) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z910 90),(R (R Z5839 u50 50) u53 53),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7112,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5209 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1206 u22 22) u56 56),Z6420,(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2250,Z7347,Z2250,Z2250⟩,Z3390⟩,⟨⟨(R u65 Z430 65),Z5479,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1584,Z6740,Z1584,Z1584⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7628 u52 52),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3663⟩,⟨⟨Z652,(R Z5650 u56 56),Z652,Z652⟩,⟨(R Z1815 u100 100),Z6864,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2757,(R (R Z7766 u28 28) u52 52),Z2757,Z2757⟩,(R (R Z4174 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5064 u22 22) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),Z5988,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2125 121),Z7146,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z306 7),(R Z5242 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z6492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2287 76),Z7506,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3456⟩,⟨⟨(R u76 Z481 76),(R (R Z5524 u93 93) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u80 Z1649 80),Z6760,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2501,(R (R Z7695 u28 28) u52 52),Z2501,Z2501⟩,Z3752⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5684 u56 56) u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1897 u53 53),Z6884,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2858,(R Z7786 u31 31),Z2858,Z2858⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5124 u56 56) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u93 93),Z6080,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2186 u122 122),(R Z7168 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5279 u22 22) u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,(R (R Z6564 u28 28) u52 52),Z1355,Z1355⟩,⟨Z2346,Z7557,Z2346,Z2346⟩,Z3524⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5582 u53 53) u93 93),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u65 Z1700 65),Z6811,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7727,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3854⟩,⟨⟨(R u80 Z798 80),Z5754,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u54 (R u38 Z1940 38) 54),Z6926,(R u54 (R u38 Z1940 38) 54),(R u54 (R u38 Z1940 38) 54)⟩,⟨Z2922,Z7824,Z2922,Z2922⟩,(R (R Z4490 u50 50) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5161 u53 53) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z6252,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,(R Z7254 u28 28),Z2232,Z2232⟩,Z3341⟩,⟨⟨(R u71 Z366 71),(R (R Z5425 u50 50) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,Z6664,Z1391,Z1391⟩,⟨(R u63 Z2415 63),(R (R Z7595 u28 28) u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3614⟩,⟨⟨(R u76 Z596 76),(R Z5614 u56 56),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1765,(R Z6845 u28 28),Z1765,Z1765⟩,⟨Z2658,(R Z7748 u28 28),Z2658,Z2658⟩,Z3886⟩,⟨⟨(R u65 Z849 65),(R Z5802 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2013 71),(R Z7005 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2959 121),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4979 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5850 u56 56),Z926,Z926⟩,⟨Z2083,(R (R Z7128 u28 28) u31 31),Z2083,Z2083⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5220 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1212,Z6436,Z1212,Z1212⟩,⟨Z2259,(R Z7358 u28 28),Z2259,Z2259⟩,Z3417⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5486,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6744,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2485,(R Z7654 u31 31),Z2485,Z2485⟩,Z3696⟩,⟨⟨(R u80 Z680 80),(R (R Z5668 u53 53) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1820,Z6869,Z1820,Z1820⟩,⟨(R Z2766 u118 118),(R Z7771 u31 31),(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R (R Z4206 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5070 u22 22) u56 56) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,Z6008,Z976,Z976⟩,⟨Z2136,(R Z7150 u52 52),Z2136,Z2136⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z5248 u22 22) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z6508,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7518,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3495⟩,⟨⟨(R u90 Z486 90),(R (R Z5530 u93 93) u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1659,(R Z6769 u28 28),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z7708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩,⟨⟨(R u71 Z745 71),(R (R Z5690 u56 56) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1918 u102 102),Z6889,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2873 u127 127),Z7798,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4408 u53 53) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5132 u50 50) u84 84) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z6172,Z1114,Z1114⟩,⟨Z2196,(R Z7217 u28 28),Z2196,Z2196⟩,Z3318⟩,⟨⟨Z334,(R (R Z5289 u22 22) u56 56),Z334,Z334⟩,⟨Z1368,(R Z6580 u31 31),Z1368,Z1368⟩,⟨(R u126 Z2384 126),(R Z7578 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5590 u100 100),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1706,Z6823,Z1706,Z1706⟩,⟨Z2613,(R (R Z7735 u28 28) u31 31),Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5768 u50 50),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u7 Z1984 7),Z6968,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2926 u118 118),(R Z7830 u52 52),(R Z2926 u118 118),(R Z2926 u118 118)⟩,(R (R Z4504 u56 56) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5169 u56 56) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),Z6284,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2236,(R Z7261 u31 31),Z2236,Z2236⟩,Z3355⟩,⟨⟨(R u71 Z370 71),Z5436,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1424 90),(R Z6704 u52 52),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2438,(R (R Z7603 u31 31) u52 52),Z2438,Z2438⟩,Z3619⟩,⟨⟨Z609,(R Z5626 u50 50),Z609,Z609⟩,⟨Z1777,(R Z6849 u31 31),Z1777,Z1777⟩,⟨Z2662,(R (R Z7752 u28 28) u52 52),Z2662,Z2662⟩,Z4064⟩,⟨⟨(R u65 Z856 65),(R Z5812 u53 53),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2021 71),Z7022,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2963 121),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5019,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R (R Z5860 u50 50) u56 56),Z942,Z942⟩,⟨(R u57 Z2095 57),(R Z7133 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z287,(R (R Z5228 u22 22) u93 93),Z287,Z287⟩,⟨Z1224,(R Z6456 u28 28),Z1224,Z1224⟩,⟨Z2269,(R Z7364 u31 31),Z2269,Z2269⟩,Z3427⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5497 u50 50),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u31 31),Z6748,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u31 31)⟩,⟨(R u80 Z2490 80),(R Z7676 u52 52),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3713⟩,⟨⟨(R u80 Z693 80),(R (R Z5674 u50 50) u100 100),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1827,Z6874,Z1827,Z1827⟩,⟨Z2771,(R Z7777 u31 31),Z2771,Z2771⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1046 u22 22) u53 53),Z6032,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7155,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z5253 u22 22) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1322 90),Z6524,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2325,(R Z7526 u28 28),Z2325,Z2325⟩,Z3503⟩,⟨⟨(R Z517 u12 12),(R (R Z5562 u53 53) u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1677 1),Z6774,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),Z7715,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3821⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5695 u50 50) u56 56) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1922 u102 102),Z6893,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2877 u127 127),Z7804,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5136 u84 84) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6196 u28 28),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2210,Z7241,Z2210,Z2210⟩,Z3323⟩,⟨⟨(R u7 Z340 7),(R Z5296 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,(R (R Z6596 u31 31) u52 52),Z1374,Z1374⟩,⟨(R Z2396 u102 102),Z7585,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3574⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5594 u53 53) u100 100),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1736 u50 50),Z6834,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2643,(R (R (R Z7739 u28 28) u31 31) u52 52),Z2643,Z2643⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5777 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R (R Z6992 u28 28) u31 31),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7845,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4558⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5175 u56 56) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1172 71),(R Z6368 u31 31),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2240,(R Z7288 u52 52),Z2240,Z2240⟩,Z3373⟩,⟨⟨(R u1 Z398 1),(R (R Z5448 u50 50) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6723,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2450 u127 127),Z7613,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3642⟩,⟨⟨Z629,Z5636,Z629,Z629⟩,⟨Z1789,(R (R Z6854 u31 31) u52 52),Z1789,Z1789⟩,⟨Z2693,(R Z7756 u28 28),Z2693,Z2693⟩,Z4116⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R Z5823 u50 50),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z2030,Z7088,Z2030,Z2030⟩,(R u57 Z3020 57),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5059 u22 22) u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R Z5869 u53 53) u56 56),Z961,Z961⟩,⟨(R u121 Z2117 121),(R Z7139 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3114⟩,⟨⟨(R Z296 u102 102),(R (R Z5233 u22 22) u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1231 u84 84),Z6476,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2278 76),(R Z7491 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3443⟩,⟨⟨(R u90 Z476 90),(R Z5506 u56 56),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1637,Z6756,Z1637,Z1637⟩,⟨Z2497,(R Z7690 u28 28),Z2497,Z2497⟩,Z3729⟩,⟨⟨(R u7 Z716 7),(R Z5678 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,Z6878,Z1836,Z1836⟩,⟨Z2852,(R Z7782 u31 31),Z2852,Z2852⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5117 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u93 93),Z6060,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2177,Z7163,Z2177,Z2177⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z326 71),(R Z5268 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z6544 u28 28),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2336,(R (R Z7537 u31 31) u52 52),Z2336,Z2336⟩,Z3517⟩,⟨⟨(R u76 Z526 76),(R (R Z5575 u50 50) u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1692 65),Z6800,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,Z7720,Z2590,Z2590⟩,Z3830⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5700 u100 100),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u38 Z1928 38),Z6897,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2912,(R Z7813 u52 52),Z2912,Z2912⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5154 u56 56) u84 84),Z88,Z88⟩,⟨(R u7 Z1135 7),Z6224,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2223,(R Z7250 u28 28),Z2223,Z2223⟩,Z3328⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5305 u22 22),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1385,Z6644,Z1385,Z1385⟩,⟨(R u63 Z2407 63),(R Z7591 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5610,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6841 u28 28),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2647,(R Z7743 u28 28),Z2647,Z2647⟩,Z3881⟩,⟨⟨(R u65 Z840 65),Z5794,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R Z6996 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121),Z4582⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5181 u50 50) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1182,Z6404,Z1182,Z1182⟩,⟨Z2244,Z7325,Z2244,Z2244⟩,Z3384⟩,⟨⟨(R u65 Z422 65),(R Z5452 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,Z6727,Z1464,Z1464⟩,⟨Z2454,Z7619,Z2454,Z2454⟩,Z3649⟩,⟨⟨Z647,(R Z5643 u53 53),Z647,Z647⟩,⟨Z1805,Z6859,Z1805,Z1805⟩,⟨(R (R Z2715 u84 84) u100 100),(R (R Z7761 u28 28) u52 52),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u90 Z899 90),Z5830,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2064,Z7100,Z2064,Z2064⟩,(R u63 (R u57 Z3030 57) 63),Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4935 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z5845,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2080 u102 102),(R Z7118 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5216 u22 22) u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u56 56),Z6424,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2253,(R (R Z7353 u28 28) u31 31),Z2253,Z2253⟩,Z3412⟩,⟨⟨(R u65 Z431 65),(R Z5482 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1600 u93 93),Z6741,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7637,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3665⟩,⟨⟨Z657,(R Z5663 u100 100),Z657,Z657⟩,⟨(R Z1816 u100 100),Z6865,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2758,(R Z7767 u28 28),Z2758,Z2758⟩,(R (R Z4176 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5065 u22 22) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5992 u28 28),Z969,Z969⟩,⟨(R u121 Z2126 121),Z7147,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u7 Z314 7),(R (R Z5243 u22 22) u53 53),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6496 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2289 u100 100),(R Z7512 u28 28),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3488⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R (R Z5526 u50 50) u93 93) u100 100),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1650,Z6761,Z1650,Z1650⟩,⟨(R u57 Z2521 57),(R Z7699 u31 31),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3756⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5685 u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1909,Z6885,Z1909,Z1909⟩,⟨Z2863,(R Z7787 u31 31),Z2863,Z2863⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5125 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z6084,Z1103,Z1103⟩,⟨(R Z2187 u122 122),(R Z7170 u52 52),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z331 71),(R Z5280 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,(R Z6568 u28 28),Z1361,Z1361⟩,⟨Z2347,Z7561,Z2347,Z2347⟩,Z3525⟩,⟨⟨(R u76 Z574 76),(R (R Z5584 u56 56) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1701 65),Z6812,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u122 122),(R Z7728 u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3858⟩,⟨⟨(R u80 Z800 80),(R Z5755 u50 50),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u54 (R u38 Z1943 38) 54),Z6953,(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,⟨Z2923,(R Z7825 u52 52),Z2923,Z2923⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5162 u56 56) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z6256 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2233,(R (R Z7255 u28 28) u52 52),Z2233,Z2233⟩,Z3351⟩,⟨⟨(R u71 Z367 71),(R Z5431 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,Z6672,Z1392,Z1392⟩,⟨(R u63 Z2417 63),(R Z7596 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3615⟩,⟨⟨Z599,Z5615,Z599,Z599⟩,⟨Z1771,(R (R Z6846 u28 28) u52 52),Z1771,Z1771⟩,⟨Z2659,(R Z7749 u28 28),Z2659,Z2659⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5803 u50 50) u53 53),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2016 71),Z7010,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2960 121),(R Z4610 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4996 u50 50) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R Z5855 u50 50),Z932,Z932⟩,⟨(R u57 Z2086 57),(R Z7130 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5223 u22 22) u93 93) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1217,Z6440,Z1217,Z1217⟩,⟨(R Z2264 u12 12),(R Z7359 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3422⟩,⟨⟨(R Z462 u12 12),(R Z5490 u53 53),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1604 u127 127),Z6745,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2487 80),Z7667,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3707⟩,⟨⟨(R u80 Z682 80),(R Z5670 u100 100),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1822,Z6870,Z1822,Z1822⟩,⟨(R Z2767 u118 118),(R Z7772 u31 31),(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R (R Z4208 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5071 u22 22) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z6012,Z982,Z982⟩,⟨Z2151,Z7152,Z2151,Z2151⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z5249 u22 22) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z6512,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7522 u28 28) u31 31),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z493,(R (R Z5553 u50 50) u93 93),Z493,Z493⟩,⟨(R u1 Z1663 1),(R Z6770 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z7712,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩,⟨⟨(R u71 Z746 71),(R Z5691 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1919 u102 102),Z6890,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2874,Z7799,Z2874,Z2874⟩,(R (R Z4412 u56 56) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5133 u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1123 u94 94),Z6184,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,Z7220,Z2198,Z2198⟩,Z3319⟩,⟨⟨(R u7 Z335 7),(R Z5290 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z6584 u31 31),Z1369,Z1369⟩,⟨(R u126 Z2386 126),Z7581,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5591 u100 100),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1712,(R Z6829 u28 28),Z1712,Z1712⟩,⟨Z2632,(R (R Z7736 u28 28) u31 31),Z2632,Z2632⟩,Z3862⟩,⟨⟨(R u80 Z804 80),(R Z5770 u53 53),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u7 Z1986 7),Z6976,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2927 u118 118),Z7837,(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5170 u84 84),Z141,Z141⟩,⟨(R u71 Z1167 71),Z6352,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2237,(R Z7262 u31 31),Z2237,Z2237⟩,Z3357⟩,⟨⟨Z387,(R Z5437 u50 50),Z387,Z387⟩,⟨(R u76 Z1426 76),Z6708,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2440,Z7606,Z2440,Z2440⟩,Z3620⟩,⟨⟨Z615,(R Z5628 u53 53),Z615,Z615⟩,⟨Z1779,(R Z6850 u31 31),Z1779,Z1779⟩,⟨Z2663,(R Z7753 u28 28),Z2663,Z2663⟩,(R Z4068 u93 93)⟩,⟨⟨Z859,(R Z5819 u53 53),Z859,Z859⟩,⟨(R u71 Z2022 71),(R Z7025 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u121 Z2964 121) u122 122),(R Z4650 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5021,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R Z5863 u53 53) u56 56),Z943,Z943⟩,⟨(R u57 Z2100 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z290,(R (R (R Z5229 u22 22) u50 50) u93 93),Z290,Z290⟩,⟨Z1228,(R Z6460 u31 31),Z1228,Z1228⟩,⟨(R u76 Z2272 76),(R Z7365 u31 31),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3428⟩,⟨⟨(R u76 Z470 76),Z5501,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6751,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2491,Z7677,Z2491,Z2491⟩,Z3716⟩,⟨⟨Z696,(R Z5675 u100 100),Z696,Z696⟩,⟨Z1829,Z6875,Z1829,Z1829⟩,⟨Z2825,(R Z7778 u31 31),Z2825,Z2825⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5111 u53 53) u84 84) u93 93),Z35,Z35⟩,⟨(R Z1049 u53 53),Z6048,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2164,(R Z7156 u52 52),Z2164,Z2164⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5254 u22 22) u53 53) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1328 90),(R Z6528 u52 52),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2326,(R (R Z7529 u28 28) u52 52),Z2326,Z2326⟩,Z3505⟩,⟨⟨Z519,(R (R Z5566 u50 50) u93 93),Z519,Z519⟩,⟨(R u1 Z1678 1),Z6775,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2550 121),(R Z7716 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5696 u50 50) u100 100),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1923,Z6894,Z1923,Z1923⟩,⟨Z2909,Z7808,Z2909,Z2909⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5151 u50 50) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6200 u31 31),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2217,Z7242,Z2217,Z2217⟩,Z3324⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5299 u22 22) u50 50) u53 53),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R Z6600 u31 31),Z1375,Z1375⟩,⟨Z2401,(R (R Z7588 u28 28) u31 31),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5595 u56 56) u100 100),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1746,Z6835,Z1746,Z1746⟩,⟨Z2644,(R (R Z7740 u28 28) u31 31),Z2644,Z2644⟩,Z3868⟩,⟨⟨(R u1 Z817 1),Z5781,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z6993 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7849 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4562⟩⟩,⟨⟨⟨Z164,(R Z5176 u84 84),Z164,Z164⟩,⟨(R u71 Z1174 71),Z6376,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2241,Z7314,Z2241,Z2241⟩,Z3375⟩,⟨⟨(R u65 Z415 65),(R Z5449 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1433 90),Z6724,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2451 u127 127),Z7614,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3644⟩,⟨⟨Z632,(R Z5638 u50 50),Z632,Z632⟩,⟨Z1790,Z6856,Z1790,Z1790⟩,⟨Z2694,(R (R Z7757 u28 28) u52 52),Z2694,Z2694⟩,(R (R Z4121 u22 22) u84 84)⟩,⟨⟨(R (R (R Z889 u22 22) u26 26) u50 50),(R (R Z5824 u50 50) u53 53),(R (R (R Z889 u22 22) u26 26) u50 50),(R (R (R Z889 u22 22) u26 26) u50 50)⟩,⟨(R u38 Z2031 38),Z7089,(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u57 Z3021 57),(R Z4674 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5060 u22 22) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z5964,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),(R Z7140 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3117⟩,⟨⟨(R Z297 u102 102),(R (R Z5235 u22 22) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1233 u84 84),Z6480,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2280,Z7494,Z2280,Z2280⟩,Z3445⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5509 u93 93) u100 100),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u80 Z1638 80),Z6757,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2498 80),(R Z7691 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3735⟩,⟨⟨(R u7 Z720 7),(R Z5680 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1839 u52 52),(R Z6879 u52 52),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2854,(R Z7783 u31 31),Z2854,Z2854⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5119 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R Z6064 u28 28),Z1072,Z1072⟩,⟨Z2180,Z7164,Z2180,Z2180⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z327 71),(R Z5270 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z6548 u28 28),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2339,Z7542,Z2339,Z2339⟩,Z3519⟩,⟨⟨(R u76 Z529 76),(R (R Z5578 u56 56) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1694 65),Z6801,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z7721 u52 52),Z2596,Z2596⟩,Z3835⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5702 u53 53) u56 56) u100 100),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u38 Z1931 38),Z6898,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2913,(R Z7815 u52 52),Z2913,Z2913⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5155 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6228 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2224,(R Z7251 u28 28),Z2224,Z2224⟩,Z3333⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5307 u22 22) u53 53) u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,Z6652,Z1388,Z1388⟩,⟨Z2408,(R Z7592 u28 28),Z2408,Z2408⟩,Z3593⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5611 u50 50),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6842 u28 28),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2648,(R Z7744 u28 28),Z2648,Z2648⟩,Z3882⟩,⟨⟨(R u65 Z843 65),(R Z5796 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),(R Z6997 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2956 121),Z4590⟩⟩,⟨⟨⟨Z194,(R (R Z5183 u53 53) u84 84),Z194,Z194⟩,⟨Z1199,Z6408,Z1199,Z1199⟩,⟨Z2245,Z7326,Z2245,Z2245⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R Z5469 u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6731,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2459,(R Z7621 u52 52),Z2459,Z2459⟩,Z3651⟩,⟨⟨(R Z649 u93 93),Z5645,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1808,Z6860,Z1808,Z1808⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7763 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u90 Z907 90),(R (R Z5832 u53 53) u56 56),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2076,Z7101,Z2076,Z2076⟩,(R u63 (R u57 Z3031 57) 63),(R Z4716 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4956,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z919,(R (R Z5847 u53 53) u56 56),Z919,Z919⟩,⟨(R Z2081 u100 100),Z7121,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5218 u22 22) u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1208 u22 22) u56 56),Z6428,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2254,(R Z7356 u28 28),Z2254,Z2254⟩,Z3413⟩,⟨⟨Z436,(R Z5484 u53 53),Z436,Z436⟩,⟨(R (R Z1601 u93 93) u127 127),Z6742,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2482,(R Z7646 u28 28),Z2482,Z2482⟩,Z3689⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5665 u100 100),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1817,Z6866,Z1817,Z1817⟩,⟨Z2761,(R Z7769 u31 31),Z2761,Z2761⟩,(R (R Z4178 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R Z5996 u31 31),Z971,Z971⟩,⟨(R u121 Z2128 121),Z7148,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u7 Z315 7),(R (R Z5244 u22 22) u56 56),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6500 u31 31),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2295,Z7515,Z2295,Z2295⟩,Z3489⟩,⟨⟨(R u90 Z483 90),(R (R (R Z5528 u53 53) u93 93) u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u80 Z1652 80),(R Z6762 u52 52),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2535 121),Z7706,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3757⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5687 u50 50) u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1911,Z6887,Z1911,Z1911⟩,⟨Z2864,(R Z7791 u31 31),Z2864,Z2864⟩,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5128 u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z6092,Z1105,Z1105⟩,⟨Z2189,(R Z7178 u28 28),Z2189,Z2189⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z332 71),(R Z5283 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z6572 u31 31),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2377 126),(R Z7568 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨(R u76 Z575 76),(R Z5588 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1703 65),Z6813,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7733 u28 28) u31 31),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5757 u53 53),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1977,(R Z6961 u28 28),Z1977,Z1977⟩,⟨Z2924,Z7827,Z2924,Z2924⟩,(R (R Z4500 u53 53) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5166 u50 50) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z6260 u31 31),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2234,(R Z7258 u31 31),Z2234,Z2234⟩,Z3352⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5433,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u90 Z1421 90),Z6680,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2423,(R Z7599 u31 31),Z2423,Z2423⟩,Z3616⟩,⟨⟨Z602,Z5617,Z602,Z602⟩,⟨Z1773,(R Z6847 u28 28),Z1773,Z1773⟩,⟨Z2660,(R Z7750 u28 28),Z2660,Z2660⟩,(R Z3927 u100 100)⟩,⟨⟨(R u65 Z853 65),Z5809,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),Z7012,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5000 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R (R (R Z5857 u50 50) u53 53) u56 56),Z938,Z938⟩,⟨(R u57 Z2089 57),(R Z7131 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3069 u127 127)⟩,⟨⟨Z247,(R (R Z5226 u22 22) u93 93),Z247,Z247⟩,⟨Z1222,(R Z6444 u52 52),Z1222,Z1222⟩,⟨(R Z2266 u12 12),(R (R Z7360 u28 28) u52 52),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3424⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5492,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6746 u52 52),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2488,Z7673,Z2488,Z2488⟩,Z3708⟩,⟨⟨(R u80 Z689 80),(R Z5672 u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1823,Z6871,Z1823,Z1823⟩,⟨(R Z2769 u118 118),(R (R Z7774 u31 31) u52 52),(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R (R Z4232 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5098 u53 53) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z6016,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7153,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z319 71),(R (R Z5251 u22 22) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1316 90),Z6516,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2321 u61 61),(R Z7524 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3500⟩,⟨⟨(R Z514 u12 12),(R (R Z5555 u53 53) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1666 1),Z6772,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z7713,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3763⟩,⟨⟨(R u71 Z748 71),(R (R Z5693 u50 50) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1920 u102 102),(R Z6891 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2875 u127 127),Z7800,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5134 u53 53) u84 84) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6188,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2207,Z7221,Z2207,Z2207⟩,Z3321⟩,⟨⟨(R u7 Z337 7),(R (R Z5294 u22 22) u53 53),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z6588 u31 31),Z1372,Z1372⟩,⟨(R u126 Z2390 126),Z7582,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3551⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5592 u50 50) u100 100),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u38 Z1717 38),Z6831,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2640,(R (R Z7737 u28 28) u31 31),Z2640,Z2640⟩,Z3863⟩,⟨⟨(R u80 Z808 80),Z5772,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u7 Z1987 7),(R Z6982 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2928 u118 118),Z7843,(R Z2928 u118 118),(R Z2928 u118 118)⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z5173 u84 84),Z160,Z160⟩,⟨(R u71 Z1169 71),Z6360,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2238,(R Z7276 u52 52),Z2238,Z2238⟩,Z3359⟩,⟨⟨(R u1 Z389 1),(R Z5439 u53 53),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,Z6713,Z1427,Z1427⟩,⟨(R Z2448 u127 127),Z7607,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3627⟩,⟨⟨Z620,Z5630,Z620,Z620⟩,⟨Z1787,(R Z6851 u31 31),Z1787,Z1787⟩,⟨Z2664,(R Z7754 u28 28),Z2664,Z2664⟩,(R Z4076 u100 100)⟩,⟨⟨Z864,(R Z5820 u56 56),Z864,Z864⟩,⟨(R u71 Z2023 71),(R Z7043 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3018,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5022,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,(R Z5864 u53 53),Z954,Z954⟩,⟨(R u121 Z2112 121),(R Z7137 u31 31),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z294,(R (R Z5230 u22 22) u93 93),Z294,Z294⟩,⟨(R Z1229 u84 84),Z6468,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2274,(R Z7366 u31 31),Z2274,Z2274⟩,Z3430⟩,⟨⟨(R u90 Z472 90),(R (R Z5503 u53 53) u56 56),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R Z6754 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u80 Z2493 80),(R (R Z7688 u28 28) u31 31),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3722⟩,⟨⟨(R Z703 u94 94),(R (R Z5676 u53 53) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1831,(R Z6876 u52 52),Z1831,Z1831⟩,⟨(R u63 Z2842 63),(R Z7779 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5112 u56 56) u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z6052,Z1053,Z1053⟩,⟨Z2171,Z7158,Z2171,Z2171⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5255 u22 22) u56 56) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6532,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2330,(R Z7533 u31 31),Z2330,Z2330⟩,Z3506⟩,⟨⟨(R u76 Z522 76),(R (R Z5568 u53 53) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1680,(R Z6796 u28 28),Z1680,Z1680⟩,⟨(R u121 Z2551 121),Z7718,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3824⟩,⟨⟨(R u80 Z788 80),(R (R Z5698 u53 53) u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u38 Z1925 38),Z6895,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2910,(R Z7810 u52 52),Z2910,Z2910⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5152 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z6212,Z1129,Z1129⟩,⟨Z2220,(R (R Z7248 u28 28) u31 31),Z2220,Z2220⟩,Z3325⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5300 u22 22) u50 50) u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z6632,Z1378,Z1378⟩,⟨Z2402,(R Z7589 u28 28),Z2402,Z2402⟩,Z3579⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5596 u100 100),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1758,(R (R Z6839 u28 28) u31 31),Z1758,Z1758⟩,⟨Z2645,(R Z7741 u28 28),Z2645,Z2645⟩,Z3875⟩,⟨⟨(R u1 Z823 1),(R (R Z5783 u53 53) u56 56),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R Z6994 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7850,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4570⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5178 u50 50) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1175 71),Z6380,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R Z7322 u28 28),Z2242,Z2242⟩,Z3378⟩,⟨⟨(R u65 Z418 65),(R (R Z5450 u53 53) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6725,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2452 u127 127),Z7615,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3645⟩,⟨⟨Z638,(R (R Z5639 u50 50) u53 53),Z638,Z638⟩,⟨Z1791,Z6857,Z1791,Z1791⟩,⟨Z2697,(R Z7759 u28 28),Z2697,Z2697⟩,(R (R Z4124 u22 22) u84 84)⟩,⟨⟨(R u90 Z895 90),(R Z5828 u53 53),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u38 Z2041 38),Z7090,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u57 Z3022 57),(R (R Z4684 u50 50) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5061 u22 22) u84 84) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z5980,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2121 121),(R Z7141 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3118 u122 122)⟩,⟨⟨(R Z298 u102 102),(R Z5237 u22 22),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1234 u84 84),Z6484,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2281 76),Z7495,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3446⟩,⟨⟨(R u76 Z479 76),(R (R Z5515 u50 50) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u80 Z1640 80),Z6758,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2499 80),(R Z7692 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3739⟩,⟨⟨(R u7 Z723 7),(R (R Z5681 u50 50) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z6880,Z1871,Z1871⟩,⟨Z2855,(R Z7784 u31 31),Z2855,Z2855⟩,(R Z4358 u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5120 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u93 93),(R Z6068 u31 31),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2183 u122 122),(R Z7165 u52 52),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z328 71),(R (R Z5271 u22 22) u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6552 u28 28),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2342,Z7547,Z2342,Z2342⟩,Z3521⟩,⟨⟨Z535,(R Z5579 u93 93),Z535,Z535⟩,⟨(R u65 Z1695 65),(R Z6808 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z7722,Z2602,Z2602⟩,Z3839⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5703 u53 53) u100 100),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u54 (R u38 Z1934 38) 54),(R Z6899 u52 52),(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,⟨Z2914,(R Z7821 u52 52),Z2914,Z2914⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5158 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z6244,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2226,(R Z7252 u28 28),Z2226,Z2226⟩,Z3337⟩,⟨⟨(R u71 Z364 71),(R (R Z5308 u22 22) u53 53),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1389,Z6656,Z1389,Z1389⟩,⟨(R u63 Z2409 63),(R Z7593 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5612,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1762 u100 100),(R Z6843 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2649,(R (R Z7746 u28 28) u52 52),Z2649,Z2649⟩,Z3883⟩,⟨⟨(R u65 Z845 65),(R Z5798 u53 53),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2010 71),(R (R Z6999 u28 28) u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2957 121),Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5187 u53 53) u56 56) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u22 22),(R Z6412 u28 28),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2247,Z7329,Z2247,Z2247⟩,Z3386⟩,⟨⟨(R u65 Z427 65),Z5474,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6735,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7623,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3656⟩,⟨⟨(R Z650 u93 93),(R (R Z5647 u53 53) u56 56),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1813 u100 100),(R Z6861 u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z7764 u28 28) u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u90 Z908 90),(R Z5833 u53 53),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7102,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u57 Z3032 57),(R (R Z4904 u22 22) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28599 ok28599)
