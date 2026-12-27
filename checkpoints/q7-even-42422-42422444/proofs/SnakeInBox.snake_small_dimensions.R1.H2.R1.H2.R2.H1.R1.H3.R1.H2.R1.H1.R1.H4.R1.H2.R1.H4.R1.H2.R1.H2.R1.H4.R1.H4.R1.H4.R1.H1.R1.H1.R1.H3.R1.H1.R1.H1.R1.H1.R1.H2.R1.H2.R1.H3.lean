import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s40785 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309935) (lf 8191246189211708604484) (lf 155653)) (node (lf 87046201075363972919787536) (lf 1144042960293183594) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028256) (lf 1130491477735243802) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 6125039685380314759180) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 1053944576715079738) (lf 106507) (lf 106507)) (node (lf 96768164659336) (lf 8634112159970596012096) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217821735768159698950) (lf 111062083518506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324271) (lf 882806691967041556) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1319057) (lf 1053944574500093976) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 136355147055210) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 5534653800828964536328) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 792718203792261146) (lf 2056381) (lf 2056381))) (node (node (lf 120407194820755) (lf 9371999917527620468764) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515701) (lf 1130488177992351752) (lf 1515701) (lf 1515701)) (node (lf 136903762026697) (lf 7231871349203642138632) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260711) (lf 7969849215037097885734) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3506559) (lf 8781650089261079969866) (lf 1138823)) (node (lf 2886000675) (lf 8633995063081749282874) (lf 2886000675) (lf 2886000675)) (node (lf 869298094524989600) (lf 1130493677161185312) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029808136231) (lf 765688909446594572) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 1008916276754251848) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082649251) (lf 136352864321608) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729259970569) (lf 138000521297968) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994799) (lf 1071938082557460500) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1220629) (lf 16643702808) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 8634085152666482901082) (lf 16174686383) (lf 16174686383)) (node (lf 16040845519) (lf 828743704423596040) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 7453277327278972731424) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 136353670332460) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399648939) (lf 1130484879725854732) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245001371) (lf 7969786148149640167432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211583) (lf 101166479114282) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409392645) (lf 900805696709787676) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 1053967669613379642) (lf 12148121765) (lf 12148121765)) (node (lf 42336097181763) (lf 1130525562998865952) (lf 42336097181763) (lf 42336097181763)) (node (lf 1630363545428901930) (lf 909804097522712588) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647215) (lf 1035947770123173978) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 9372026963314640552008) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 130854635290686) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723664432) (lf 891813891356016662) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 84023517438318590189256710) (lf 136355548889112) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 1053968771943579750) (lf 1466531) (lf 1466531)) (node (lf 16175079569) (lf 7231799291609604079624) (lf 16175079569) (lf 16175079569)) (node (lf 3178765) (lf 891800694129475616) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 9371999926323713490988) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 122055186694156) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 882780300735184904) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 7969885249331675054128) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 112162266734668) (lf 188423) (lf 188423)) (node (lf 1368227) (lf 8486421113790339317824) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 1130500274633703462) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177957) (lf 693635713455046676) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574581133446) (lf 136354877988966) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 139652204838998) (lf 3288719399) (lf 3288719399)) (node (lf 8634004080183119200394) (lf 1130534361642156102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114800375) (lf 972859989864153110) (lf 17114800375) (lf 17114800375))) (node (node (lf 32437539397651) (lf 8043681221830785957916) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416606375) (lf 1144050660498456682) (lf 12416606375) (lf 12416606375)) (node (lf 118761551708356) (lf 828750301493461000) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162395) (lf 882806693040783396) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 15302557876) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 1130534358286712852) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 999906876395864132) (lf 155659)) (node (lf 123705863938193) (lf 7527136375461634375738) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421857) (lf 1130500273828397082) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 7453205258689818394636) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 105562176667712) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 9371999937318829768768) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 1130525563669954602) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110621361574202983892762670) (lf 7305766418486741418004) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1812111379) (lf 116561654906904) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 139654621462654) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 6272523563778688778248) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 999900282681540634) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8043492070650799079562) (lf 7084387488397454164012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2039993) (lf 1130496974085505032) (lf 2039993) (lf 2039993)) (node (lf 136354476007636) (lf 8781397851398063046664) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195179) (lf 891803992664358950) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 126452897726475) (lf 1071978764487688286) (lf 1204363)) (node (lf 15235063971) (lf 981886979388653626) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 96767761055776) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 8781442889593360089100) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 6346382602072256233604) (lf 136352864755784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 8634058121173113978952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514274869385) (lf 138002266783818) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452463) (lf 6493974572352735019030) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 136354072313880) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751766673) (lf 136354744451162) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101190345) (lf 7969660047360073564168) (lf 15101190345) (lf 15101190345)) (node (lf 3252619) (lf 882806692772347936) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 8486484153190006341676) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911211163) (lf 1130491476795719692) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020317460381850) (lf 891813890416492552) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3350935) (lf 891806191687614506) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 1035913685531148316) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 8855473085556978401338) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853827) (lf 1130494776941264932) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411962059) (lf 999876090070286348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 1053962168901124186) (lf 1302673) (lf 1302673)) (node (lf 103915460059277) (lf 136353670594636) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291179273090748661770) (lf 1130514570298343492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507124990128) (lf 7305766419586253045782) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 86871553228934) (lf 136351522717724) (lf 86871553228934) (lf 86871553228934)) (node (lf 103915996995733) (lf 1144042963514409066) (lf 103915996995733) (lf 103915996995733)) (node (lf 1080987069697327248) (lf 8191029983444245594120) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3293453) (lf 8191327234213792120864) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 136351925567546) (lf 4228112411) (lf 4228112411)) (node (lf 12684992669) (lf 1130485979774369812) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862875) (lf 8191246156226359771144) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244363) (lf 972874283515314224) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 123157383012448) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 136353670496320) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 1130511269750145062) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676909) (lf 7305631310497920057364) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 1080992560946429959) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 136354073313370) (lf 4228243499) (lf 4228243499)) (node (lf 1679437) (lf 138002266128458) (lf 1679437) (lf 1679437)) (node (lf 2089207) (lf 828750302701420570) (lf 2089207) (lf 2089207))) (node (node (lf 50031738707987) (lf 136349911531548) (lf 50031738707987) (lf 50031738707987)) (node (lf 16577405079) (lf 16845553686) (lf 16577405079) (lf 16577405079)) (node (lf 52232775721031) (lf 7453205256490795139080) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293467) (lf 7969885242734605287460) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 16644735156) (lf 1318945) (lf 1318945)) (node (lf 140200686117023) (lf 1130494776001740822) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818464) (lf 7969660049559096819724) (lf 193520556818464) (lf 193520556818464)) (node (lf 3514795) (lf 999917876880851032) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 8191327255104513048646) (lf 548883)) (node (lf 1008894837821505680) (lf 8855301948771138011194) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115557171377) (lf 108861986488346) (lf 106115557171377) (lf 106115557171377)) (node (lf 129757741858980) (lf 738667311682322444) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1155085) (lf 1053947875249963072) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 981901280421822536) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933166964805) (lf 138001058758704) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 7453376399873705295892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 14227783704) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 1144034160575987798) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695943) (lf 7305541231908302716936) (lf 1695943) (lf 1695943)) (node (lf 1720444884026638398) (lf 891797395594592282) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1286173) (lf 8633913990591875072044) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 1130511267736879112) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 7305676339897124077576) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 828759099868315690) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 112159246352408) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8265123232001670463546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 1130507970812559392) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 999900281742016524) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980775231620) (lf 15302557831) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695749628042) (lf 9371954905720602493000) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490495625) (lf 138004682702958) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762365821102) (lf 720658410730946582) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 810733704834072708) (lf 136354475016216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16174817457) (lf 8855491117547673960538) (lf 16174817457) (lf 16174817457)) (node (lf 16174915785) (lf 5682272789415183171592) (lf 16174915785) (lf 16174915785)) (node (lf 3350935) (lf 101165808025632) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 1053967668673855532) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 96766418878476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 101164197412872) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 882806693846089776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 837764098019508268) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 9372026955618059157562) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 1130507971080994852) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224444023324234498218) (lf 7305586274501646270484) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1433739) (lf 1035951068658057312) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 136354744336460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129206509478091) (lf 130855037943876) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023603) (lf 8191237156723686408214) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 8633913981795782049820) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 8855491124144743727206) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 828747002958528520) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 981894682009878600) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 1130494775867523092) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699612367) (lf 8191264170624869285896) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457357) (lf 891820490707484740) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13745036271621) (lf 16644472971) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879637129) (lf 8634058116775067467840) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167501956) (lf 137999850209318) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129856929895) (lf 7305658332095684329492) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 136355549110384) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 126459139752038) (lf 7449600047) (lf 7449600047)) (node (lf 13758980293) (lf 1130534362850115672) (lf 13758980293) (lf 13758980293)) (node (lf 16712122552) (lf 7969714100451206758426) (lf 16712122552) (lf 16712122552))) (node (node (lf 85232590957989897410068490) (lf 1026943870812553244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16577257623) (lf 16845766704) (lf 16577257623) (lf 16577257623)) (node (lf 1540282755513507910) (lf 6272631650169745866760) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3211553) (lf 828755801064947750) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777233) (lf 1053962171652587610) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551866543) (lf 1130507970141470742) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321377) (lf 675616916899020812) (lf 15101321377) (lf 15101321377)) (node (lf 3342697) (lf 1071978769453793374) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1071965570348154950) (lf 1138821)) (node (lf 1008911880453062800) (lf 8855337977568157040698) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 869299194305118384) (lf 1130522264061280282) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 828755799320117260) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 1144019866924613643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 136353670561864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964745) (lf 1130514568956166192) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203907735759) (lf 7969903248337021779988) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161207443) (lf 128657088397336) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 16644866134) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972619) (lf 5534689829625983565832) (lf 14966972619) (lf 14966972619)) (node (lf 1148555360443678910) (lf 747685506053357600) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18143888187405) (lf 8633941012189639344172) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814563866) (lf 122054918258696) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224209946) (lf 8781415865796572561416) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391803) (lf 8781442906086034505770) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 123154362794008) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 8855419042361449857082) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 1130514567882424352) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 7305793435686459179020) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 123154362794070) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 9371981927318366765128) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1130514569895690302) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 765694407004733462) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957683957892) (lf 16644866072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 1144050659424714842) (lf 12550840499) (lf 12550840499)) (node (lf 16174915729) (lf 6272568599774962565128) (lf 16174915729) (lf 16174915729)) (node (lf 3227913) (lf 8191237162221244547104) (lf 3227913) (lf 3227913))) (node (node (lf 846763051944411276) (lf 1117019162968637484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107381) (lf 1130507969470382092) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 7305793433487435923464) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162439) (lf 1071957878195994672) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 1053936880133685292) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 8633977051981774651456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 1130525563267301412) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177963) (lf 828747003763834900) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695879) (lf 16644866187) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 119860995244118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129206509461699) (lf 122059079008326) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 1026926278626246684) (lf 48930482233365) (lf 48930482233365)) (node (lf 828761849185206420) (lf 9372026979807314968678) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311307530437) (lf 693629116385280008) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227927) (lf 8781415881189735350308) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 1035940076561678412) (lf 14966595743) (lf 14966595743)) (node (lf 11732696719070832476190) (lf 1130507970007253012) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144037465621479582) (lf 8781623031379431981064) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3473755) (lf 972886383511928902) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205143287027277830) (lf 981886982408585274) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 1026943873228472384) (lf 12416491657) (lf 12416491657)) (node (lf 56630687883331) (lf 138001058709546) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574799) (lf 8781415872393642328084) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715081) (lf 1035913683047514136) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1080990368634110054) (lf 16040468655) (lf 16040468655)) (node (lf 15906480325) (lf 1130534363252768862) (lf 15906480325) (lf 15906480325)) (node (lf 2056427) (lf 7010528444612839030810) (lf 2056427) (lf 2056427))) (node (node (lf 102814874558611) (lf 8634112140179386712092) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107986675349635222) (lf 16846274670) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48934106505241) (lf 7453223270889304653832) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195173) (lf 8781442903887011250214) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293657) (lf 1053968768722354278) (lf 53330676293657) (lf 53330676293657)) (node (lf 9371810785588751483038) (lf 1130522263792844822) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772459235) (lf 7010456379322219577356) (lf 15772459235) (lf 15772459235)) (node (lf 3506539) (lf 8191327250706466537534) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 891820485338775620) (lf 286725)) (node (lf 123705863954589) (lf 136355549446256) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926222913568) (lf 1130493676758532122) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 828750301761896460) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 136351925231674) (lf 221195) (lf 221195)) (node (lf 101166211170440) (lf 8855473088855513284672) (lf 101166211170440) (lf 101166211170440)) (node (lf 127007083520195) (lf 1130514568553513002) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438291535) (lf 891813891221798932) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1450129) (lf 1144016568389681176) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 1144042962440667242) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 5682227753418909384712) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 882806692369694746) (lf 1941693) (lf 1941693))) (node (node (lf 120409073901723) (lf 1144050655263965212) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 1130491476527284232) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930377) (lf 7305658325498614562824) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309863) (lf 882796793409601574) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3539327) (lf 999917871512141912) (lf 1204359)) (node (lf 11208532131) (lf 1117004870256787514) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1130494776672829472) (lf 1597507) (lf 1597507)) (node (lf 1612349146718330950) (lf 8781415867995595816972) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 112710479093893) (lf 125357748478024) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361715875) (lf 1144024264971305032) (lf 129204361715875) (lf 129204361715875)) (node (lf 57730333745161) (lf 1130534360165761072) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773485263) (lf 828747003898052630) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339626131) (lf 139646433148952) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 1117015867520712794) (lf 12953460909) (lf 12953460909)) (node (lf 13893214409) (lf 7231790284410349322248) (lf 13893214409) (lf 13893214409)) (node (lf 3195139) (lf 7969786161343779700768) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 1035922479141011500) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399648923) (lf 1130485979237498892) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126021967331868874) (lf 792708308187611144) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244351) (lf 1071957877793341482) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 136354744188986) (lf 11611185285) (lf 11611185285)) (node (lf 1459208065542299714) (lf 10738270240) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 131407546245347) (lf 8191327223218675843084) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 81605370723245044590002182) (lf 1035947770391609434) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1144050658216755272) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979639883) (lf 1130534361105285182) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194349) (lf 972878684648833046) (lf 16175194349) (lf 16175194349))) (node (node (lf 10256777031044749778950) (lf 139654620758040) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466515) (lf 1080990369707851878) (lf 1466515) (lf 1466515)) (node (lf 1080987069697327304) (lf 7305586267904576503816) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3195149) (lf 8781541979780278698016) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 9372026947921477763116) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 1130525561656688652) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 8781532959386884407304) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342663) (lf 891809490222497840) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 14228553863) (lf 319495) (lf 319495)) (node (lf 1433767) (lf 8633995066380284166208) (lf 1433767) (lf 1433767)) (node (lf 125907840311429) (lf 12349390886) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177933) (lf 6125039689778361270292) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 136354878021734) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1008926177526284378) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478226456714) (lf 1130522267282505802) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712130791) (lf 999881587628425238) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 1117002669220233244) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819308711) (lf 1144050660901109872) (lf 12819308711) (lf 12819308711)) (node (lf 118761551708308) (lf 7010483398720960593928) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195163) (lf 891813892295540772) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 126458065748070) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 1130488178931875862) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375457) (lf 999910180299456586) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 7969903275824812474438) (lf 286731)) (node (lf 123708011454621) (lf 864793388808405050) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389105) (lf 138001058578458) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 7969714092754625363980) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 981890277923356679) (lf 1269899) (lf 1269899)) (node (lf 58827026571307) (lf 9372026958916594040896) (lf 58827026571307) (lf 58827026571307)) (node (lf 1035941177416278150) (lf 138000118644778) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192090855) (lf 855765300040679444) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812127763) (lf 136352864206872) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 125358956036182) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731143) (lf 6493884492663606050824) (lf 7449731143) (lf 7449731143)) (node (lf 210015244632158) (lf 101165405372442) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 8043618172539944263818) (lf 7379535393577343860780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 1130500272620437512) (lf 12953526453) (lf 12953526453)) (node (lf 136354006204616) (lf 6494019600652427411464) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244331) (lf 8781541983078813581350) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 85770966892568) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 1053944574500323386) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1130500274231050272) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 882806691430170636) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7526974222789667537028) (lf 136353133191244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 1117012567777820744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270279) (lf 138003608961118) (lf 14564270279) (lf 14564270279)) (node (lf 9372026984762366017742) (lf 828750302432985110) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525670533) (lf 1144034160575987736) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607917) (lf 8634112174264247173210) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174932169) (lf 8191020976244990836744) (lf 16174932169) (lf 16174932169)) (node (lf 3285391) (lf 891813892027105312) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 8634058105779951190060) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 1130493675819008012) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 909828288926007304) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473729) (lf 8781541985277836836906) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 136349911932956) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 9371981919621785370682) (lf 15369281669) (lf 15369281669)) (node (lf 125907571876035) (lf 1130496975964553252) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962027) (lf 5903633724897170210836) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 136354072715354) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 1144030867275890764) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385855918090) (lf 1130522266879852612) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 7969849206241004863510) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768341) (lf 7379535384781250838556) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517816152213) (lf 136355549839472) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069697294480) (lf 675614717875765256) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3162383) (lf 972865487422292000) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 116561118920768) (lf 6375596059) (lf 6375596059)) (node (lf 7084401006900703232156) (lf 1130488178797658132) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025195679) (lf 891787499989942280) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260747) (lf 8781623053369664536624) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1368199) (lf 126455917895782) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 136352327450688) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 1130512369261789222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906480301) (lf 7453205263087864905748) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 136355146457194) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 1144034166347645018) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 1130534361910591562) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023655) (lf 7010483408616565243930) (lf 2023655) (lf 2023655))) (node (node (lf 85231410240267290920763402) (lf 8486484144393913319452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819259559) (lf 16845586458) (lf 12819259559) (lf 12819259559)) (node (lf 52232775720983) (lf 7969714090555602108424) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391773) (lf 8191246171619522560036) (lf 3391773) (lf 3391773))) (node (node (lf 53328528793629) (lf 139652205281406) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 1130496975025029142) (lf 12819325103) (lf 12819325103)) (node (lf 193520556769312) (lf 666609717644263436) (lf 193520556769312) (lf 193520556769312)) (node (lf 3539297) (lf 118759604682840) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 972886378143219782) (lf 548899)) (node (lf 1008911880453079196) (lf 9371810782835944980538) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171361) (lf 1130512368456482842) (lf 106115557171361) (lf 106115557171361)) (node (lf 125909249589412) (lf 6272640659568023879692) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 42334217805837) (lf 1080969471201902599) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 1008922878186094664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259987013) (lf 1130507971886301232) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735783) (lf 7969885233938512265236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 119860995244056) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 125359358738518) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827023) (lf 7453115184498247565320) (lf 1827023) (lf 1827023)) (node (lf 140204310257855) (lf 8191327230915257237530) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143888236565) (lf 9371783753541599313964) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 1130512367248523272) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 7453250292487068925960) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 7453277332776530870314) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 14228185112) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 1026940574290886714) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1130511269347491872) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 101164465848332) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 139275) (lf 16644735111) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 136354744303688) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1130511271360757822) (lf 119310502109321) (lf 119310502109321)) (node (lf 9372026984762097385646) (lf 7969732112650693017622) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954848892909928580) (lf 1144037459110920216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16174686353) (lf 1117021365078933594) (lf 16174686353) (lf 16174686353)) (node (lf 13758963857) (lf 5903633718300100444168) (lf 13758963857) (lf 13758963857)) (node (lf 3482023) (lf 1071957877122252832) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 136354744074284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9224218816401005428890) (lf 1130500272888872972) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 1071957875511640072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178821) (lf 891813893100847152) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 900814492802809900) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 7527172407557188288576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1130511269615927332) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224444023324234301610) (lf 7969669061156398088212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1695883) (lf 136354475335776) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 8855473095452583051340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410282221763) (lf 1130534361507938372) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 882787997316579350) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233367) (lf 9371783744745506291740) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915996881045) (lf 1117021365884239974) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 7305604282303086018568) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 828755800930730020) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 1035937877538422856) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 1130496974890811412) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140202699612319) (lf 909801898499457032) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424599) (lf 999906881764573252) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 139650057429118) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 8855419045659984740416) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 1130534359494672422) (lf 1630279) (lf 1630279)) (node (lf 69826572574827) (lf 747678908983590932) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715085) (lf 139654620864638) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 128658163007594) (lf 11879702699) (lf 11879702699)) (node (lf 15906480331) (lf 14899019870) (lf 15906480331) (lf 15906480331)) (node (lf 136905708208312) (lf 720660609754202138) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 87421711769747) (lf 8486511165991677591580) (lf 87421711769747) (lf 87421711769747)) (node (lf 855785096216887446) (lf 16845881406) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 7305676356389798494246) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 136354073051226) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551866527) (lf 1130511268676403222) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272225) (lf 6125012663782550487052) (lf 15101272225) (lf 15101272225)) (node (lf 3359083) (lf 130854232637544) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 8191327257303536304202) (lf 1204357)) (node (lf 1335331) (lf 1117002671233499194) (lf 1335331) (lf 1335331)) (node (lf 869299194305118368) (lf 1130525562596212762) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616135) (lf 7305676342096147333132) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017453136398098442) (lf 918844284475113544) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129204361732267) (lf 1144030867007455304) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259986953) (lf 1130522265537675312) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735727) (lf 909808495569223700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013756563) (lf 16644735000) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1053968763756265558) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 5682263782215928414216) (lf 16040714443) (lf 16040714443)) (node (lf 1148555360443547838) (lf 8781397864592202580000) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1279039888305635348) (lf 1116998272247398444) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 172627285327898) (lf 1130525561388253192) (lf 172627285327898) (lf 172627285327898)) (node (lf 190221619118106) (lf 828759097586614280) (lf 190221619118106) (lf 190221619118106)) (node (lf 3473723) (lf 882806693443436586) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 126452897726488) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 1117012566838296634) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 118757993938976) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 7969885229540465754124) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 126452897726550) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 8855491107652069310536) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 1130522266477199422) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317723713640) (lf 7969786155846221561878) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 954862087519248516) (lf 1053968763756265496) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12148170915) (lf 136354744500320) (lf 12148170915) (lf 12148170915)) (node (lf 16175079625) (lf 6493929528659879837704) (lf 16175079625) (lf 16175079625)) (node (lf 3260681) (lf 882793494874718240) (lf 3260681) (lf 3260681))) (node (node (lf 846764701413179532) (lf 9371981911925203976236) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685107373) (lf 1130511268005314572) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 7453367386077380771848) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211591) (lf 7969849220534656024624) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 136350985707564) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368157466630) (lf 1117002671636152384) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 117111478853765) (lf 137999715991588) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726117) (lf 7010456383720266088468) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433759) (lf 1053968765702455398) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 123159530176598) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129207314800843) (lf 1130525565549002822) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 891795196571336726) (lf 1859763) (lf 1859763))) (node (node (lf 48929945329673) (lf 8486367050803601473564) (lf 48929945329673) (lf 48929945329673)) (node (lf 846776247694688404) (lf 1144050660230021222) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311307530389) (lf 6051252706886319079432) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277079) (lf 7969786163542802956324) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 136353133527116) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 1130512368053829652) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161129118) (lf 999873891047030792) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490139) (lf 999907981276201030) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490004101) (lf 981886982677020730) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 1117015865775882304) (lf 12416589961) (lf 12416589961)) (node (lf 98530627489893313900199942) (lf 1130507971483648042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574767) (lf 828759098391920660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879456905) (lf 136349911056408) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 136354878619750) (lf 11745452199) (lf 11745452199)) (node (lf 13758931085) (lf 15972810856) (lf 13758931085) (lf 13758931085)) (node (lf 2056411) (lf 7305676349792728727578) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 8855473069064303984668) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974287171734) (lf 1130480481410842632) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287234073) (lf 7969732104954111623176) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))) (node (node (lf 87045020344130017658339344) (lf 136354878357606) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 1130525562327777302) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 7305604284502109274124) (lf 15369789635) (lf 15369789635)) (node (lf 3539307) (lf 972881980096708670) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 8781541999571487998020) (lf 548869)) (node (lf 123708011454623) (lf 139654621200510) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421881) (lf 1130494776270176282) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 7010483400919983849484) (lf 15772442819) (lf 15772442819))) (node (node (lf 352267) (lf 1144016568994218042) (lf 352267) (lf 352267)) (node (lf 101166882275464) (lf 8855491103254022799424) (lf 101166882275464) (lf 101166882275464)) (node (lf 927851487757353094) (lf 118758665027626) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 110620845065368920025317422) (lf 972878684514615316) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 125357210992664) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 136355549708400) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 5903588682303826657288) (lf 6375989323) (lf 6375989323)) (node (lf 16779149500) (lf 891813891624452122) (lf 16779149500) (lf 16779149500))) (node (node (lf 120409073868947) (lf 116560313548844) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581241) (lf 1130493675550572552) (lf 1581241) (lf 1581241)) (node (lf 1117015867454554312) (lf 7969741112153366380552) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326247) (lf 7453376409769309945894) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 94567060045835) (lf 8781650096957661364312) (lf 1335431)) (node (lf 11476967587) (lf 981901279482298426) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 93469226123296) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 7969786150348663422988) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 1053952273296474184) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167055019) (lf 8265123239698251857992) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512069) (lf 138001461477438) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485231) (lf 7305604289999667413014) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670547) (lf 1008926169741606936) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 1035953273251348570) (lf 11879686289) (lf 11879686289)) (node (lf 15101190349) (lf 7305577260705321746440) (lf 15101190349) (lf 15101190349)) (node (lf 3219847) (lf 792721502327144480) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 136350985273388) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399583387) (lf 1130488178260787212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331868826) (lf 8781442887394336833544) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277119) (lf 855777394668585002) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 981870490002604060) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 1144039662160953402) (lf 15369347237) (lf 15369347237)) (node (lf 11953832472922519257092) (lf 137999447556128) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407546245323) (lf 972854492306014220) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187979) (lf 1053962166686400519) (lf 1187979) (lf 1187979)) (node (lf 103915460059301) (lf 981901280690257996) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829979607107) (lf 108864805060676) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194289) (lf 999900282413105174) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256777031044682629126) (lf 8486276978811053899804) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 136354878750822) (lf 12550824099) (lf 12550824099)) (node (lf 1008919579920498832) (lf 7453160220494521352200) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3244301) (lf 8191264183819008819232) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 1144050656337707052) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 137998105378828) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424395685918) (lf 7453376393276635529224) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162443) (lf 8781541988576371720240) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 12080701526) (lf 581639) (lf 581639)) (node (lf 1892519) (lf 1117004870659440704) (lf 1892519) (lf 1892519)) (node (lf 125908377182341) (lf 138001058676774) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177901) (lf 828750302298767380) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 1144040758250029158) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1035947775290556506) (lf 7449485359) (lf 7449485359)) (node (lf 8634058123378647646346) (lf 122059347443786) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2040055) (lf 6125039693076896153626) (lf 2040055) (lf 2040055))) (node (node (lf 50031738724379) (lf 1117004868243521564) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819308695) (lf 16845438984) (lf 12819308695) (lf 12819308695)) (node (lf 117112082825364) (lf 7231844327605877866504) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244315) (lf 972878685588357156) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 128657089003626) (lf 14966841503) (lf 14966841503)) (node (lf 17114341567) (lf 1130491477466808342) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818520) (lf 7305577262904345001996) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408225) (lf 111063023288394) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3539313) (lf 909835983359918150) (lf 548875)) (node (lf 123708011454609) (lf 8043645209526441345082) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389089) (lf 1130507970409906202) (lf 106115691389089) (lf 106115691389089)) (node (lf 130307497435301) (lf 720652913172807692) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1400971) (lf 1035933476472012864) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 954875284610973768) (lf 58827831877675) (lf 58827831877675)) (node (lf 1035941177349128326) (lf 130853293113386) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735787) (lf 7305793440084505690132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 116561923375128) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 1053962166686400598) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 828739306377019400) (lf 7449862223) (lf 7449862223)) (node (lf 210015244632126) (lf 7305793443383040573466) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 8043618171440365453450) (lf 8043618180232095678508) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184565) (lf 138001058430984) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354476007624) (lf 828755799051681800) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309867) (lf 8781559997477323096102) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 94567060045848) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 136351924797498) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 138001058627616) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 891813890684928012) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046280383705464964) (lf 14228185174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 9371927884122838220872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490512009) (lf 16845832296) (lf 13490512009) (lf 13490512009)) (node (lf 9372026984762366017710) (lf 7010483406417541988374) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 125359358738456) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833297) (lf 8855473103149164445786) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079631) (lf 666607518621007880) (lf 16175079631) (lf 16175079631)) (node (lf 3293443) (lf 972878685319921696) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638229) (lf 1117012565898772524) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029098) (lf 1130494775330652172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 972878683709308936) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 8191327239711350259754) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 136349911965724) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 8855491099955487916090) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 1130500274499485732) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411765419) (lf 6124994653782087483412) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 1144034161180262490) (lf 1695889) (lf 1695889)) (node (lf 103915728511117) (lf 136353132757068) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291233317385788735498) (lf 1130525565414785092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 855766399552307222) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 7527109337371195686940) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447589) (lf 1144046262049292400) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069563076752) (lf 8781325793804024987656) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3211535) (lf 999887085186564128) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 1053947878001426496) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 1130491477332590612) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 8781541966586139164680) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293515) (lf 972881985465417790) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 128654941151338) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 1026940574693539904) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 1130514568285077542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8855504637150434525356) (lf 7969714097152671875092) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473609) (lf 1144042956669141003) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 136354475966560) (lf 4228243495) (lf 4228243495)) (node (lf 182524098199620) (lf 122060286967896) (lf 182524098199620) (lf 182524098199620)) (node (lf 136905775325369) (lf 7305631313796454940698) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590831888008332066826) (lf 1117012564825030684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819161239) (lf 16845684774) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 8191075019440519381000) (lf 48934106488855) (lf 48934106488855)) (node (lf 3473693) (lf 891802893152731172) (lf 3473693) (lf 3473693))) (node (node (lf 35736342732825) (lf 16644472918) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325087) (lf 1130500273559961622) (lf 12819325087) (lf 12819325087)) (node (lf 15101321433) (lf 7305586270103599759372) (lf 15101321433) (lf 15101321433)) (node (lf 3457383) (lf 1071975470918910040) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 8781623065464292442182) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 8265042167208377647162) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557105825) (lf 111061009776666) (lf 106115557105825) (lf 106115557105825)) (node (lf 1062975421309026468) (lf 7305658327697637818380) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 80999653353768227677749252) (lf 136352327852096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 1053958874459881544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 1130511270421233712) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058063) (lf 8191246162823429537812) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 123159530176536) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 136354475016278) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1958095) (lf 7969624018563054534664) (lf 1958095) (lf 1958095)) (node (lf 140203773386943) (lf 972862188887408666) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236557) (lf 7379562415175108132908) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 1130514566271811592) (lf 34638576050203) (lf 34638576050203)) (node (lf 190221820584010) (lf 7969759126551875895304) (lf 190221820584010) (lf 190221820584010)) (node (lf 3244337) (lf 7969786166841337839658) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 9060401176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315075282931302404) (lf 8486484160886587736122) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14161600707) (lf 108862389141536) (lf 14161600707) (lf 14161600707)) (node (lf 197919140266056) (lf 1071957875780075532) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 139271) (lf 16644735115) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 8634112164368642523208) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270217) (lf 1130512370872401982) (lf 14564270217) (lf 14564270217)) (node (lf 9372022478413690945710) (lf 7305658333195195957270) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087519248530) (lf 126459138850840) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8855301943827497320592) (lf 9371999951612480929882) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16175079629) (lf 6051207670890045292552) (lf 16175079629) (lf 16175079629)) (node (lf 3178761) (lf 7969849211738563002400) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228692) (lf 8634112148975479734316) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9224227823600260169882) (lf 12349177868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701855) (lf 7305766411889671651336) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195205) (lf 972878686393663536) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 94567060389932) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 8043681241621995257920) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1130512369127571492) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224435015574619766954) (lf 675621314945531924) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1302663) (lf 136354475368544) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 1117021364139409484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129206375243971) (lf 1130514570432561222) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056403) (lf 7453376400973216923670) (lf 2056403) (lf 2056403))) (node (node (lf 48929945346057) (lf 7379562406379015110684) (lf 48929945346057) (lf 48929945346057)) (node (lf 846777897163571364) (lf 9371999958209550696550) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569923) (lf 7453178234893030866952) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 7969759141945038684196) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 136352865091656) (lf 10805829783) (lf 10805829783)) (node (lf 96114251527134608856825886) (lf 1130500273425743892) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621479630) (lf 8191327221019652587528) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3359067) (lf 107764488405060) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 864793387331960839) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 1117012567240949824) (lf 12416589989) (lf 12416589989)) (node (lf 47834058006599) (lf 96768432144426) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929871) (lf 7305676346494193844244) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 116558701756440) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 16644866260) (lf 11879702695) (lf 11879702695)) (node (lf 13758980237) (lf 138003608305758) (lf 13758980237) (lf 13758980237)) (node (lf 16711876792) (lf 7305649328194964455450) (lf 16711876792) (lf 16711876792))) (node (node (lf 102815008792731) (lf 1117015863359963164) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974287270054) (lf 16845946950) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348809) (lf 828752500516749320) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 7453250308979743342630) (lf 3277089) (lf 3277089))) (node (node (lf 35736342700049) (lf 136354475704416) (lf 35736342700049) (lf 35736342700049)) (node (lf 17114325167) (lf 1130512368188047382) (lf 17114325167) (lf 17114325167)) (node (lf 123709958062240) (lf 6272586616372495335436) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391851) (lf 7969885257028256448574) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 972888577166475338) (lf 1335429)) (node (lf 2617548835) (lf 9371846811632964010042) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305052832) (lf 137999044902938) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616103) (lf 7453250294686092181516) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293082253) (lf 109960223178824) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 981894675970048072) (lf 129204227498147) (lf 129204227498147)) (node (lf 57730333745221) (lf 122057602613296) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773485287) (lf 972858890352525332) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 119852807929880) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 139654620758102) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 5903624711100845686792) (lf 14966972615) (lf 14966972615)) (node (lf 1148555359906676926) (lf 6494019613846566944800) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1279038238836817932) (lf 1117002670293975084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 137997836943368) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 7231916385199915925512) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506491) (lf 891813892698193962) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 16644104216) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 9371927876426256826426) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 1130522264463933472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 199018987479114) (lf 8191246158425383026700) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 385055) (lf 16644104278) (lf 385055) (lf 385055)) (node (lf 1351106279510458404) (lf 1117021363870974024) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829174317131) (lf 1130525565012131902) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657386792662138928) (lf 792716004769005590) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1237015) (lf 1080990361923141656) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 1144039664711090272) (lf 12148170899) (lf 12148170899)) (node (lf 15101141137) (lf 828744803935240200) (lf 15101141137) (lf 15101141137)) (node (lf 3293449) (lf 7453376406470775062560) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 8855491092258906521644) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 1130512367516958732) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451359) (lf 7969876220142187741192) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227975) (lf 855780693203468336) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 1144008872681259052) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269638) (lf 954875284074102848) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125907571875973) (lf 1130534359360454692) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726093) (lf 7305604288900155785236) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695903) (lf 1053968763756265483) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 128657088397398) (lf 1433647) (lf 1433647)) (node (lf 129207314768067) (lf 138001997692998) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 8781541974282720559126) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233353) (lf 1116998271173656604) (lf 48930482233353) (lf 48930482233353)) (node (lf 846777897163456660) (lf 1117024664687607914) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 117112149942421) (lf 6125039683181291503624) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 792723701350400036) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 119860995981402) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 1130514567077117972) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144037465621381278) (lf 1071931485487693832) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3539291) (lf 108864000032838) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13490069641) (lf 1053944574500093959) (lf 13490069641) (lf 13490069641)) (node (lf 828759099600830600) (lf 1053967670016032832) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217785703672605851654) (lf 1130511270018580522) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 7305703368091958116372) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187977) (lf 136350984929304) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 1144040763417411686) (lf 12819226795) (lf 12819226795)) (node (lf 15906480269) (lf 138004682096744) (lf 15906480269) (lf 15906480269)) (node (lf 2056379) (lf 7453250302382673575962) (lf 2056379) (lf 2056379))) (node (node (lf 120409073885339) (lf 8855491083462813499420) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107989973884518550) (lf 1130484879457419272) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622493385) (lf 738665112659066888) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211559) (lf 101166210678822) (lf 3211559) (lf 3211559))) (node (node (lf 87046200935750735069642768) (lf 1080992565509881962) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 137998776467478) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 7453178237092054122508) (lf 15369789603) (lf 15369789603)) (node (lf 3244399) (lf 7453376426261984362564) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286727) (lf 3408241) (lf 972885278631592004) (lf 286727)) (node (lf 106113677893777) (lf 7379562422871689527354) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421873) (lf 1130496975293464602) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 7305631306099873546252) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 1144016569262653498) (lf 614411) (lf 614411)) (node (lf 101166882259080) (lf 1117021363334103104) (lf 101166882259080) (lf 101166882259080)) (node (lf 8486430125394151096454) (lf 1130522265135022122) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110621361578709332299202606) (lf 101165002719252) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1543675923) (lf 136352327270424) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1144046260975550576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 6051162634893771505672) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 972878684917268506) (lf 2089087) (lf 2089087))) (node (node (lf 6862900449933387776138) (lf 136351522848812) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 1130494775062216712) (lf 16711688377) (lf 16711688377)) (node (lf 123159866671304) (lf 747672311913824264) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162411) (lf 7969885243834116915238) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 123154362793995) (lf 1071975465952804952) (lf 1597575)) (node (lf 12013838499) (lf 136353670447162) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 1130496975696117792) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846534) (lf 792710507210866700) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112711552966797) (lf 136352864723016) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 8486484168583169130568) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125765) (lf 138001998348358) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773452495) (lf 6051252714582900473878) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136283283) (lf 125358956036120) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 1053967671760863322) (lf 16174686381) (lf 16174686381)) (node (lf 16174932173) (lf 7453151213295266594824) (lf 16174932173) (lf 16174932173)) (node (lf 3227907) (lf 8781442900588476366880) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 1026940573351362604) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911276699) (lf 87970325725196) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331803290) (lf 882806691161735176) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309887) (lf 7453376411968333201450) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 1035913685262712860) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 8634112156672061128762) (lf 12148056197) (lf 12148056197)) (node (lf 11953832472922519257092) (lf 1130534359092019232) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407546245291) (lf 8781623033578455236620) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187975) (lf 1053962168632688730) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1008922878454530124) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 1130512371275055172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177905) (lf 101165136936982) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671546515) (lf 8855211860285916020764) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 136355147186282) (lf 12550824083) (lf 12550824083)) (node (lf 1080977173958426768) (lf 7969669054559328321544) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3260685) (lf 909815092638990368) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 1053944579466543162) (lf 2080595991) (lf 2080595991)) (node (lf 12685058205) (lf 1130534357749841932) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195727) (lf 7969885227341442498568) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195211) (lf 8191327243009885143088) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 119858848129114) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 981901279884951616) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 1130507971215212582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676941) (lf 7010483405318030360596) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 1144040757645852683) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 1053962173800071258) (lf 3154468903) (lf 3154468903)) (node (lf 8634058124478159274122) (lf 1130525565817438282) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114783975) (lf 6272613645666841002010) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738740763) (lf 136353670201372) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577405095) (lf 16845471756) (lf 16577405095) (lf 16577405095)) (node (lf 118761551593620) (lf 7305631303900850290696) (lf 118761551593620) (lf 118761551593620)) (node (lf 3277083) (lf 1071957877390688292) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 131955623886960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117039) (lf 1130493676490096662) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457315872) (lf 7453151215494289850380) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490145) (lf 1071967774337515594) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 8781560015069509140550) (lf 286739)) (node (lf 864779649745649808) (lf 8633941019886220738618) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691323553) (lf 1130511268944838682) (lf 106115691323553) (lf 106115691323553)) (node (lf 129757741859012) (lf 7969732107153134878732) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1663115) (lf 1053947873035026443) (lf 1663115) (lf 1663115)) (node (lf 32438747488291) (lf 1117004871196311624) (lf 32438747488291) (lf 32438747488291)) (node (lf 1646665) (lf 1130534359763107882) (lf 1646665) (lf 1646665)) (node (lf 132507192090831) (lf 882786897804951572) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 136353132675096) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 136354072313942) (lf 62125695672337) (lf 62125695672337)) (node (lf 1695947) (lf 7231754255613330292744) (lf 1695947) (lf 1695947)) (node (lf 210015244501054) (lf 7453376403172240179226) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 8043618172539877081226) (lf 8486340038001930223660) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 1130507969201946632) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454554312) (lf 7231889363602151653384) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375405) (lf 972868785957175334) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 109960223064088) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 1144016568389910586) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 104464342564896) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 972878683977744396) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7527046286980976582794) (lf 119860995612762) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913990596238000266) (lf 1117015866312753224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564270277) (lf 15973417070) (lf 14564270277) (lf 14564270277)) (node (lf 8855513644349823500462) (lf 7969714098252183502870) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283269) (lf 1035951066443415576) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460881) (lf 9371981937213971415130) (lf 12953460881) (lf 12953460881)) (node (lf 15101173961) (lf 8781316786604770230280) (lf 15101173961) (lf 15101173961)) (node (lf 3318163) (lf 999900283084193824) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 8486511174787770613804) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 1130496974353940492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 999900281473581064) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522881) (lf 8781623050071129653290) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 837764092583575559) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 9371999934020294885434) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 138001058660388) (lf 125907840311491) (lf 125907840311491)) (node (lf 9224444023324234498250) (lf 828744804740546580) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1302667) (lf 1144034161448697946) (lf 1302667) (lf 1302667)) (node (lf 103915460010125) (lf 1117012568046256204) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 138001863475268) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 7305793441184017317910) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346069) (lf 8043618171436002656284) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916265447573) (lf 139654621593726) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698586323) (lf 5903651732698609958920) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 1071944679627227168) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 136352328220736) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244511) (lf 1130493676355878932) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202833862815) (lf 7969903241739952013320) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440973) (lf 104465953521726) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 16644472967) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 8486484164185122619456) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172895966150788) (lf 1130525563401519142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 720657311219318804) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 1144042957541720170) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1144037464882528352) (lf 7449468967) (lf 7449468967)) (node (lf 182524098150412) (lf 1130525566756962392) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712122584) (lf 7453205266386399789082) (lf 16712122584) (lf 16712122584))) (node (node (lf 85232590957989897477251082) (lf 9371927859933582409756) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16577454247) (lf 16845717546) (lf 16577454247) (lf 16577454247)) (node (lf 52232641372183) (lf 720650714149552136) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 972867686445547556) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777241) (lf 1035947773143072858) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325179) (lf 138001058545686) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179297) (lf 7969669056758351577100) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309929) (lf 122058139566174) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 999907975907491910) (lf 1106053)) (node (lf 1008911880453079184) (lf 8633977048683239768122) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115288670369) (lf 1130514567479771162) (lf 106115288670369) (lf 106115288670369)) (node (lf 129757741613220) (lf 7969741114352389636108) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 81000833945388945089052676) (lf 136352327884864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 1080980472224153672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57730333745223) (lf 1130512369932877872) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058031) (lf 891794097059708948) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 15302557720) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 126459138850902) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 13893198023) (lf 630578721601978376) (lf 13893198023) (lf 13893198023)) (node (lf 1148555360443678942) (lf 7969732118148251156512) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15944730714125) (lf 1026926279699988524) (lf 15944730714125) (lf 15944730714125)) (node (lf 172627486793770) (lf 1130522262853320712) (lf 172627486793770) (lf 172627486793770)) (node (lf 190221820583962) (lf 765686710423339016) (lf 190221820583962) (lf 190221820583962)) (node (lf 3309873) (lf 792726999885283370) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 119855827861528) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 8634058113476532584506) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 1130512368859136032) (lf 15235342531) (lf 15235342531)) (node (lf 197919610052680) (lf 855760901994168332) (lf 197919610052680) (lf 197919610052680))) (node (node (lf 253969) (lf 119855827861590) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 8855473093253559795784) (lf 26941055131661) (lf 26941055131661)) (node (lf 972888033719779464) (lf 111063425695806) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 7305676347593705472022) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 128658162139160) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1482931) (lf 9372026973210245202010) (lf 1482931) (lf 1482931)) (node (lf 15101173905) (lf 6124994647185017716744) (lf 15101173905) (lf 15101173905)) (node (lf 3211529) (lf 7305793446681575456800) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413228684) (lf 8855473077860397006892) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559227) (lf 138001058463756) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 7969849198544423469064) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227973) (lf 101166881767472) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 1035922481624170540) (lf 11074183301) (lf 11074183301)) (node (lf 1324083581831888902) (lf 8486403099391829803072) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 112713432342661) (lf 1130514568150859812) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224444022773874507946) (lf 6125012668180596998164) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1433735) (lf 16644866183) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 1144050658485190732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129207314784459) (lf 1130522267014070342) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056371) (lf 7969885235038023893014) (lf 2056371) (lf 2056371))) (node (node (lf 18143619751945) (lf 8043645193033766928412) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163571348) (lf 1117024664419172454) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569875) (lf 7969687068957837836296) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 765702103586127908) (lf 3162391) (lf 3162391))) (node (node (lf 12819112095) (lf 116561924227148) (lf 12819112095) (lf 12819112095)) (node (lf 11732696719620923834398) (lf 138001058529300) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1008928926708908190) (lf 972852293282758664) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391835) (lf 909835988728627270) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 900822189384204346) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 9371927879724791709760) (lf 11879620745) (lf 11879620745)) (node (lf 56630687899719) (lf 1130500274902138922) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574823) (lf 765693307493105684) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187981) (lf 125354794778648) (lf 1187981) (lf 1187981)) (node (lf 12819243183) (lf 1053968770869837926) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 130856782774366) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089211) (lf 7305658335394219212826) (lf 2089211) (lf 2089211))) (node (node (lf 120407194837147) (lf 136354743943196) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107989974287270038) (lf 16846143582) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287348761) (lf 7305649318299359805448) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178789) (lf 8781415882289246978086) (lf 3178789) (lf 3178789))) (node (node (lf 53328528744465) (lf 16644866228) (lf 53328528744465) (lf 53328528744465)) (node (lf 17114325151) (lf 1130514567211335702) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 828747003226963980) (lf 15504023779) (lf 15504023779)) (node (lf 3457387) (lf 891817186803892286) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 999910174930747466) (lf 1597573)) (node (lf 2885984291) (lf 8043699252721969889338) (lf 2885984291) (lf 2885984291)) (node (lf 869299194036617376) (lf 1130534358689366042) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 7969759128750899150860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479126669) (lf 981894679258415176) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 1008916274136924232) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166948361) (lf 1130525564072607792) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994831) (lf 999880488116797460) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7748434236364146507923) (lf 123151745466392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 1026943874973302874) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 6124985639985762959368) (lf 16040714439) (lf 16040714439)) (node (lf 9408965512754617893054) (lf 7305676353091263610912) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521223397525) (lf 1117004869317263404) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559963) (lf 1130534357481406472) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 7305703361494888349704) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522875) (lf 972878685991010346) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 16644136984) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 9371954898024021098554) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 122056528871456) (lf 1613893) (lf 1613893)) (node (lf 199018987479082) (lf 891789699013197836) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 647199) (lf 16644137046) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 9371999941716876279880) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 50032947060803) (lf 138001460822078) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317723713584) (lf 882806692101259286) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256524826167014998022) (lf 136355146186776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532083) (lf 1144050659827368032) (lf 1532083) (lf 1532083)) (node (lf 16174882961) (lf 7010438362724686807048) (lf 16174882961) (lf 16174882961)) (node (lf 3326217) (lf 7969885240535582031904) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 1117021361991925804) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 1130514566540247052) (lf 12953559221) (lf 12953559221)) (node (lf 69825364418639) (lf 8191237149027105013768) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260743) (lf 882802290967740464) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 109963243479112) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 1026932878112030784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 1130496976098770982) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726061) (lf 7969687075554907602964) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 1080990361923141643) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 16644735062) (lf 3288719403) (lf 3288719403)) (node (lf 8043708269824413548682) (lf 130855172161606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1126035161941164210) (lf 8191327228716233981974) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1269787) (lf 9371810766343270563868) (lf 1269787) (lf 1269787)) (node (lf 12819308723) (lf 9372026982006338224234) (lf 12819308723) (lf 12819308723)) (node (lf 119311307415701) (lf 6493974564656153624584) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326231) (lf 8781442902787499622436) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 123159530864736) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117051) (lf 1130525562193559572) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144036915530023070) (lf 6124985642184786214924) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277151) (lf 1071965575314260038) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 1053944574500093963) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166882275492) (lf 136354744238144) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768226848774) (lf 1130512369530224682) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324303) (lf 792714905257377812) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879587985) (lf 16644472856) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1080992567657365610) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 5460866824533992112136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 8781415875692177211418) (lf 2056429) (lf 2056429))) (node (node (lf 102815008776339) (lf 1117021360918183964) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 1130485978969063432) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930389) (lf 6272640657369000624136) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972919820304) (lf 136355146793066) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926223028272) (lf 1130534358420930582) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 7969687071156861091852) (lf 15772475619) (lf 15772475619)) (node (lf 3285391) (lf 7969885260326791331908) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p40785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c87e8c06a2c7304c8468c16a2c301cc000813e862f0c5c061515f812a4576189915b8e86456640a8792a27f023c89ac50f01c126ae4d5826b13560c04044912f16f244fc0de81e503c207740eb826d17de44d46485157a296030a89ad14722694556407875895071be437b8a8b150a19f454151538dfe1b228a5c759101e1d3a89acb8d00c20b940768c2d181644d40a8810b0ea241c409f513f860243344d58089225e01ac5bc87010dfa1bdc1fc80e107f610841b681a1227e0acc8a543178ea60c5c3978796a2971bec37b914b208e45468a78c1b039e2f8a8a7c1c703962fea8a5d14b19214536002847ca297451c28080070a2203b437f86fb04da09945c08b930d922e7428790590d72186c596400785ca1bec37c831321b61e44003806100ca1c845f58bf50f0e423414a91498c762fda8a3c083010a301a89fc22300a6022438086ff0dae1b5436980ad22820d5c08f825320da113c30749ab86020224897806b16f21c0437f86fd0dee1b5c36a82d304c226ac1fc83fb06c60db4866842101c206848a0811f227e31e45f78c9118160bac0e380830a02022436a86d300c2436c0768b8d0092143c28880ad20da13ec21e51459812071c5f65143980e071c5f5513f992244fc6275141811206ac868513f856a31e289ec7c7099144ee409875693571c0437f8301011244bc1698b79019206f40f281e103ba075c899808505d626ac6268be71806308462c80ef0a1a2f3c87f8151189e09cc5c24bcf811206440c980a900a22f3a4d5cb7906020224897913305d602140eb81e103ca06f44d58c2b17da327c286913922762e2a87fc06121fd44ee1398c90a273018401e80eb02a2435603980c321aa1cd24d5cb79060202248979133043e075c0ee81e103ca06f406e87010dfe0b4c15a8363135544de2b78144a26b2fbc65580610a1a030a4d5c0890df61be45f78061135643bc654513386c631e2898c6b919151d9e3ff876693570bac04286fb0df2141c31d89ab052a1e24392874d018603bc60085931881433638086fd0dee032407990cc98a7314c5c2849518a944be37e86f904560ac2896c21f010a13ec27a8cd319d6011c2138014a23f0fec88f512b81861d3c894c7290efe4382893c2f70dfa1bdc19183f8a24b0b8403190eda1da030a891c7290efe095a890c1c7027d06860d09108a23f0c4c8428256a23b204c3bd511b902a1d8a88cc7010dfe1bf437c82d705b6023417e9117844a0ac288ac1d70dfa1bec37b85df0baa037c10583f8a22714642ef511190261ee2887c1d70dfa1bdc17b840f07f11f2e3b387ff0f9543b68768752a21b1bf437b83f901c20fec28081fb2217030c86a876ea2131bf437d91078116062a869d0d3032a02245e351058dae1b2c034806b06f1440e390873500e5440637e86f703ae10341fc50ff8216030c3a5874d0e9e1c8439287290ede1d8c3ac81fd02da16bc0a050fd83ba432287dc75b21f31ffc3c050f7827e01cc87ac75710261cd2879c4e9098d43c637e86f921cb023487250ef89ea138a834c08f20d143b612b90eb8e5e1e0a874c81d0feb205c3fa50e78f06030c3978752a1bb1bf437d90dca1cb0bf415650e381164372870c22104ad437e2ef8cf8a1bb04540c750db8626436606190d78f224356409874aa1a706440c9819517c22f1c868c0510151433e37d86f90a121414404cce1211a33aa35ec81f0d7a1cce3998808a19b10841fc50cb8b722692845c2492115432637e86fb218f022c0c750c58a3a177a861c6d30d9618a2860c6fd0df21bdc18286b501ba0fe285fc6ff0df21bdc1f083310d9242f628a86b4a1771a4c38c50b988a6158285bcedd1d6a187476d50b58b021bba859c1ef0bcd42c60b2819aa15f040410a50ad8dca0e1e1c386f0a1570cdc1ab50a983ca0fe406f85dca14b1b9485250a7845200d2852c3910de5428e08084208f3b1f6c3f4879c8fab206c3ea50a18dfa0ebc1d883450555427e01780310c11427604f8209036d426e11782ff055542663699038a12f0bf4154481985f60aaa2a6c70b0d76206440d88048a87150c066854ca12b006c0188468844f089c1129080a1270ebc840808d044a0bf41555091844a0b14154508f86960444098508d811e145c21984e6a1170e2c844c3bf06a9421e18a90858ef6420e409879087671bf41dd83b2a1031bf41d9507f819203342eb507d83c6175a83dc6f720f30f043825077819a0374108507580da1212839c06701f201fa838c7ff0eb541be1dc833906a941b606980d9006908a611382290dbd41ae0368517090941a628c84e6a0cf0d44098506580ce0404831c4b500fd418607c81d5041d417e29080e0a0bb07642eb505b81f2075410850598b221bdc823904aa0af04340994219818e035410a42138432032410950558dc21bca829c5f120a3144c2a5504f8dee1be437e8a4ea09b0be4359504b972a164c5cd50498492185a820c08f085a41022ecc51100da129421584868bab176406e85d4a08f07642f885130bb541160338511095a121a821c06701fa12c403f504189e2143c26f503f8a2212b4242503d84a208fc01a503b87921c1281cc3c30e0940de17f82aca06b08ac154464189821902819c4c10b3514a6294853d01c140c640d8818a05f04740c4502d8aa2154c01a46c1861a1b02815c5af0b29) (ReplayFast.packedGroup 6 0x1ee63808049009606e2059c9ab22ea1b2c369863116f2011c172848f2322446487880b3175e317c63f80e90a161cbc5c486ff0daa12c425a86c9191615848c6472f8072469c03b82590e6a004c39087b908f902ce0f0916f232244648789147091e26ac36586d30c622de402382e50df61be437b80b323161cbc047850f09c614c48d482b7136a26ec33989b6a35345d45d68bbd16f602ec28591a681671bec37b80ef01da03a45d48b7b208e02ca8c8c48f13561b2c369863103c245bc0238b79232246648a391a50e5e1cae287872a8e5f0b9437d86f9222a1cbc07780ed17062e045ca90590c762caa88ac5070a163352397d1750dfa1bec37c872f18d6304c66a80bb0c761dfc5238b2b0e52059c8cd472fa35202ec3c191a70e5e2e543e09114a3531bf437d86f9180a31b431d8429148e2cac23e81670e631f0c06187310ea9469e3bd87830e421cbc39a87c1229946964d59199011245d45bc804705ca317c63f8b890a1603b407b91a301be1cac641842908fa1ee43e087210e5e1cd43c18077000609628d1c1e122de301c8a3806901c2144c8d0c25d1912467e3bf81cb233b1ca48cdc74f0185466604486fd0df20bf415682c706ca09f28cbc0c30e961d3c39087290e6a1ef48a6d14d00ed46464d58b79008e462c8c85195818611f43a79193901e1ef2877c1e122de1bf437b83f907f60c643c887210e961dec061825d21dd464604486fd0df20d9413f8c7905fa0b1c156518f86ca09fa8c5c48f0d961b4c31882e50dfe1b5425884b50d9215848c5918d8d722be28c5d17519ba333c638850b084a02ec23e91858f061f843e0517580c6019463550ef82ce301286ec2591347086c15840b3816602d61b28caa816702d417280b301760d9463240bb84420962059c0bb016a1e0c39787c101660d9465340b3891e11f423f84250ad212c425a8cca808f26ac5bc8c611346437405980e3008e07848c28c7721de45d288ac42908f943be024822103c245bc60482ef222a1df439290ef193e461e289916aa22b0bbc0319114a2eb0d9414250ef811245fc3c487c722ea1cac64c863b0b260a5426582b317ab13a4056472b81121bec37c90ee808f437407180b713462de44d58c6105de018c5f68047230a31dc1109187171603ac61581a11812095c08587810e561d6c09f814d19222f5420681ab8356083a8c3c9ab16f2268c023918521ba038c648804918c231dc04487010dfe1b4c36582790c52328430882d30c3a461c0565189851a29228c3c6f909ea32648c1c63b1681011e5f690dd01c602cc4d18b7922fe26ac63082ef0da61b2c06d80dd03ca07740eb8c9f181230ac08580eb1716411413c86291942187402350458dae1b2c1bc40478092022403187010dfe1bf437c8c4d043a09643be87830e4a1cbc39187c1208a00cc21182b1002a0b4c02380ad09f63252822c6fb0df2139c8228c99192e4516214856f090143764d1808916f245fc4d58c6105de018c37e86f921ba036c0de81dd1812020c061874f0e521dfc650861d04b2086c11082b118ed43764d18089135631845bc9183230a31dc8c380df231243748a2518984420bbc031911522de30248bf82ef00c61dfc394874f0186072c8b58c9ea30f26ac6308b791346461463b82210112460c8bf82ef00c61bf437d86f90dee1b5c36986cb07f20e1488290cd06f2095c070916f0efe3024394874f0186072c64f851d0a3218c464b8c990c4218ec52381671655461604486fd0df21bdc17e82ad058e0fe41c2827ea3071bf437c8083010a302463b90c905fa460601782b0a28b45fc177806301861d3c394877f00c61bf437c825721c2086c63b82fd0561437604490dd228a45e60d08c2aa1bb06fc0e08c0921ba2fb288ac2591937187465049a39356318488c90f118ee08845d98b7922fe0bbc03186d30d96095c3bf87290e9e326c31489a2993702040de81d70186039c61549a398c244648788c7704420bbc03182570efe1ca43a7877d0e4a1f1c5d9808122fe1bec37b86d70d96445406180e301ce03946158b8b208e45e464f837917da0e1413c8217189a32842f982b90c3a326c2b589a2a2ff1bec37c85070a1645f664c908d192d45e68b78c0900d244648788c771766020437d86f7208e040464f850d018603945c5917522f20f848bdc0e1005205228bcd16f00d21c0483081b922ef04340a451758a1a143c2888c99192e45ce31d84290b26133288ac6fb0dee44548b78c09039606fc64f9171a08e30aa8b7c08b21b945ae37d86f70bbd44560de8bed228a07040e791091856445464f49ab96f21bf437b8301135644648b5916f037a0fe41c2836d04ca3244380842107f606f405b82eb010a01ac37d86f7176e0adc42b83130f221e4c39087250f0e1d0c823810122a20384884819f0a1e064404a800300820a5431d8bdc93871be437b89b7138626f28b7cb7922d626ac88c90f1060201ac37e86f722e2075c88083f906da09946488bb707f60adc8b7850110ae217608080e090af1be437b885d10b219f442b49c38cfa270a8b8c3010e021bf437b836308420fe41b681e519220bac0428bb7056e03a46558bef0a1a0184061874b0e421e4418a86b9195945be04282b701d2001a8b6d08d19b545ae4d5911921e244ca8b4c759027d459e37d86f70a1a411c6445165820a)) (q (ReplayFast.packedGroup 6 0x2f9487e80ef17c606fc89251a58c76468a8acd1590629468e37f86f90da61b2c364862917fa468635c861d16a1467e4d580b3208946462b58b0ca31f0ad45d55073809641ca8c1c03b00e52f564d58b6c918b1b5c365910106f102ce4d588c5016516d6636862119a902ce05989ab0b6a2f548c18c6ca31320543a150d9a1b20c528c1c9ab16f21be437d908d18d6454e30d8c70a27b03a4877c72b17592f565bc80b30b6a1bec37c861d17aa42346744bd596f22dd6310861d19b926e637d86f9180a305c310908d182516d60f0916f016626ac5bc85b5180a187460e45b593562db45bc81e1016618842da8b7512d62dda2dac0b316f216d431d86ff0df61be437b8593166a19dc3648b308b6b07848b7914701662de402382e513561bec37c8c5f180e018c3108c7f211a25ac4dc8c831912141c0e5859301861d343a787250e521d8c3e3877f0b6a095c15986f90df6188463f908d1906141c37b800f002608740b684cd098e312c0c8867d0126233c5d78b5581ee2c8602980a88b6b018c28382e501861d3439287c70e961c843c89125062a004c33884cc816707848b78b79008e0b944d586fb0df202cc846896b0b6a231462f8c89180e320c28689bb810e26e403181e112d646824d4c9a9018526e603480e301da03a45c48857175d26a63a787290efe0972462c6fd0df2023417e82ad056208dc8c745b583c202cc4b5916f16f2011c17289ab0b6a231431d89af180a26a463749af810a018c11080bb052a1df440a878893532de44d580470166231431d86fb0df21b4c365859311d318a459548c5810a07844b586f90df642348b78069182e31b467381cb0442143489280e301da03a45ca8bbf10af0124344c4ad00fd16d6042896b0df21bec846916f05ca0acc15a82b710ae1ae4186830f0b6a305c6368ce70396018c05d850d21cd16d637d86f90a0e18ec47485b500c626a446245b58a0e18ec4748085232216d4394877f017631c22dec20b084116d604486fb0df21d3c3fe80c30d12072c2da81c50b7a300c5908c0114e2014c07b820b015123a60428bc318b231bc044805300c603dc05680bb09d213ec3be8ccd0e4a109c89e485792d645bc17288570a0e18ec34287fd0e521dfc4748c6f00c602ea474c6ff0d921bec37c88e9166202ec4d4c5931809215e15b82b5056602144b586f90df642341728bbf18da315c67380630176014c286877d0efe1c9439487630e9e1ff4342828d10ad25ae28e916a90af022437c86fb211a45bc60b82e501ee1444054916b0322339c28681cb018605ac0778109187245045ee40b383c245bc5bc804713561bfc36986cb0c6225ac42b80b313521b244c749a9856a0acc042917505ca1bec37c86f70d72462c187828d16aa2cac33c80f70e5626a40618167183926a6044808522ea1d343a787250e521f1c3bf80bb18d631b462484290992014c5ea498f8dfa1be48c48b508167215c4b58085135645d40f0916f16f2011c17280b3180a088405d877d0e4a1e2414a863b0e56305a148c673165d02ce38086ff12d60a2414882d3048a215c05989ab22ea1b2c369863103c245bc5bc804705ca03dc3959153131e26a44bd89b7128926a635c8ce8931f1be48c1494598da2e5405d80ed210d0a4642b896b010a02cc4d586cb0da618c40f0916f008e2de437e86fb0df21bdc4d4898f136a26ec148863b0cfe03dc3958c6d182e059c0b29125128a03bc07689b720b230e242bc96b010a26ac8ba86cb0da618c40f0916f16f2011c17287010dfa1bec37c9119137206dc8cf91a3056e03a44d4898f136a43bc4a2829101be059442b8c05180226bc0f59124a34702145d68ba5175202ec07781bf21cd215e37e86fb0df2215c4d4898f136a46644a2863b0a6a05942718c16a33f1bec37c86f70a0214342859115177a336c04784e3056e176c29a9198937302cc0f0804716f21bec37b919f13721434285904719b5467e03480e301da03a45bd807f003605224dcd11912d602144d591750d961b4c31881e122de2de402382e50dfa1bec37b89b9019603341fc90ef041a0adc2ed9190937344644b589ab0d961b4c318804713722de28ccc6f90dee26d44dd8673138526e61b2808522ea07848b782e50df61bdc365904723220adc87791ad0de626e28c8c085175a2e945e1919f017543be17286fd0df61be437b89a9131e26d44dd867321dd25ae4d591750d961b4c31881e122de2de402382e50df61bdc8c8919918be301c63f8b890a1603b48d28baf00721cbc24c8495190e31f48208c8312d6040482391ad234632242c988c292d72ebc60391470e021bec37c81b7184e06548d58979098225aa8d6c1e10be60f8410b51ab837e0654061809723531d2c4098740a34b46a48c889ab23322e2463f8089234a125463e80f709f6015405651a9808e46444d59199171203b45bc8c7f0a16317c059917503c245bc17287010dfe44641698245011246940298499092a321c63e80f709f6468c23880ab01be157c2a285f30369466637e86f9011a0bf415691992231464605980690dfa1be48c8808d05fa0ab41589119003a03c403f5191816626ac36586d30c6207848b78b79008e1bfc60380fd136e44c4364897aa31b022402480a8a3171bf437c86f7149619cc523497b8dfa1bec5968a4902ca25ea4dbc06900fe) (q (ReplayFast.packedGroup 6 0x1ab289bc061191231fc8b281cf226d44f613290c090af43c418486f70df2215c059830522020d944bd80dd037a07740f286b50d62451c35b82650df61b4c36586f917d2317c6118c6f0c5a018416f80ef211a43642828c6c8e4314242828720a24b03c48c650d1821e43f2822c0c9019e43425e5d04517962e840c98ba4979706640ca8bcaa08b2f3460081971751215e8a18067227a4114182910104aa43c436986cb0dee1be44bd91250192037407480ef0d6a2ea442b862ca28744f48228305220243c43c99125860a0b8412a80630da61b2c37b86f912f603740f286b50d621adc0ee862d228e11cc89290d916a21414644497b8dee1bf44bd5125860a0b8403186f70df2088489285010d6a1ac430c86b7210e02ea89ed045060a1bdc37e81bd12f5411618480b298e330e40e08bf698b746b45f181bf17c92f560de8c27037e0704603916f17d52dd64098786927b24f48c78bae96a31bec37c8c83211a31fa5a1c08d05fa1bf437c82b10436449258dc6fb0df2138c56984e9138700e404b425f8442188412f498f80c6438412e862118fd2516407877e927b0aec15b8c4a91bf1dcc3fec80f0e711cbe03191828e5318ec63647258df61be4283850b0e4331b48468c6a86170184061914b028906ae37d86f70e4902ce4d58b790df61be437b86d30d96011c17280b3061606ac6368be9227a023c84680610c6231ac285904516a2317c04287211846075c88080df09ce00c487e8c05038e042c061874f0e521d640a287258ade177c6374721810a142c03082e50dfe07043648c710d72186c4c790d8835702cc4d586d70d960de40318725061602cc5bc804705ca26ac37f86d30d961c8413c86c90c5206ac5fb8b9519d21ae430e893d02a230e488082fd1906263c4a241ab84f21bec37c908d16ea06ac8cc872b223106ae37c86fb211a2dd45a887fd05ca06ac35c918b051a322a0d5c0630dee2d6446f893d131e19fc5c48c7f17d6322c8d7814d0936309c5e9872f03ae44042068baf019606aa390c725061602cc02389ab16f21c0437f86d30d961b24314872118ae316c5a886b90c3a0b4c625898f23311c8636986ff0c221c0458d872116a20b4c4e186b90ce2322c15a91989387270c15a8c7f0c422d0a5a8c08f0dfa1bec37c86f705fa0ac401984e701ba25ee1c283f88e43087403182e50e021bfc2da8ce912f609648cc86b90ef60b4c39082fd0f22231418a80ef18712c6e37d86f9211a33a435c861d168525ee15982b521e2320a46ec5f3042d1ff607680e90e562dea392c0b316f2011c4d5872523462fa2392c9ab008e0c2c3658b790df61be436988dd211a18c439286ff0d9225ea392c9ab0d961b4c37c86fb16f2011c1858bd501661ff403088dd211a18c404282e5044243843be87250f120a5437f86f90d9246dc8d0830d19ba18845a848dd8dfe1be436986cb18da1b2431491a119d11ff65bc86fd0df21bdc8cf87fd190631b404682fd056223141fc821b187206f40f281dd01de339c60b850d010644923fec06116f20b9437d86f90da61b2c047908d0c622c6c06f82fd09ce317c63f80310a16188487e8a8111ba09748a1877f0e521d3c3fe80c306221a1258dc6f90df6423404786fd0dee0fe406e81e509ce00cc1588b1b18bd467e37e86fb0df21bdc5fb8beb011e0bf415883f9006603742734bd5816626ac5ea4b1b98fe3224310856f16352f561c2904495a71bec37c808f211a138c27a8bbc92f71bec37c8c6d18e2423435c8c6b0c362d423c9c0ef01da2e0a185c04713562de45ea919f0f2618ec4bd80ef06161034569430b92f62f543c9822116f218ec0318087008e0b9437f86f921c21df43928789052a0c2c18786c9150925ee5bc87930c7646948cf8bd50a0e021c02382e5135625ec0de81c1038e46d415b8ad3081a1bfc37c86d30d961b2431491b7061a2d4430e8bc5034230728dbc6f90dee2a045418677151146d6110806323670a548d8c7890e4a1df48704ad38dfe1be436986cb0d9218a48d08c4492f708848924793a34a467c5ea806316f2141c043804705ca25ec8788ad30f26309c0e080c30e9e1ca43bf91af171209e46458c4b0c3a087412c51af80c60704061874f0e521dfc3a587210e6a054403980031916187412c479396f2011c05980870a0e2f548cf91a512f62b4c3c990f122ca018c17289ab0dfe1b4c36581d72202103406580df041e06448d781a1033e2ebc5e982bb189609e4364862919162e2435c861d029a24f28d7c0870df61bdc8a18c0701861d34392876302da164c2ef8c8895a743c407180ef01da03a46138b89175e075c2068067009201fc04480ad0a5e085a3c9d0f115a607048a18793184d2b4e03182e5226243623c9d0f103ba43240878bd32212064403182e50df21bdc0d08baf008202543a087430e421c943bd879304ba0c543388677138125ee8d2919f17aa018c5bc8507010e02cc02382e50e021bfc159911912f60b4c13c8c8b17121ae407690d9037a07048a181a1184d25ee88c8089234a2f545bc8507010e02cc02389ab0dfe1bf437d86f90da61b2c17e82b1118a00bc10d90fd235a44940778c010d9218a462286b90c3a2cb44bd8b510982029c56951ad8382071c60051a597aa2de428380870166011c4d586fd0df246945f5808d05fa0ac4462802f0436) (ReplayFast.packedGroup 6 0x1bdc82788ef8e12411c60d48ed8dee1be41e88a0090ff1bdc37c86fd132227041e8899890bb018c6039147044246ca1e7c7cd10fa011c42e83cf1809217660686830e021bdc37c86fd225e21744c889c107a221644cc485d8e021bfc169826b18150f3e43e87cd0e0209541e78859870a1062341c7010dfe1be4046808905ae21621e7c6f90dfa21fc3418c01126e1f344bd8069180a21f46048c0d008e0f3c07180ed01d2083c10b8b81174a26dc0448528879f018c17186f70df226d41e883cf11de26c43c187e10ea6217447680c290bb140442e49b180c61be437e89b0936b018c37c86fd11220c4c3ca880f0efe26c687082571346301a341c9370f9a3014031887d1812303417180470df61bdc37c81c307fa03bc4478a7115120c4c86d87950a0216ec4078c1b0efe25ac12e91990d06307a49bc7cd12f624dc0ea8c0092f71b5c365837c926f06f4602806310fa30243e68c0d05c6011c37d86d70d961bdc37c83fd01de223c5388a8921b60df42dd81e318351f3643e80470dee1be437e89fd01661f346049143180a018c170893707f2430406e81d70c321ac4600825d0d6e03bc843493790fa011c3e68c0922861a2488c8089016627f438083fb126e4414866842103ae460a49bcc0505c2018c4fe86fb0df225ec88080dd037a07946009199183603bc8468c17010e141486d487d808e1b5c36586f70df21bf443e89fd136224dc8b781dd12f60fe41bc8323066209944de86ad234626d2520c40b181524de023887d0d961be449b832308161bc44df4937808e21f48878c0113fa1b5c36986cb0dee1bfc37c86fd07f207845f18a4106f209d413d8b810c22054449b4a418dfa27f437b83f903ca306c0f08be3037a033c8878c0104d209c489e912f18062e045bc8c07228e14341759138936321f44fe86d70da61b2c37b86ff0df21bf44e0832307f207845208b4906f121f643e86d70da61b2c37b86ff0df246bc60689b107a229041ba8b4984d218445a44a418dee1be48dd49b1a35e26c4191831b064e1b5c3658b5f04ca29041ba4b5f8dee1be435691b7183d26c68d78c0d10fa1b5c36986cb0dee1bfc37c89c107a226641c2837504d218444d84a418df21b4c13a86ff0c2229f419189b090fb1b5c36586f90dfa2644191831b10fa2d7c5204b6b8c5218b428f86b094831be437e887f90fe302a43ec6fd0dee0fe40ee8b6a808f1b5c36586f70df21bf4023904f10fa29044fe91cb22de07744bd83f906f20cc41328a4d148e1ab48d151cb948221f40238b6b9816443c60086f90dfa09ec1b28b6b1201290643e80470da61bfc37c86fd235e302c13a8611148147261348374a35f1b5c3658b5fa2de0ddc8b786d70d96271e137837c90fb011c37c86fd235e21f48e0887f8702271a43ecc0b1812011c8d78c0d0df21bf4440904f05661c0437d86f72396032c06d80df10fa300c15a82bb180e2e9415782ff003a307c05680a90e12306c2ed8535149a0c34507820b083921f602391af0df21bf444082b304d62d7c6028c0d18120b8c37e86f910fe21f48e48c06a3970b8c37e86f9008e21fc440887d05660ab460382b5180609ac60291c9844246c68d88298a35f0acc37c86fd21e227f43e68c07181644041b291af120230045b5cbe302a22e023e6c9fd03ba42fc4bd8c90808f1c0436b87cd16d647248688357008e1bdc37c8a00a3932dac60551c58b661c3a5b5c7cd13fa25ec0ee8b6a8f9b1f345b951bf994a09ac1378c51056a324a8decad3197146e665c85071985273604586f90dfa27325afc225055d273615782ad005e036c86447cd96be0f3436b86cb237a0f444e691b905661be437e8c070f9a02348df51bd96be0f3415986f70df21bf447791bd22de301c3e691bf84360aba3e6c2b30df61be437e8c07011a0abc156801d0066089411580cb01be0b7417982ff09ce300c6028c09183e305c15d806304ae021c2838ba50f0602b43f084e90f9a132421384fb181d2d7e8df8b5f07a247128e3c4a1007e01da8e2c9cd18152d7e1e686f70df246f45af91bb0e021b5c37b86f906aa28025afcc0b0dee1be447782b304ea0e146048a89056e0c341fe8ba516be3004079805303aa02b429a8216a37f45bc1e691bd07a246fa8e1c26b06f947068b786d70d960dda8dfd16f0dae1b2c1bb89cd87021be41c289cca37b1b5c36586f70df20ddc8ddc38916c146e68b78376a36b450421051af84f609e460482b5180545be0ed916ea34b022c37d86fd234946b604586fb0dfa00e401d8bb917b2469608781a50319011e4fe87010df61bdc37e808b03ba43440c590bf12f60fe402380910376443c64849fd860a27e617b80b2808f07748b790d10e021b5c36586f70df2011c198831f08160d5c1bc826513fa1ab44fc91a38cee2de2023c1dd0e02011c5d98305034246864bd8420a17f07748b786d70d961bdc37c86fd061202cc182897b07f242fc1bc514181e645025d0c151029a2f340d08ba0a33f13ec05650cb980e18ec60b504ba0962e0242bd0cb13591a2642b9143061202cc18291050e021b5c36586f70dfa0de40f083f90842467c142827f01f20134344519f8a2a466636986cb0dee1be48c7c62d0d69460e28a80e0a2eb0b7c1708c5ea2cb45d462f8c7f04ba187c6455143861202cc18286f70df244f485fc265217e)))) (q (q (ReplayFast.packedGroup 6 0x31bc0f2837c84ab1b5c365916f03ba0df40e981dd01ba036c06787010df61bdc37f86f92396477459082550a0a143428490cf16a21ad4358862519ba30dc65a8cd50d8a138c569872b09e2107416b8c970a62331c1fe82b709422652590c0850102021c5d7828b8e56320a12ad1cb04aa074c0ee81bd00be0a2c63d8c2701d605448a180c30e9e2c84407800122d1450e8e580dd01b61bdc37c82f105c6323c87bc8ed18ed2c8612a81d32396309c0a880eb22050a2e12a81d303ba45bc0de80cf00be1bec37e914305162c840a88c2d186246945e682e90072043c061818d0e9606444098741012a0adc8f7428ba28609540ee81bd00be0a2c00091ad027e0ba48ab428ba28609540de80cf00be1bec37e828b031a041487b514383a601bc075879301ca450c615428b83a601bc14591e703ba0a2c8f681bd23fb017c86a51ed85d20b7c649428b83ba06f406e80db00be1bdc37c828b2286440c06182e905d623b4661510380be440a8d2cba9234a2f328a1c15f008e074c06e80db0dee1be40758ba90e5647b461c428b8322057c02381bd00be03948a1828b21a9450e07291dd04aa07740de80dd01aa017c04a91430e8a1d0c247880f102a1d643a68143018615bc17482eb196a330c312848aa3bb472c12a81d303be07740de805f197a310464480eb010a0ba48fe80c30e961d3c409880f0ede1d648ee83fd195609bc64f51fda396077c644808504aa074c620815101ba036c06786fb0dee1be437e91fb19ce42342738cdb006210b4285818d199a33e40c8803f092a1cac3588bc30d8a450c15b8c9ea3f7037406d86f70df2140c2838cdb19f247e631286b4a3ef33e48fac63b19cd47ce01c803b175a46945e847218df61be439051f185e2323a8f7c26f185547b631d88ed188d47ae1fe831898a70374067805f00de1bec37c8c57211a139c62a8423085a15bc629847a9897472c63c826b189547a62b78a2ea3bf44e4625514d98ba09ac65843d7892a11f212ad16f03be2fec8ef81dd17e209545f491cb17d60ba40e98be501d606f402f808501861d443ff87a50e9e203c3de874b10261cd48a68bff0e120f5c1fe8bef04de2fb28a6c0dd01b6017c37b86f90d6a189430c8bf517fa126c8a651e781d61e4c61549a381b6033c37c86fd21c2095c4d18c26a3cb017c8b087e10f06095c007800321ed458602f873d0eba45828f1c50d219d09568b781dd0dae1b2c12a837ca3c330e48468c36a3bb06f4067805f0df61bf40a8813f03f604148ee5103a2061d2a8efc6fb0df214142848bf7211a2fd28eec1910319476e3a982930f1b1f843c651d983c20dd288bc6f90dfa313463b808d222d475e08691d4a3a7474c60f51b3844a46ca8eac06903c605228e9c395191d1ede40787b6a3a30bcc62f51cf8eaa11fc3e1c7a90f850b0e04486f90dfa0b0c15651a9a352030a8e6cc77072a324a8e5c08d138146ee225903ca3671be437e808d05820aba590c14d164124de46f81fa91df24dc4774b6b8da61b2c37b86f916d546be1ca816aa287017c0729142a34705345eb515981d603946158c2114022ea28a1c09500ea1ff43a2513d821604fa897c395052543362d78596a1831bdc37e81dd210f0bdc1fc5083810a0a4a5fcc6950da61b2c5fc4c3da192043c0dd4bf98a22189a5d0c3d107fd270637c86fd13812d7e40e8799902e1e625a4c05f01d607040fd813f22aa1dca0c5c70101161bec37e818b2192043c0dd809122de2e845e48b2182ae2f923a4c78d0fc21d22500c08901ea0b2c59049cda21e30224e0c22b05f60ac24dec495181d26d63c680150fc21cb24ccc7ff0ea124de49b8be502ba2dfa49bc15502a62e0a477cbf9187a05445cb48ed8d8a1ac243fc81d0faf205c3eb487d8ea6030a3e6cc0d22de2fc2341d10f22310f3e5f781a1a2de302a023c6fb0dee1be437e804710fa1f3434183cf22de21fc6498bf100c2068461880ef038223bc06d80dd03be32f44768c7b056244bc0198c6709ce0b8465c80870a0a436435b86b10f0f1e1c66148ed81de1bdc37c808505be23b466186b10d6a1adc30c90d9135e14246338625196923b628688ec91df45bc43f8bf1034230c40e0806119261a0c38086fb0df21bf40c7818b005e008c018810f037624dc63d88ef1332330c47685010a0e26c62738cb891db0b7c04280ef11d9266628a80f701c123be6498c7b05be021407786830df61bdc37c80df09ce32e4477830318ce26bc1108619052a1aac3c486b722b123be6498c7b05be021407788ef198524de8b78bf1038203bc03086fb0df21bf44e682b1014e037c16e82ff09c6330c65c808711df141c476d0d90f0f1ae465f41a18d0621fc8b78bf100c2324c37d86f70df21bf40e9818f031606840178031021e06445dc8bd9010203a402080950e861d0440a88130e9a1e1c47682b101be0b7417f84e7198632e428380c3208e073c65e48ed977202046498c7b05be0a54110821f18ce31441358ca4911f0ac463d487fa2de1a0c38086d70d961bfc1be837704c644bc135838505a621fa42ec78721060c4a1e7c3cf01b621f460487cd181a0b8c02386d70d961bdc37c8263180a0dd403183850702217417f8c1f11da30040e183fd01de223c54490db0e12142c60d896b182523b660f86fb0dee1be449b88ed11de2a2249bcc1f0df6) (q (ReplayFast.packedGroup 6 0x1d2c409877716da323c15882ad043608941598c5d22db00f411a4b6d84aa307c04181bd00be433c061874d102a1e243b180dd0192033c37d86f9072a088414982b321a605ac0b780010b2633ac27184e92356268e3958bc69133483c90481e1240e095437d86f9113231bc65e8c1b134632241ca8b6d0a0e142c88bd16d19cd2db64d18c890442095460d8083037a0374067805f0df61be4061874d0e9e205440787890f7a0a6431d8ce7211a139c66d8423085a18841ebc3d71999268e12a8c1b010606f406e80db01aa033c02f86fb0df21bf41588033043608942738c5919ce00f428390e701861864310874b19b6204c0a24899a41e48240ea81e1037a017c38086fb0dee14344d1841d16da226404180c30e9e203c3de9217222e308c6338c6d18c21c2490d521387fa29da88bd2130e0207840ea841d01b6033c37d86f70df21bf410d821d111e0ac488b8709184e320c90dc3fd0b2629da909c50d037a450e02f808321d943e62c98c9891331c0490481e103aa10742868255037a036c06786f70df21bf46028c0d18023024603870907fa0ac444c821b21f12db6380920903c207544d1841d0a1a09540de8085242630146068c01181208841fe90f8934714349078255037a0374067805f0df61be44d18047180a2db48a38c072196030c31d908d09ce1d3c4dc8c13084610b44078c0f0f7a0f5a5b6c255037a037406d80d5019e017c37c86fd05620b0c019821b174a020401c80c321ce1d2c30c86211026304c0a2c7350289268e286920f241207540de805f0106030c3a7880f0efe2db44d18c2296db143490781bd00be020c061874f101e1ef490992170ea21ffc3ef874b10261cd43a0920903c2036c06786f90dfa2db490f87092436164c64182ad05860acc8a18bbea43f020c06d80cf0df21bf463d82ad05860acc8a18bb8a437483c90481d5037a037406a86d30d96170c2f1921b18fe321c255921d8c52122a90dc25501b61c0437d86f7058646cc0db896f03de06548b48baa96db143490781bd00be020c061874f101e1ef490992172412078436986cb08e618c45b6850d037a017c04180c30e9e203c3bf80db019e1be437e862121ba486637d86f718f6320c3848593165d485e06e80db019e017c37d86f90dfa12e42738033084610b41588c7d18be48545a852138a1a483c0de805f0106030c3a887ff0f4a48240f09212a42b18841eb5213837a2dcc384839507b1483637d86f90dfa483461852118c7628da907d20903aa0784903825501b61bec37c86fd01d603b40728c01186231046238c2b17520b0c3958c27241b30e41ca863b0b2628da873d0e704b1482e07686c517d948260388b68a40f078c0f2897aa40b1bec37c85070a1647828ffc0dd01b61bdc37c86b50d62186435b875d8eba09728acc63b18f543e6177805f01da030c3a5874f1026203c3c8877f0632096435b86710c3246da477c2e101ba036c37b86f90d6a1ac430c86b704b21d768428318858f0ac46134071858e04f412a80db240a1cb40388c0d118a3002396c1d903ca30c2038c0db027a0b1c90292070dae1b2c038837c828b121c247807680e347fc163813d01ba036c37b86f9118a01c417082e705de30ac6138c4721e20c9c358407180be042c87c8c390b261414041813d037a037406a806f13461e0c3f087530e5a1d743b480c3227a05140b6879300e223bc2b78191186e4564255821d090a108c00a50f9837a037406d80cf0df61be437e908d09ce30dc019856f05620514613875b05ce43e48705207997a23146205205827a1b5c36583cd06f9480e1598292a403306c0ec8c00a3ff0b1c09e80db0dae1b2c61188c506f9282e2dc8a0aa2d3017c8b451e7872a0f4a4e1c10b010626540b5488f81b6033c37c86fd04360884447475783d204f412a81e70df61bdc24787571966127c65d85ed0ba91d5e12a8c0d0216020c0f4813d03ce054407581bd01ba032402f91e702821d5c40987410ede47fc0fe85e10a8a13a427d89c3177147fe06480cf032606545ec8bb900a247be27d80aaa3cf037406a86fb0dee17542f68cbb0ada32d421584849643017c03c49958df61bdc3b188150ee21e060fe85e10ba90b1e0a880eb027a09540de805f16421e046028083227a1d5c3ad88130ffe1cd43a8899501860b1c6249169807a01ca163c0eb0192033c02f8073006e00e45d68a01015231841639174a28700e48f349958dae1b2c39089948f0305440758255037a46943c08c092286300c8d99169180d450e0a880eb04aa06f406e80db00be1bdc37c821d23ca458417787e1183e1e0c8f74781837a46948a1815101d6017c89e875710261cd43c08bb3007201ca8d2c15101d60b848f2478180be05440de913d0eb61ffc3c0875710261cd407580dd01b61bdc37c91a523ca01cc1778003007a47748f7c25b0c321ad28f3c1950129477664791b318b946960a881bd01d645a617391e496432c8438081e904aa06dc8a1c05f02a206f48a1913d0eae204c39a875b0ffe1e040a880eb037a037406d805f0dee1be48f2807305c20b9c1778003007a445c12d82c30c321ad4647514382a203ac12a81bd01b6479417082e718120b0c6034b218e0207a412a81b70322054409e81bd00be3014041810b227a1d64407876502da2c843958c6c96431b5c3658593132b) (ReplayFast.packedGroup 6 0x1bf46008c27188a30dc1ca849b0e62140c61c84e30e5614c416b8ba9128f0adc4c5473180be465a1ebc00700e2037406d86f70df21ad43128619062e09548e59147037a017c39683d7184e30c46228c3718820b7c0f0849b0a122f94061856f239d0f5e18b872d000e01c406e80db0dee1be435a86250c3209548e59147037a017c0ea81d717e2226465f8cb5197a126c2b785090e6211fa003c07113562dcc4a38071239626ac44c831704aa451c0de805f0e021bdc37c86fd151626f406180070e9e3004613841d101e0e545098a0f0f7a18ec1eb49bd8a0e2a22003c1d9062e01c44d591cb1132251c5458255228e06f402f80c30e96204c3c880070e123224655826b137a3162003c25500e2472c8a389ab113206f402f80c30ea21ffc3d281d5128e0f540038beb072a2f8a003c25500e2472c8a389ab113206f402f80c30ea21ffc3d2894707aa1d2c40987910e6a075418b8a8b0e021bfc0038c79189609ac01e82d3062601cc49e814d22822f4a003c25500e2472c8a381bd072a011c14680069517095403891cb228e06f402f8c47191e076467c90cf01861d2c4098791229a26f615a8312928f01c48e589ab11320c5c12a9147037a0374067805f0df61be45b98947183e311c8e981d503b22ffc67c810b219e030c3a6874f102a203c3b187bd02e2164c675908d09ce3384211842d0ade11ec24a8cd2928f017c12a8071062e26ac8e5889916e6451c0de80dd019e1bec37c894716de18ec54480c30e9e203c3de83d7151630049008c1703aa42342738be31826108c216856f137a11ea1ebca8901ba033c02f86fb0df21c2433e83d703b230e484684e7186e108c216847d092a30ca1ebc0dd019e017c37d86f919ce42342738cdb084610b41eb4a898df61be4902850d15112a2e1ca825500e2472c8a381bd00be26c606187510ffe1e941ec4947a28e06f437d86f70df2011c4a38c2722ce07540ec8beb1912042c18587090ade2cd42c98b50928f06f406480cf0df61be41ca904f0e12251c4d88789102a1d3406192051513142c0ec911694e7423467349b18dfe1be437e8297061a1b2452649478a0e030c3a688150ec61e243e38299052e004c00782b3056e13240b584e9032202bc5b34787837a486c37d86f91972423465a856f061519d603891cb18f609548a380dd019e017c37d86f9007a087c00a8295084618ec4d8431780e2037406d86f70df2482435889ab062e19d41fe87868ceb482403880dd0df21bdc06d86b113561c040f4841d062e251c8e5889904aa451c0de805f0df61bfc37e8a730cea307c64791d31312283450782d721b6130c3958cea8ceb095403891cb228e06f402f867494e7095403891cb228e06f402f8cc30ceb436c37b86f90cea19e4544494781ba1be437b80db0d621e1c18680dd0df21bdc06d86b100e2472c12a86fd128e283c8e98265236d251e18680dd0df21bdc06d86b100e2472c37e8947142619cc64782b52299251e06e86f90dee036c358825500e2472c8e9828d22610c5e38081e900e2037437c86f701b6482435889ab083a472c12a86fb0dfa0c5c4a38a8b14e62844542828d191e301c63d870902d2059464481e317d646f60a88b48928f472c1fe91bf18f50c5e03891cb01ba1be437b80db24121ac44d588990e0207a420e8255037a017c37f831707fa46f46068091032a06dc16b8946862f451c37b86f90dfa0c5c5458a11150a19fc8e98cc2a37b03741fe8cc32452141c28591bca453095403891cb228e06f402f90d8a4131bfc90486c8a44f054489e5115a22a33842818ceaa44b32f40f18bf0a43f1d2c06152178e5632e2904c07101ba036c37b86f9240f099435a498987fa0e544c44899a3da0b8c63d488f818643643a588130f2247ac63d82b518a10b1e44780c280e309540de80dd01b6017c37b86f9240e48240f081d511321ac435b921700e230146118c6718de1c8404180eb01861d2c4098791058e47ac63042c781ba1be437b80db11da2262038c0db0df2226490481d5240e033c02f86fd00e20b1c62080eb2446327c1fe88ef0436088490f522381ba1be437b80db11d9487e1588c88858f485c06e80db0dee1be444c86b50c3248240ea8255037a033c02f86fb0dfa0b1c60080eb22c6478415880330436139c8738087182d47868a38c070442439a8b1c6fb0df214142849162858f485c06e80db0dee1be444c86b50c321ac490481d5037a017c37d8083243e0b1c91090e70a0a14248f0522181da1b1461542c781b6033c37c86fd04360884163521f810601c490b80dd01b61bdc37c88990d6a186435881bd019e017c37d86d30d961bf4075862d08e6423490f821b04420ac45a885051351487e35b90e704b214143bd88130d8a1e448f58c98a1af030c1fe888fa1ae0c62038d21701ba036c37b86f911321ad430c920903aa07849038071037a017c3e68c31111e32f404180eb21ce486e37d86f90a0a142465c908d1969485e06e86f90dee036c44c86b12412078406786fd242e0bb417082e718f6483c649521781ba1be437b80db11321ac490481e1019e1bf463382e905c6317c630920f864e0ab244cd20903c222645b6cb6d05de0bc46334b6d98e60bb46614899a41e48240ea81e1240e09540de80db019e017c37c86fd113231cc60f8c47198633e486780830186))) (q (ReplayFast.packedGroup 6 0x17c0f38363185a489c8b980dd019e1bec37c8bfb0b262fdc2739167085a2fca8b9c2f12262413c12a80712396451c0de805f027a07849128c7b19860bac061874d102a1f1c3c3917319711e1e12a80712396451c89881bd00be0bc48278cc318f60bac06180dd019e1bec37c84e722ce10b4659416185e2413c12a80712396451c37d86f902ca05848fc81e903aa075c5458bf118f6330c2b782eb161a18ec3c351f98cea0794827867516f2078403891cb0df61bdc37c91bf23ef0bac5f58c890ade2c343408b10a37f19d40f0807106c644c412a91cb228e06f402f80c30e9e203c3ac8c2d17de254c2b78caa8ceb06441789131209e001c12a80712396451c0de805f18f6330c61882eb032606540618bd917721d345009045102a314415987230f1219d28cfc70907b1314e12a80712396451c1498297043e317462c863b18a52f9e061874b10261cd403b4bcfa09e095406e80cf0df61be48f784e722ce10b46074bb789d2138a5d5c14d02812da65f58ba317ce41144e1c21f2405254e02f815102810bc603891cb16de413c17891ef04aa01c48e59147226206f402f844501861d3440a8789072a270c14982b312a5270e827825500e2472c8a39131037a017c22280c30e96204c39a800700062da424d807692a7254c82782f123de0e5403880071386126c5b4c26f1959270e12a80712396451c89881bd00be413c22280c30e9a20543b1874b10261cd400380c904d201dc0008039007a05ac6108bcf1755254e82782f123de0e5412a80712396451c89881bd00be1114061874f101e1ef43a688150f8e1e243b180c9019e07540ec8953138633345fd8cf919ce109c085863b02d60a5c2648191056613a404980af1785270e02f91f10e12334c6758bff092a109c2b7847a92a707640ea904f05e247bc1ca825500e2472c8a39131037a017c22280c30e9a20543b1872312a600dc02c805b00aa270c8f8870919d62ffc62e84290216087c00a49c397f62f7c5e1810b032e05aa4a9c1d903aa413c17891ef072a095403891cb228e44c40de805f088a030c3a688150f8e1e243b189c304360a648fb839512a647c42148bb6938707640ea904f05e247bc1ca8b6904aa01c48e59147226206f402f844501861d3440a876301aa033c01a810502e2270c8f88593176f1c2467549c3a09e0bc48f78395037a095403891cb228e44c402f844501861d3440a876301aa2da40678035020a05ac0c8919f0f8e1e244e18ce7178610a48fc4b69a09e0bc48f7825500e2472c8a39131037a017c22280c30e9a20543e387890ec611cc36986d5003e108c21e91bf12a6270c5b481d916ed2da65b481e316ed2da612a83cd03ce2da41ca825500e2472c8a381bd00be030c3a688150f8e1e243b1810b02d606448cf8bb7175230e48fcc63b052e024c2644bb7800e01c40de8151176d270e1ca800700e206f467c81d903c6311c5ff8151176e270c0c8919e92a70e5437d86fd12a607548f8870917fe33ac2b78593145147c637d86f70dfa28f451785930ade2fda8f7c071239609548f4c0472196307a4a9c3cd037a032406789530322467c8e98195241a311a8e9cbbf178e164c8e7c63b0999467e06480cf23dd254e1ca87010dee1bf40b7816b0b26003c67582930e120acc4a9919f036d46fe03891b7a3962dba5ddc25500e2472c60381bd00be2eea8cbc0712396309c12a8c07037a017c3808baf036e06544b78c891777078c9138bea92df1bec37b87090b2625ba222c2e923e10bc6898904f04aa01c48e59147037a0374067805f0df61be427184e709e21cac2748445191e31f41789167018511162119131209e095403891cb228e06f402f82e9018611148b38cd3181e2eec38483950072465c8d581d51865465e37b86fd23d22fca8b3c74b10261cd402f87b2888b095403891cb228e44c40de805f05d2030c3a588130e6a11140ec8ccd0f6700fc24a8076888b095403891cb228e44c40de805f05d2030c3a588130f66459c619803f092a11128b3c2e92262095403891cb228e017c8b381e3183633348cb8bc2a2cf0ba41e6913104aa01c48e5914700be079c8b38bf317462f8c8cbc03f2355459e12a80712396451c89881bd00be0ba4061874b10261cd40038151176e303c01f849500e92ede1ca89c3032a09bc5db5131a09e142c5bc50cf82a2270a827d223000d312e37b86f911d92ff62738c8295171cb465e81d718812a261b18caa92970d8c5f74947832a252a003c00716e1131637b86f923f10f5e17483950022004c0b884c505310c5e2b78709145d001e12a80712396451c0de80dd01b6033c02f86fb0dee1be418b80070d6a1ac430c86250d6e0f5c1718a8903aa07644a380c30e9e203c3de8a8b16ce33d45fe91450ade33a4240842309cd2d9e24d87309517095403891cb228e0b8c0de805f01861d3440a876301ba304c66d8c7f17ea0e54085817121b2164c15b8ad319a9251e37f80712396095406e80cf0e021bec37c86fd128e304c66d8c7f19ba14141ca8cd509c62b4c39590410a620adc16b8cc70942262a4a3c6ff00e2472c12a80dd019e1c0437d86f90dfa14242819201191233d467383950936138c395853117860b5c4a34a8987ae0b8c06e86f90dee036c00386b10dfe01c435a86250c320c5c12a91cb228e06f406787010df6) (q (ReplayFast.packedGroup 6 0x1c48e58755209e036c06e81610f022de417591328eab413c038800702c2240c0b182552396451c0de805f01861d541b181e116f22f245dd8c2d0df21bec846825500e2472c8a381bd00be030c3a688150f8e1d2c409873502c62fbc0a88bcf239e32a25e7c0dd01aa017c2118005090a123c03a4bc982c2329a5ddc071239631e23aac7510ffe1f7c3a688150f8e1e243b19147037a037406486fb0df21d540b7816d00222eec1ca8cb5198642348e78cb897771d443ff87df0e9a20543e38c7b18fe2d446138c89191e131c38484e90b8617842f18c87095615123aac1bd0192033c37d86f903221d545458bbb196a30c48468193032a32e45ec8bb90c76014426584e901552eee37d86f70df21bf41ca89c3147a28dc8468b698e1247d2545cc471986434c1ca82b302e2003c14947558df61bdc63d8c271912323c38485c303de24aa14bc7550185058e0b0800704aa01c48e59147037a037406d805f0df61be40b181d703b219d43c082f11206030c3a887ff0f4a413c14b908d0e720e544de919f19cd26f62c98b768f0f2fec2c98bf68e7333e42c9875a852f09bc653416382c201c40de80dd01b61bec37c878703ca078c0b187810e7226f4165908d098a46e41ca8995219e0a5a4cacbff0a0e2fda165c1e303ca058412a80712396451c0de8c3717ea0b2c0a88994937b472c63f84c510111e063c082e905d632d42628cc28f03472c63d8c7f098a111239cc1630f0e078c0f2816104aa01c48e59147037a037406d805f0df61be4061874d102a1d8c3c482cb211a1314396873902d6003c085829922922ffa39cc78702c61cb43a588130ede07942d681bd0df61bdc1ca878118611cb63a7880f0eb201c48e58bbb184d0b2e5fa8c7f196a042c8d741638f0e078c396904f02c60a5e4de8c4682c701c48e58161101203040b181650322001c12a914701ba032406a805f0326065414b850715a62fdc5ee8bbf19aa0544500904518ae0acc01e821f05261e2c40787270e72005403a8423091e121214bc1950182058c0b286f90dfa1d6c8698bc7098612ec15982cb14420a5c62e912d0f16203c393480996a2141c647472d8f0e078c0f28071239620243968953888a254a396c78703ca078c404816503220584003825500e2472c8a381bd0192033c02f86fb0df2030c3a6874f102a203c3b187890f8e1d644a589c3211a2a2c623872d18720f5c31d84c9052e13a404982b3015e2ea2545c1650322078c003825500e2472c8a381bd00be064c0ca922717922e8c5008b689387064461b8193032a2f6c5de8a01208a270c62a494b84aa01c48e59147037a017c061874f101e1d640b0800718f62d446138beb191e465c50091de901306440b0800704aa01c48e59147037a037406d84c5186e2fd463f8cb5032a0ba45de8a01227231523c3c161000e095403891cb228e06f402f82f112061e1c4a58b7905d6030c3a7880f0eb220245fd92271881202640480712396058417882550f0e252c5bc82eb000e240c8a381bd0df61be42c98bcf211a30e45458bf6979f058412a80712396451c0de8c3717ea2a2e0a890fe9013095403891cb228e001c0b08903037a017c178878712962de417580c30e9a20543c486fb0df206440b28a8b1012336a545c1650322095403891cb228e001c0b08903037a017c178878712962de417580c30e9e203c3de874d102a1e2437d86f90b262a2c8468c3917ee064c0ca8bdd177e280482282b318a52a2e2c980dd186e3354522c19515a5252e038825503ce0d8c0b080dd01b61314653478780e2001c0b0890323960bc412a9147037a017c37d86f903c219d41ca82e901861e1c3a688150ec61e24827816b001e0a644a58cdb19f242348fa494b80e2058400386d30dee1bfc37e85930eb61c2413486111489240e06e80db0df61be462591e319b647ec5394787832201c48e5816105e2078433a82e9072a09548a381bd00be1bec37c80c30e9a1d4440a87ff0f121e94827878719b633e4404cc41211a064c0ca8ce717be2f0c31d904505660a5a3c3c67505d20e5437d86f90b261d6c38483d50f0e30dc846920c8f0f1bdc37e81ed12051d6e37d86f9101119d637d86f9196a32f4846859319710bc65a885931911058612a80712396451c0de805f209e44c40b08c1f180e2f3c17580c283d318ec65c41618df607a40b086f90dfa0bc451b86f7147a413c23986d30d962de433e862714690bc60f4816122e60bc40de86750eb6079439690cf17e11d6e0f491732262413c12a80712396451c0de805f16f21e1c06182eb0eb6042c5f5478783d22fca33ac1e922e644c482781630cea07943ad91be83d345cc178904f00e2472c37d86f903d2075c5458c7b19861e1c5f8856f197218ec2c98b0c82c305848b982f12262413c12a80712396451c0de805f23f2252c06192010df61bdc37c91f716f1252e8b982f104aa01c48e59147037a1d3440a876302da042c4a58bf0a3f305848b982f12262413c12a80712396451c0de805f02d247e4061875b240307944a9cc7b05d6330a3adc071239606f406e80cf00be1bec37c8b7905d6309c5f58c890ade164c4a98c830eb6139c3ff8423085a1efc23d849518f947e617881bd0df61bdc3a588130ede2fcc2d681e50e5a1e0691281510f012fce3a7880f0eb245cc0388255037a) (ReplayFast.packedGroup 6 0x186435886c500e2164c147816902ca059c04180050dfa1e1c65c8c9919d20fe407683fb237a30e446291cb098a320c66a82df0a122d9a038c5930df61be437e839500e20094010802701ae03641588bfc851f01a414782cb016a32f2165c0050e021bdc37f86f90dfa0e54644808d05fe0ab415882250a2a0b2a147c069000a017c37d86f70df21bf42c98071051e19d418283f906da0fec28a872d0d621ad484686b70d8a18646368c9901da0b843ae428f80d201c42c9816902ca059c041805f0df61be42398509097e145439687551972039401c808f09c6139c2748423012e1d143a1880f102a1c9c3a68015051e030a396c5150da61b2c37b86f9060a1ad41b6862c897f01a400286fb0dee1be428a8007190631ec04784e3060a1ac4242c53901c101c62c980050e021bdc37f86f90dfa0e5403882f1011a0bfc15682b1044a07a466a851105971ac407086c504ab03dc16d41e98dfa023437c82ff056200cc37d851b09cd058630c90e680e30e542c9816502ce020c002805f0df61be4239850900e2040428a800719060a2c04784e301ca00e407084e9012e0b748d440718a1211cc2c9808300be1bec37b86f90a2a001c6418c270516023c27180eb007213a48d582dd05c643da003c5150da61b2c37b86f9011a270417f918e800b1bdc37c80db01ba095400280ed01ca001c6048ba50e5623b48f74007800a0394076807101ba036c37d86f90dfa001c0eb81d902c22b4c1658317090a07a465e8ce719f20e5490841e9890a0b2c00280e501ba0584569800703ae1bec37b86f90dfa12fc51b8a3d0e5a1c240f4472d8dee0b2c37e86fb097e28f406d80dd00e200140768161062e001c0ea8bff145215ac2d98cf10be628c225fc48501b60374038800501da058418b82cb01ca2b4c00381d703aa1bec37c839517e2330c65c863b097e464465d44bf800e075c06d80dd00e200140768161062e12141ca8cc301ca2b4c65c863b177232d416580c90df61be425585f31552151427d8cb3094232fa242c0db01ba01c400280ed02c20c5c165800703b2075c0ea91cb01aa1bec37b8c7b18fe2fac6448c8f0e122c442b58c8709562ab4242842b18fa128464543178dee1be435884c50d8a325a165c00501ca03740b08ad3000e07640eb81d501da01c48e580db0dee1bf433a82f10e5a0e541658739062e339c38484bf19c615ac51744bf82c2001c0ec80db01ba01c400280ed01ca0b2c39c81d70cea2b4c18b8ce70e122efc66a91cb05e20e5406486f70dfa12ac2f98a1d0a8a13ec66484a119d10c5e0b0800703b2036c06e8071000a03b407282cb0e72472c17881d70cea0e540ea872d0df21bf42c9863b19b60c5c677815512010c5e00281d901ca2f0c06e80c90df21bf425585f3142e151427d8ccd094233d2165c6f70df20b2c3584161800e07640eb81d5000a039403891cb0df61bdc37c86fd097e05844048903072a28dc5148a3d129618ec3848765062e2fea4a5ccf90ade2ffa481c6fb0df232f45f88cc3177215bc39581e91619202637d86f718f62fac6448c8f0ade1c245884161897e001c0ec81d503ae001407280ed00e2472c145872d0eaa0e5418b87650b26058464f431793460c5c3c0c72b17850c5e37b86fd062d1d966758ce70e1247c20b0c07123960014072800703b20a2c0eb8755072a0754396810b097e02e412a91470852164c67c863b02c209a462c4755997a2ee42c992168e5b1e1c3958ba2851732245d78593051512fe00381d903aa075c00280ed00e2472c06e80db0df61bdc37c86fd0d62482c25f86c5239a327c2b78a28897f001407680dd0df21bdc06d86b1000e076407282cb8d8a2ecc64f872b21f1058e3628c76800f00140758071000e0d8c6164007800a03ac0728ba90e5630e403891cb184e001c623863b0df61be437e8c3102c60e542138a37186612fc27d8a2082c7001407580e517521cac61c80712396309c0038c470c7603b461580b904aa451c618920d072a31040f18be5021605841348c2082c3017c01e821f136a0a62003c00501d6037406d86f70df24884358400580e2095406e80db0df61be40b080051826423426291ee800b0584003825500e2472c8a381bd01ba036c02f8163000a07540eb81d90f02240c061874d102a1d8c3c487c70e5a131437c86fb0e5a42345b782cb1776042c0b8839516e50b2e5ff82cb19851cb65fa8c7f196a0b2e085839502e100160b1816104aa01c48e59147037a037406d805f0df61bdc37c86fd0eaa07940f18781209e0014165908d0e5a1d943b188150e9a030c4ca91b9072a28f451b90cf0cfe311a3b2c16d02de042c1ca8bf08e5b036c06e807102c207943c082552396451c0de805f10121cb40614005a09e1d540f181e502c6058412a80712396451c0de80dd00be1bec37b86f90dfa06444a580050eae42344ca91b902160e5451e8a3702e219fc3b28c470eb6203c0ca84bd0e4e2f1c50f912d22991d5e61b8a45222900160c8894b209e036c06e807102c21d540f2878103c6058c00382552396451c0de80c900be1bec37c80c30e961d3440988150e6a1d8c3c487c71516270c8468bbb021605c41ca8c3119721d5c0a891cf000a01d25ddcbf117ee0f5c8e749c3996a0e544e1494ba09e036c06e807102c21d540f2878103c6472c404894a8eab))))) (q (q (q (ReplayFast.packedGroup 6 0x58c0a286fb0df2023c37e878685171be43398677231605944bc416381361be437d8145211a01c48f181cb0106017c6478c5f18f60bbc145878b233a058a145c071191e317c1778145011e1bec37c80df09ce10b43ca41638eb244dc5f5836518f1026e0a2808f00e2478c0e5808300be1bec37c816301be0b74273842d0136472c17a82f118fa31dc01f849501da2f9a04dc145011e1bec37c816301be139c01982dd0dfa0a2c17982af01361ece395899481370acc03886cb0df21bec0a2908d0da618c404784e7085a138c8f181cb0106017c37b86fd01861d2c409873507b21c24395809b149e292c3388a510a6a28fc2d78a2e8137020c02f80c30e96204c3a086f9011e1bec27184e902ca026c58d8bad0f4718844d443d980be33843d98cd2851701c464783d901ca0a2a0b1c14500e2478c0e5808300be1bec3c5816323960bc422280c32082459c63e478b811e001437c86fd01c6039414582b1004a44d20b1c071079a2db437c86fb028a023c8f181cb0106017c37e80c30e96204c3a0816307b21e1e15880330b6b143c27344bf807202621ecc70900e2478c04181cb079a2db402f80c30e96204c3a086cb0df21bec0a2908d0da618c404786f70dfa0bc462f862114960594145850f00722edc04b4163811e020c37d86f90dfa323c15682b1056600cc11284e518ba13a427a803d01322f1a0a2c593028a1e2c2c981631906051416e807119d6478c0e5808300be0e5438483d905ea326407689b087b301c42c98ceb0e12058c6418395028a0b740e58c6d0442017c1ec91230f45058e03891e30106072c0a282dd00be164c1798c9901da03444e08c6d19d626a430e8ce8828b01c42c98ceb23c6072c041800500be051464182eb02c612fc65c874301861d3c40787590efe1e1c2da474381d603b43a18c38897f320c37b86fd072a1c24443888501c2040c25f416380e2164c675814519060bac8f181cb0106017c2888903018603ac0768c391932443c65c83950e12058c2888cd50dee1bf45fc8ce90c36292a481c0710b2633ac0a28c8305d6072c02f874f101e1d643bf890319720a643c38c6c92071d4c3f0880119d60bac8f183950e12144466a8ceb02c61adc343861b19d1058e37b86f90dfa293c36986cb14a219c43138a4a828b01c42c98ceb23c6072c041890302c60512481c0ed01ca32641618bbe8f1727f465c478793560db48878787244e30e22dac2eb053231b20a2c05f0df21bf404689c1056231b40128033043608941778c57018600f43a590e7102618640a285b48533017c870416381a601c42c98ceb23c6072c041805f0df21bf44e082b118da086c17790ec80e3020c002805f0df61be403881630532023c846851b03d2139c66d8c89085a333401f84950e562f0c072890105ba0be41818c9f18de0adc110829300ee1ff43c54901811e146c37d86f909ce009c37b825584aa1ac214cc16300e2020c02f8ce705320b7417c8303060a0bfc64f8c6f197a322407682210392240466d8903098646c2481c05f0186439c3a586191026176439a8ccd238e33d2480c50321ce187c67a42998a2a058c67380710106001403786f70df21ac43628c9f02d233d464482990392453c65e836506da0a1214cc2df01da1bdc37c86b50c32017c3cb8cdb098a31bc11080bb21ce1dfc261880f0f160a623cbc0ed0a062d9a3aec319210a438205ac0b5229d058e04181cb02c60b7417c8303060a1d7433a8c9318ce202465f475d82c60bfc18182f905ba037c0688593039601c404186fb0df2240484684e30e5613c427384230f2a26543cb85350a621d744818cc709423372481c49b092a333a3cbc05f0dee1be43558619120631ac3cb8c969207017c284919d1205265607680e51765240e02f87bd0efe11f424a80bb18d11e562c981cb0106017c1458b5118fa039401c85090f29240617f830305f20b7406f805f1906326463680ed04421e5c34b8ce9101233542ec8cc9007e128403b873510261dec12b480981da142430f8b668f2f088437b86f90dfa1aac30c825921ce1dfc2dd880f14a21e2c3d18293061a0f523cac49517cd1d9624a873082c7164c0e58083000a017c37b86f90dfa058c28a86b10d6a1adc362861902d21ce465c8c8319320fe407682df07f60c643ca8797101e1f843bf87530176030c6368509098a335239cc6fb0df21ce23aec6f70dfa28742d88a148e87443c64c41638b2601c400286fb0dee1be428a86b10d6a1b1430c816902c61cb439cc08f09ce009c12a472d800a145437c86f70d621b140b484bf0e5a0384035806d23311cb664c87010dfe1bf439641638b26072c0418b510516058c645850901ca0b8c5b341698df21bf404682b1004a05a2396c089177e0b5c15b8850897f326464183cd0e021bfc37e810101ee30e420e82cb977e0b5c147c2b71311095637d86f9011e121427141698e021bfc37c86fd011a0ab415880e1044a09520b3c105029101c60b28169051e01c40b380d7060a0b2c65e416797f6001437b86fd02ce32f41fc83fb237a31048808caa82cf1be437e8395059632240128021056101c60b281670106017c03884bf05ba0be418282ff0eaa31ec90d8c9301ca00e415b91a9012912fe28a80050df61bdc37c86b1097e023c27184e70a721c9e01380e0897f145437b86f90d6a) (ReplayFast.packedGroup 6 0x2cba5dbc1c90106017c061874f101e1dfc06f80d300e21bec37b86f90dfa2de43108a35165e0e5438490dd19112e8e3dd8b6f902a1f1a58dc08d05e60382554c08f09c52a2e37d86d30d961bdc37c86fd19b633843188709165e28f459a88cd0ce20e5459b8c7f14a30bcc5284a8980be030c3a588130e6a01dc00190e694a31be437e808d055a0cb40704a4f81be034c03886fb0da61b2c37b86f90dfa336c67086310e1228f459a8b2f072a19c463f920f166d292e62f82c3175929260b18c72948f2ee41618c7a948b2de437b8305000a1bf41fc86fb0e02411c8d04a3f8186452c0a04a318df61bdc5154a2f8da61b2c37b86f905ba463a515d047186128860af81bf18b60db46184a1d85ee1d9250cc6fb0dee411a50bc6fb0df2285604784e693f3441407049c38d6e1bdc37c86fd149e19dc4dec6fd231629224dac2e505de31824d8c96b186d268e37d86f722e1262e37d86f7208e309c1618ba8928f323c1618bc6910b1b4c36586f70df22212443c08f0df61be428c84e7085a1bdc00285db09c60e5414483cd0e021bfc37e88870e56411c2f685350a5e0b5c20e894712f228644c5830d140d25e624c84951995251e380815f036e1bf464a8bb3185612544a3495586061312481c3fd141d221e36986cb0dee1be417c86b512d618b203cc6fb0dee001428085db0bc20e540e4805f08e6140c88a8887208e17b43968c3919c60be40ae8c9907fa01e446f820082c3017c0b0409b8392020c04d4887893217b4671488585f2463a400c08f0df61be428c84e7085a1bdc00285db09c612e41e6815f0e022d4463e850b092a323c3958901208e14bc5d781b705f2309c20e819518ee0ff44aa47b3800a45aa038c78b00e11e9600286fb0dee43146354777811a1d2c40987770df21bf415682b10566086c112916d18911e5610d90e68e73017c39c478b800a461a3c3c5130bbd1e063a7880f0efe323c04689c118e60f345b6805f23ba087412b475588e6140c0038c828ea70b8c1768c608e630bfc0b443138df61bdc00280b485d31bec37b80b58a42177a04dc10b061501c637d86f900e2026c189908d19b60ba439883d5197a02d4178ccf905e20bac285808300be088439cc62121cd0f56398808303920f52398c0e50f010f5667c82eb0df21bec8468cdb0a16023c02f80c30e96204c3a083d5193e1cac287867517850f5637c86fb211a33e466d850b05d6017c061874f101e1dfc1ea8cf905d6336c02f825f18dd0ba6038809b19f21be437d8313211a336c285808f010632244e08c6f05de188439c82e9197a072439847398136322418980ed0f160bcc64f47318e721be437d908d0e62336a39cc6f90df6423466d849520823332343c621148d0b0e17982c28627026c4de8ce685e32a2463742e98106001402f86f70df21bf404689c105fa43c463782b107f20acc177821b07f6095c3c1877b0fc2204c3a9879101860c4c0df8c9f221e31020a2d0d905660abc10d8256813701c4002814501360bc4174868701ca1d54180876513551a1e04d8071028a0bc41748b7905d6023c8f181cb0106017c37d86f901861d2c40987410d0e26ac64987950ea919d615b86748d0f051417883d5800a0bd43b242e98396020c1ca873905ea1ecc04786fb0df21ce406f84e7085a108c17a82e9051242348f1805f0e021bdc37f86fd018622143a787510ea61c2440787ff0fc21ef43d2880107aa1cac16b8993110e1a1c3c3830d192d221e37e86f70dfe1be452786710d9229423c3c05f0d0e11f4186849519291ce639c8005011e01ac07191348e730ba403582890df21bec846808f23c6001402f87010dee1bfc37e80c30ea21ffc3d28787110a1c241ea872b2082143c39c82d709c6038452889930a660c3464a8a1d092a325a442d1e305d2017c061874b10261d04651808f0df61be44d18795856e143c33acbb7097d0bc604d814500e21e54178867501ca1d5417b87b28ceb01c40a2809b0f2a0bc404786fb0df2037c273842d08460b748f181cb0106017c061874f101e1ef44fc807116f2017c33a8c67242a32ca178c08f0df61be406f84e7085a108c16e86cb211a1b4c318828923c6072c041805f0dee1bf41e68395060e0bc406180e515a6268c3848a4b0c4243ba178c6cb0da618c437b86f90dfa0bc43848a4b149e19c41908a5085e31d3c40787bd0d961b4c31891e300be31cc6708cd305e212542dc847a8f2b051400287950eca1eca3cac09b00e21e5437c86fb028a4234442888723c6020c0e58b7905d6017c061874f101e1dfc12f80b318cd221e0598cb4910b1e1c0a24765811e1bec37c87648f2b01c40a2809b0396020c1ca87950e121bdc37e86f9149e1b2c37d908d0da618c4525867114a2001439cc50f0e711e563ca80e513451e56639822105d21be437d908d011e478c02f80c30e961d3440988150e6a1e24149878719460f6415b842d178e13dc27247878df21bec04780050ecb143c08187278e4e139a178c6f70dfa292c0b1c61f19f9026e37c814500e2478c0e58083000a1bdc37e809b16f2058c8e582f118f60c041fc89ab0f160db41fd910f17d6309c085856f237a0c2c0b28a2b0d0228ba0b1c07101362de40a2808f23c6072c04186fb0df2058c3c380df05ba0bf417984e70cea319c649842d0c4203b43b28cb28f0f)) (q (ReplayFast.packedGroup 6 0x2de404686211656439c597821b0ce60a4615782b321b1051603888dd0d961b4c23986310f02020c02f8b6d01861bec37b814518e6317c14887b3177631ba148c0df0eed051646e87810106017c5b680c30e9e203c3bf8b710df21bf4510898f011a0a4435b814485231b2c36984730c6201c437d86f70df22cb4310829114312cb60418b710f6633e44048cfc931f11cc4c78c8e9443237436586d308e618c43c0808300be2db4061874d102a1f1c37c86fd01a6037c289850f144228be61082b09443323c1ea8621243123763c082f10106017c51788dd23da030c3a588130e6a288465a8c67044205842ec8cb3238e32fa510c08300be030c3a688150f121d8c5b880710df61bf41ca887b02e205bc007819105260acc15b82b516aa017c89548dd8a2a0bc400288dd0e6231ea46ec781145e14545b882f10106001402f82e301861d2c4098791165a2d4462f8a21091e30b435b831923d6322c1fd8c270946040446e8c86985b020c02f80c30e9a20543e3851500e21bdc37c86b10d56032c0b08547002643ca3c0c1c9037e28c43c04a2f945e0bc48f68b7100e2020c02f86fb0dfa030c3a688150ec61e246168c67072a21ec0b8816f001e064414982b3056e0ad45aacbad16aa3122616c74f101e1dfc14c4a2f88e614540038a2f18f60724510849b1915308610d914282d30bf40b44bfd8e121b2437d86f70df22cd436986cb17f32cdc3388bf38c522cba5b8c2f116e12fc637d86f922f92fbe1e88318976f000c8a14b49855a31ea596c0050e610a461488b2a94e71c243108b2e9443020c02f80c30e9e203c3bf874b10261cd462f80770006095a3afc4731912320c5f58429226e15bc3af87c308f5286637d86f70df22cdc598867d165926d66498b0d194521164da8b7887af45d41738c6085e301c400286fb0dee1be418483d700d60bd41788501108a0c5c5bc810301c2233c33f88c8918725ac3ab48458a020bd4239876511da4452178c3d705e20724510910f14321e02178c3d705ea472c035830900e2057c00287010df61bdc37c86fd05e229cc88783f907f60db4461831716f22d24081876501c2022446481b70c76211461c8195177d2d260028c2717d6040c0a8810b01c22d240448195175d230e041805f0d02254c17580c30e9e203c3ac8511118529ce17883d705ea472c035830900e200145e7831717922edc5398be697932de4081876517920382539c6fb0dfa29ca5f3c6fb0dee323c63d87090206233c0704bcf8a261454340895316222c345b94b118a2232d2586c6fb0dee1bf41ca87091479254e28a851119c11a062888c7e85e30f5c8e58071000a1bec37b8953162223b45bc8b0d0d02177c1784b1192a60f5c8e580710a2a2de458686810a260bc2586c95307ae001417a836d239601c4041805f17d61d941758bf701861e8c5b7874c8d03020c37d86f70df2042c2b78b0d16221a04185495387ae0bd48e580710106001402f8be711da254c061874d102a1f1c5f783d705ea2f9c0358071000a1bec37e8bcf14e70e5443d8a7297cf0f5c8e5808300be2f9c28a895301862fc42898cbc97e31d3440a87c70a2a0f5c8e5851307a92f9e1eb82f5239601c4041800500be14544a980c30e9a20543e38be717df31ec5bc87650f4632e25f3c0710df61bdc37e8bcf072a28f43848b78979f46dc1eb4bc9919a32e25dbd1cb00e2001437d86f70bbe2dce37d86f90dfa336c6448cf9211a0e549088ce696d3177c1eac071010633e464483d50f46339a461cbf5244e30da3d1c429239d0bc61788c888f0307240e58cbc87af00141eb87a30f020bdc5bc91e30a0e1d9488a896b19cd1e8e1eb86fd05ee001437b83f90816441403886fb0df21e8c46181030eca23b40708c6d16f20234464863b18bd230e1eb80710f4623b45bc86fd05ee001437b83f90816441437d86f91186329c84681031952038404688c90c7631e2461c7a307ae1bf417b80050dee0fe4205910500e21bec36986cb08e622145bc86310c42230c539c10301c11e8e1eb910f0f46144c53947a387ae1bf417b80050dee0fe420587a30a22329a58dc0050dee0bdc37e83f90816443c61647a38a2a0f5c5bc86fd05ee001437b83f908163194041805f05de1e8a539c1cb037e3102528c2e721c10f5e1eb8b72919b1bec37c808d22b223221ebc071000a1bec37b83d70a02177c46647578df6140437b80050bb601c40af87010df2445404784e30e56410482385ed0a5e06dc663875719ae127c4b048cd8a021bec37c878123c633e4285850714e62a2a3c0c50111d90f5e3c58071000a1bec37b86fd176e23b41eb8c6f18e61c240818a3d119a233c070839523a10f5e5db88ed16da01c437d86f70df21bf45288473211a0f5c3c08395146e2da451e478180da00143c0896f9912040c58d478180da23b436986cb0e121e04247921c8f0301c437d86cb0dee2ab425586ef16711d6e0ca896e87af0724041805f01861d3440a87c70f121d8c03886fb0dfa1e043ad8103072a08841eb84c710f605bc14984e90126064415980af178d294603880050df61b4c36586f70df21bf43188a8b16f218844608b2b146a2cbc1ca87090ce632245288b2c91db1bdc37c82f911d92ede28a8b6d176e14445274bb780e21bec36986cb0dee11cc3188bb718de31cc5ddc70922a6) (q (ReplayFast.packedGroup 6 0x22464f89c10e1231840a28c9b165d051603c80ed018202e44ca808918ee270486140c1800a01c403c80e5017203ac36986cb128e262c52380c100d6472c17a8c890eca2f9c2888bcf1916189c30d9218818301e40728a4b01d6262c05c8947000a01c407186fb0da61b2c37b86f901820514545806d12de1c2459a88cf01c20c845fc41458df61b4c36586f708e6188431888c1165e1c244b740c180e202e437d86d30d961bdc2888631149e188459780c10e12126c67a40c18df61bdc37c8b2b165e2a9c339852b143102e6002851511da01e4076816919260e5437e80710df6038c4ca808910f203841818c6101d630ac05b80b90106017c36b86cb06ea43841c284c50f0501e61788079016601e40a2850105e2001437b86f90dfa19bc18283f90d6a1ac41fd86b702de240413280c1148a0c4c25e872118dd12f602f875c862732642828c9e82df0c143378005058e24046418505148a322203cc14505e201c438086fb0dee1be437e831300f2478c18c816f072a28dc51e867f19f2411c20e8c47062f0ff4506416f828a01e48f186fb0df246e45bc8cbd211a142c3ab407986260514280800500f201ac4aa8303120205bc65a8503197105be37c86f70a021ac4002890100e21bec37e83950e5a28dc43d84bd01c214e450f4079828a140400286fb0dee01e490d80bf8bbe32f203cc079062e0c4c1788071000a1c0437d86f70dfa0e5405f9047083a28341fe89b0817f132c1898317028a0e5437e80710df631bc05f80c10106001402f86d70d960dd487083850f0628343f083fd0ed231040b781010322083a265c313072a1bf403886fb0dee28f40a285bf145113163f0820f0ed206440b74079862e0c4c0a2850100e2057c00287010df61bdc37c85030a1201e465e8cb90bb628c4823808f0e56410427185ed0a5e06dc5dc8979032a258203cc1450a12140c1788071072a13144438078898b0a2438086fb0dfe1bf4673872b05ae2f0c1ecc2b713190c5e0a2850105e200141ec8303062e24042818c9887b30bc46498313028a00141ec8c9717e214144b58c9e87b3051417885030a1232644438c9e86270514002831323c62de4285850711861bec37c9116863345fc6514313828a0bc400282c718f60c645a885050626322218cc5090eaa200464442c78a021cc20b4c73118ed051617881450166051437b86f9060a145435a82650df21bdc0a2830505e2001437e8b7102d20b7c18c85150d621adc1fc83fb0cde020c02f8a4518de072c163431996e205a416f80050dee051437e830507f20fec02f86f921c21dec409879106320f5635b825f8a2a1ac20b4c005028a0c14178805f0a2a24040b48c8b04be13141b6916b18fe126c3af425f96e200141788145060a14540b486f70df21ad430c8901190619bc041815f00be1b4c3658c5f148a18b48ba89a9137645420a2cb7105e201c4041800500be1bec37c8781028a472c44c80c30e9a20543b187890f8e097c1ec83d50cea2de465a908d1972233431d91cf0996004400984e902da0a540c882b3056e2ee407b80ae8ceb2f3c44c878101061bec37c86fd072a28dc43d817102de003c084819105260acc15b82b515a61ddc586863b16e625ac66a43d587b2097c3c0808300be2dc4178814523962264061874d102a1f1c3a588130e8201c437d86f907aa2de43d18cb9011e1cac287867517710f561ec825f0f02020c02f8b7105e205148e5889901861d3440a87c70f121d8c03880050df61bdc37e839510f605c40b78011001e04240c8829305660adc15a83d50eee2c345b4477797c22f1c62e80570eed0f5637e86fb00e20e5443d86f7147a020c06685130a1e0f548e9870901522f8402b8c5c8e531ae459b43d9a36e051212fc7810106017c5b882f1028a472c44c80c30e9a20543c487630dee1be4181825f07b2145435a89550c3232d45b38cbe87b30c0c03580710106001437d86f70df21bf41ca887b02e2003c14982b70a2a240435a80e10e5a186407b8bc512aa1e5c5de425f8606472c37b86f90a2a1ad44aa861918fe2d9c64541458f022dc4038808300be1bec37c88dd16da030c3a6874f102a203c3b187890f8e1dfc0a2825f07b232d46338b79211a32e405d91cf0c32109c2ec8cb287b301c41448bcf16da1e0404186fb0df21bf41ca8a3702e2003c14982b715a60a643948c7284bf05143c0808300be23745b680c30e96204c39a825f196a2c4403690c30bb232cc01f87b284bf051446e82f100e21bfc12f8c730f4a2ff4637425f828a1e04041805f11ba2db4061874b10261e445b882f100e21bec37b86ff0df20f6412f89a901ae037c30c898f14422cd433886c9166d288637d86f90dfa19f433b8bef146d263e041805f01861d2c409873519c22edc3d9c077091e122a1ecc14511ba2dc41788071000a1c0437d86f7060e323c63f8bcf00da1e2c5b98709119e0384080841d2426309a12fc08d0df21bf451741458f02020c02f88dd16da030c3a7880f0efe1d3440a87890ec61d2c409873516e211cc0a283d9072a319c12f8b7887b31b2c369863100e2020c37d86f70df21bf451b8a3d10f605c40b78a35001e04240c8867d05262f841ec82b3056e01645e3877781ee02a20a2c6cb11ba1b4c239863116da1e045b880710106017c37d86f70df21bf40a28c6718f6) (ReplayFast.packedGroup 6 0x1bf40e88bf1182631ac076916f031e043c3af41d18172058436b86cb0e5a1d4c0d584b900e2017c60f8c09180a26e428580ed0a1e285c2168c0f092a2a248d3800b04b106ae37c86fb211a01c4002805f0a3607a450b8031085a43246078c0918263014603803f092a03b403b873510261dec17880ba82c301c402381610356472c33f916f0b7e05840d591cb0cfe1bec37e808b000a063c08780b9053245bc222805f0dee07445fb8bdd190600ec0a680852206030c28091e30bbe339a0e8c1610356472c33f86fb0dfa022c002818f021e02e414c916f088a017c37b808703a2030c28085050a0e437a0e8c071008e472c271805f0e96204c39a82910c7607445e942918e96204c39a805f03a22f820d5c16116da02e40d5867500e2001460f867f1812305c6098c05010e141c148896b00f10a46076808d00e2011c02f86f90dfa030c3a7880f0efe26a412b867104360a420d5c161017201c402381ab239619fc8b782990b7e11143c5867f0df61bf40458005031e043c082916f08e64454038804700be132c04380c30e9e203c3ac84e3098a18ec4a58bab17c1131602f8bd3098a3222271c4e317fd132e02f8c8317ee2f746738085029a15bc51f41ab82c202e45b6867508e6445403886fb0dee307c60b8c050eba18840438071181203b45b38c1c82c301c400286fb0dfa14540d5816100d60c0c4aa8c13011644240c780e1021e1d520b0c5150996145400286fb0dee177c05c85150e62022c8b7800522120a6437d86fd031e008c087878105fe1d4c02f816118be47cc5f48bd118de02140a6872121a9058605c851503561cc4045916f000a442414c86fb0dfa063c011810f0f020bfc01887530eae1d7c24687650442021402f861902c202ec282878317f62f7c3f0814d22c11e0600287778eaa03823afcbf50ebe2f6a3aac7010ea91d5e5e9875f17d51cc63a98071000a1bec37b8c17180a177c03880050e62301c0438c0901da017c03c8c1b22c644aa0d5c515000a1c0437d86fd0eae022c884818f0046043c0d5830301c21d5608080f7037506ae28a875722de132c05c82990df61bf40458005031e043c3a9875505fe06ac636876597ee2f743afc14d23c9132e03880050df61bdc2ef80788533001407580ed22f226520d5c503010e1d4c37d86fd011600140c7810f020a45bc02f80c30e961d3c409880f0e6a1d643bf84cb05322fa45e881ab1755132e37d86fd011600140c7810f22de2f4c5f584cb18bd1d5e28a80b900e21bec37b86f91812305c17180870eae0c0c35a8619183a1e5c3aec1c300f2411c6004757817201c460480050df61bdc2ef8071180a021c17180791836202460e475588e64662395d1ed113231da265c14d0e5d02e60388047000a1bec37c86fd02c6132c6068b790116063c01880b90c761a062da8cb88173132c05c82f318f5132e0b1800509961cac8e582f502de1a02395c4cb00e2001437d86f90dfa1cac3aa808f211a139c6098031031d1d56395816309961b5c365872d00e2001437c86fd182619fc036808d05e60ab419280e08e57132c00286fb0dee177c36581630da611cc3188b6d099601c4002805f0df61bdc37c80790eaa12e404784e70062108c21690c9181e307c60d89b9092a142c384847d11ce1ef4407874f018603943958ba48eab1b2c0b184cb0dae1cb436586d308e618c403880050dee307c6028c1b0cfe040c3848621011a0bcc47280e082df1c0437d86fd02dd19fe03891e8899719fc06f81632396132c340473997d646f4613468180e2011c0028c1f0eca432a33fc0710a26037c0698047000a1bec37c86fd0cfe254c39c818f005e0ac4340863b0eca144466a47398a22304a33fc0df000a1d94038807902c62db436b86cb0cfe1cb68b7837c8cff140406f80d300e2011c37c86fd183e301460b90cb010e0b0c1588ba50436039439c4675a2de25ea2dfc1cd17fe2fdc271c63b17d5132e8b78312898b15bc5d543138dae1b2c137837685e3187c60e416f811644240c78023021e05bc07041d180760534039416f81ea03fc0dd4169a2221cd20b1c51511d902e603880050df61be437e8c0d18f6022c05c414580e2001437d86f90dfa305c64180b9a302063a03cc1cd03a22fec8b78c1a80e3001403c80e301d603b403880b9132a30ac04480b301830c1428a910113f102e6038807901d62c6a038c07901da03ac03880b9018205144d189b5193d0516060800500e202e437d86d30d961be40a2806b05ea1d940b18b79179232e42888b110c7632fc313861b1655058e060839500e2051437e86fb0da61bfc134861114650516060800500e201e407280b901c61bec36986cb0dee1be40a28bb916f202243958cb90c762cd446381630a2203841908b310cee23a20b1cc6716f21bec36986cb0df218c465a862116550516060828900e201e405c80eb0df61bdc37c86fd072a28dc0b18473211a0514586863b16e6411c61c41458df6001403c80e30dfa01c4060839510f621e407580b901da0a240a280e106420c7c51c8a0d0d7e20343d887af0805058e37e86fb00e203041ca80b90dee28f437c8a370da61b2c3188a350cfa31cc0b18ce0828b1bdc37e86fb147a1be451b86d30d9614445e78631146a19f452440c180e201e407680b901d61bec37b80c1132a268c6498ca318ee)))) (q (q (ReplayFast.packedGroup 6 0xff415b8ba886031bec37e8c2b1766327c0ca8593129d0bc637d8c77175e309c644819507fa164c4ab42dd800a1bec37e8b8917162e0c8258395062d0a6631686aa852304240b542558e021bfc16b86fb0dfa2ecc5e18593131a24f413c81058dae1b2c1ba40bf81e2019c380918d22ee06d205cc6d70d961be437e80b9019e036c06480dd037a02fc6068c17180a021c03182ed02c647a460f91b305860ab42838c03174a0acc0218105031e039c60081ab83aa0df2082c005170213a42758c0f09620c9c2a340bf820a02fc0028b9504f632a205fc6d70d960df40b180bf017207540f181a1095a037406a86d30d9648720d0c0050e022e7c8258b9b17062c345c482c3036e1d6c5bd417180c626a205fc0bf020b00140b840bf8d961b5c1be86cb0172037444286d703c602fc0d540b9817200140d040b98dfa02e437c808d05e60ac401281050206144407041058dfa02e437c808d05e60ac4012810503f7040c0e8c51301c104160b1810503571b2c3698631000a1bec37b8b87173e2e4c8258a73173506860828b8e831f46a404c4171971e09ec65240b982c602e48f4416f863e03820a2c32101c102e60b180b9020a05120b0c9c31499051600286fb0da61b2c37c86fd170e2e3c5ca8b9f072a18ec51b904b12d618c43438b92820b1b5c36580bf84f60dd205ec00516c902e60028b8904f631e205bc293001e08840b88c6d0b2631ba038cb6b0d59001637b86fd000a02e40a280b706020fe41fd836d00e202fc8878c5b017a14640b740bf80e202dc05c800503a101c605c80bf217e02dc05c80711356001405f808b060201ac88486fd0dee0fe438083630842081c070852106da05145f681cf193d01c605f80b9016e001437b86fd06020db41fc83fb2396443c0b78071017a14845bc40bf817207ec05bc0b9000a1bec37b86f90dfa02dc04780bf22de063c01884e701be14641fc88c507f602f205fc161016f02dc05f80b9020a02ca038c14500e2011c5ea863b18e1041605c800522de1bec37b86fd060a0fe446283fb016a02f637d86fd011600140c78105221206448b78145017a46f40e78c40817b2f940e28bfa816f02fc0a280b7017a02e4038800500be1bdc37c86fd180a30240d0808d21e20bf415882b307f2086c88f41a180e2051405b80bd0172001437b86f90dfa19fc603830507f20fec1ea84bc831714844424145817200140a281ab0342062c0e8c2551355062e05c81450356068400286f70dfa0c041b683f907f6472c04786fb221e0744884818f031605bc0c881050a361ce41758b7883a3051405c81ab03f606820d5c0b9000a074450e82988343051404780050df61be437e80bf0356063c01884e701be140428d8845034106ae0a28161817e02e40388c0518120b840d580b2828b02e40388047000a1bec37b86fd02c2472c18083f907f60db40a2874303a2022c884818f05320644082910f02c61ce431d8b78828b02e40b080050dee1bf4180836d06c60fe48e58701028a0a44045910905ba26ac210820701810b7637d86fd0522022c002818f020a44240c880b90dee0fe41fd910f0e720bac0b18b78852301c433f8c0705be058c60441458172058400286f70dfa0c041b183f900d6017c38086fb0522022c884818f21a204140c58421040e038428082dd01860214043814485bb02e41b1805f0e9e203c3ac82dd234604fa16ec0b906c601c41e7418b8df61bf40458005031e041488481910172434437b830106da0fe41fd91cb00d6017c887816f03161ce40668501010a44340618bcd0076440a148c0b902c207ee1b180711815058605c86d70d9605840e8916f053207a6860840b06f1074607680eb017201c44e68c0082c302e400286fb0dae1b2c37b86f90dfa058416e83f907f60744045916f2212063c4628379032200bc082840b05620f5c39c41d18dfa02e400286f705ba0fe40388c0505c229046044161817e02e405981d10a021bec37e8161011600140c78023221202e486883050eed074605c816113fa068637d86fd011600140c78105005e44240c8916f0172017c37b86f907f2231415883fb03161ce404280c30e961d3c409880f0ede1d640fd813f17c9058605f80b900e2302460b8c0502c214142838a45183505860388c17010e02e402f80c316861d3c8948c06817f02e403880050dae1b2c37b86fd05ee0fe420581a106f102e603880050df61be437e8161181a022c0c780310d0201c40b087cd181a1bec37e808b000a063c0878bd9029a02e414c91ad008e1bdc04380bf18ce472c63d872b0c762de40e891fd039e07045158cbc83a314042818955196902fe03881610f9a02fc0e781c1146232f205fc0b902c2324c03887cd181a1bec37e808b000a063c0878bd9029a0a64397873510261d2c170808700be1bdc06185010a0a02fa0b0c0b900e2001437d86f702c2074403591cb0e5609540f486f90df642340478071000a1bf4148842318250a4637c86fb011e001437e829105e2108e0c780310b690bc6038800500be1bec37b8c0917c6451c60f80ed0a16030c3a7880f0f7a143c50b8423085a303c24a847b0ade177c60d4291800a143c50b80310291095603586f70df2146c181825483a31bec0b08071000a1bdc0e881e9a22601e20e8c0b90ea61be437d8161211a023c25c8071000a) (q (ReplayFast.packedGroup 6 0x26a2082ccbd0b262de464986d30d961bfc3648629197e1ae450c40bb994a324c61880ef18ce0b840318005171e1bdc37c86fd0176148413c8c51043a041435b916b019e036c35a861904b21dec4098791062a0acc15a8b48820b148437d86f70df204120b3c5210df61bdc37c86b7020b1ac406d85de817730c40df8005171e019c04186f90dfa32f428280fd0176001e04682ff000e0ac4256801d00fd02ee0028b8f0a2a324c077806305c2030c3a7880f0efe31ec05d8279111d02ee17080630dee1be435b86ab0c3202ea05ac6fb0dee06ac82380b5017204146758ce70e1233ac64c8c6d0da61b2c37b86ff060d041618081ab016a02e4082821b02ce31bc36986cb0dee1bfc364862919ea1ae430e8a83137a0f445ac41678da61b2c37f8292820b1d4c0e48083000a1b5c3658b9f18e633e403380630b26041413c837d18ba0754830821d0322095c3c187e10ed2059c0b643078d9218a467486b90c3a2d62180c0b90e022162149c6c90c520a4a178c2bb01d2436a149c6fb0dee1be42c9870914322cd4147c671165d086e6518c9f0b261c246518c610df61b4c36586f719362fca0ffc2b5131906ae05a80b90ea61c0436b86cb083a086c0d58c6d193230e403183fd01de07fc1478ce68357086c36b86cb051e1c0405c841d016a0a4c6308c2b0632328c64f806303550b1e31d8cf884371c0405c841d016a1d4c0e480830df61bdc10d8c6d193230e403183fd01de0bc40ff8ce70bbe140416341ff800a2e540338c3919d6072404187010df61bdc37e91e30e12030c53b8a130e960594409895f0ede1ee40db81ff01e2178c8318ce285e3326461c83fd000a2e540338701083a0c1c64182cb072a022407881d107a9086e05c80b50df61bdc10d878705250b1e031808d0df21bf406f82ad0566436a149c7010172107405a86fb058e0bc41fe829318e61c946378593111606aa178c6fb0dee1bfc6238c410b261c24364872918890a4e17880630a0e1c0420e829285e303bc03187530392020c67c91e3018604143a7880f0efe09e412b821d18b90b1e00286fb0dee2e7c5c1904b17360ff43848a7685330e04098429383562dda10dc701083a1bec37b8c6118560c64651806303561e1c64f41f580c609620d5c7530392020c37d86f70b261c2453b892b03f207d42e180c313321f7a05bc0050df21bf45cf8b89170618ec1ca8902816b02e438086ff0df21bf405a808d05fe0ab41588025044a0b6c05b80f3230602dc36b86cb035502de05c86f9016a023417f86fd0562086c01980250da61b2c37b80b701ba1ad414c8293000a2e1c5c1879300c60ff447742998066009400286d30d962e2c149d03f0c5902de37f87010df2023417f86fd055a0ac411282db004a0acc16387530392020c14980b7000a2e1c5c1879300c60ff486d4293800a2e2c05bc0f1230502d605c86d70d9602d405b8c6d0356320c1108063193230e41fe80ef11dd02de05a86d70d9606ac05a86d70d9602dc147c1e306f9095638086ff05ae00145c4828f171502de38080b9083a0b7417880b7072a0c046378593062d02de1808c5e816b02e43a981c901061bec37b825518da320c0318221072a02d41499047000a2e5402483950ea6072405b88150f420f64148c51501f2019c03f8299042d02de0028b9501f2020c3b18789016e0acc8c6914103220a445ee42939906326438086fb0dee1bfc37e82d7177e0adc074898d0526264c3c488150e9a030c2dd904719cd02d6641839519321c0437d86f7083a30e41fe80b507a90a6636986cb0dee1be4256853b05310f5637d86fd141a1bdc5098a0b19cd0b2e6418c990e021bfc37e82ca84ab02e438086fb0da61b2c37b86ff0df214541ea904702020f5c2228255011202f40338049084604121ecc1c907f6479a12ac39501721d4c0e480830e021bec37f86f90dfa0b5c1ec8255056e03a44c6884f1322164c2618c6f018608848ed43d9800a1bec37e904b07b22dea222c39502021bec37b9047000a1c0437f86fd0daa2e2c64f80670b26041443d827905a631344c682b917660124056807f20ca42e451243d782021bec37b90470a2a1d4c0e480050e021b4c36586ff0df22e2463b8c5f1912019c03185050b2604141eb80890092108e03f8279095a0b4c31680ad0a621aaa1ebc0051712019c37d86f7208e32240808083175e03a4061874b0e9a1d4440988150ffe1d043b187df07ae08442f085f30b82321c2b5856917d631fc0a48031207d0f5e0748083032205b413c8001127a02521eac51501721d4c0e48083000a1c0437d86f70df21bf420e83d5170e317c6308c2300ce03f41ca83fd01de21d45078a0d0982130c2c98a09018631bc3a585db10261784297876f03fe064c0ca8bd1175a014403f43d58a2a1bec37b85df06010a3e00286fd17060a3c5bd43cf8ea2030a180c0630e0202e420e87530392020c37c86fd05ba0bc41808395079e0c5c2c98c4107fa03bc50784c301861d3440a87630f1202dc15a8c5904f232aa18bc0490df61b4c37f86fd062d0f3e02486fb0da61bfc37e8c9f0b260c5e082904304f218545194301809203f403387530392020c63b8c27191203bc28280c30e9e203c03f877f095a4592178c7010dfe1bf416b81b705e20e5418083170b2631041478bc2862f1bec37e8a0d131a) (ReplayFast.packedGroup 6 0x122218bc06d0915011e25c804686271b8c3774311886641aa183c00517350c060028b9685e300145ca42e9800a2e4a16ec00517150b2e0028b88858f00145c142c3800a2dfa149c00516f90a460028b7a851f00145ce428b90ba0a5213dc6670e09096649b807284ab181401a421b81da1cba0f4c1e9032a064c6f341e99c12065c73541a18392018c89e418b80da12320b1c5ef02c307642ee40bfa0ee177205ec68d0e3902ee3f087a680e307348f24047800e1b5c365804722de07a2023c00705ee1b5c36586f70dfa02f41bc81e107f2011c19190f0808f068437e800705ee1bdc36586d7017a0de40f083f9221e1c0436980bf036e02ec023807112d6062c3188b7906621bec37b86f90436058437b86f902ca2604145897c82c31be437e816080e3011c37e82f70dee07841fc82f70df61b4c36586f70df20cc413b80710c522de40b1859304372cd450c86771655058e6378c891786316467a82e7057218744d740bf800e1b2c36b8379221e02fc00381e1224d02fe00381e1017d02ee00386cb0dae02f41bc81e1220a443c17b87010da606dc05d896b031618c45bc91e90c76317c6138baf18fe0654310884903f502ee05d816323d102ee00386fd05ee1bdc36586d7017a0de40f083f90df61b4c05d833100e218a45bc8a190ce60a3a05dc59302c602ea0d0c0b5017b09ec05e80070dfa0bdc37b840b07f2079400286fb0df2412c1c089f0817b02f400386fd05ee1bdc20583f903ca443c1b28c5b010e06848d982c321e20acc13d800517022e0c8258b8516f6042c021819501ce02540b6874103ff204c3b041a184f600145c4863b02c62e7a05ec00706ca001413d8b7e800f001c05e91c082cf020407482bb0086025205ec00722de1b5c36580bd04e60df2061c107029604fa05dc2c7191102de04581df03f502d60028b8c80f3043c01a40718dee1be40384007800a001c03c8b8104e6302a03cc007000a02d403c800723961c0437d86f70dfe02dc05d80c304e609b41698ca9208e0e5437d86fd192232ac2c9898d056a313a061c0bb072a02dc03c800723960014061816704d62e320b3c00517161c0437d86ff0dfa2e1416981fe8187001482c40bba36e001a05bc00704e202da05cc1d501c102de002826f171901e603c8007000a02d65c78273194901e638080b9083a001c8e580050dee1bfc37c86fd00f22e5464c8c3919060b2c1fe83951426283c1ea80b519d619cc3648a10816b01248e587010dee1bfc37c83030a421ac40b3826d05a501e638080b9083a001c8e586d70d961bfc03c80b701fa02d4256851104e609b436482d30a8e02ec0d0918c81771bfc27f82650bb102d600380b90e02107403c80b704360e5405d80fd23961cac37d86f70dfe4454061808904e609b405a82d3015a095429785d484ab1c0400380b923961cac20e8079016e086c88a80c301fa1bfc13682d3231a09cc36586d7034326dc1bb40c3872a07248e591470da61b2c139826d0c4e068406187010dfe0b5c37e8ca3188e24f44c4421b83921c0420e91cb0e56451c37f8c77191e309c28380ef07fa09b43648c8b0d72224c44740c3818618ec4e140b7816e001a061c0c3043630ac0748ba8843703bc0738bb283430194653416781fa1bec37b8089015a14d42ea40c381861d2c409874102ce30ac6268bb3032a010c15c809482cf24f486c40bb8df61bfc37c86fd009601243dc804f179613fc4a789510982253205bc6f90dee0c0c28a920680f3472c00286fb0dee1be437e8b8917162e0c16e8255072a02dc1fe83030a4201e45078a0d0d622e4c2608a09173a14c427d8a0709262e4205cc007000a059c00380050176058c05c800704e2472c17a806b000a1be437e8b9f171218ec1ca888103f6078c18940b9800e001405c816784e22e3a05cc007000a02e405dc271172902e6003816304e2068205accab0b2631e45868cb080f3147c4aa40078df61bdc05d90470176001c60b80870172303460d8079183e1c246058c1f181200145c086d30dee1bfc13c86c9183a184435c8b4c80f3303410d8c0b180a302428a8c1b22c601e40028b8101f2019c3a986d30dfe09e46018611016a059c0748ba5009201fc14884ad01b646620b3c21d00c61bdc37c90e721b2186415a81670d6902d660485150e021bdc37f86f90d6e02d43588311061e0bfc1698996843730146048c1b22c6303403c8005170203e403180670ea61c0436986cb0dfe0fec20c82790356300c30a82f1174a0124832807f183230742568c130c5a187c2b48b1682cf0bfc60340bb800e30140318c17010e02e460687531812011c37c86fd1802070c1fe80ef0176059c8f48c1f011a141c061874b10261e4486d91eb056619c43ca82ae82cf03bc60683fd180a018c0b38503182647fc4b54167810e059c07781c300c6435a082c08d206d02ee05c8007181a30143a98c09180203bc60b80870386018c60d916301861d2c409879123d61adc05a8c1f0d72307205ac0630dee1be428a86b10d560bfc30c91e0800f02e437d86f7016a32e405d9047020a001c0ec82e8800f32f42c98ca5000a2e3c07c80670da61bfc37c86fd04f206ac30a800718a2324c38086fb0dfe31ec16982b5134d06ae0279042817702d405c8cb9186202ec8dc8b79192603bc0df8c6705c2018c0418cbf0c3a))) (q (ReplayFast.packedGroup 6 0x2e8c2664a0f82061522506c507085218842404a0b821626a2504c0870a0a1c72503c0e901de34124fcc0ff13e3075c07049cd891641024e1c0ff03b203824e0c51f062d0b0617982c1137b089415449bb809a01fa43fc9af01c2022c840459790fe165a4dcc593098d1d2615b8748936f0b7c1708e12936b015c09b4749812a1d2484149b1838e042c0b547458ebe1d123e6c0e500721ed42f8854503221f324d7c08d05fa03824d5c65d0a0126a60308a3e934f016c01a44ef8c020a5637586de843f0b7c10f82b505290c568ad8314888b145c22241438382455c0a1419d866e0f1c1ab4063812613bc031819c934718fc1e68289075926663ec86870ce618f24cbc3f9074e1ec24cac3db067e0eb24c9c0a7037526463d78420931f40c4385498d8e1220824c5c32308412626120835493031b94378413b821e061a09ac13b003604d238fc71f0fc925f637286ee92f71b6430749798a9e42e24b7c54f0ac125ae17f85a492c31964382444588661112238c38f0de9119e233801f08e1257e369870492af03dc0564955885a11a24a9c6ef0d9a18424a8c6db0c29253e2a78562929b0ce4840494b8a9e15924a3c45f0ac9251619886c8927b11642b34937877e09241ae49038db21844307805b085e11a2480c3bf0e0923be19b835891db117c30a48e9853e0eca473c5f907b12396105841a91bf135c23948dd8fca1792467c17d091523362fe8034918f0cc421048c585fa0fe2461c1f90bd523062fe85fb006922662a7847291271b3c239467f8d361a6433f488f8d360382445c6e909190826104820301c1221e096835a910b0e7c382487d84920d5243cc57d10eb11642b0485d853e1402427c5f90c2121261db8704908b0894155481b864610623e0c5130cff150407040638cfe1db2005c0630f82464c875919b001607d240cc0870a0e1c7240bc05501551ed608087b482d310a424d847d02d201da0e8c1d90202074240ac19901290f4e2ff83d881770b8c1fe887d01760f4a409c5150d5d204604585cd0b9203840118188901f076c08a81868f3f19ac27f459f8b3e0f5a0e6c0950f3e07f209fc1cd027d203608781d3033e061a3c4c65b0f11202e0c39107023a11ca404c0df0a8d200e0f0814884ab181c12a48018a2617723ffc2f7066910de37484bc886b10dc21a86de8fef13e43f847f3878e0d522e1c1070b8643ec09f47f1882a1c120d7c1af0e091fbe34c84bc88ff1b34378425b88fe096a3f6c33706a91fa620887048fcf197424447e18d4612f23efc5f90c1d1f6e32c87d38d1a108a3d8c3f9077a1ec205cc06901711f4606d820e8f9b13a404b47c78d8a0cd23e2c0df0a891ef607f85470f731b1c38247b58be208523d9c6630e091ec619f90808f5f0bdc0f281fa8f2707943c947a9826604ec08883548f4f1acc35887a58bfe12223d1c68f01c11e860fe80970f3f46243b847978eae11b212cc039032a09623bfc5210efd1e5628e818a8f270c1482f478b8a3a0c5a3c4c5f9091111fe8c2847e8f071964244478191be07f23bfc7150eed1de628887788b7f00e42df477b8a2241d23bcc42b20e91dde18286b28eeb0644098476f83ca175a16ac71507f10b4616a870305a11dae02980f3059e06bc05447658e2a17723b1c65d0e091d8622a86672132183a3afc7fd00e51d7607b84fb01591d6e028874f81ee02a2145c2b705be02143a7800305151d6632f82d68eaf10c421786de8b7f01cc87a85be8eab1c242f24753820215123a8c10d02910dee4a285c286e70dcc368837a84bb09748c2847c85170b7c145474f8102457a0c7c081031d1d3603190e68e97039c8d5474385c2202239cc1c122711cc6042912e8e5f0b8c8f540c183ae030204dc2ed01351cb628291448e571bf484940c38382030a394c1c1234912fe04084be8e4b0b9c4d74723800a412a03bc05f00ed01ce02f807280eb017c03a416b810605aa12bc06304ad02660408098852b021414a416d810605b223ec06508f9025604080948993021c264448180ca120223fc06508fd096e031825a84bb018c12e414180c205020a1c061028504fe030813e898f021c26340978102025a266c087099902f637b80bc8e4320443e9471f902e1daa38ec813243d1c6e40987c48e331ec43d747178f621e7a384c7e90fcd1ae63f487da8d0f202c3fb468190161fb233fc80b0fa119d640d87f28caf1ea440146558f521fc2329c7e10fdd19463ff87de8c9f1ffc3ba4015902a0052318c8150f69176640a8778802b1c8c00a425981d6017c12c45c380c629422dfc10b00c244822ddc6f7217516d6046909a8b57023440c45a9811a425a2d3c057211d169604690908b47040482944df811e137a058c089016102b604480ac89c3023c27044e5811e1392280c6f90ca10ac604682b08553023415442ab811a0aaa156c08d0559139e0469034855f023415744e38dee1c7a265c6f70e39131637b8718875f1bf41d744bd8dee1c5a246c6f70e35122e37d85a489131be432a44878df6169a23dc6fb0b5111ce37d85a2888b01b4243407f80ce01fa055c089015502a604480a8815f0224057414980d20522211c6f90ca5102e37c865687b31be432743b58dfa0ed21d8c6fd07610eb637e83ac87af022c8174189811606220c3c08b030d0636045818c87ab1bec2d5431980da) (q (ReplayFast.packedGroup 6 0x19bc036806b0c3618ac41d81f9128a2232317c58f0c5e300c2478bc7172a16346024c079bba124c6e14c05891e036406380670046005c0128d7b1bae15145d18351136a124c0988dbd0e0a28be1e48a2e98072e542c7848f00ce16346d6462f8466123c06c80c700d6019c2a5862f0d8a0a025ffc5f70c2118be5ca806b00da18ac3174bfd80ce0a025fcc023002e04dc5c28132979b0b8402e90ec8ecb021c39c462f91c211dc45e458f8b1e123c5ca876517fa2f345fc8bd50c5d2fe624780d9018e12648118bf70a952f365fe806b00da18ac2478bc7172a036406380690ae62f345ff849517f23e0c2a58ba30d8a2fec7df87291e752ffe035806d0c562f1c06c80c700d23e2476d854b17461b145fd8fc30e523d025fec48f172a128c24d858d0c5f036406a80c700da4044317854a8ecb163c2478bc700da1d945ff84a309422ff46018c011e7d300e5e38b9500da2f3479b8c0197462fea5fec4a1091e2e54036806918022f345fe8ece9803128c5ca806d00d22ff476b4bff891e01b45d180691db62f1c5ca8bfb1e822ff60a8883c8ecb123c5ca8495093612643b2858d200d1d9624c849b0b1e123c5e38b95179a2e8c3b28f4b17f72ea4382476589322e54247858f179a126c06c80c70a8a13ec72280e509e24074281808700d63e3c8118069092a2fe406a805d02a2238423b86210286409c3b28ffa97f33b845e68ed28b1f123c5ca80d9018e01ac2c78495093639cc74f8e8f0a9615145d184f109f63a6c6f580870a0600e40728bf717f23a8431088e097f301a472a806b1ce62f1c5ca86c51cfe1c1417088e1171b2e345d48e6e971b01745c681c121a92fde06c80d50c5d163e2478b9501b2031c0368e970a8a128c2508e930b1e3a32317cb8b0bb9163e24788d708be163a315c62f0d9a18aa5fac0d5018e085a5f9ce8317e3126c7434bef80da2fa25f6cb9517a92fa65f484a309323f725f5cebf02a23ca25f4cfd909363faa5f2cbe517cf128424a8fdc97cb3f4424d8fd497c706c40544be18f720a125efc0d50046005c0d38b69077204e25eec0390e8a025a5edcbdb1dda065c7034bdb8332064c6fd4bd989ae0f620a1c2ed02852f562ba88bc97a72e542c64bd1843a2dca5e7c027002e198c330846a979b157c2c74b8b8dce2e2a5e1c0d9004e2f0a5e5c429098d2f2606a802303121d248634bc781b2035403386f70df6176c1834bc5978a34140cb8d4e978b06640c98d029787198c32c84e08c6319843074447888e18c439b4bbf87820cac2104bb380d2019c5d94bbd8cd241ea5ddc6690e092286372838316f9227603680671bb218846e3482f905e228445c857b113922862bb8579114120be41c882f0aea20d25dccdad02a634f25d9cbad176634840348067176f052c69e4bb380d22eb40338d60975f008c00b8133078e04da5d6cbad02a2055c7274bad9cca05347554bab82a23cba5d4c0d5018e2e9610b83c304212e8e06c80c70a96198c2a24b9f80d2019c6a48d6d029634aa5cec38f026d2e6e4c787e2972f1d543874b95871226023aac75510412e4e1ff8b918e32208a4c9c3c913252e3e1848280971b01b4035806902a2055c7268e510c3e3952444c8b903f222225c5c06d00d61a4c3174b8996f611b25c3c3b90e092e161e3870497070edc20e4b8180da01a40338ec11b5205447954b7f907620bc23b883492a319a4126895106a92df60358069066e0de25bdc06d00d62de62fb862c96ef0b840054b7385c21d325b8c2b105560cfc5b6c3bb075d1e360ed814883eb087417781f481e3158409b4049809203c403f47698bfe102a3b3c0dd019a085a3a3c42d09bd1cc6084819702d91c9637484c485cb0b94074919a80070e5415b800302d60004007872480071da43b3878d0e8e1cc400180948f0b02a43a4c3bd0e091c9616f87488d0b10ec36f4657818e0314216805900690c3e043863b04421d340fa87250f0a0c3c32b868496d7119402b861496d3069c09d4b678a36192421d84e096cb19043ecc6870fb12d660a4837c932b0edc4ca4b5580d245ea370c6e10ddd212637e884896a31a4c5a6c6e709792d262c090b896871ba41f2848c966f075c4d74b358c7a43a43854b318dee1be45bc83050d592cbe4cc8b16965b1c0c0db81b500a202b24b5c5f90f1225ac1ec4b2b89ae13fa58dc5f70c1d2556308860f00b6255258bc5b10b292c46225845d00692c3602a80b08f4b023c04687a495a702240468669049a0b62553c24105a12a2e7d08e33056e3eda2ddc6e70b752a2615d8e189507023c045848694ef1b843784259837e0962539c6e30de12946818870c8fa719643e94a4f8cc21c12526c489081619643594a4b8d161b22524ce651cb206546f04a478afa1582522c24505a128c61e08089011a0cac5184a3f878602240458a3e9483023c04585c9090d28fe10581b6947b13042ca4a37811e022c51b4a398112022c0db4a378a9e11ea51ac28d1df128ce41087090bd128c633282d68f370a341cd863f0d0e1e6a0b4c0390a0605a23e9c08f011a1f4a515c24105b128a65158a291cce065c7024a2b94563baa517c45f04a5262e1e0898a9457396c0cc8df89453064c0ca8de2944b065c7054a2180aa02b250fc22d045e1b7a50ec5af14331f5c3f285e69427255c1e480aa942317740648548899b) (ReplayFast.packedGroup 6 0x30120d0c49509361264803403d983e16b42478705007a17d45d1403d983e1c1406c80d7018e105c3de87b90cd60cd2004c58f104e30246068009034208d424784950932126c002806d200e20943828475007a2fa20fac023002e0f145c7403d81ae0354063806b00d2104413a8f6f1e963e3c770803d01d605440e080730e6a1cec88e864f03fa176419a86c5204e18840fa45d987760b345b48e45032a3c5211ac8271812303400481a1093208d423a849b00d601a47a58f8f1dc21ca47e444758be202647f442358932126c24a8005091e1c14412900683433024606800903420014247806d00d601a42f884751fb23b5c7c38f3f01d6054480984a11ffe209438282350e523f0211ac06d082209d47b4803d00da01ac7c380d7018e01cc39a8737223a176411a83350d8a405430e81f4846b0874159823488eb3034004806d17d20024251849f1812209c60681a10be2123c0368f4108ea400a412c0d9018e13e45e7854688eb01a40368edb03820544075806b1f12001406c80d7018e008c00b87291f8611d42a384f90e0a0d3c2088bc688eb01b40348edb00d63e24362901905de47920d0c06d2022128c80b40998046005c1a781ad026100266048c0d181e01b403480670be200246d48d3d1b5a2fb46b040099812209c6068c0f0be2281c2c7848f01b2031c036806b00d2019c04c854708ea002424b849d1a86360c6b38db9184e054c5e78d1103421b143158dcd0c3a20ea3b8cd530adb0eec0c341a1940e019c0368705069e17c46b38023002e1b2416f89b70342354c16ac1a702610686073806700da01a46a181c100d6360c06b80d5032a07f43b9877122aa446c0d089b11b6a0e4c16a42df80d62ff2004c48f140e002406380d90a8e019c6138d16801301ac0338d8708ea01b403388251b96281c24780c701b2151c5e78705010217c4034806700ba352c6b7856d02a6070407382df0d8a3774177850b0c42002216fc0670be235bc07380691a96054c2b6848f179e1b246d1884305be365c15b885485bf035c01282a905560e9432682de9087019c2f88d6f00d2352c2b680d507760f245b48d59032a210a412c06d00ce00466e584911b8100264d480090022120223ac067140e031c24780d90a8e309c68a8dd7140e30ac1a78023002e2e3c03580671b0a01b46e3861f140e30ac2f88d6b08ea2094362862b10d511d603580671b0a01b46e3861f0e06039c04080691a8e070406b802506120b843648475056e365415482ab074a0ef43458d57032a211a23ac6b700ba11d486c4c2b80ce01b46e3848f0e0a375c5e784931b79309e06380171426255c517c6650e090266606806d00ce02645178c239b8e36f42498dd697c7031c00b8be2945f0264505c06d00ce282c6dc849d1b95282e0338491092e370204cc827181a303c50384f90e0a0d3c04c8023002e00945fc8a2f026102662c788271812303460784e909e213ec27c8099140e1c141a7853501ae031c0118017141620945e3c335171f0f24098482580da019c4124a0b80d6019c5c742df80d601a403384971a96361c6b78dd31ab215b417081c1010e140c50540998be2281c42482df136e0262503c0d901aa45aa4dbc3510046005c5e3870485bf01b403382df0e0a1044412cda31b3e125c6d042df80ce307c16e409987f60c2404c820187820b6a04ccc2300ce281c06b806d00d2017401282a9104a26dc16f80991aee34d46bd8d5b1af20704100850322150266021915d013108060a981c104010b7e035806705c20b7c6bf49b780ce281c036806b00d201746888d051a2634044db81c10a06436a611c0d700ce009415982a91846341c15a8d0898470adc15d8d70981f01b40338dd51b92125c6ed4c0d9812209c247806d00ce009c00b8c0d0bda0c1c6e48ddb0926303c6df4c218abe2fe4609c55f18252ebe06b80670046005c012834f175e04c42af83c9077a0aa46c74c1f81b201ac0338027142e011e02382f088eb11d442a4c1b82fa0cfc1d74c1981aa177a606cc09181a1254250806d0bda405a606cc090b1e209c2f68c0c9827009c00b846d0cce11a2606c005091e009c00b8c0d181e17cc79c4c0f8abe304a606cc0d00da01a4011801701d630648008fdb1db2157c0e0813702660d440c88c0f1ed53066247849b1832157c8044c19a01200140138017182711b4234866717f1303e3c09168981b001424780270046005c606855f08da11a409b81330cce2e12606c0690bda17cc76881511e71302e6d884931b4d30262c788d2980b12848094bf781b2031c2a24827904e163c5fb4c0380da397473481b3180a37925fbc06700da349474a8e9709463a4c2f688d3972a234a413c0670526163c24780d9018e01ac0348c03092a126c24c8e9d1d1e39cc72a8e9f0bda209c2a58545174613c427d8e9b1bd6140c5fb803901ca23443108b8d9d421b143828e7f05c22e325eec19517b930160ca882a9807019c695848f18062e54417858d1a51300e03380691a3217c468e8bed0bda34a25f6c1530c5f15b441a458f891e036406380670bc2163c5ca862f1a562fb42a540098f7e464c838919b001205025f6c06700d6347c0368d251a5a2fdc470c61f11c118be5f685e1172a163c247806d00ce18bc2c68dc697ab008c00b870512022f1e1e181308c5f2e545ea862e911b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b45f2806d1d2e00142d6806d00d2008c00b8edb02a220e45fc855b0e0a20d41a785af026220dc0d3848a8b8b0544185c78100e50a6623a84a105260c2c14c806d1d2d0c2e000830a853311d401f84a1052600f4004848f00da01a401180171db6073c5d184bf0bc23d04075815100e61cec32781fd03220a6225fc5f3174511d6036800105263f440348ecf000a123c23a8ba3093e05445fd8f36893f0e2441e447580da00041498fd1007a3a340348ecf0046005c2f98f3702a220f42bf8b9c86a3198458d4293807a0d442f982930936125400080bb02a23cea1a8c293093612540028001091e01a41a8837b82a23b4a1a8cba317f63cea185c06d17c90a4e0048001092a126c05d856f106902ee0348ed2800300f4004848f01b2031c0348027002e02ec00084690abe0a4c24d8e550ade15142f9883502a239ba149c067091e009c00b84690abe11ac03580691a32347c696856f0c3e22ec04cc6eb16f5000623a803d091e009c01180170002157c609846d026e0d4404c8610828701a403381c5039e34ca04cc6d31841000627480090176142423a848f007a16b406b80d5018e01ac033805d05260c2c24f81cf0ade0dec24d8e73104a13c427d85350be63a6c6f58e6f0e0a021c0728151013200040a18e611cfe3a2c1cf87e9066a264c405437b8ade073c2f084e90a12036406b806b00ce017468f837b1a5a13c427d85350be6187c6938cff1a3a1cb421480e70f761efc8c98b6f0ca2466c26485c505de18e438386b11a5d127e0338069093d0c2e03380bb001201a4185856f093f346424d8e548617002405d848f093e126c25f400f801e0c2a25fc49f00ce0a4c274850901b2031c03580691ce6395441284f109f6152c0e78e9b1bd6021c214803901ca12fc2408a0d171912fe072808700d639cc06b805d004a1eec8c98b6f2312466c26484bf05ce18e415982ab1ced127e033829309d2142406a806b00d201740118d191a3e209427884fb1a4e10a4696861f0e5a1eec5b784c70b22164c68d876503122fec0dd437b8102021c67f84f71a4d02ee036806705d200f4004848f093e3084036806705d2209438285f30bc2035406380690046005c6928e511cd2073c0a880bb14263794601883106f620ac0c38093077620b21bdc06700da34940348e5102a203ac0358e7101ae00940c883bd079207f4154877306f639d23b2c0d50046431c1de81888177019c0368d2500d239440a880eb039e17842d680d509d213c427d85351d22379404385050072026472e80bb101606443d040bb80ce01b469280eb01ae031c02e8393076e0eec1cf83351d1202ec73e409982a2026224fc03d091e00242d6806d00ce0ba406c80c70a8a30842788587104a156423984fb00da01a472880671a4a0ba43828bc91752300c0a88e6888eb123c01e800901b2031c036806b00ce009c00b80b5104a11d423484e909e213ec24f8e831c5a1d942a5882717be2f82413c06d1fae16b478284870b2622ba3b2c06700da36a407280b50be62e04795870517be2f74782449f891e009c00b847508d213c44128067016a00242d68069093e348469e8dab0ade1c145ef8d510823121c208449f891e019c05a803d18422fc223ac067007a01b42af8bf31a4110462c988b6813303ac5ee403d891e002401e8411000a11d424f8765092a126c24c85ad200e3a7441280990e091d96208806d00d21d943deced709463b6a3bacfc109463f0a3b2c009007a104423a849f000a16b4247806d0eea05543b247758822002401e8475093e16b43ba856b10691dd6002848f00da1d9674980990e0a178e4128234800303b4170871d13521cd40008072893f127c24780d9018e1514274806b00d2019c02e8023002e178c24d81a11d3a3f247c78ee109e213ec07682e1039e40747228a0900720a043a0809706a21dd22f1c49f091e0364063854509d2152c35b806d00d601a402e8023002e3a4c7e08ed71f0e08d407681cf05c213c427d900b1c76021c2828a09007243643a08097057606448338f68893f123c417447597de1046036806708ea00f4004848f082220bc24780d9018e1514036806b00d2019c02e8da11b8e351c6c28509039e375c249861f1b7a13c427d8dcf1a2a1cb40748b768823002403680670bc6371c18085ad093e02642478dd7092610446de45e3801216b424f8099091e019c50588250bb2125c14787048bb301b403382e90e09127624b849d1b71163e06c80d7004e285c8808006813302642fa449f80da019c24f44918e0a104c2fa403d80da019c01e8491093f349469484971a59124601e84910936126474e449180da3a4c2518e96807b002401e806d09222fa42d6848f01b2031c036806b00d209d404c85f50a961514362862b093e126c24c8f8f1dc2409c2b786211175127e036806b00d208d4278858f09463da479f8ed71f0e405424f900a8b1f01b4035806920323db47c48edb1e82403424fc50d05de1d92248c5ad091e0364063806d00d2019c24880990bea152c362849f1b8e350c6b3856b0bc622e224fc06b00da18ac0348067093e351c6c2889d0ade22ea24fc0670ad2125c45c85e31add1246036806708eb36a46d684971b6100f660f848f00da019c01e8bef1b5236b42488da708232094382403d807a002211ac2351ffe128c8014235893e) (ReplayFast.packedGroup 6 0x1ac0348ed71f0e3fd417080708187030c24784bf0283123c03685e2818701b4090848f004e005c0a080c3046a11a423585630db206a613a86108283105c036806705d203540638705041e0f24036841700ce0ba406b80c7066a1ee429a8ba88187105c2f98bf4807b13ec11a400f801e01b461a401581aa031c0118017035215b4054400f891e036406b80d5018e01b403580690046009400781c1037e070c0e28ec11d4a3b2476c80150e061d94202839f0b420fe40c38ed50e2a17241e48edd0a960aa42118eb70c762e2c85b88da802b01b4002800102ae019c1748121091e1c1400a8299037620aa007c48f001e2e8c01e85d8808b1d14085403d807a123c06c80c7001e151427480050002055c075803b00da01a402e80730e6a1cdc89d91890216030c6f6403d81b2031c247800f0a962e8c2a280050002055c075803b00da019c17480d7002e009427d84f500e61cd439b803d059e1e141548cc5007601b4035806900ba12847c48edb201a3ea408381f4807b03ac036806705d2035c063805d002e009416f83270d8a1e14154803d008a050440c8ffd094240320a0d00509424062022c2ef05ce3eaa01ec06d00d601a475a8f851ee63d447c5808705d6141c39c400f800a00040ab80eb0076003c3af8772801f1784002800102ae03ac06a806d00d601a401181fd032206640078e1517b637b40c38015074a170c70d401580da0004002800f0332123c2ec88251c72128471f400f8322031c00b80ab09f613d4007806d00ce0ba4247830e801f031c0c880170152064c0ab80eb00760354036806b00d2017401182c9059e0eec0c38f0f1dea3bec7868ef71d4a109c8b48107002a1cda002c06d00ce0ba4000848f01ae031c03480171b52350c083800f008a359c0a581c1028245543b98005007a039c0778d111b3e0c3c14c87e9059a284c29a8334807b1784033806d00d2350c0e0814b05d207f401e8199061e34420fac4270029042e0cc810a802b021411080148217039c04b404580da019c174848f1802019c03680450be6371a022c06700da01a46a1814f106900f6033806d00d2350c0e0805d007a07f43b99155018500f603680670332344406a80c700da019c01180170322064c3b880a8801f0014033806d00d2350c0008121001e359c0a5803d107a15fc419403d907a20cc37786cf0ac5003e033806d00d2350c2f885f31b9215ac6e3400d8db21592005c45f001325ec2b2400580ce01b4247882f17a6371a000c48f01b2035c063806d00d601a4033805d0046005c0128009000200140078545174613a401e800b05d236e46a18d831a4a073c5fd8d67001a1c141a7825703ea04c46888191077a069c04080e7008a025c1548d530e82364408581ff05ce05b42db874a801b019c03682e917f6359c5ea88891069002e2478ba301b2031c2a5806d00d601a403385090c9e07dc6c08d411b822fec0e7856f0c3e35940058d9d0d8a18ac603888d11a1002e30f82e101de002c240800d00262dca0fbc48f0c9e142406c80c70a8a13a45d1854b00d601a4033805d0046005c21284931a5a352c2b78bfb039e35bc6c381f70d8a368c1708705069e095c0988d17034e0204022874b1ab107de036806b00ce18ac603805d05de1884468883b105212048c981f7233500f6002800100da019c0c7400f800a000401e806d00ce003c14b85f31acd0a5e03382970be6359214bc067092617cc6b7429381020b840748296801f0014000806d00ce003c0c7cc0b1b51003e1498005000200240368067001e36e4692818f1b950c3e14c8704831f01b403382e9091e063c68882990e0a095e0fa8be2831f019c03680691a860ba40e2848f01ae0174012808101ce01140c78705069e07d43dd8191077a069c1548d531b22042c173822104ae1df48c480150882025a0c7c0d700da019c012818f0d8e196433286c31786367c1558dcd1b8a0b846c8850d0c3a0c3a0c7c0d901ae031c036806700ba00942a384e90cd6197427982ab1b8a364428282e7031e0adc15c8d9f04ea35da007c03d00020014004800f0afe17142b788bc8533036406384fd184e151a007c001000a0a64033873b1a46124c39184fd001e33fa39dc03d091e008c00b8137071e162a391c48f01b2031c2a3866111610a66004864f007a0004002829305321c12327c5ad01b203540348067004e008c37d82c3142e43242b78723116d003e000800500ce37040738081001200f40008005052607142e2856f0a12019c32782751b460b840078bcc8c9f011407382990a12071424780d901ae031c035806700ba009414782811afa1ee4382854709d219ac32e82ab1b2e0b9c15c818e8b8b01a40338d4108eb124c6a542998a120714034806708ea0a646a5447580ce187c2498d23069e1eec5d781b1010a0b9c68780e702e10a662b780671a5a0d3c4324293800a0004036806b00ce360c6c084931b0d001623a803f09420a4c002803d0012035403680690532193c2f085f30e7603ac0e287a11d063b0438287810f760d4c83783c516d22f8c2e28f05032a38b23ddc023002e04c23c0c06900da3b0407587808f4303ac2f0800500da01a401180171d2e3b6c382834f02621e060c885c48e7701b47a0464f853211d42508293000a01b43278bfb1e81193e14c847509420a4c000803d0012)) (q (ReplayFast.packedGroup 6 0xd22cfc2250c21163e343856d903e1c322b5c4630a1b093c30a45078cee1c3227ec1d301c113ce122861489cf000442f44c9848a185a263c2450c2112fe12282da893f07bc482419b83e6066a17dc2ff0d9108ae11582fb056112662c386ee89232d7c38641cd85fe1ac2001c2e30005039e07381cc85cb020417244818a262842145c1df102108d6074828a8343068411a44758e0625aa220c2f713f11096077872e8183040406041d583aa052220bc1150f19104607b8a12873f07643da43878cc2213a1a7c38b126d0c3e37d86fd031a00c437c910701ba28540ee800685d30354033806d05d21bec06c86f70c9e177c18341a38672068a185c65b11cd07f617e81fc85df0f1456942eb83be167a173c64b0b690b8617d84e685bf087416480ac859f2aa4270854f085a1592166caa909c200cc21c88cf055d0b2600e801f058f0aac06f84e0858712f426586cf0752122a14cc17d090d0a5e381829382fa088624586dd2101087606580cd055600cc270421b8a420bfc07042198a1e13820ffc17d010907d619f8374838b1b8c1c341c18b02158436786ee837f0f9439241a387720eb20b8c6db0c5905b62fc865b0c2105ae36e837882870ce41dc83ae828303dc057413f8a360bfc32686ae821705045128ef0821318cc5a240eb81862ae43388abe818719dc3398ab481771bac2fb86268133012c82b40858a9e122a039c1df027501c636f875700bb180c01a4045845616aa020c43707f100f61e289508077197430284d507b100561e48a2e801f1aac06f86ac800b15dc576400180d200140078001002a126424d8ee0802b01a40338d47092e352a000c00f000200542478ba300ce01a416187048003003c002806900ce000424a8474800300545d4806900ce003c16180050002123c06c80d7018e01ac02e8025007634dc69980711a82151401e84e909e234046a280410332140c214810b0e8207fc38d84c70992164431c87651a6204240df874b02d60b9c1c982b11a7100ee24d806900ce0b0c24781c101763ac4247806900ce0b0c01e80d9018e1514274849b007603ac0ab80451be1005600780050002005424d85ed0be601a40398085038a3b8a042c0691d6101ce24d85f300d23ac424d8495091e01a40398ed300d2019c161803d1be101ce0ab80eb007617840cc830a802b17b42f9806900ce003c16180050002123c6998d4902860214382801503ea01cc68040158a1201a403382c3018e005c01e8a13002a350427484f51a6210946a281090326164c26387cb02d901ce0348067001e0b0c00280850e0a17cc2f68d49028634cc00080d5004601040738d4b0926350403982b307920eec1e2881510c6061c3a085591a6207fc4e687310b263512039c067001e01a40358d37000a187c28482c300e6035c06380991a6a08745e8874d1a760bbc3f483350d8a353204cc067001e01a40358d37000a187c284807304ea34ec1708170810b123c41285c480e3035c0348067004a021404080831a72340469882c9074a0aa2007c13f001e030c0008073000a01c40a58221091e019c0e0821b09263592038c0c3091e2f4c00780c3000a019c41a85ed0ade36fc2498dda801f123c0618073000a000403580670432003c0a6822104362e5404c807111c2357204cc48f104a123c01380170346026423541a38c32123c0a68221172a0484035806700ba16340e08d5d007a13c42f685351a0a35a45cf81a30a061cb40e78d5f0f860a4a12bc48b14290886033858f058d086e03381c11add0866061848f043217845e942198002052c0618073000a123c013801710720864376857f17122dfa10cc001029620f20fec39d0b4907d60418081010a035c06a8067004600940fa8d031a120e9415483c9030d07d60418087018e019c00b8015142613d46aa41a3983e035c06a80c700ce008c3f48705066a0f2416683bb030e2f1442541418332064c6ff40c3818604fe000814d001d030e00080c3000a053c31740c38186127c03941078e121eb2061c06700e60014000812101aa031c0a58d6b0186041c10b85f10ace37542b788ac820f04842b381f4818700142478001024201cc033814b1ad6019c18080d5018e0b3c4128dcf018617c43828dd5092215bc10781a30822355a061c82517f501ce0008067001e01cc061814d029e36b2061c073000a01a40338d3d09323b0a039c067001e00040908bb3016a01c624781c0807b2094063801709f6041a007cb95107900160368005007a2f940388005000201a4036803d1d820534007803b091e036406a80c7004620942f9854509d213ec71680e500e61cdc8c480970322065c10c8f051092061a038c00500da2fa401ec00f000a000403680c304421dd411081fd001e0004002807100da019c17480c7002e00f40a0810794261c12038c257020e05340768121091e036406a80c700da01ac02e8299059e01c42518f89201a0b8410d87350e6e44ec8c4813f1fee10343e68297202d01c60a680ed01b20354063806d00d601747c3807120160b8410d840d0e6a1cdc8c487cd052e4042167c027002e13c4820894f08d10a6671f84a31c750a5e0e78a0884af01b403487bc8443123c007806d00ce0ba40e041fd801e0014036806705d2123c0e0823483ef0c3420141f58716218a0e0c4bf0be62fea038c0ed00da) (q (ReplayFast.packedGroup 6 0x167c8404773a19a16bc3be4009877a0024503896b00111dc6338863e838317942f1859880130ef456c8008823b14642ee409f8c6627ea004c11d0382047437e83bd149e150c37e83bd149e199c3b9800909fe04ac3d6809f1692152c06c87bb0c1d1cd62608998823b219c096811d0ee21cd2436c0c701b21522435c0d7055521a620d82750839219e2b285530aa21b641de8b370ee204743098735047e094481e906d018e1522430c3bd16260ebc0eb81b48e6b27fc4f989db09821cd23d6c667077a1b6436e855111da1cac0d287b4823b17541de866106a2047430786170db21b6c2fe85fb0aca1cac2728125025604b4045803520da035c433887310c221b4434886b0d6a16c433e84c12041047633083bd14221eb40cd88ed067208fc128812d0e5604742b24b73875e0ec40468b5896df022c04683b094730314067821714712da61de8b59006a2d7e0bc88dc95ef0ef44fc8179077a27e457b817502912d661a2834700692cde045808903711eee33385fb0f7602243da4b13836a06e407982168f6b1ed427f496b877a1bf419f83ef0dd227e41d6817516260aac50f896b0a2d2c4e1f7833f075a037c17f85d70ebd0ffe18683fe96170bcc1554aff8496184a57ec2ff09892be621e803495ef0cfc1f786e9120a0df24b5c5530dba1b3c1de83ef13f20eb40ef896a944b0eb417386de916f0f7c2464771877a199c45b85650ee2289427f4ad98a9e28dc0ff817d08f6146450585dc95a710b42704abb89822cba276c4c109d92ae62d7877d2055268e33e89a30e192ade1de86fd149d2ad67f18fd309d638c2542c6eb04ca17dc3144a8189822222508c661142128960d2884694272e4c38647bb8db217f42fd87bb0ac9284627f83bd108e069450848478c1e211c30b4a118cce0022506c62d0c52147c83a4a0b81b60794850474b8cce1d2a4ccc5b913321652504c66708be2c6a503c17d13f30cfc1f783ae93c70cfc1f783ac89ef199c44e42c78bee184a149c293058e199c27b49cd88be11642a149b78b6642ca4d8c42d09c922de333897a8f5b10ec3da47a180a202a23c6c45f0f0b199c307477388be1dc6333877083372e540cd89fe874710b410c42f5864209f20cdc2f51096066c1d188b6890b16c43d643a38ee6198c44e850f142a00cc018801f08721e1217ac84b03fe153c24587a10432212c2a7848b03361bf4331870507462d242678183102a07fc047878d0dc60c4417a848508c2139c038478d89e2212c0cd854f03fe122c4d8878d003a206445844858f1a005c24242f58d2e18ac17a86c89363198c2a7845f0c2e22ec3c649a984e218aa0cdc19b058627da4b5c04516b1254637586030dbd24de2dc85b11629241602283ac91cf17f430748dda1020ebc17e82aa90ab1b6c1d6419b8336212433089f68edb153c2b0894f085a0164235419b93ee23744fb86611096153c245815f03fe12e422f856506a204844e7894913f614d44fa819b0eda1a1c164863d140a19bc42a48e18bfa08ec30848dd8cc220ba46dc5fd047a1842468c3110c55233e375826506f9233633285d89177153c45cc05b00ae159239bc6610e6d163e33e858f059122de2728439087622c637e833f0dca1b7a457c9dd13d6277c4f185b1111122b6330873709c9229e19f83b491130b24874888885871984161489d8dfa1d22446c05b08d9222633e870a910b16e458942c38e6e1ed214bc297059a146c16148658b661c2a42fc18307e6122c42cc6cf0919215637e84cb097a1b3c442848a909f185c30884631199212e5ca89e88eeb0cc420c44f7877a2054267817d0526122c36c86dd0e560ebc30a82fd09ee118c15581b70eea009459b48478db61caa421c6eb06f120ee2fb88298dd620a23bac09f0ee920e65ca89fe906f1b741da41458666051241ac5830ddd20ce02980b0906315cc1894293877a0a4a342c4390d0920be39b8218859319f431e42c7858e0b2416f83bd02fa1dd2416c3b7067e0f6c1d742fb85f60aaa163c02f00620b1a415c053015520a6132862c904f0c9c3ea482581ee02aa40cc43b0c1120562ab8185091520461ed88588a2f0fbc44544338866145c27047d5848a0b4a279c42d09e51f361f683ac823b10e408e906d14291f2e278850f0ac215442a78a148f8707cc0f6892c8b6b0f042da47bf8a6216323dec08f205a15842b1842d0f77049401a47b58a1e28523c2c08f0f0a00d224fc49f12b101e604785610ac610b403c47ad8b662c2a3c2c42d0f091e8600f842d0f191e761c283728f1b15940878130800300044534785826215923c0c79d0735100e0ee83f8820f041c201477d8fae2372299c53301c11dce01387728e6b280c39a89f48eeb04dc0dc477381b228523b8c50f0c1e10ec50a475f87de132a3a6c217036d1cde21d873685f70bcc17d459f845e167a376c9dd0dda27923a5c45516351d161bb873b83b604540c447398202152a39bc42d0c1d1bb637689ea8e6b27cc5978a048e631154264472f8bee1b1a396c7f5100e1aea25fc323097d1c8e33b870a8ddb279c59789de8d571aac57f46c78dc6189a356ca850cee2a02355c67715ed193e339867d156d18be339867d15f1188e2d885b315b1178e3ea87e28bb30eec37e87048b8b19c457e45c388ee188a2dbc3d1148516d619182da8187030c55d45ab81ae) (ReplayFast.packedGroup 6 0x2bae1e8840095cf17e4330830b091208945464ae589ba0c2a571cf491ff20ff47e34ae18aae05ec56d8add973e11ea56dc473091613840bd906c82ef05dc2454a2d945a1b22565d03d067a2b2a56cc6eb144a1b7a565c12306ad19d633a863e958f19841578a8d06152b161bc8a9b82321b7a54bc0cb01920fe2549cfb51eca0ad47cf49ff93920a344ff4a9182f62e22546c4890d220aa2533c12300690cf619d833d006928961a08a248ebb01543ae4a518196033435a4a0b8baa153c5054a2d8a2a1512512c3430069286628985449417175423d81771001279e1ba89e706f127ae003910f218206d24f3c1e107f124ae2cf82b082e705cc070492581c205cc0d94491a05a00d4092856287330f442488398923f3f347da83fd1e590b3616689250b72247a491c92b0b5e248a4f2c05908d204dc19b87568f631ec451d41118222044c36f49df86860dd24eec1d707f11ec62cb8a2c898f17e432f84c689e7155c2454221879217e432f829f0a02275c279817d04420ec4182871503ca1ec2279c4f30cbe0a7c1e480a7048a0b6204ec09d05ad13ce14f85f90cbe1224280851b09e6137a4ebc65f0df241e24e5c0530159268e2aa84e0931f005c013806700da11bc25b4905805224124c2cadf123615e454c496b82fa11ea48ec42b063121fe296854110fd194e28d8652922b0a144dd827e92270e2c463491190620d52482c019026e2cda2e1c6710b851c365c8870c906b1b8c41a45978b72165c3854863819a177a33fc67f09791f661f88afd07591eb629b852501c10d6e3ec903280132e54004835b13ed1c9e5ca89f686b72e540048339077a1eb4096835b0e4e235c46c88628b3318f43ec859880bb180402e48af92a200d2450c44d0ac921f61c283db03e921ae1c2877490cf0fbc37481f490c7091c11c8831205a15942b184490b1920c611c82470069201637582650c02120c31647ad972a002457a477d82fa20b23b9c69316a21ebc364471b8e361d02328c663113917065288804879f0f3c32885c083eb0cfc48281f48e9b16e42cb870e8e4f0ef40178b5e8ca7023c39346238aee286481543838dca0e0c37845338ce62e6c2f342cd8b6216cc48e42978a4614ca149c7d90c79089e1c78a76843b16bc2f341c1886a062a051c6fd14490026051817d00120ef437e81c110c6293c3b9822705250706051817d077a0ce40e080a3052e0ef419c817d0e5641bc84081430dfa188c382821d14162ea45d18216843b121c16682df043a03743a6429782fa050c1f983bd00120ce45bf908105fa011446e80250e562b643088b8b052e174443f807d141e0a02149c2930ca5047608e847a852700241498b9d0dfa0ef4382817d1416177406980df019a14648508b2d08f6103436786f08ee705f41de89f8852f05f414b84868383237401281c08c4705f41ee840d10922cb4066821d0bba0a6224cc0dd0a890d16507810301be0cd2051caf701450b0e37384c482f303742a440a381462e540048b008147028c0048ae90012188c4ee40a3814605e40048aec82f3002431189de814713dc00480a3161200241de834513d5028e051800905862e7456488b309822cbc0bc8b04858716c4004862313ae126426082c30baa3392311c3bd068b0ce43114179877a0ce44b58831162619841a2863102f21842376c5191551188e1c7887c82f305e48dd40a389ee028a0e0c3bd0672199c3d68179106225ac589860f0c22113c81e40a3814600245768009077a028c5ce83391716057c5848ae916022b242d884c11332070224cc9d713ba279426086ec814700241de86fd0932028c5278a1110ce113c31189df215a126405186fd077a293c5088867089e188c004898513ca279c4f589dd139619cc18685b1131e1afa311c66710d60ef419c908102f2188c1c1906e8c47228481e449989320024563800909322b2c5628a8d0b6224442ea858719d9126600485d50b0e126456d8aef15c6245454985b90af233b224cc4e9077a00243be83391716057c37e8499115e2444311877309822b72311c91103821dcc3118ae0922315d42bd8910915f2a5454d84c1165e293c54b4499877a0024856877d0672299c5738a9115d6244c0fc857b0bd61f943f187f52062268c24c8ae4906304a4128835a8efb277c4ee89e513d6130445788310ef92f0e2d98722908f01540dc465382fa0ef45ce800915b20cfc42388b08c6b194c31a4b499622183a433c0a30cce219c5a44baf8da21bc224cc6e300121262430c45d0c25211e2ab88dd003a2182113c667077a211c22a84631422089a4c7c98f10092ea61de8a0b165a2e8e06685dc973f1464270429382fa0a4c2434b9d801227a25c9c5ad0bc90d1633087ad108e0d141a38b10971f09b425b4b8d8cc22ffa58bc6610c2d1df62d8877d162d2e2e56c872b11ba007401984690c252e260da81b901e602b25bfc6610f592dde0278280852b17dc14a4b698496185a5a4c60f162717f42fd8b68844f0ef456c86670c1e1844227822716d1028e333801f0146118c3da4ad98db617f446e4861826e2182505c0cf1415284606280d30a95281e5ac83ac9333246c002c00515bd21ae2cf886b16d125ae045802b11b9219e063886690e705241b9486781b2152a004c00908be116437e83bd149e150a3ddc9ff13b613044f947ad91ba)))) (q (q (ReplayFast.packedGroup 6 0x185c28a85f90d6a29441818281009e12c403f4c0d86fe42aa603c37f0fd91cb6396863c97ef016c5e44be38c4218747ee422f855a0aa411783d88813102438244f581ee143c27a80ab003e137a5efc5f90a012f5634686c8979b1a342804bab82a23aca436c06b00ce0a0a3b0c76110d916fe07285be97372e445754895972a22525c5cec5175636ba5c4c16521992dee5ca886e829b1164318414b829a052c6b74b2b895e1592591c66506561b2257fc6eb17fa2bde36d837c90bb197c42e4ae788b22c6a25fc3c1097d1e7e053879e92270efc4894adb8dee293a2b5c66b0ad52b2e33484c891db199c4764ab78cba2caa46dc66911b52a461dc8bcc865304340ea431d86520c740704a1380b2425409946018c0241d2505c24517fd27fe025807e93d715f42fa4989878a26223b9c6e70d5213122ddc6610ee616ea4f3c60f11c22c424e1c3c50e0911a602c8468911f04048c148058d32223a345c4cf08e50fa617c89c287cf0fa41f380e08ca30d0c1a086eb16f617dc4028b1115fe289206bce851b5a053476140b78cc202dc1e382490d1503061e88a12816f02dc34a866111c2194406089e908be136c30b860f0db21b6c3668565024a257c01a806901aa035c1fc876492bf022404784fe924b022c047847a920b068461147bda046404424d8dd48f630c143644765a3860dda34ac66108c62da2060c6610786251484c87050c1e13ec278845f1646001c48280c08ca3194405bc661016e0f24122868b92be18422d5c6eb04ca283226dc5fb08a2183a1ccc3c30416231a0d6cbc908f5000e074800282e7185c30885fb08d102de33088e1156e27a405b84e7035a0d442fb868b08a20e6436486950d2e150457b8bdf02e621c42d5416981ca05a20b9c5590abe17b42f98adb037606cc4f5808b0eca05ca1ccc661035a27a41a884510bee139c05b88e10732136c2d5c49100d601b45fe44db818a28b21ccc9e9035a0d442288ab70d16139c33088e10ab20e6434a8bdf09b6282c56d44db956e06b434583990d2a2f7c34b835113d2157c2ac8661016e2f8c22884e711c216ac3808a2d17ee255c3a980c5006a136c0d945ab94722e2420180071596136e08d82948733198405b86c8835b27a427380b70cc2238426d86c90a5a06b430786d90bf617e42b286b5024a03442d541ad89b602dc330852d0d9227a427388e108a206b43de86b501a2035c24841ad816e198426d89e908a206b42738ab715ee1b2433788e10ab2157c2f685f30366057c3de8adb139e28144c387b113fe0e623dec9e908a2139c26d80b70cc22bdc2a0852d0d922adc47085f9151a1a446038b8a89b727a427380b7156e198447084db17aa1b2451685f9151a10445fb81010c1e41043de8bc90abe05ec0d944db956e19844f480b7035a28e426d8bd489cf19842328b6889b719842fc860f0c221144232823b1736139c24880350abe2a420d6c3c3128a2f8c382820b0a5a1be4577841c816f2adc26d82f3016e17f411d8261068208c205bc3330cc22adc198832113ce28844f48ae708ca114426d80b7024a157c2ae906d17be24940d681a70bea11ec4388c19006924963828b23115b443c00340b78cc22adc198832113ce2b9c1998a2113d2119422884db115a02dc6068029004614b41048924981b41b45ef89ea816f158c4a786cf0db21b7405b8611040609a413a83f906e927ae2f985ed036622640458765006922b633087050df622b44f549e78c2e183c134827513cd2b9e55b84db05e60ccc4f4854508ca114406980d9144a2b9c06c845108ca034c2c6849098170dcc134861118131b6c366837695cf17f411d8261046102de0d98765016d136e190833313d22adc33085f90c1e18442288465144208ec5cd8ae709b6301e2738a3709222f24070855f09e605ec0ec81b2980b033c2ee4c038786082c0dd40b78bea02dc0d94c0183ca0fe25f1c3c3145a032410380f717c52ff6375862c97f71b5c1ba49e78db61b344f34bf983a6431a5dbc2b10f8b032c3e24bad9552001a565d0c701aa00d2128c251159523461e381bb036e048c46844ef866e13ba15ec28d05790b765d68d61176e3482165c4c10b1d0a4616e82cb05212e7622885510ac92e6e5738b9b171608945ce48d1811600d2345c5f90cc22ffc3458ae70a020b844684bf5811602348404bf38cc21842544cf9115123d4a5e4c08f17912fc60f283ae97db2fb47ca8e2505723d6a5f7cfcb056e391a5f6cbed056a0aec70f4bed9c1e0adc7aa4be99002121a5f2c6cf141913ce0bd84f285e70bcc1564be38e0a30f40db4be18bba121a5efc73709c12f7617982f90a010e5e14683968933032424c4bd5945a29443644bd394a228b25e8c05b0c1d292e3308a4a859743c434482b705952f3e11282ae979b0ce41ab4b2385d206dc0dd808b1646043c8688059000e2f262168034978f10b45e2c50f09bd2ea627285fb085a18525cec0df05512dfe5bf8e6d1a5205447294b9b8bf2198428084890d1e2e2e39b84de96ff2d7c6a381571d5d2d7e0a5814d1ad52d4617e82b0965f27fc4c34b23806600bc37d90c721fa037450bca17000d2c4e21c84de961f159436786dd0aa640b4111880386f2200c1ba4b09926e2c3c2d98b2295fb3e6c6c684951f39218e064886295ef14d44ab4acb878e2b2a577c3050d69) (q (ReplayFast.packedGroup 6 0x23cc358867307a2330215fccd511b108ce03780d3198d01be31b838300de18dc44b8c1311b101be31b838311b2291431b823307f60e0c32a88d5129a220c1c083371312216c471806f019e03140468cd5049223ac14387f3051a0c24683884d042a0afc35b81f300ee126c78f46558c6e2534522823307f60e0c4418381066e262442d88e300de236466a824911d60a1c3f9828d0612341c42682bf0a6a024c45542338c6e08cc1c7c38f14e508ce31b8a4500de08ca15ec08f011a1da2119c94d11060e0419b8265131218ac5fe82850506216c33785ff061208cc47582bd051a19d43c7420181120c8c10088d88c6f2e544384077807218dc03b86550e7d0afe044808d057e386c3c7861b0ce91e9e3d384229193199c4644a45972a2912464ca1108aa257a43dc87b051a2322522ccdd18fa29146808cd5011a23ac471885b19e2225c6738ceb11060a3467f8ced0cc2340c13c8d0899d734044718cdd19aa23ac63e80d3011a022c453833f19de2bbc84088f30e0619f468f8cfd061a23c2673ccf1112e337463e8a4510b634044718cd511d6034c0688089011a339c35788f10ce20c347cc8e291b4a0ae41368f5e99cf337463e8a4510b633544758d010cc2347c441828d19f2339c1358cea99f30224046827319f1347e069808d0116229c6778aef0d9133c666e8c7d148a216c66a88eb011a022c416838511060a346c68cdd18fa291442d8cd511d6022c4168883051a340447180d301a202240468cf104da346c35788f10ce23e6471182bb1eb1346e3308d098356185a678ccdd18fa291442d8cd511d6022c4168883051a0e1468080d301a233b461e86b516860f9420c841f06e60f0c2f8905a99db34044718cdd19aa23ac06980d1011a1abc478867119da3eaa63ecd0119ba335406980d1011a022c63e90ad105a0cc419188eb11c6220c35788f110b60a343388d991f5609c4676c61f1eed31f66788cdd172a3404683832710b6238c66a88eb01a6023c046808b04d209dc67f828d1106229c6778aef11e631f433e8ced0c3e3732678ccdd172a3404683832710b63354475866111c6184430b86d9124a232c68488ab098233c41468d0f9106342e4a688709a13117c45a4cf1811e02346c9827119e1341e5ca80d1018a0cd4177c2ef10e134160cb8e009a073dc430f8f9c9a0320ec66e4cff9b22187c6bf4c798db6184a5edcbdb18f1339e044808d19ce33fc68382b51a1533fe15b82b91ae52916044808d148933f67bc861f1f8905c6368817099f309b45444cf1811e02347d3861f1ee933be046808b07de229a526c0d301a2023c0468a4c99db35fc31d8d88980b034c6024ceb811a363240dc3c110352536046808b07722532673cd091ae20aec6c54ce39482232c670c4c10a5e22aa66ecb9511b1213e333884e985b1b343688c2c801b117c00688ec99b700c42aa8c4988f631242394cd78dee1c1266ac08d011e1e22286c66908ca1432669c2d901ea02aa667c5fd047a23b2666c3c504820b4a386c3d10e1a2baa3bbc51b0eed332e07c89ba9993164c4f94817841617d227dc0f709f6205a663c02d0315331634d86c892670c84131828492471a5c36442cd859a248c49945998dd60df21d5c4c10b310bae1c5877481470eac17580a299870fbc4fc841706f932fe1fb8148997b10e42ce8a14997716742eb4cb584ca1a742ff8cb499730dd41bc81e1158a052265ac6e70c5132ce19b898880e711ec0398472996301440584ca98bee199c307844f0e9616aa100c2450cd20802653c245194b19a43084ca388be15821f4c52107d10a6626b829897e3077c5f845c38c66170a030c05f00c201946a14c9f8e0606da64dc6fb0e0932660298956992701642b04a0b8cd2282a639c52118dd31c66498c7118e5325e3338616992b043c089848a8fdb0e043f6488f811a0bfc4474c93833231ca223c199032637ca176c3570e021b7a12ec61f05da097201fc03f084e13ac223807781ca01da648c00f0d5e14842464c8f85fe0ac22b6c56d0d0e18f2644c511062d321e1c28c8384ca09fa63fc1010be931f663e8f850c363e3263ec61f0c3a403a63ccc791bc931de63b8dde98f737a472f81951cd931e673481951cb931de72b81951cc531ce70181931bed31c60cb8ee898df0c143584bb9977205740a88ec298db31b40ae81511d7531b66378d3a975731b40ae8baa98df054c6d04c6d9af6054c69a4c6b805e04c2634c02d08d507ee2fc865b03f5319e088813083f72f740fd4c65878606da630ca1f0551317e0ee83a9101531760a88e5498b717b40f185630aa6052262cc0931599315e50f85a898ab040c2a34c53871a1bd23bcc4a50ef111f6214850308f901d601c807498a3032406e8546989f15fc8524c4d812623f2625c18712e7006c4b94c4983be061a4b9c03108d5256e334860e91f325cc47c81f912b5311e0258136988b10ec23d848b0c2631062168b9e987b19844a24bdf8cb62f7a61cc04904f930de26b847a986b17242454c338b8e143c2394baf8afe25f223fc38f04922ebc1aa870308fe1842618c2490bee30b61aa87030c2130ae096819c88771b64245847b08762e7a613c51909bd308e81685609843143c34783d8983f0f8c20f4c198d02207a603c3bf180d304e1df8249180d303e26e847294a30cc45c686c90c22) (ReplayFast.packedGroup 6 0x53e0a78b5e90bf174c42f48278cd2209a4a8c34112a12a7654e8aad0b662a926b5c057214d359e098813500b225ba203c4070e0935962d090689abb193410c431581d20c5404a416b8d9e05aa02ec12b024a01726abc5b3172d35562c0897c9aa70e141f44d5187860cbc10384209a9f16044bc40bf83b202fa5d0c26704612e461e88ba10e1f2e443874991878626444724d4d84c6099435747458dd227e419f83ef0e8935262fb88ec8f3b09943ce4d4792de0e8c44c4d458cd617624f8c51513e12d8e1fa87248fab19a41e083230fa90cae1e0832a96c331fc2a34b5d86a604d20d6c6dd067e0d040c381ac96af3e8c71a82b71f712d4e5a98b570cfa2d725a9c6730cee2d4a5adcb5b16c619c45b04d438cce134c22784fe8ebf174c243847303ba1b3c27146a381c2174435184870ebe202a65fc6e906ea32fc1bc4d4185b60b441dd8c8e9a7b12241ec82ff0d6517062e086ba8e3f01642af9095026d0876858871f04390d6e260835a8c7b09a4364435b86b618f235ec6770d7934ee1f28ce287d30fa42464d398cba227245bc3df07d222da638c65b18e134de66086d9186d34d61e891c48e230cbc21046bd8d7a1c4257cc12b0abe2be2698c15102a63452318c6db06860d0458886309a5f188c304909f003a04c2353c6e70b9a1a9c25e4d2b88aa325a1f4c41b08320fa42624a89830e06340ef84728123024415b8a889a5310d483a4d25803a00bc09947d181961f42691c0590f2d03ce07980ae9a3f1b9c24649b98a0a26e2687c1b700a206d2457c0c5019e0852277c33709de22ba0c4c10f0311342e70684eb1e752096028882483a7043c0e981889a1310d418c4d078aae155481e4d03867a285c36f45e38bc61652680cb09167d04265598109169533fe2e5817697b319745ec4cfd80660aa415782ff007533e626b87da99e3230430943878cb20e1c02d87de99db1a3426245ab8aa216aa662c6f912c12da61908cc493cf279c47088c116222da23d1c6910f4531e663c908a99d711842b248618bee2182606c3bf180e015c60643959f9e3e841ca8f0a99cf0f1412087ec99c70efc19b8c0706fe472420c4ce18b9e33761fb848c8c4700c400f8130857716bc31142b58576389c70882b51c412ee6381841882b70edc20d40d781ae2ee4727815b1a792ee60aa814f1a4123961e188e486570cac20c4a35977228d24e1c6fb138527f637e86f713fa0fe2443c3c7110d31160b68c4496572cac2b14ccd83ca1772663c65f053e1222660c4d70fcd32f60f6830d1e423c9c31d8f1c996f1b6c366837493e30c144f842bb85763e5c15c8f5c85770aec15b8f568f8f0be43e34c7d801e1acc28d848889a3134463dc65d07a531c62fc861484b7040c12d4b6d85622db4155425d96da01141da425b85f2460a009c61f093615bc12e801304b5305650f82b09537147c0c5471d878a42aa07fc0ff0171045e08b8a9a8387070c171871c934f1d5c4d34bf58a3232f21d1c4f107452f8607087ef8a261fba5aac33301fa0a1a59bc3552156015c0994a498cca0c9c6664a4598e229222dbc5b714fd28d67968d6102aa3aaa515c15502b6057472543b387760eca514ca29145631c47324a2b87fa31c473d49ff8b9a1fba09cc051027125560ee811e927b060c0a143b3876607741d645db8bb6065c07048f38236061a46ac0fd13fd179e32c8bdd0d221b22083c1f9020e179a468c0fb1103013c03f469392aa119a313c23b02d908ce2fb86930dce08cc313483586620a1a3c1c12d0f051e3e13282848f070f1c59b4769811e02343c1473f84921fb233ac6670ce91a76146808f0112023404580931c3a37d426081651101042e0858c7a8ceb117c4af46558afa24f225fc669097d18de2be856285df09a4439406f877e3032015cb9500de0eac4654021946e0084044802d0052006401582ee875728dc45a42ef8266234409b41e98b5a2d0a037cb9503d221340378637078e0bbc606812d11690bbe1e38a3883d32e5433a8b95107e01bc46a81ef019e03140c8821103d20224046808b098222ac1778ee710e22534441828d10b60f143358a2a85df059468741e98322023c04480290032022c777816503d2220c4a68130852713041498594857f2e5415f419781a6033c047808b17c101be03780d3005a065c83a883503150af61db8bf4832f065c037823381a600b429d9074840305941d54197832e216c10082ee832f02341778995110608cc03780d301a2033c0628655079a1a740cb88eb057a18945aa879c832f23cc51f884d11e2034c068808900520064046808b0c720a3433986b11dfe388c0b28197119639e451b81328d3b28fc426808d132a220c069808f005a022c0df8a410d3a232c83a88eb02ca0a346718efc8cab0bbc51f884d011a26544418233011619540df8a4107ca1a7446588eb02ca28d232ac2ef011a265444186550ceb0afc475465591e223cc06980d1011a18e414686730d623232177c0d1019e19541778d0b07f10bbe15f88eb112e23c406880c5011e023467788830cea1da417788d88ceb01bc15f88eb01a600b467190748cab01bc15f88eb112e034c016808d0116229c44186551482232c83a867519c21cfa3b4c85b066a0c341468f928e7f023c0458c15011e02341ca8c808ceb023c6718cb68cab23ac47880d301a2))) (q (ReplayFast.packedGroup 6 0x308a503c001140d0c76000831c87cf00041f34805800220124f3c00113cd2f260008bc8961f0004587425180020942248c00109210cf6000833c8f5b00043d6487f800221fa512c00114490a5e0008296906300044184b5980022d625b9c00116e5213e000884e80f3000403c4071800201c2588c001162126be00089ae888300042204209800208220e8c00103a11e4e00087928f5f00043d74c5f800240f2070c00101c114a60008528806b000401a4c0f800240b24d1c5c90a2d1d7e1dd829f13c51a8e2e488de85fb172461a89a3090d0a6e000868d0fa6135c67c822f0ebe0a6c29c86a2845f198c34684d719f22f6411786cd05fa33b25fcc5c91685224e449846e97ab1724520867f80021ba424683f70cfd2ede3468bb38dd211ba405c80b090d299e3748a6696f71ba43b04b6b8dd2162c3b04b5b866e34a20f4c1e90bc92c4e1588c8f05fa131221bc68d086d299e00083e51aa51f6e3748d3a8f8300043e045db85fa1bdc11785db18ad031e3ed80c710f51f8600086e90e4a1ebc25e45db8d9e2c4c2ce87e0854b00042fc84d70fce0a9c1528d7f08c61b2a152c001186e060c46f84d70cb214d429c85db0f460a9421143a9800230dc46f84d70cb20ea421185390f25215614f8855198d263e2328b6b0ac925ae0588b0d00a21592488c0b1161a014c63848d78dba25aa436c86d075230da436c65d09ae330421185ff0efd21a648184728533237c14c86d9107b135c6608c5f090d1fde0008d7f181e00d2324c5c90db21b34239864908dd095600082548ec300042e48a411af611be2e484bc85d300044884117800208e441886051b0103561868106818f1814613406d96b63282035c65917a901a62e485f480cf197c382402797f206ea012c44d0ac1008e000812914cd005e08b814880032e540008023018e1fdc1e18869004a005c4c7802700ce11bc0638da305d213e420340019b461fdc4c78067018e0004105806c8047005c4c780c7004601a409b838b10d9019e0638017131e008c0348137071601ac03380d480db16240364025818e0e1401280c7176e235a012c017131e008c09b80010fee368c0638323066201ac03380250506094c41e8bb304161d824c7c7f7131e36746d08b7a931f031c1c2800108b2368c063832300d6019c00b80251b4a031c3fb812d00dd1fde00b80230fee04c4034c0c7070a20f46d180c700d601a45d9840f06e51fde0638c1311ad01b606382e900da019c25b87f7131d369612982829b4701ac0338d9d0509357e33389009837197448045bd878616f2443c12d110e1b742b14b81998a00225bec65f0a01234e6af8ea902aa3c8a45ec3bd1835031e6ce80c691671b742b248958cd240ea284c24902d9004e284801290df04b42b342178ce220e206cc3c9014e19ac16d40d584920a0a063c0c7130220f2063c0c7130221ba063c9811166368c06a80c700d2019c06c8217041e15f409680d681b3368c4c0889501b20354035806900ce28d45c0857d11a607e475588bd0ade2e2c1b98b7d0e2617726d1c9810001368609683c71b3f159436e83569b3b0e045bd4d9988b21b2a6cac3b90f65211e02c8846916f0edc1ef8b6f116d31861ec848905fe31822edc5270a72176a005c6670015364e188830a9b2311543c24d8f8d9e160443a4d8b8bfa088c30844fd87de33b20cac08b09f9000e0ca80029b1306cc00490c6810302040438dfc8b3b167428c8b129307260c4b685b912d1361e0b2874c9b0b033c4a683f88adb19cc2b64d839e4a389c0ca8f008a1740b42b243fd9d623b341fe8ebc80cb019428591949b031bec36f8d7f8aae155401a4d7d898a177a310cf4f1e82188478c4d7b891a27c42fa4d7999221c926bbccc70a3621726b9c47717b51db62c6876c9ae3157c09a48f385c243941ba421b811a086a1d3c1dd074e23ca59ec0c901ba152a442c88516792a8e2d885af154535b60cd88989a8319643644be39fe62f8c7be4d198c0a13742054cf58206152a5adcaaf0aee242a5a9cb5316b506761c0819c99d30e2c1cc4cdb8dba15442a98831110d32864908aa10af62c52645c0a70cd61ed21adc16506b531ee37485c9091931e626b8c7a8ee70fd43b9459399461b6447644c98e060c9c122816d0d920f2438182450992236c2c94c7388aa1b2a634c01918d1308628d84de8d4309141938b170d92236c0b6859389f63502282c1531a310f4e35083d2879f04247f542438106164c28283ce846f08dc1218034983b31fc10785f495d707cc5754c159cde052c7584b498db60d0c5a44be583e61c325e6c7030c2a31c421d4b6796ce11ca5e5c245162d1b5e36886d70dba30522b8c5b90ae12ce65848b3893e304044f84bb7849231e2590c4d319b503b60768b2094a319845284aad8cb23082552c02f1559072636c8aa4800707240014b5f8a062f2a398c66b0e61270e33589c28f8f040c3e34291a2320a42447c71518e501d6072807490f719645e647df896a23520e9c19f03a51b2e32d87de83b7076c87146898df21bdc36586d3001e18b428f86fb211a31bc00346538df2075c08086fb060a194c17489f1005633a40458c1d0dee411c67a85930dfa443c650870101121bfc44782d70d1221ec64549e5a12a2792570c225176d2b161a18ac4951b19645464aad80362b82552c55517c9) (q (ReplayFast.packedGroup 6 0x2fca5a6c5c91699306e22f894a970322841ab4add8a9e2b740424b6fa0d2066a59bc12b024a230257ccda902652a9e0078fec954b235424a8db094f309246954a078cc241224b8c093051a38824acc6f7002923de22f8c968f8711dc7d4449f91da19d46fe800c815b02b43e1849f14f1228636e8cea84bb0fb412e48558dfa2e02427c083109d211637c8c1a8b770eec42a4233846616ea3c2c0311549020e2fd87848103020c04047a98aa22282184c55b15f106b61a181ac83870cdc59b409186120242077c0ef03851c768788c5683f733540fd434f96de281a128c251108902b64ac88f703f225c2011c12d069e1e0c1c5802319d202b236bc0590f510c6e1c5871d025e360419186d7045638a216cc2db05b20c6c15846d79312090413e804900fe2a9c06586d69a5f37ac27080dd027634ba625c0dd189538a61208e29154d396e4c2858b1fd511a636f87570aba11a266dc6dd0aa6154441883588047336c45080229cb339345234e5785e609fa72ac4530b1936160688d849ca7091c02c835c862b1e0c18a4ceb867636b4675833c9ca326642c48fea9c9f0e2c1df86dd0aa615441744e4d88b611246d68c0f0c6d392e1228323050d31961058c03021e319212fcdf904bd391e33988649a0b0e2c40b40ad878e0e2c10585bd11ca008c191832f0062007c33680ad120243f40db4c77821e04da4c8c57d12de25e42a78c331c721124270497b8cce25ea2f5c1ef0bd5221622c8aca890b116458b43f3890a22121a3c18308f505fe1a383f302fe0ed21eac5570ba606041ea444798ee111c6828ee4874f0e9c0ee813b06ad0c5609689908047211412382390045010e0218314908b0f1c3f9835d02520cf2011c3c700460cf41ab43ad86720ee4837884507591a8633286a085af0b5c1694b678d9a2d9a56dcadb016d38e66f5894e9c6319ac3824e2980920a1a711c02b1b99387e3338cd69c3b341c0c0847a9c3711442484a0d8bee00ac26d860f141a099c6fb4df38c1637ca1d1c3a308f52d9e36c85c916ce11ba0e8c1d1083d209e26488269c333384374802b1c2b176c4ff8dcc95372a6c3ca84bc9c27040c19a4785889e1e1220ec11102650c7618e820d07821072707c5f716f210ac50647e180561f843644363850e0d8c14045db87ea176a6fbc4511bed184e22c857d0056184c70785609c2315f452386131c1f1544704c5531c05381e1c283230b79381633490789c07092c11d80349c032ffc470824b006937fe1f083728c27184c36c85609bfb17ec2fe8dac9bf70dcc4398417065203245964df98196037c2a44df78bee11946f040bb8a22145405d4df5941e428c2a44d03803611942dfcb2309b600ac30786d90da61b3468142cd946a0b347218dd51dbe16fc789468f8d1e1d1a497c4a904da2de247cc8f903da07cc4974df38ab21b7a6f8cb9f033520ae24c90ae85af20ac16b4b238056185c3088465118125ee22f897b19450cae59189f1065537b629c852701c12dc637489e3008a2dc26d4d09f022133863748ce09b2b1bf46ca486b876e0f6c4354b1f803602b2442c885163d34be04285191bd5319e6978c669a1f343c0568c648a8b15143a98da89897252c62580849bd7153c0394de99bae0de26f3c3e308352e8e0648ba29bcb0f8c1f08dc69bc71bec2a786de9bc3303c56c4dc78a56371a6efc3f501c1377638186c89bb30fac1f680e09baf0cdc1b28149021a0d5a03ccc9300f136b60978dac9b9f17740ef847a9b9b150407046018c5618a428e86009b97150429680e09927324c2b14dc983560a02681cd030ac92dde02d8b769b8f14fc0704dc38a2234a26dfc1e501c10636087818c9b7b2d0c29081be9b7327f450b4db5a10e0a126d7c435096d36b609380349b5708341c28da9865e107a5b8c33f07de145c1be85cf082e05241da802f16e1056e1ed815a9b4f0f841f1852899870cfc1de8cc29b4b049400041178dd20fbc08b87449b4720c46034d9d841a1c426c1c10f0265360619c838b13110bae1df82ea953f2a742d885b9153d30e605381b69323336c2b145b5864630e42da4817841628fc4c888169af73b2c6db81511e69287e50f82ae84bb0cfc0f181df04ba0df26b3c1f30f03024c5d343df92e60002063c68d0cb2031c67640a387be0edc3748b43037e028c4ca459b898205943c0859a970300545c042bb89820aea5c0c3bd1701176e34d8724818f176c06341f5992a359a08bc11703e92ace6bd8a77156535fe00b83729af70e245594d5b861a360a404c0cb10110c9618d832501c12eae1b5827c83732eac0dc8f1702aa3a9a0dccbab1ab5009e01381b89ad70f0c5334d53a18e3192468cb95156503ee14180fb04fd16ae14188d104fd03ee07d807e8a171b642d5419d825a06720b7c32f02dd03d607a80ae80030004285421b8002086a0cac001032934ee0008d809a0f00046bf48b7800222da681c0011ad5336e0008cda846f000411b4b4980022d2202ec00100b906b600081ac93e300044f84991800226421f4c00107d10516000814495f3000457c4cf1800233c2318c0010c6133e60008d069943000468144ef800213ba3d1c0010f45323e000913e934f00044d34bf780022fda12dc00104b52f860008be095b3000456c48c1800223020b7c00102dd16ee00085ba83f700040fd4c238002) (ReplayFast.packedGroup 6 0x107a1aec17506b90dee6d88f3102a23b1a1aec3dd02850c565848d0116720c062d78b1c855b1974518427789aa1e22128c37504d2107a111c5f502061ee4103c5130a8d06862af8a12825330540ab8c5c818724140d0849d0021011e79d837b1b81008e023838b00460efc13b835c808f0e2c0118047077e04a4839871100fd008e8568023008e0e2c615858a8047314c01180470186081c1c588170446113c464825084470efc02380c3040e0e2c111881700da0c04603805b004611b40168031085e13bc1e742238f0604b458a42078186011c609831508cd067e6f78d311c15030e1df873f018505ae15682308187011c682804702d621bc4c28301170a197401183bf07161b5c288890515820424061416b808e34142a18023833e011c0b58023040e0e34111416b98a6067c02383bf15b61084096888702d6158a210c3bf008e2b6c0cf898508ce0c043318900833f067c0238023071a3684103cce90b0d008e1df8cc5008e162c011858c833f011c629838b1b422614180819f191214443758b5a833f011c1c5881718a636844c283011202198c18d83bf198a002441a8ae115b62414559806f0cc6205c66287b90d8612642108419040e067c1f08a19191e2fa454a864f0817406c812863b1f59011e1c5804684f3052c6a5416b8daa154402d87b308d503e60e98142808f09e41df80471cba0cbc07c8420808f0efc02386f912c2301c0b580470492102c4228c6888170efc13c816b0472136420582851ca6011c1bf80310df20efc19b8431134d1366729808f085a0dfa205c31f04d208e412483bf02d6394c023827900de1f6c55185df024e0b0444f865d18d20954205832b8a2a1aca0b5cc07008e1be413c83bf048e08e40b5828500de0cdc1958127011e095472786df08630dbc20c432b850a0cac04480c501a610c42a3432b80de049c19b86f9077e393c1bf8255087a1b7c43b836f17720f620b5c04702d60efc13c8239048e023c1bf84d909aa0cbc2a3416b84d208e4123804704f20efc03787db1546049c2ef82c102d60ca46f3814882d70cdc1bc816b0d9a2934195843d06fd177e41683db0af7105c1b944318cba13fa195c31119e90c6e1958bbe85d70c444e0830a84470efc37886f50da2157c1ab4047808e301a0c7cb290b722c62023c04704f215ec18d83bf00de303419b81270c36063c2ae8535044611ac175833108620a4436f847186de0a12111ca4f08a20a3c0158c5e831f011c2bd831b00de14d413c8127066e30342ef856112de11c436786d50db2338c65c83db0446393c54f818f1081177e023857b0be6244a27ccacd15ae16e45674047808e09e4037812709f218342288c5f120200ac14744f984f2011c18d85df08e22b04084828f120213e433645df8abe01ba023c2790af6011c2b086cf0de6154436c86d512de0efc6cf834b024e04bc3ed8cb919c6088c1f18c0f153e41b42ef8b611abe228c0c7ce611209011e18d82790af615fc1df8d9f0c36049c1fd85f30842106c0ad810305ee0f8c1d38c8f029209241348aa3008e3224558818f1151214e42b89c48c3b248449485b91285186e50091b48af70efc2bd90ad0b1a01b418087b3122641dc3a9457b84f2186c72a406d8af601b218dc31b04f1186e856858c81d72bb420f40c3956601b4007902701d6030a1bfc33d1c2109e61df82790df20e2c1bf861b21120d7436886db0096107230dc37f07160efc13bc277199610821bfc2790df20efc4b0861b07160a1c856837f04920e2c4298d9a86ff09e42ff86f906fd186e6f48c0684b3096430e861f1fbd09667bd861b1efd063e12c818f17ce2faa12cc18f1702128412c4de984d20924198838b215a2a8c2c58d9b930a0f3a12cc4951e823c4412c8e3e99eb27042054a3198fa1402452c2ff0551227e44d904d18fa1814836489b8a02108c047825484f30efc67a82791136244c1c5907306b9226e13c8cf5106b0e2c41a427999ea0efc44d82791996231a44dc38b10a6314c4c2830119ea0efc17583310492091c142806f03861e3c1b7909f083921de31289c090a742b42c5432b94620caa420c8a5113621dc42988410d3a227a54ecfb31f6212546cd437f86fe2a72694c031003e04ca576c0cb01b60842558c7050f5a19b2551c3bf066e1bac1ba83e3066e1bac6f44a9f886a41b46944a9d877e2bb2327ca9f153a2a8c55840eb81d6193a008c1a10021269647e85791349398641f8579117d397e80c900d0c763ea272ec9bb00fe04bc1ae45c18ce617025c0ce2b17d63ca412c8f02962b11345c0457b962a15ec2ba8920962b24c42bc8b149cab150c50888a1877e393c2b08563089a049c45082e89c2336b41ab4cf599ea15cc629898499eb0e2c3ed90ad0b162b041264aed80de070c375811095830efc19b86eb19c60f8c1328de89237259c48d8aed03de30ea327c64f15812afe4908b1503de25a2553c1091fe51ce614689a08daf33d439c842086ab04042a4405786aa0d5c02b905685f30be4357424d96a62a9a01ec03d049a1b5c1ae40c381862afa667c4591c211196232812b12950036006867508be199c5ce87b500a60004667874e9c53338437489a30b9211bc405851b09c20bf401881869c43153c56e842d08f537f619f8b21144937ce4a78e55129536061e38ada99d737cc2b14c579182))))) (q (q (q (ReplayFast.packedGroup 6 0xbd654b837482d70bd40b548a599b6158a226c12f024e1132451cce1100918f63818263217a18f2450c6e90dee32fc84f8cb8913f158c2bdc5350b19135642c84d4875f15ec1d7489b86a61c122adc46b12e62f242ad449d9a0e12721f6c3ed12791fce13080fa859b17541664099866e1fcc1bc91d901310bbe37c8cb90d9e0bbc5e485610fbe0a0a443c65904c20b841d382ef1792226c2b087df0ed121de4778127025e095419b87f320de015c2a782ad1b5a098411882a310ed21ee1ec8c2709be0374020887290ef100c439837303c6203c042486f805a257c298846c89ab095426a80348ed31f1c14344038806300424546a38d461da23d7c6e90d1a1f4c67684bd0f5e01aa3b7c68d0a6a149c437887b0d9a33b43b784bc90df26f42d480db0bae02f242cc0cf1b0a29340a48c088d57049c09780350eae1aaa42bc3370fce303c093856281330cdc1ba805711de41bc8438098908b098413f82f3843a0bcc8438cb70461190e37483f504c60dd225bcbdd04fd094611c8d0704a220c213ec6e90ae61d844cc40118ae609b400884b7156502661bc809904f90fce37c8255006a1a141ec84890d4a0aa21d6c337077241bc11c878307e60eb22aec8d50c8511363808703089a182401a86df0aba257a36ac8ef066e015c26a8dad04c208c41518e1304fd0bb666d800105da427c36a48418a9e378c41e881900e520f651b8de31296427c4d3483591de049c09787ed0dd21bdc6158337089a36b41308cbe889b1c0c22686850e9e13fa405cc2b0a9e192426b80731be51f9e37486f704aa1b7c65c8261181d045e83783b9129a0cdc08b46a38db22492063c68d018e12f2324c5c90c921a8c41e88588fb70ee41ae478b83f207b44ba441988321f340fc897485972d1c5688b45169e0b2c5944445888a1e2c44c418991ba1e0c0c447cd920e10644ae478381b60aac3e6477f8efe05740a98d3e8eff358c0aa8eac8ec733fc07047398a223152388c13b01090e2e1c588fa84f307cc4984129825209e469646f385e63772378c95f0c991b5e1248bf30db60d6236ac9a706b11b0e2a089ba8b032fdc14885808c9f193c2b28239048e0e9a148c60705211af65d1880a8d5704bc611464f91660d62326ccdb0ac9190e70982868c77290c14689b28c0b11ac4b98bc90c0a1602148c2550522023444d42cf9362310462582ce8c5f0c3435e41c1886a41b40e0461b9a0e122a1a5cd6106963ca22e2cb010e72289a26cc4d90c5e1aaa2c3c24918e1135667e84d48b0334f406f80b0819b032c06686b28523003c12a864b0c860344148455b8c0a0bba277c64d055d136658385c51605127626e843c85a7334c16944318cba1f9c45283d8885f216c146888287c3084c1f0441983de07b453d43e1815a30ba1dfcc0f1cb10e9e36c8a4d181d0ade7d28fbd056e38da1c5c93103e6241a1aec6f90ec50d2e24a8f2a865319b464d42ef8cb22a341ec42ad8062094626e8c48843b036c064833480af1f6c02b42119676290c4bb8b19043a2ca20e7cb0b008a0a12091cb531fe102c61548a3080df259c5748a2706b62b2202bc06f071602c4011805711ca28fc6d340578162301c1a583bf0716008c02b80b1180e42b4124823911b2048a0e1c15d1e61015e0e180570052369c20c826906e504b60e78f088247008c7268e4f148d02c6058806e81f31624218800081d70c7c07540b1877e008c1c590ad0162231c3ba83e307c214fc108812d0b1226647f5802b1b8d02c6603838b0162048c12883db117a0d7417780f884a302c40968123004642b460382470492090411c838b158216244cc83a70056368c12883e307c216a419489b3052e10bc68382ad023a003c5a9866d034a3ebc2038bee885f26642c484218baa10ba128c38b1582048c856834b048208e421082510499108606d83f384c621ca128c2a904a10e9e058838b215a04b472842ad9a321dfc3fb425184a21b3451882ad1bf609a45dc43298df22d4c59842918c0a226c83686b28163301c05890ad0347092457a40b181620f6c4a68127180e091c12082390716177c13481a281630e2c5608c070696008c19480b108a642e445086cf0daa1b642a880d31972062c5c740b180460ca48528127180e091c1248241047202c414886cf0ac2112446c803485230e2c603834b04a20f8c0a4837904d209b414883a7018a034c2a443a78472008c6d189a71b5d0ca6093838b1582301c1208239077e008c2c0855b07e60e9c36684210baa0ca40158da3062a33f426a800f0939135626a87e68653175419483e10b520ab400784d888cf0c5467b4421946e2c846d143298baa0c54194837304d20b841318bb918fa28c423343a78716301c1a583bf004609441f183e1074e0474210802b052d10862ea838b062a3fba1f9c0230b02156c2b9812707162b046038247049209041df80b107e610841f183a7023a1754568831513662f04049897688431b34194837304d20b84131841f177228c463e8421017e136618a849d96a633da194c3290835119e5a9902887e7301c1c5834b04920efc12883cd07c60e9c0a4811d06f209b423383f3169d119e83b8df484a309441948376886312cc142411d823a122a217c3151fd1108640680bf01090fce2ea83f317162e5c49641a3883e068c07c80bf15da1fdc15540f981f2) (q (ReplayFast.packedGroup 6 0x9f603984e1173e037409d848a807b00f4176806f0d9e0a8c118805704fa264423f83e1080642a406d871085470bb41c0803d00de0a8c19a42ed870200f4477824900de08c457a88ef0492015c2a78a37114a159431b84b30892084c41882ed05ba24e2176c80f028e0472167c6cd06f2051c1f942cb848e2be2151c54f146e0ab4093883110ed08c65ca823084a32b7c57d8477153108c61288af504a201bc37d8381066e092439f83590e06284c118425180de015c1c0803d0546049c097827d04a237ac25c8b47168a2d3c23f858e84a328dc128887684fb04bc093806f0492142439f8d2f08a209f2151c06f0a9e0e0401e88ef0756159412482cf12e63122103c337215623bc38082390492091c176406f972a081c0d182a3007a015c1658381007a1fb438182070546339c1ab84e31962015c19b806f13ce41240868c2d06ee026454b826313ba3004179853b062a0aec2588b8a85e71ffc0b9c1ab050d01be3f68703040e138c0378173140d01be01e8207054601ba118c6150d9a111a037cb5300de2c02103c2a3007a015c10382490595081e271812f024e0a8c01e8ce706ae015c1038c570595081e1c0803d09c60a8c02b82cb00ae1fb4381812f024e339c1ab8cb1066e279c46086150abe2404103826104620c542ea821300da16a417990e515c5138e5ca8381007a0a8c477824900ae0b2e23f82ca896f042467d42a385461424177cb9515e90a8e1c0803d19ce015c19b82ef0ab632c4093812f10b2095427186e5054614ec25b42a3870200f467383370ab604bc093805710b2095427186e519620bbc1518239077e12de18a85d504260aec2d4878b187d0a8e093838119ce0cdc02b87ed0e060f6415184b701610a8e0198231054621ec35980dd07f221ca2adc2ef070200f44778239048e0e9c59543f39b6a32da177c03d0df20eac1f9865911360bba271c6f919721b7c13083a685df0e0401e8ce707e60eac0978057024e216412a83370fe6221c177447f8b6e2d3a1f9c03d075604bc02b8381024e216412a85090df20cdc1f98239074e1b7c2a18381007a1b940848ce7024e32c402b88d5040e11fc1348371127a17cc1bd447f850a08748438872887b0f6405880cb17ba24521f9cce70fda1c0c07d83d984c2098c05843ab8702339c28490ab11de1c0c11c82470c9e156c302427d8e062f3430a808b1181089e5688b47148625dc594859b0c762d1a056c48907b21a944de403d844e00f40568e290dee0cdc374827d069216244cc805719ce32c415d82130b521e2c61d43499a5e1a146f5427d80ae00f40568e2904261ba419b86f7070223bc11c8249048e2104450826914ee09f42c48a690756247c69d83f70876427c0c342bb842623f201ec38114ee1ba40568ce707020cdc479803d057616244cc85c519090aee0568ce706ae0d2402b86e907020cdc01e86f7024e04bc65f8261038236b460786850eae10f42fd82ba86db1ba41bb91d509190aee49c8a7f0f160aea1abc8eb109a220c42d88ab0d3a232a1a4c381066e190c3748057007a084c05688ef049222841368a7712720b741b68725091a35e434c907c807b0e0453b803d15ea00f41c0857f06920cdc374864319c227fc2a088d901c10d261c08cb3015a00f41c0857f0dee19b449c835719ae04bc1a488d90dd2228467082610ea20efc35581090be623541bd4357807a02b437b838100ae0cdc47786e919c208e41238bcf05da023c1f9403d87020d5c23f83c5007911fe056847f06ae2c045748ac9144e259c2e2859a888f1cfc38189e520910d5e124847f015a1bdc1c08057088e0d5c36b866117e62c5c2738485185a23840d58c89024e2ea459184e3118222a447588e3117e1da4235c4771cbd111e1e28bba86af092423f80ad0dee0e0402b873f066e23bc3748ce10e06049c4798ba9197e09841ab86ab07e70314107878086af157c82440ad866e0e0453b80ad066b142457a40ad815a0e0451b8335024e04bc3f343358a1202b42a782ad07020d644a58247165611aa063cabf0f9a11dc47c40ad870202b428480c6815b02b41c08127025e14243f38a7711b102b61c08359049202b4063ca7715e902b61c08a7707020d5c37488bd1312031c321870306b220cc12382490472015c4a08213015a0314015884d112e216c47883351ab502b602b838113120d6411c8249048e20cc1ab87030c862504374864d07e6241c42b8973015a25dc53f8213088e09a41b68a28888f084c2538bdb088e187c5a249418dd2015c6708941018a213442d88f1066a083c0158d5b112d25061ef83f2920f0d5c3818359048e08e44c48cdb023e0fca2bfc57f20a91e0606280d1066a1e0247ec8fd120d0f7e6078e5907bd24c62f9856691fb23f448788fb1ace24c22d4c2130b5102b610980ad18850aee5688b2916322d1c15d8b3a927b250447e8907121e23ec1868093176124b608290e509891e0606880d3109a20fc44b885b11d623c43578cbc89eb1a3427a83d88b531e044cd44e3855216a417380db01be35f4271478192ba29943e687809227116c4a548bda20e07740ef848c82ef174c0bb475b8eb61ed2431c3810492127c53c8e5a82e701640b94207917a218c10349059a4a13c421847299c16389468a8e170e5237ba480c4511b5922f65b080dd183922ce1f5894d1b8d) (ReplayFast.packedGroup 6 0x23142ff80df060a095c03188a51332102c580406381f2163202cc3810022018c19b805880c7004437386f7007a0e04673833704ca32fc0ce8c31197200bc014801b024e17fc00088a50b1a114c113403d807a004419b838100b330c457a403d80ae00443758337070209941ba884303c227f46188cb910061d4436c86030052006c477863707be00f484381430f1d00f6375826506ea210c0f086430f5900461c18059007a3654008405980220ee439f806f007a00441dc87ed04720e048558ce70672018c0c48247129a341c395810f05d2134c239878300b22d4c007873f1a5220041df8aa680c700443ed803c80b30ee43f682470702339c19c86e907de27e408b811506ed00460088063033a004606381a3018e2bd40088109018e00f402c838119ce015c53c8bf3140e1a543668b550a6a026405489990b0a098c36c81331b0606ac109810d059a100c6044109818e01641c086d715e9031e02c803d025e031c1a9810902d71bec3d941098022016401e85310a6a0e04036858d0841031e008812f018e0e0485580590c7a00f411c81090f5218243808531066e32e4367889e825f031c0088ce700b200f429883370702015c47787ed025e1c040c786cd11aa05ac07d8371031a2c8451b8dac831b14c40c685350e9e084c036858d059905ae130816a818f00446738059007a14c41c08057018e049c09784d504721fca063c011070223bc11c8247074e158c01e80590a6215ea02cc0c715ea00440638059070200f453c89850b160932063c0c7070200f409781c104720d4c0e98b21146e0dfa0e9c03d00220164103852f16a6003c0e94207807a0424008805916a6003c1c08aa6838300f4063805900220cdc1c08ce700ae07045908a37108a36b20e0c011018e01645a9800f007a070429781d38baa119a0e0c12f0702339c02b80fb04c61572084c249093d031e1c088ef04922bd402c8011070223bc1248b53001e00f413e8453096d01660088059018e2bd40088059018e00f467385870bf22412063c03d0cba0e046738057024e04bc42c829109aa08e436a405980b20e040d188ee80b300441c088ef047200f432e824719ce09f42c0802908a60e9c2b1833700ae163421e86cd02860b3c13187ad028e25543b24011807a0e04008866300b209041e2898914920c9c4e186d10db60cec58984f505b501660638381066e190c374803d00221bdc084818f03821ba433186f715f2006c02c805106da13fc1fb8539191d070637b838100221ba4063803d0212063c124803d0cc62d5434a86e9066e04cc4318029021a1f841bb83f71009063e19b803d0f66049c1a98803093e09842264109866e190c3748ced07ee063a063c381066e1ba401e801111de1b5c11c82470212031a0c7c7d31bd9042633186f7045e2c8441e860910de34ea063c38111de091c11c80110dae1ba419b803d0cc622f43b780c70a621bdc3cb874f0f6a1a1427f40c78dae1ba419b86f7007a015c2988ab31a12031c1038089117e213447188af1ae5031e29a803c8023339c0c7824915ea063c12482390dd20cdc1c086f7007a004440588408023063c1c083370dd200f402b824903a6031c13e81271006091c11c86f703820d4c09082130c860db453f897707ee375c008802b052e0422008c26d00220dec13c8210818f114c48e8109018d074e0c78249066e1ba437b803d0a5e22f455981091a12074a13ed0ab0e061bc20e9ca4312ee2d145948b1902ca11dc788418f831e074c57a423197da26820e9c381007a236441a418f80ae00f453c849f031e084c118418f87020cdc32186e9007a1bdc0e98d7907ee218c01587ac818f084c559858d00da063c063901284ab3f745528fd483a7092424f85870bf233542278463083a074c1ac42318b16261448d41d38cce1b6c19e84630c29063e2c6806d1e95050e13682f500fd018e1e3806280df067457a40638e7e2bd201ec063007a0f1c1c0873f031d018e0ce803d807a0ee41c0906f06722624031872b048e2a446c18381007a41bc0a183b906722624031872b030a092403783ed152220cc02b8751075a074c1098231172a22cc15d876d0b1a28d444c8ba31cb908c601e8381028641bc1dc83391312092419441d380c60e0401e906f067226240a183b90e5606141d683eb07da092437e887f0cda1c12031c063070200f48378249031f260457a406382860e0401e906f048e253411c83b91522049c3fb833917e201bc400803d02860e048378239048e2a44093894d1a0e0ee41bf84dd08f6063c0af83391312092412a8121077e111424e843f15a225dc03189b280df0e0453b806f070200f40d1906e82872e540a1418f929a049c60782551161050e01e838120de068c0a18381007a0ce44c4906f00ae0ee411c8833048e25341df821305761d142ea83150b521e2c7974143807a0e04837824915ea01bc1c0803d067241bc11c898915220ee40c4824900ae3314084818f06722624837883315220ee402b8143075e105c0e9826d04d20dec49e418f998a04241e689b3169629fc5a28b4f031e18ba037c03d06720e04837824713122a440938116807b2e54176806f0df60cdc151803d069208c412482ca846301bc37d82a3066e0bb401e834904621fb43818af52092184422586d904f900f603782ed0d9e0a8c13e803d1a51))) (q (ReplayFast.packedGroup 6 0x9841c2828704960002005c00b04910ae62a180d98646091406c400b870a0674217838f03460994005839902b5002e1c2819d085e0e3c0ea82e104ca2e7418c81a304c242b4005843b06d60dbc143824b181e33ac000400b866209a4005816d0282003c5a98db31fe63d9c7ef8e351f46126c15c899c88770e140ce842f04c2107c143824b181e10c62f98562885f42b41c2858d00da253c21080eb870a0744075419da15a27da0c5c6cf0339048e00785d5062a048a016c0d3005a062c015808d11c622fc454841d0f8510ae069802d031600ac047808d11d6238c45f846b1151107621788ea87bf15cc40b8998847b08f41ef8a4687f31164123860e849f236c01a824f109d08f633485fd047a18521efc6d90a1a303a11bc23705a10e3e33482450faa16d48e59078852716bc149435d8dd2338470a420193e625244ed89c9040220e20e0c6e9018e1d820adc20b02b60f0c4728b9506ba0702157cccf049103d689280f510660a1a124d0ad13d107060e08b53166209ea05fc1d507b62e540d1866708be02fc4738b53001e0abc5978c8c83ab212432d8210817f199c22f88e7017e068c2fc8c7101620fe412580db0ea22c3a05fc8490cba084200dc66113ce006c470853f187a0cc44358531071e37943ba841f078607545d280bf0d9609240c0861a83ab1dd41e181d4831f1ba40c781bf07ca36f438189e707be0b4c470801b13be34ec2fc8d4c881720544f343f987b237fc05843f38dd6194457382650bee1bfc65c41898dd21a346768189097a0c2c1fb83ef0e3a146465d43ed8cc2238434a808300690fae2fc8a3087d31bac1a882651c1d0e3e082864b09de2b1a156c6fb0a9e198426d84e7144a0a54198886b187a0e3c5168515055a151407e847083a3176c19883e503a22d0a1f0c5f90f1903ae0c7870307be1ba445b8d6b07b603aa1efcdbd16860f941ef838281d70ab407543db866e0f6a1efd05d03c6302c60f43db8dd617dc542826517fa147c1ed831f0d62383c36543db84ca17dc3758a850d122b145fe851f1906380c21586cb0c1e31bc5dc4025804a164c7048ca287a717e45ec43bf8b6617944c68722855b153c32d85f91bc60ab44c78a24875f113c2318a24875b287486643ab82ca27ca1bfc26500220dfc4da8c4705050ea631187a8871f0cc45e9894483ab0cc40ea8775083e2bb483b86b51bb90e0e6de85d7168504ae09588470ac90d764eb820b0786056c1ae81c0859b04ac48941c18b7a23946a8831f07c60b340e0419d8db21b7465c411d882e067408e437f868604341bf405380a61d3a1c0c8df17b2330461b8ba303be086a08ec54f0239068e0df83e51b7a33846d588a3034603821bfc26510850d5e26b8ab7086200743a7433d8cba135c2918d3d0db230dc1ab88de845f1be419e404b8b560a0c07d804b0ac9031e67086e9018d019e37c8066814302841174359840a307a0eac2650dd6107c3ce89df03a90ba606d80dd0d69072e017834104c2200a0e3c54f0ba21a2a096c1c7025a3a8a0e3c1c703963b12166c54f0599070611381c1218d0a6e4bc857d06b10a663e9868d05362f6436c86cd053233b2052c5ff0cba0dfc05284d716420f4c660829d006a0ba414b437f832e0db21bcc6911bd902960528457156d0db626b8cc70b761b6414c435989ae153c44c8c3706af077c4004179840a05e21a9c5b905250d2637484fc867b17fc56c433b81261304720433787ca2d0c373833686730e1418d41a387ca1ba45a18337037e1bdc1c286a504c6068c6bf4337870a09943ce89df23a90cd61988c86854b335415242ad8a9e0ab2174c01b05d10ca637b903881330d0c04c41db8c06076a012c55100490c9e6c790b4863b2b9c50643098116373217ac6f918c10bce092830885db031418e42438396090a174c0cf1c39028e051882c85b71ba46614299875221b414c42d386822d220fac1f5129d0b3e3fa863e859b28fc61987628597331c6bb84de857735d424a8f62854f1bec51b854f12de25446fb42a38df628dc2a78ad88523204c25e427d8d420f2a13cc1851c4109262fc865b09121a3c5ef42478db22cdc2b2424180360b4a11cce39129e25bc2168d2e845f006c095802683832c7c0e0422784160f0c6874211867e0edc1ed8995008a0eba103c6e91af107860a1894a83b70d045d040eb87ca06fc0758c9083a70edc43e41c1841631946a941a3870a1b3436d83e50c8635e20cec1e30109063e1f286e907d1061e6288186831b143470d41898d1a2f7a0bcc20d0f45050e3118d2e8267135c5ec85151a7904be25c812e823f0a9c1d2811f006904be337830a824f15dc4db4117819205e204cc6e9013104564608d3a8213288c2608a3a81f30fdc6ef40c78bda1eb41fa848c81330fdc0a3837c80df037427040639252130448740598a2a144c265405794ca2a1c2608a74807b12e43c4400d98360032008c011007a0ee419c83810dd6015a01ec011071e00f202bc265108642ac0868802807b00441c0803d00ae0164132833710861bac1ba81e10292105c2ab811c80b30e0419b801104ca210c373837503c2190c02b86fb0292005c20b80290aae17fc21d848b0e2a0a5c3004057807a0e04008805700b2175418a83370dd6099442183751006076c0f08d85210e00bc00d8031021a04644fe801707f2) (q (ReplayFast.packedGroup 6 0x7402d81e50a6a37b41f888008187066c36883b503ca1c4c29a88008153198c37d8b870336133c04780a904ba198c6f68145124502a640c86fb0cc62e1c0cd8bf5067e1b7a02ac6630ba62da46f6404f8a6a05ac0e4804f09ae198c05482fb054202342788ded05f608b4017801d00a902a637d8b87033501565f883b90262252c4f0404f8cc61bec44e870510920e841ce83a5090e11ec367854f0aaa015427f85350a62149c29c839f1a4611b400e804f07ae086c0f18b9513321614085814f11e901560b58663113a1bec38283a5090e11ec2aa83b30aae153c1ce83a10772212489281390a7202a400e80550a6a14c4293839f07ae086c0f18b950b0a030c0a7890887af11ec36c86cf090e2f642628b6d01b617721d9c51d0a6241d20b5c3bb02d50ebe46b9080875b141c60c85c2873315dc2d98532871f1e3422f8675048d0e362e683e6834701240d1437380a2043c0d2813086df2e5447f436d8db2182c2b2401f8066007c129426b84d638ba1acc5c908de0c1424642b5856a216a1a7c5210e2a2bba077c42501de1e4218ccdcf0ba9019e1e4806685af16448204113826a04c408985608583004409a42bf81fa040c1424251820a1bca127c38507b507361c68a72839334e400441618c5218b428f81cc81e3199c37286fb16361d2c2fb8463075e1b7c69d8d8b03910366013801114161a841228731172a23dc64b891d0b16261406c82512025036615789d50c662c12013c3c9004e30e40458993021e09144274027898e029c1e4866901b200440b08031003e113c6a1879f0e0a17cc21c86fd01e2009a0b0c0d9014e0f2433485250e0a1a0c50b40d98792387c16080d90ece093c0418160849f040415f41618582232412780d90ece285406c876702c213ca160c3c902b228ba15fc79f08aa152a0fac22103e90af65ee82d6857713042b642b9998a2eb438242af802227ea0e9c23503a50ab62bb83ac855316cc3aa88648507004441c4097884e13ac4dc871b012d09de2898dbe8377255c63b81ba84e3007463542698b221752126c235001108be66a822e8493004437c82bf000100fe01f8e32847f00440004235867e0af4117c0110df20002114c5b9039d07d62fc856b07760db414f885d198e09dc1a78b590eee23a41d983d7045d07665cd8d3483ab0e140e841cf972a2a820dbcd930e5d06062b4856f1dc1047e3538ce10ee6038205ec6cd0db6271c604405b96b20ed200dc08f0cc2143c41785f90d9605b400d8747085a016c29d85410d26179c0428c8f0302380a02dc661105e1b2c0b6850f0e8e006c04780bd00b606dc5fb86cf091617e408f41b78cc2189c417405b8d9605b402d808f085a17e40a684af0a1e1bbc4f48cf9194105567c08db71fea3fe47fd87431f75047e0c085e71b8d02f6330882f0df217e4365816d0a1e1d1c349854f0036021408d80bd0dca02dc042854f0b1a01e411f81f482371b7c114811b17ed006e04785f9003602f440085e70f81006e28786cb0e8e16840b6805b085a17e437c86390b3a023c06d81d903c6172c24c84af029a047c0aa8d5d149e1044527814d0c621b7c3728ca70036229c0db826b00220f2c4cc81911f3e3ed4717891f046906de1b9834d13d1055606d86cb02da016c21685f90cc214046ee8b73194e26f208fc6cb02da016c2fc86f90cc21b143dc8501058a16940aa8b5916ba047a05ec661036e02f434685190d961b243a385d303f506de39b84e1173e146c26541a3837606dc0878c4682d301742b24155834614ec42a816882a7054c0aa8d6e834705a45ca83bd15b6063e5ca818b802227da0b4c22505520b045e786911a81056e112801104a504ce32e813281e730a40798bb082b31b4c653414f96fe28ac0ad814f02b234ca0adca2b0a0a34720a1c4351535048e3bf8d7a81f7370c06140eba0fe286205fce2d1a1a1254715404b97d6054424a8ec080170aec7b04001833a000400582af04920e142ef845907e62b2c365801b049a2f3c72b400b870a00040c590ad13d2002c025802581fa26ea005c385033a00040c585df215a002c0d1838f050a0a0c198832f063e092c1ed815b015202fc4a480250c4603ac18c8143001e2d4c2728db31efe3fcc71a8fdf1fce187c0b4402583161594306802481d717e432d80b1131e31aa012c4070fe20dcc20b8a4480170e14012801d047603ea000c19d04c20994005826d01d601ec1248d2b02da42b41c28ccf08b21214607800119e2063c091810f188903ae136816d04e2099413090ad070a012425f804501d6162c4c28a93130d03ae1c2816d097e42b401281a314a2003c5a98b57130d002e0ce8385001603ac72581cf026a0abc1c290ad07be35ac2c4801b03a9073e1c28e4b04ca098466784590d9608440e7824d00370e140e8801a849b42b41c2818f001e2d4c5978fa281d7002c0ce90ad070a03ac2c58985026a35ac40b80b7057207561c2881704ca42b4210824d0efa17e432d83d881d70e140ce8261004a42b40d1826503aa0cc4134816d01d507560ce8261004a098c1c283591b960e141308025071e075417090ad0346099413180eb0cb60faa075c00f16a632ba012d0ad070a163403680eb004a10842a7896f1926114424882ad0a85002e124819d001611644a586cb199e0994856838506de0cc40c7812286df) (ReplayFast.packedGroup 6 0x16c00180391bb6006c6b780130a6a018c1478661018607b402b80471a5a209483c8d17017a001a023cd6f0242064c094873b1ab100e6009853500c602a4008805b0006006c01c812102ae052c0948f4d01721cec6648ef28073004c29a80630152004402d853b0006006c0748f4d1cde03bc0c88adb017206c40d385f5027a3834779871f008e039401c809681df006c0748e6f002214ec0018535104a17d46b883511a163cec6448a8f092a3d02074c0130a6a018c054805b051e15040a880b9018607b402b8661149e212420287e90782030c02f80870d6e02bc12880e9133e2b545678a23051a0adc26180ef1f2d03a602f808701d22ccc4df84bb01260adc0778e2681d3042426089711359030e4bf896d0982259205ec0130a8214d40578661105e02041ae40b980b60a3c29d80030026198444e8895016e2b6c128888b06ba0d9420e8eb88153016c14786610a6a004c41780110a76000c00d8db11e623f94031837b0386055c7f58e870e3e02a4086861706a2183c44e8895136a00b4123406380c624fa054c623104a38cc2fa871f0ef63f5412a84eb151d026e00889d480ff004413e407797a2184202dc53b0d86346a003c98310a6024c27c40038a76000c2f6800700b61a843308b690b9e1bdc00887050f820e1467783ca8007198447080130a6a17b4003805b0d420bec2e685cf16d2388c119801b01ea01dc3648541069e0a2c00140778bda001c02d86a10cc217342e786f700220cc40a28cef00c30f2c382405b8b9e19845b482330dc21bdc009889d112a00b43e040078bda004c3308787000e02dc37a8953062609d402d40078a6a004c37686610f0e079400381df00c217b4470801100361a8417d83e905d201dc364822303520f2c36d83b480ef198400981e503c60ba460586c880c317b433080110a6a004c2d690a5128a02dc33788490401016e17486c880ab20e433e8a04803717cc2f88b950026198429a853b0a5a20bc030805500ee01fc4f883050036360402d401b80361dac5ca801301020f1443840818056216c42688eb11560cec465407f8cc214d4009882f00aa1c0403b840903ae1b2417b8041113a307202ac6610e0a015432988ad0d9101de03f8661002614ec2968c7f003626ec03b84150d922d0c499878f0d6901de00d824500ee14ec0408011079502065ca888b016d01de00d8c7f0a5a004c330889d119a1f4409c807680ff14b429d8c7f172a006c0098661069a104c44588e1099202dc17d83cb0fa201de0ca88a680372e5400d406b8796293a030cd47105e21a202dc8710411006e02d801b171a004c330853b0a5a1b142f886110d9a12f405b842b0fa2110407f80bc80b70cc400dc01b00b605cc58b405b881a104c02ac661193614d429682b8809f034406986b4803719843648b8d00361a6434d86f700261984027889d035e082444a810500560ad2027c541171a006c10785cf03ae12343668bf2803714ec00980b70a820ba410740138a6a0e1c02a8cd50cc21b242a087a3002605e4027816d198a006c23a401380aa19843648cd500d617e42f3860f02da14ec5258aad0df23314208801b091211d42cf82c503fa22745c383a1074a02a436f8115172a15043d1805b037a01ac18b86b70bc2054c05c85f300fe018403b801306ce09ac7f48fd91f9a3ed47f08f071d8615bc17180e9048501de4ea8077010218742bc89ec8103392424b8e3c80ef2694061815b0af23162009c08102aa026c0098dd51c861ef403b401390a6260c27c80931bde345471d80131c2d026e78a8fc9203a39147c78ee12026408c07485030302026a0a9c1e703560dc41b48284822b1be42fc8cc50cc2006c244816d08ea0e8402a853b149601ac2cf80a90dbe1b2466a85410f460b145c38411113a07f43078aad062e17c42f68b9503c606ac0a9811506ce09ac51a80c282a723fc0ad89d50af205ac535815307f905ae24b84a3134a15e462c8d1082b7258c2bc8968822b1ca4085c94913b6024c4c340c3921e313447d40a9874e240a02dc5cb090d006e02a86610d9233542a087a30bf2179c307853b00361a4c5e3827703ba021202ac0550cc21be40b6801b0e0a07f43628bde80ab1b14185404f87ba2e0a001cfcf1e163cc47d08fb7000638ca00fc25917c50076331801d0df61d2200ec01d0df6198c5c3816b00aa135c054804f02b6007c45d810a80ab045402a801d02d61bec3318b870186007c6b284cf00b604e429c81839bb2229a09cc22505f5015608a816b0186016c00e86fb0cc62e1c00f85350a4e042c2a780550631045600e816b0df6198c5c380c3003e066c6b6810b8cc614c4446805309fd030e0618a83102a0fb2061c66302d6007411d82fb0496030c683853519de065a061c083003a092c331892516b20fb40c2847b076a133c0f281450f6237b200ec01d09ee013c5f98b170d2a1b6436d86cd0bfa249408a81850745013e14c82a4803b013c054801c80b7198c02d40a98cc6135c3518d370846060c1bc401d8cc600745b4885f1bda016e00c8a3710dd007600e804f0a6a065c02d83211bda149c0c180a9199a121a02dc16b0cc6013c44e801d0a6a065c364805b015237b41818281224a372427f40a9830620dc1a3405b8a721e4c1828487030637b200ec04f0df6198c5c3808f09a6066c2d080c30152)))) (q (q (ReplayFast.packedGroup 6 0x29407f86b70e0e178419e40a58156039401086e3002e19743d285ff03220e4c38385e10186029466082e106ae129431640c381ca005c2ff8013018605945c485970fba19bc38b89ab05120e6a061d0ad14d9008607280f1020a005c06185ff002623442ba82a90cde0082082c023002603fe07f87e5024e24d207fc02300261f5c5c48b2481e3005c35b819107261c1c2f080f102661b6446f8ba320a103c626b80c30a962cf435e40e5802e008c00987070bc20abc2ff80e518f20e04337854f13320aa2072c0b90fca049c49c40b98fae2e2459440238026005c5e180ff103a208446887d70e122e240938023124e1c1c14d8916804703fc5e1881d0cee208438481270fae2e2400988d10c32005c35b8191072616cc38385e1001e008c4448cf70baa2c843ca8cdf08f22d7c3e487b708863344229891680472bcc5938d4f168d004e00b86b70e0e004c3a5802318e60c9c0078d910db202e45e188210e12049c48c86770b661c1c2f080e5111102e66c886d90d6e1c1c3a58c73001e16cc2f080b910ca2084384812712762cd4072c4b919ee144c18c40b98d6e1c1c3a58c73064e1362011c01700261d2c1578bc310421c24093805a8027005c08283d10d6e16cc00980ff0aea025c15485e50cde1f943eb8b890172008c072883907a606dc4f740e590720f4c4f940b98cde02e453a83d3150d02e633780b911221ab40788a7081730f4c0db8a6e802704141e88191072616cc38385e1002620745e1870b1c8e19bc07280b914b206dc52b40e58cde008c072830b0622275439789d281cb42b455e40138fae2e2400b810507a216cc072812703de0e643f190310e1619bc084802300262742084ca5507a62962082cd57238a208438481270aea039200bc1050156005a082c109215a041469a8a5e820b208c38c8aeb14bd005e084810d020a044c5298575012e0aa400b8a6282270714082410d82120c9c08691c510421c24093890c821b0c9c1e890ad14b904265688109159236644878ad503de0e62084ca8f0aea355c1e88a650046276a082c105172a2a3a082c0ff0aea355c1e88a610046276207fc575077d03362fc8b7d07d6033415e40f582fa0eba077c7850795003600e83a9001a117c3ad40e98226159a073c75f03e903965ca890a807700ec6f840e388b208f2050c3c90141031e11a821081871a7c26840bf8dd60c7205ec0c905d902e65578ac31436258c52d80ab83e60762054c66111c209145e584c909f60b6204ac66107f202da048c039016d01a65ca89f480972d9451e403786460f0440840178cde06da005c00b169a1aa45208ce10a52005c5ca8b6a802f17240058b4d0d52338452087ad16ce047c68f86e71bc60d7c1b582be80172e545d980a9002e002c0348a410b921bec67086e918f6070412d835916ce14a407080fd0b16153c04288991296378c08d835f1755005e2e4850f0a2a224a005c5c9015201a464a800b002e10dc32489a3058215f40c38084802f02a400b80691482031a00bc00b006e11bc28a801705f900de2e486cf08e600443118218802f1724246835908de077418486ae80171ba42e4835908de14540058473186a33fc0d383090522191466b400b815211bc28a83590b9212340c880690fbe325452086fb0db21b742a78143002e069c0ee81a519360c2429487ad04b60384148846901c618e432d86470eb22acc2c58011037626d401b8389153a02fc0058091012a1d045ba821f15f9005e37d86dd0286153c36c80a908de14541ac85c9032232540348bf90bc2121c05c8291027e135c3228cd7078e0f240d887c70156032429e84690c721f7c00b8137136a162c01b8c7115660e24096834b153a02fc005809102ce039c3a0804b16ea087c6c640b9976e14d417e40ab86b217242438ce1191d02a62f98b7a812f19cc15440938ba2146c44c4081842e280a031c0cf0705016e008836e80af19841fc403b803a2dba01cc5f902990086363803b20e9006e2c190a480270f4c41c40038a76198429a800300ae008400189250a6a006c0098661066225141c28541105e107c3c984728043000c330853500ae24940108c9b0026004447084c9172a01fc17d85410a5a20bc0c18347030a03840a2826300722ddc01a84db13d100e630b860f0bf6380a010c03900422e5405b40218042004c00185350f0a19844f340218006006c0458089004206ca02bc54f120500e65ea8002800f061456e4003972a14ec0018007005600e433f80b68073004429a80130f7600e2023c01113d100e600889e900b6198429a8013105e000c01c8dd1003635a417880070056150429d84db1a0617d43bd80ab1b8a344c02384931b760684693835d0332260a023c90b12c62a3c0f6809314b641e44ce4039800e198429a8013105e004429d8003003600e40238f4513d2136c3bd8f3d09362aac1148ac2808f004c29a80030a7600440038661105e00e4023801b02ae05744ea84a10936015c26d85f50ef63ff40d08e9080af04d42c58e98808f242c49f890f1252250c250849b094613b43e787210ae2248201cce19000f02a400d86610a6a004c41780391e8e016c6e980470006407c2a086a1015e0204720835d000d011e29d80b70172054441f835c8073016c147853b0026198401c8047113a225405b8adb04a2365c20e835c808f) (q (ReplayFast.packedGroup 6 0x355403f801100b6020c03285d5062a0224229903b014e01f4183407f9aaa020c229807f0136322c6aa852f00fe0194008808c8137114c4af8011006202664f389f680ff1ba4041845312be25e44a5854f059a05dc03f829704c60fd41be86db0682289426984ab05e5007604185d90a5e355400e806500221bf4229808312be0004298808d80b602264f6898700d2280c4e785af0aee035200ecd5500221bf4229808312be000402d8979003a15cc2be898700d2280c4e7830d020e16b420589f6810700446aa866713ed01fe3a881490aa6159203ec4ff096a1f2a03dc623173901de339883880d718cc02b403f870a00fc12740638c3e0aba012c08d077608840124061861a030202bcb9501350156476845f049608ec6d28e02809b19941e4809d17c1005600a80a88087005446d804301b60132021c043002a236c00185dd01be01361588826808701f400ac6a10dfa005201dca0500d225244e789c900aa2f92016c1ef02ca0ab2006c9590019007e5ca8003001a162405e803b00860fa401686e90cc2007c1fb888b03c60134605826f15ee06a2026c01f07ee222c0f180c90076198405e86e9125a00440018043001a266451680830d2a28943b286170eba015a00fc6610dd21fbc01d801f017a003400180430bb600440a280e11bda20bc3a980f701fa240c02686db01120d0c307807700c201ac4da8d8880c306b464d847b034e105c0a7805a809b198400680430bb61ba43f781451bda240c07080fd01ee000c05e86c90cde00ec49689990dee1b7c2fd8063212a03ec026878500c1018e701823080c31bdc330803b003e0044030403b801a000c02189990bb61ba405e866100221bdc01d8cef0a2e0fbc19f825d0e4a201483f801d11c20ccc48182ab0dbe11ec07b85fb030a380c02bcbed130d010e02186610a56176c00688b50a7e279c04c80e08087015c00f804280af14fc330852b0bb602f4008803b19de015c03d4043801a000c4cc853f017a0114330852b0bb61ba435b88b500b60b4c4f380e1028e0fdc445876506ee174c82e86171a5609bc139806b024628840558bed0372067c0c882e30085015e4f383d501c100360088b9510e2198406b800d0d920534173853f00c6015c330814d0dee139c068807f0e0900365ca800d00c602f4330800309b60864062854f193611ec2c6854f002225bc6498563019a0b52062c0d70cc200340018a2d01fa1ba4075848d06c6000c06b8661001a28b407e80c50d9219bc37484db172a02f437b84e711c2303c51286df0c1601342c680fa81af1ba400187ef0d8a040c26284bd03ca0bdc13b8a370bad0346460817f1009003603180bd0cc2004437b87b3071e00341e5404d809a073a066c27901dd018e00181d5146e018a05ec003031102e60ac8e04807f17dc375803f005602f405c860f0dfe09945628b790906380a063c2dd00b502e62fb88290dd602f449780b5089600fc015845d144a0a542fb84a70172380a05ec03f005617dc3758bf3058e2ffc4308ca502da112c37f8703144a2b6441d84a7095202e4588826703b60dd4872886702c100fe2fb8829150a32b42fb86eb09061894562803f0cb63354700403f8e9610cc7f2874b091e17dc25684a51b620b1c4ad8fd5193200fa05cc1190222035c02d40ab98da234a051c97b00061efa050c25b0c5501f6330882716d224aa00fc385003d01ee1f786e900060d24445852b04ba175a027c04f049a028a032c011172a27ca02fc0110339013e67081bf07ca2d0c6de86e9076e265411a833f0fb2086c05e8b70809b2a3c5558abd05262aba01dc7370075009614f80e70199006636c85530a9e154404382cb014200d200bc385018d00164358249000a0064012831b002e0cd2012c1ab06a1005e02686eb002d006600283310f1d001618d8331000a0a1c1428261003e009400c804f187a094a012c005016a000200fc31b06620f9403281d0800b0cc402f8b95004a0abc03d826d18c6007c1f28775078614ec25684b5096203a472880050c3e3f6200fc26d015601f4256852b0a76007c57782e9174a1dd2055c331118e107c6ee852b15dd0096012833100bf017c13f408d811a023c06880d30f4d02961d589c8810f00cc32f8607053a021a044c28106c20a1a043c5011842122203ac419071501ae00886f700d501960158089011a022c1ca8a8b10a1017e1368c0704da06ac58b872680470b44115828080430044501401784a60e140e54013802613a42f086b70e0e120400984e9004219ec33c86770bc216cc00b86b70a86123c0118c3f0bd20d543f285110a1e1f5c66c8ce5171210a4266847c804717842a1848f03de07c40f580230a22143c66c8ce50852021c03240238a86123c2a48a0f01fa03dc64e8b991782017c03a87fd05c9008635b85b30e0e178443282a90a9a207c2bb85750e661afc2408cf71bf2145435985490c3203f45cc80ed0c6a1cf200bc6b70e0e18e4339848104be33da009c023002e008400980b9103a391c5a34023802e004c0118e47103a20843eb87091712049c49340238046008400980a5039a20e2052c0ab14f9005e00982ef0026062c01180210026005c6a788d10aea025c6ab83d1038a29f2011c0a500460abc0108013002e04146a788d11682030e2ba8096814b008c0098af08043008c00980170042) (ReplayFast.packedGroup 6 0x1bdc438823e80e3313c0614023804601c4042845b08c231443bc8265005602845bb408580e2062c22f845918a2008c2fb845100561bac512803f0a1602ec6dc86de80e3008c042850b01aa01c422f818a80e30994375802b0ef2383c315817112e6145434b919900e1035613287790c561b145bb4023972a035401189cd0315008e0088023172a005450240238046035405ec01100d1008e5ca80d50046035c0c5845f139a1c1c0c587c50022273c61e8515045e1ad2011cb950046021622c818a80472e54008818b08be03544e68023093200ac1fd87070f8a02f427d808501bb252408581f3174d028e05182a8810b131c04240db8112158a06ac0d501af1164257897d031503565d782af00d6062c001802081a324dc1808b3e818b001c4c380c5019b092402140c59092199c0c5404380ee010a03ec08900f9030e00386f7017f38140c540578936015a05cc49300ad02de2bc8056814b11dc02b40a38aea015a04fc591155102562c8910680cb122c032409388f60192048c4d700c9021e26e80648103134c03240738b8e0192031c18500c901860be8064809b1bec032402581ba0092025cb950145009e7038226800b0044002400d972a0032012c0d304b5004e00989f6803315cc461805a8027001c33483bb19ad001e4fb80131406282c0034013919a004a003c013004e19a450286b7004a0abc141867713b621c44f6835300ca006440f87230b5a27a41228669000e226459184b90e59006633b835300ca09141dd86690d021a1c2e182c90ee2015c25c828913ce03d4120401393d20064502804b00d2013419c8a03002611944f6805b0aee0efc15482af0cde01dc2fb8ae50545004e0258069009a0ce450189c9140a004c4a4404d80d2006437d89c9140a273c44a894903e607644f6404b80321bec4e48669140a21c400180e320f2280c02b89cf07a227b42638283075a170405f82ae803327240138a0500ca27a40258a03003201a402689db0cd2381c83c89d712920c3c14180a500e6305c03d8bc4809b281401389db139e0f4415d84c70505012e4f480651392281419c8003010a02444e7806912920f442d881f300c5009e502804b009a01dc05c89cf004e252402d81ed0e1a35144e4404d8096000c04289e8806300c44fb804b87c227a2018c03114060a0c33882af0cde0132018c2b3165e0a0c50189e90316000402b80311412027a018c6bb059e201a005c2b3165e0a0c50189db0016012c01880648097280c32084c10ff21fd435c88070b2a1afc2d6830d1686273a005c6e900160194320804b0ff616b438c848d16860f341ff89ce80870a0c4e480431392280c5028061139e21c401f818a809b2a144fb40318dd218e437b854f143e01a44e48b2f00620134040866f150a062a040c18b054e15cc2a7863f0f361fe40af87091726122a026ca0310e218e41578081191a024c17c8c751ad60c344e740318c72062c018858d000211640f040438c7201dc5028a03001e32bc0308385139d00f650482ae8063153c65182388047005405b40198032252401189c90027004c4f6401980620a0c2fc859110e2009c04389e9003227b401e8573055204bc55c403d831a1582018c03113d1008e0118037139d00c655d89db0002015c06189ec804716c44a483bb0dfa07cc71889db15760a0c4fb829f007a008a00fc0150689001e0188006802b2e540c5801110e202543d7801f0086222c1fb85db0cc224ac06286e9009a0052062c7af0dd200440c78b95003e010c3f7832d111621c407c4095919a2e5404a40c18022276a039c4e9097213040328deb00e502f600181011b8e02dc10a40ab82f60192042c339002a0f2404240a983fe0192053c1ed00b502766a380648137282c157409989ee062a04ac01f031501de50280771405023627980648113153c0324045877a0112042ca39001b003404a40839296019203fc1690dbd01f6239806480eb0214032404599ae278c1f782db008a191c39240739c42252a031c70f0801014633590788077002c03240238bc617a2000cd55000200766cc818a8003114c041895f1aaa0044011852f003a175418a803b070a32ac000403b80fe008c2978d55003a0c542ea8075042630fa00ec01100fe008c2978d55003a114c041895f0df6000402886eb00760aba028c01100fe008c29784530106257c37d80010426355403a854f1296007403984cf04e204744bc83a900fa2b2c29880510956022403190a916a2100c64a82f7046d0226132822b1a9a2d4c6d4823704de3cca031caff055e003c5a986211e86018c78d405180221bec000811d06e601440428dfd18ce42a4467407d802201fc29784530106257c37d80010426355403a854f003a01f2011c07f003a114c041895f1aaa004437b852f0dd2000403a82130112153c011807d943e355400e8011165e3092011c45312961ba4011808519ba04ea011c083011a114c03e81c712961ba44af85d323ae0a5c192826307ea008c2d3837c811b114c565894b0dd21bdc041895f00220dcc02880851bfa319c2e991d704ca16641fa829681130044229808312be1bdc000852f1aaa0194298808d159627da03fc0831aaa114c4af852f011214c403f408980220e141e18a6700021bec2ea8315195501fe6aa84530106257c008807f1296049404c407f8a5e))) (q (ReplayFast.packedGroup 6 0x11c0078089128e14dc3d04015809a062c00283cb04f5003e0c58047002a003c0158023001a002c0c5800301a209a44f689db140a042c00f8bc1161a0d42011c00f002a002c0c5804713da276c5028a030e6a0a0c01186ca803f002c0c5800301a209a4157801f15020a0a00fc18b055e011c01c82eb014a3362007c015130e002c0078005031627b44ed8a050b72007c501830d0e6a0a0c02b810b12222ec45e0821d03f5007e4f68a050b72062c001826919e5005600c8015130d00660c5804b008d00560078019140600540238001003e062a00cc0191405007e035803c80331eac04c801f1291005639986c0801f00540078a04802b261c4e489ed07a2361c4a4818b008e27b443885b9001a2e441868a02801f002c00a801100322722002c047001e00140058a09031500160028030803b280c4ed8069140a011c4f6828300ee025c39a801d0ae6022443a4031801e1bac018803703a500c61c28031001e0214023803f009a02244a886eb0a8612046fc8117165601f403a810f011e143c647813b101a01e432b8a0f00ba107c255807f06d62ff201fc38501a209a4655823f00563fba01ac08915b2022c60280748063003c04280470002284401f805e803b27b450280a300d1003e02d8049000a011c007800b00021634036897b070a0f3a007c011055e001400e8031001e15cc50189ed140a0efc034400f801e2d4c02d803513da15dc0344035808e120481280d1013900c602380010b1a011c4bd818a803b011c00e8031008e00d4025818a806b1be40028a11047d00c604280050a8500b601a806300c9004e0448012803f029c0fb4019802200c200bc091061617e424482ff0c2a13fc4de889d00a5002e00889e90022002c4f6401380de0192005c0170016004c00886f700b615dc00f8949005a17ac0f780890fca27dc00c8bbd0e0a042c4b58ba708262ed200fc01f00b6002c2bb81e9002d007e00b83290fca006600880150026280c3fa8799002e0e4c0c58bbd0cb6261c1418b2f072e016431f40178016004402380c1003e005c00c87e50fae062c4f685af147a36641414019802e002c00889ed0b5e01442f24017808e007c0058017002200643f587190316273c02d81f903ee22144c34019811227dc4e784590032158200fc00b0bc200542a1401780220054501400b802a0084005801f017a062c00889db0dee2254141809b00760044009867106b62522005c01f00220114034801100760a0c4ed84c100260e4c5978987002a1ba4670892d13d2320400580170142013c5b1804080b30f34027c66f0ce2027a00fc01100d232d400f80670076004c1c9801500220abc438894913ee27a40b280e313da0bac0528c1118a20252022c011000a01a200fc01100d2004c1c9818b0cb617e401d816d0d960b5c0564013803e00444a48013010e011200fc0150022280c0088087130e007c0098cef009e00440438191139e042c02c401f817a013c04385e10322005400889871406273c085830d03e6007c0794059861a27dc4f48ccf028200545d881030ffe01642a3404f8026021c027409f85860aba043c087002700444e4400980ae004c0044087972a004a032c093173e0192037c10f151201bc09d4031930e0e4c018407181121be44a886eb0bfe196c4c782f5010e378202bc18b0cb62272028c57700b5010e04780928053032410181751659009e0448075012615840398ad2804b0ef416f909d010226bc5b940138022004a00dc3bd21020ec40f28996802f146c04f4005800a2d0c00d8011004a261c124805b0092005c02140258036004403889e8800b0e1401280050be2107a002c3e5004a016c0028027005201444eb888f016500a600d805b000a005c0144027804a009c1068d9d1316107c1db801b00b600141f28029802203344c34027804a16f400d805b000a004401388710f260e340088007015e042c71a824900ed009e2de8011103600a2012c01100360c8c19780b701760e140128a05004e00a6057810b1769009e0088871065e009c472815f03be0f340b780730e9a27b2012c0250022006c1c2840f00ae21c413286eb17f608fa012c3850176015c19783310052151c39c80d3004a26a405a4029870a015c01489eb06fe2f5c743802b047d02ee05d8205019e0e141f1823f0e02106a05dc057063e006c65488d90f5902e60218986816f0cdc02bc057063e0cc41f28249040d015e00d8057016e02e400d804681730abc19880110c2601ac50140b780360c7c198832b016e09245a940b7870a3fca02bc18b0037006c62783910022015c10583c3147e068c05ac0b5047d015e00d8c4f038a0e440088029026a3a1c05b8e81123a3a0c02b8d2101fa220205bc0b919123a0a014c0290022212a050c519013d00a6014808580b601261c28004805302140148c4f00220312014c0bf016e048405d83850092313c00889ed1406202462889db010a28140508141005206ac07e8565191e02240618ab48053048405a8029018d02de0908931010a02fc05d8c4f00b604841c2801113da02dc06a843080530524014823e81ab02242ac80c31fd102fe09080bb00b617b42d180be8093300c10583c3009206d420b80c6818727b42dc8a04817f159c2fa81ab18b6053a05dcc4f024219540c540a1989e275c1418735009a02fa042cc4f0022) (q (ReplayFast.packedGroup 4 0x24085898703160034001800f061a0082007c001031600340018047001e022443c800912d600145d888091c2500360078001001200340098047011225ac002806910560372009c0470112005c0c5814d007212142fe85fb06da22e40168012801b0004023800f0112002c026818b001a0abc2fb80150cb6136c4c78034802b062c000800b003900360008009001627b45018069129228142d981f314662f0a004c18b002a05b400780010012002c023818b0112005c00680b88013002c0238089000a227402b83bd001202a403080290256009c03985ef01262cb464f80250196006a00ac00f002a00cc00c8057077a018419f88dc8033011c00780890316005422880170bf6003430780010016062c32d80b8802b011c0c5800f0112005c00680010016005406d808306da183444e8019005e02ac046809300ca14640b181b31396032c03880b08033011c0c5800f0112005c7014015808e003c0448015002f022c0214015808e0494701818a8003011c007818b08be19d400a824700aa062c023867508be091c0448947194600040198081141232241794015801e062c0238089194600042c6800f002a00640c58667008e117c00b82830112251c651803b00f6007c27f85250bda12e412b80630b7e04c445c8d4916a61cb4501401f8316) (ReplayFast.packedGroup 0 0xb9503160004008800301b2002a001c0070003004400289cf0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40785 : (runProg 6 (evenMask 217) (s40785,get4 s40785 0) p40785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h104 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s40785 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7800,(R u1 Z5 1)⟩,⟨Z783,(R Z5414 u26 26),Z783,Z783⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6236,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6933,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4408,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5643,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1791,(R u58 Z6469 58),Z1791,Z1791⟩,⟨Z2840,(R Z7129 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4822 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1172 71),(R (R Z5784 u42 42) u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z6714,Z1977,Z1977⟩,⟨(R u126 Z3199 126),(R Z7351 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z638,Z5053,Z638,Z638⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5968,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2282,Z6810,Z2282,Z2282⟩,⟨Z3503,Z7601,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3885,Z7841,(R u65 Z24 65)⟩,⟨(R u1 Z823 1),Z5538,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1658 u128 128),Z6296,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2632,(R Z6980 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z290,Z4486,Z290,Z290⟩,⟨Z1060,(R (R Z5678 u60 60) u107 107),Z1060,Z1060⟩,⟨Z1834,(R Z6528 u116 116),Z1834,Z1834⟩,⟨Z2864,(R Z7172 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z440,(R (R (R Z4874 u60 60) u76 76) u107 107),Z440,Z440⟩,⟨(R u84 Z1215 84),Z5819,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2023 71),(R Z6738 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,Z7438,Z3318,Z3318⟩⟩,⟨⟨Z680,(R (R Z5275 u42 42) u60 60),Z680,Z680⟩,⟨Z1478,Z6032,Z1478,Z1478⟩,⟨Z2336,Z6835,Z2336,Z2336⟩,⟨Z3608,(R (R Z7650 u28 28) u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4076,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R Z5573 u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1713,Z6340,Z1713,Z1713⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7025 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4630,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5706,Z1103,Z1103⟩,⟨Z1879,(R u58 Z6597 58),Z1879,Z1879⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7250 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4901 u60 60) u76 76),Z515,Z515⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5853 u50 50),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u104 Z2076 104),Z6756,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3372,(R Z7472 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z5309,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R u58 Z6089 58),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,(R Z6861 u116 116),Z2423,Z2423⟩,⟨Z3649,Z7714,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4270 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5603,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1756,Z6408,Z1756,Z1756⟩,⟨(R u126 Z2809 126),(R Z7066 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4702 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R Z5760 u42 42) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1920,Z6652,Z1920,Z1920⟩,⟨(R u121 Z3045 121),(R Z7288 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z605,Z4994,Z605,Z605⟩,⟨(R u91 Z1369 91),(R Z5871 u60 60),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6783 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3441,(R Z7523 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1584 91),Z6168,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,⟨Z3756,(R Z7755 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R Z7815 u116 116),(R u1 Z12 1)⟩,⟨Z799,Z5510,Z799,Z799⟩,⟨Z1635,Z6252,Z1635,Z1635⟩,⟨Z2556,Z6940,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,Z5649,Z1023,Z1023⟩,⟨(R Z1815 u107 107),Z6484,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2851,Z7138,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4839 u42 42) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R (R Z5788 u42 42) u60 60),Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z6719,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,(R Z7359 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z647,Z5222,Z647,Z647⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5984,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6817,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3519,(R Z7616 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3955,(R Z7852 u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5551 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R u58 Z6305 58),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),Z6991,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z294,(R Z4508 u60 60),Z294,Z294⟩,⟨Z1070,Z5683,Z1070,Z1070⟩,⟨Z1848,(R Z6548 u28 28),Z1848,Z1848⟩,⟨Z2869,Z7191,Z2869,Z2869⟩⟩,⟨⟨Z483,(R (R Z4881 u60 60) u76 76),Z483,Z483⟩,⟨Z1222,(R (R Z5826 u50 50) u60 60),Z1222,Z1222⟩,⟨(R u104 Z2061 104),Z6744,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3322,(R Z7445 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z686,Z5287,Z686,Z686⟩,⟨Z1487,Z6044,Z1487,Z1487⟩,⟨(R Z2346 u110 110),(R Z6841 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3613,(R Z7671 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z5578,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1740,Z6352,Z1740,Z1740⟩,⟨Z2757,(R Z7034 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),Z4636,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1110,(R (R Z5715 u42 42) u60 60),Z1110,Z1110⟩,⟨Z1894,Z6608,Z1894,Z1894⟩,⟨(R (R Z2926 u116 116) u128 128),Z7258,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4950 u26 26) u60 60),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1320,(R Z5859 u50 50),Z1320,Z1320⟩,⟨(R u104 Z2080 104),Z6761,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3378,Z7483,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5338 u26 26) u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1546 126),Z6104,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2430,Z6866,Z2430,Z2430⟩,⟨Z3665,(R Z7728 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4286 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5615 u42 42) u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1760,Z6420,Z1760,Z1760⟩,⟨(R u126 Z2816 126),Z7075,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4709,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5766 u42 42) u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1924,(R Z6668 u116 116),Z1924,Z1924⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7297 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z618,(R (R Z5027 u60 60) u107 107),Z618,Z618⟩,⟨(R u91 Z1377 91),(R u58 Z5886 58),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2194,Z6787,Z2194,Z2194⟩,⟨Z3447,Z7548,Z3447,Z3447⟩⟩,⟨⟨Z758,(R (R (R Z5380 u26 26) u42 42) u60 60),Z758,Z758⟩,⟨Z1589,Z6184,Z1589,Z1589⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6897,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3763,(R Z7763 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,Z7827,(R u1 Z16 1)⟩,⟨(R Z806 u76 76),Z5518,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1643,(R u58 Z6265 58),Z1643,Z1643⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6957 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z247,Z4456,Z247,Z247⟩,⟨Z1041,(R Z5664 u42 42),Z1041,Z1041⟩,⟨Z1820,(R Z6496 u28 28),Z1820,Z1820⟩,⟨Z2855,Z7152,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4859 u42 42) u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,(R Z5795 u107 107),Z1202,Z1202⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6724,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7381 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z5231,Z652,Z652⟩,⟨(R u84 Z1438 84),Z6000,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2295,Z6822,Z2295,Z2295⟩,⟨Z3545,(R Z7633 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4006 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5559,Z859,Z859⟩,⟨(R u65 Z1695 65),Z6316,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z6998 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z298,(R (R Z4566 u42 42) u50 50),Z298,Z298⟩,⟨Z1075,Z5692,Z1075,Z1075⟩,⟨(R u104 Z1857 104),(R Z6568 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2875,(R Z7200 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4887 u60 60) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1226 84),Z5832,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2068 104),Z6748,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3328,(R (R Z7451 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z695,(R Z5299 u50 50),Z695,Z695⟩,⟨Z1497,(R u58 Z6057 58),Z1497,Z1497⟩,⟨Z2404,(R (R Z6846 u28 28) u116 116),Z2404,Z2404⟩,⟨Z3620,(R Z7689 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4200,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,Z5585,Z910,Z910⟩,⟨Z1746,Z6368,Z1746,Z1746⟩,⟨Z2767,Z7046,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z325 71),Z4654,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R (R Z5741 u50 50) u60 60),Z1123,Z1123⟩,⟨Z1900,(R u58 Z6625 58),Z1900,Z1900⟩,⟨(R u121 Z2957 121),Z7269,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,Z4975,Z551,Z551⟩,⟨Z1328,Z5863,Z1328,Z1328⟩,⟨(R u121 Z2117 121),(R Z6769 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,Z7494,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z5355 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,Z6120,Z1557,Z1557⟩,⟨Z2441,Z6871,Z2441,Z2441⟩,⟨Z3675,(R Z7741 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4308 u26 26) u60 60),Z152,Z152⟩,⟨(R u84 Z1002 84),Z5628,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1764,(R Z6444 u116 116),Z1764,Z1764⟩,⟨Z2826,Z7100,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),(R Z4724 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R (R Z5774 u42 42) u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1951 104),Z6700,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7303,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z625,(R Z5036 u50 50),Z625,Z625⟩,⟨(R u91 Z1387 91),(R u58 Z5910 58),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6794,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3470,(R Z7568 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z773,(R Z5393 u26 26),Z773,Z773⟩,⟨Z1594,Z6200,Z1594,Z1594⟩,⟨(R u104 Z2489 104),(R Z6915 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3800,(R Z7767 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R Z7832 u116 116),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),Z5529,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1654 u128 128),Z6280,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,(R Z6972 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z270,Z4467,Z270,Z270⟩,⟨Z1049,(R (R Z5670 u42 42) u60 60),Z1049,Z1049⟩,⟨Z1827,Z6512,Z1827,Z1827⟩,⟨Z2859,Z7159,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4864 u42 42) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),(R (R (R Z5805 u50 50) u60 60) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2018 71),Z6731,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3259 u128 128),(R Z7421 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z663,Z5243,Z663,Z663⟩,⟨(R (R Z1471 u30 30) u61 61),(R u58 Z6017 58),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6828,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3591,Z7642,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4022 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5563,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),Z6328,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z7009,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),(R Z4594 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5701,Z1082,Z1082⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,⟨Z2885,(R Z7236 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z491,(R (R (R Z4892 u50 50) u60 60) u76 76),Z491,Z491⟩,⟨(R u121 Z1268 121),(R Z5837 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2072 104),Z6752,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3353,Z7465,Z3353,Z3353⟩⟩,⟨⟨(R Z703 u110 110),(R Z5305 u60 60),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1533 126),Z6068,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2413,Z6856,Z2413,Z2413⟩,⟨Z3642,(R Z7696 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4240,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z5594,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1752,Z6392,Z1752,Z1752⟩,⟨(R u126 Z2800 126),(R Z7058 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4688 u50 50) u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,(R (R Z5753 u42 42) u107 107),Z1127,Z1127⟩,⟨Z1909,(R u58 Z6641 58),Z1909,Z1909⟩,⟨(R u121 Z2961 121),Z7275,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z559,(R Z4985 u50 50),Z559,Z559⟩,⟨(R Z1338 u122 122),Z5867,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2164,(R Z6777 u116 116),Z2164,Z2164⟩,⟨Z3425,Z7511,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R Z5368 u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1579 u27 27),Z6136,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2450 u107 107),Z6880,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3738,(R Z7750 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4390,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5632 u50 50),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1779,(R Z6456 u28 28),Z1779,Z1779⟩,⟨Z2833,Z7117,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z365 71),(R Z4746 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5780 u42 42),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z1962 104),Z6708,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7334,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z631,Z5047,Z631,Z631⟩,⟨(R u91 Z1391 91),(R u58 Z5950 58),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2251,Z6800,Z2251,Z2251⟩,⟨Z3489,Z7587,Z3489,Z3489⟩⟩,⟨⟨Z777,(R Z5408 u26 26),Z777,Z777⟩,⟨Z1603,Z6220,Z1603,Z1603⟩,⟨(R u121 Z2538 121),Z6923,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3808,Z7791,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R Z7801 u116 116),(R u1 Z6 1)⟩,⟨Z788,(R (R Z5415 u26 26) u60 60),Z788,Z788⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6240,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6936 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4416 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5644,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1794,Z6472,Z1794,Z1794⟩,⟨Z2842,(R Z7130 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4825 u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1174 71),(R Z5785 u42 42),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z6715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),(R Z7354 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z641,(R Z5056 u60 60),Z641,Z641⟩,⟨(R u91 Z1424 91),Z5972,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2285,Z6811,Z2285,Z2285⟩,⟨Z3505,(R Z7610 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7849 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z5540 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z6300,Z1659,Z1659⟩,⟨(R (R Z2634 u49 49) u59 59),Z6981,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨Z291,(R Z4492 u50 50),Z291,Z291⟩,⟨Z1062,(R Z5679 u107 107),Z1062,Z1062⟩,⟨Z1838,Z6532,Z1838,Z1838⟩,⟨Z2865,(R Z7178 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z472,(R (R Z4875 u76 76) u107 107),Z472,Z472⟩,⟨(R u84 Z1219 84),(R Z5821 u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2057 104),Z6740,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3319,Z7440,Z3319,Z3319⟩⟩,⟨⟨Z681,(R Z5280 u107 107),Z681,Z681⟩,⟨Z1479,Z6036,Z1479,Z1479⟩,⟨(R Z2342 u110 110),(R Z6837 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3609,(R Z7651 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R (R Z5575 u50 50) u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1733 u42 42) u50 50),(R (R u58 Z6341 58) u116 116),(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨Z2746,Z7031,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z317 7),Z4632,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5707 u60 60),Z1105,Z1105⟩,⟨Z1885,Z6600,Z1885,Z1885⟩,⟨(R u104 Z2907 104),(R Z7253 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4903 u60 60) u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5854 u50 50),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u104 Z2077 104),Z6757,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3373,Z7473,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),Z5311,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),Z6092,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,Z6862,Z2425,Z2425⟩,⟨Z3651,(R Z7716 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4274 u26 26) u42 42),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5604,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1757,(R u58 (R Z6409 u28 28) 58),Z1757,Z1757⟩,⟨(R u126 Z2812 126),Z7069,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z334,(R Z4704 u60 60),Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5761 u42 42),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1921,Z6660,Z1921,Z1921⟩,⟨(R u121 Z3046 121),(R Z7290 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,(R Z5000 u60 60),Z606,Z606⟩,⟨(R u91 Z1372 91),(R Z5872 u60 60),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6784,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3443,(R Z7524 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5377 u26 26) u42 42),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1585 91),Z6172,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,⟨Z3758,(R Z7756 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,Z7819,(R u1 Z13 1)⟩,⟨Z800,(R Z5512 u107 107),Z800,Z800⟩,⟨Z1637,(R Z6256 u28 28),Z1637,Z1637⟩,⟨Z2596,Z6942,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4437,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1027,Z5651,Z1027,Z1027⟩,⟨(R Z1816 u107 107),(R Z6488 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2852,(R Z7143 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4847 u60 60) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,(R (R Z5790 u50 50) u107 107),Z1196,Z1196⟩,⟨(R u7 Z1996 7),Z6720,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z7360 u28 28) u116 116),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z649,Z5223,Z649,Z649⟩,⟨(R u84 Z1431 84),Z5988,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6818,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3521,Z7617,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3974 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5555 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z6308,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),(R Z6993 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z295,(R Z4548 u60 60),Z295,Z295⟩,⟨Z1072,(R Z5685 u60 60),Z1072,Z1072⟩,⟨(R u104 Z1849 104),(R Z6560 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2872,(R Z7192 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z484,(R Z4882 u76 76),Z484,Z484⟩,⟨Z1223,Z5828,Z1223,Z1223⟩,⟨(R u104 Z2062 104),Z6745,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3324,(R Z7446 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z689,Z5288,Z689,Z689⟩,⟨Z1490,Z6048,Z1490,Z1490⟩,⟨Z2347,(R Z6842 u28 28),Z2347,Z2347⟩,⟨Z3617,Z7672,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4114 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z5580,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1741,Z6356,Z1741,Z1741⟩,⟨Z2758,Z7038,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R Z4644 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z5716 u42 42),Z1114,Z1114⟩,⟨Z1895,Z6616,Z1895,Z1895⟩,⟨(R u121 Z2954 121),Z7261,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z547,Z4967,Z547,Z547⟩,⟨Z1322,(R (R Z5860 u50 50) u60 60),Z1322,Z1322⟩,⟨(R u104 Z2081 104),(R Z6762 u116 116),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3382,(R Z7484 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5342 u26 26) u42 42),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1547,Z6108,Z1547,Z1547⟩,⟨Z2431,(R Z6867 u116 116),Z2431,Z2431⟩,⟨Z3666,Z7729,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4294 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5623 u60 60) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1761,Z6424,Z1761,Z1761⟩,⟨(R u126 Z2818 126),Z7076,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4716 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5767 u42 42),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,Z6672,Z1931,Z1931⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7298,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z620,Z5031,Z620,Z620⟩,⟨(R u91 Z1378 91),(R u58 Z5890 58),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2196,Z6789,Z2196,Z2196⟩,⟨Z3452,Z7549,Z3452,Z3452⟩⟩,⟨⟨Z762,(R (R Z5381 u26 26) u42 42),Z762,Z762⟩,⟨(R u91 Z1590 91),Z6188,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6899 u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3764,(R (R Z7764 u28 28) u116 116),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R Z7828 u116 116),(R u1 Z17 1)⟩,⟨(R Z807 u76 76),Z5520,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1644,Z6268,Z1644,Z1644⟩,⟨(R (R Z2610 u116 116) u122 122),Z6959,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z267,Z4457,Z267,Z267⟩,⟨Z1044,(R Z5665 u42 42),Z1044,Z1044⟩,⟨Z1821,Z6500,Z1821,Z1821⟩,⟨Z2856,Z7154,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4860 u42 42) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R (R Z5796 u50 50) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6725,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3256,Z7392,Z3256,Z3256⟩⟩,⟨⟨Z653,Z5234,Z653,Z653⟩,⟨Z1447,Z6004,Z1447,Z1447⟩,⟨Z2310,Z6823,Z2310,Z2310⟩,⟨Z3546,Z7637,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4010 u42 42) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z5560 u50 50),Z864,Z864⟩,⟨(R u65 Z1698 65),Z6320,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R (R Z6999 u28 28) u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4582 u42 42) u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,(R (R Z5696 u50 50) u60 60),Z1076,Z1076⟩,⟨Z1859,Z6572,Z1859,Z1859⟩,⟨Z2876,Z7211,Z2876,Z2876⟩⟩,⟨⟨(R Z488 u76 76),(R Z4888 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1227 84),(R Z5833 u60 60),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2069 104),Z6749,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3335,(R Z7452 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5301 u50 50) u60 60),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1498,Z6060,Z1498,Z1498⟩,⟨Z2407,(R Z6847 u28 28),Z2407,Z2407⟩,⟨Z3632,(R Z7690 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,Z5587,Z915,Z915⟩,⟨Z1749,Z6372,Z1749,Z1749⟩,⟨Z2769,Z7049,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z326 71),(R Z4666 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,Z5744,Z1124,Z1124⟩,⟨Z1902,Z6628,Z1902,Z1902⟩,⟨(R u121 Z2958 121),(R Z7270 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z553,Z4978,Z553,Z553⟩,⟨Z1331,(R Z5864 u60 60),Z1331,Z1331⟩,⟨(R u121 Z2119 121),Z6772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,(R Z7502 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R Z5358 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u27 27),Z6124,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2443,(R Z6872 u116 116),Z2443,Z2443⟩,⟨Z3719,(R Z7745 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4310 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),Z5629,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,⟨Z2827,(R Z7105 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z362 71),(R Z4732 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R Z5775 u42 42) u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1953 104),(R (R u58 Z6701 58) u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7305 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z626,Z5037,Z626,Z626⟩,⟨(R u91 Z1388 91),(R u58 Z5918 58),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨Z3471,Z7571,Z3471,Z3471⟩⟩,⟨⟨Z774,(R (R Z5395 u26 26) u60 60),Z774,Z774⟩,⟨Z1595,Z6204,Z1595,Z1595⟩,⟨(R u104 Z2498 104),Z6919,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3801,(R (R Z7768 u28 28) u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,Z7837,(R u65 Z21 65)⟩,⟨Z811,(R Z5530 u60 60),Z811,Z811⟩,⟨(R Z1655 u128 128),Z6284,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2619,Z6975,Z2619,Z2619⟩⟩,⟨⟨Z271,Z4472,Z271,Z271⟩,⟨Z1053,(R Z5671 u42 42),Z1053,Z1053⟩,⟨Z1828,Z6520,Z1828,Z1828⟩,⟨Z2860,(R Z7161 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4866 u42 42) u60 60) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R Z5807 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2019 71),Z6732,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3260 u128 128),Z7422,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5245 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6020,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z6829 u28 28),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3594,(R Z7644 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4030 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R Z5564 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),(R u58 Z6333 58),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z7018,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R Z4602 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5702,Z1088,Z1088⟩,⟨Z1873,Z6588,Z1873,Z1873⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7244,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4894 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1270 121),(R (R Z5841 u50 50) u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2073 104),Z6753,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3355,(R Z7466 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z704 u110 110),Z5306,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1535 126),Z6072,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2415,Z6857,Z2415,Z2415⟩,⟨Z3644,Z7701,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4248 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5596 u60 60),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1753,(R Z6396 u116 116),Z1753,Z1753⟩,⟨(R u126 Z2803 126),Z7059,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4694,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R (R Z5754 u42 42) u107 107),Z1128,Z1128⟩,⟨Z1911,Z6644,Z1911,Z1911⟩,⟨(R u121 Z2962 121),(R Z7276 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z561,Z4986,Z561,Z561⟩,⟨(R Z1339 u122 122),(R Z5868 u60 60),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2166,Z6779,Z2166,Z2166⟩,⟨Z3427,Z7518,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5371 u26 26) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1580 91),Z6144,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2451,(R Z6881 u116 116),Z2451,Z2451⟩,⟨Z3739,(R Z7751 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4392,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1013 84),(R Z5636 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1787,Z6460,Z1787,Z1787⟩,⟨Z2834,(R Z7118 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4749 u60 60) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5781 u42 42) u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z1963 104),(R (R u58 Z6709 58) u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7336,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,Z5048,Z632,Z632⟩,⟨(R u91 Z1392 91),Z5956,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2260,Z6802,Z2260,Z2260⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z779,(R (R Z5410 u26 26) u60 60),Z779,Z779⟩,⟨Z1606,Z6224,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6925,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3809,(R Z7792 u116 116),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,Z7802,(R u1 Z7 1)⟩,⟨Z794,(R (R Z5417 u26 26) u60 60),Z794,Z794⟩,⟨Z1633,Z6244,Z1633,Z1633⟩,⟨(R u121 Z2550 121),Z6937,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4418,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5647,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1813 u107 107),(R u58 Z6477 58),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2848,(R Z7133 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z387,(R (R Z4832 u50 50) u76 76),Z387,Z387⟩,⟨(R u71 Z1175 71),(R (R Z5786 u42 42) u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z6716,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128),(R Z7355 u28 28),(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨Z644,(R (R Z5198 u26 26) u42 42),Z644,Z644⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5976,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R Z2289 u107 107),Z6814,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3506,Z7612,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3907,Z7850,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z5543 u42 42),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R u58 Z6301 58),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6988,Z2658,Z2658⟩⟩,⟨⟨Z292,Z4500,Z292,Z292⟩,⟨Z1064,Z5680,Z1064,Z1064⟩,⟨(R u104 Z1845 104),(R Z6536 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2866,Z7181,Z2866,Z2866⟩⟩,⟨⟨Z473,(R Z4876 u76 76),Z473,Z473⟩,⟨(R u84 Z1220 84),(R Z5823 u50 50),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2058 104),Z6741,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3320,(R Z7442 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z683,(R (R Z5283 u60 60) u107 107),Z683,Z683⟩,⟨Z1481,Z6040,Z1481,Z1481⟩,⟨(R Z2344 u110 110),Z6838,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3610,(R Z7658 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4092,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R Z5576 u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1734 u42 42),(R Z6344 u116 116),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2748,(R Z7032 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z318 71),Z4633,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1107,(R Z5709 u42 42),Z1107,Z1107⟩,⟨Z1888,(R u58 Z6601 58),Z1888,Z1888⟩,⟨(R u104 Z2914 104),(R Z7254 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z519 u27 27),Z4932,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1279 121),(R (R Z5855 u50 50) u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2078 104),Z6758,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),(R Z5312 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),(R Z6096 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2426,Z6863,Z2426,Z2426⟩,⟨Z3661,Z7717,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4278 u26 26) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5606 u60 60),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1758,(R Z6412 u28 28),Z1758,Z1758⟩,⟨(R u126 Z2813 126),(R Z7072 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4706,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5763 u42 42),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1922,(R u58 Z6661 58),Z1922,Z1922⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7294,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z609,(R Z5010 u60 60),Z609,Z609⟩,⟨(R u91 Z1373 91),(R u58 Z5874 58),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6785,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3445,(R Z7527 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5378 u26 26) u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u91 Z1586 91),Z6176,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6894,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3759,(R (R Z7757 u28 28) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R Z7821 u116 116),(R u1 Z14 1)⟩,⟨Z804,Z5513,Z804,Z804⟩,⟨Z1638,Z6260,Z1638,Z1638⟩,⟨Z2605,(R Z6944 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4450,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z5653 u42 42),Z1032,Z1032⟩,⟨(R Z1817 u107 107),(R u58 Z6489 58),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2853,Z7145,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4849 u42 42) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R Z5792 u107 107),Z1197,Z1197⟩,⟨(R u7 Z1997 7),(R Z6721 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7370,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z650,Z5227,Z650,Z650⟩,⟨Z1433,(R Z5992 u28 28),Z1433,Z1433⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6819 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3524,Z7622,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3982 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R Z5557 u60 60) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z6312 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),(R Z6994 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z296,(R (R Z4554 u42 42) u107 107),Z296,Z296⟩,⟨Z1073,Z5686,Z1073,Z1073⟩,⟨(R u104 Z1851 104),(R (R Z6564 u28 28) u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2873,Z7193,Z2873,Z2873⟩⟩,⟨⟨Z485,(R (R Z4883 u50 50) u76 76),Z485,Z485⟩,⟨Z1224,Z5829,Z1224,Z1224⟩,⟨(R u104 Z2064 104),(R Z6746 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3325,(R Z7449 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z690,(R Z5290 u60 60),Z690,Z690⟩,⟨Z1495,Z6052,Z1495,Z1495⟩,⟨Z2401,(R Z6844 u28 28),Z2401,Z2401⟩,⟨Z3618,Z7682,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4116 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,Z5581,Z908,Z908⟩,⟨Z1743,Z6360,Z1743,Z1743⟩,⟨Z2761,Z7040,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),Z4646,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1116,(R (R Z5723 u60 60) u107 107),Z1116,Z1116⟩,⟨Z1897,Z6620,Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R Z7263 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,Z4968,Z548,Z548⟩,⟨Z1325,(R Z5861 u50 50),Z1325,Z1325⟩,⟨(R u104 Z2082 104),Z6763,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3384,(R Z7486 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z5348 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z6112,Z1553,Z1553⟩,⟨Z2435,Z6868,Z2435,Z2435⟩,⟨Z3668,(R Z7737 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4298 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z5626 u50 50),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1762,Z6428,Z1762,Z1762⟩,⟨Z2821,Z7078,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z340 7),Z4719,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5772 u42 42) u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R u58 Z6689 58),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3107,Z7300,Z3107,Z3107⟩⟩,⟨⟨Z621,(R Z5034 u60 60),Z621,Z621⟩,⟨(R u91 Z1384 91),(R u58 Z5902 58),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,Z6790,Z2198,Z2198⟩,⟨Z3455,(R Z7550 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z770,(R (R (R Z5388 u26 26) u60 60) u107 107),Z770,Z770⟩,⟨(R u91 Z1591 91),Z6192,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u104 Z2485 104),Z6910,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3789,(R Z7765 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,Z7829,(R u1 Z18 1)⟩,⟨Z808,Z5525,Z808,Z808⟩,⟨Z1646,(R u58 Z6269 58),Z1646,Z1646⟩,⟨(R Z2611 u122 122),Z6964,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z268,(R Z4462 u60 60),Z268,Z268⟩,⟨Z1046,(R Z5668 u42 42),Z1046,Z1046⟩,⟨Z1822,Z6504,Z1822,Z1822⟩,⟨Z2857,Z7155,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4861 u42 42) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R (R Z5800 u60 60) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6727,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3257,(R Z7393 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z654,Z5235,Z654,Z654⟩,⟨Z1461,Z6008,Z1461,Z1461⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6825,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3547,Z7639,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4014 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z5561,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u65 Z1700 65),(R u58 Z6321 58),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2690 u20 20) u50 50) u60 60),(R Z7000 u28 28),(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R (R Z2690 u20 20) u50 50) u60 60)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4584 u42 42) u60 60),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1077,Z5698,Z1077,Z1077⟩,⟨(R u104 Z1862 104),Z6576,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2877,Z7220,Z2877,Z2877⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4889 u50 50) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1232,Z5834,Z1232,Z1232⟩,⟨(R u104 Z2070 104),Z6750,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3351,Z7457,Z3351,Z3351⟩⟩,⟨⟨(R Z701 u110 110),Z5303,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1499,(R u58 (R Z6061 u28 28) 58),Z1499,Z1499⟩,⟨Z2411,Z6849,Z2411,Z2411⟩,⟨Z3633,(R Z7693 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4218 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z5590,Z917,Z917⟩,⟨Z1750,Z6376,Z1750,Z1750⟩,⟨Z2770,(R Z7051 u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z327 71),(R Z4668 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,(R Z5748 u60 60),Z1125,Z1125⟩,⟨Z1903,Z6632,Z1903,Z1903⟩,⟨(R u121 Z2959 121),Z7272,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z555,Z4979,Z555,Z555⟩,⟨(R Z1336 u122 122),Z5865,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2126 121),Z6773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7508,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5361 u26 26) u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1577,Z6128,Z1577,Z1577⟩,⟨(R Z2448 u107 107),Z6878,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3733,(R (R Z7746 u28 28) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,Z4369,Z163,Z163⟩,⟨(R u84 Z1007 84),(R Z5630 u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1770,(R u58 Z6449 58),Z1770,Z1770⟩,⟨Z2828,Z7111,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4741 u42 42) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1954 104),(R Z6704 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7313,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z628,(R Z5040 u60 60),Z628,Z628⟩,⟨(R u91 Z1389 91),(R u58 Z5926 58),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2247,(R Z6796 u28 28),Z2247,Z2247⟩,⟨Z3472,Z7572,Z3472,Z3472⟩⟩,⟨⟨Z775,(R (R Z5401 u26 26) u60 60),Z775,Z775⟩,⟨(R u91 Z1597 91),Z6208,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6920,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3803,Z7778,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R Z7838 u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z5531,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1656 u128 128),(R Z6288 u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2620,Z6976,Z2620,Z2620⟩⟩,⟨⟨Z287,(R Z4478 u107 107),Z287,Z287⟩,⟨Z1056,(R Z5672 u107 107),Z1056,Z1056⟩,⟨Z1832,(R u58 Z6521 58),Z1832,Z1832⟩,⟨Z2862,(R Z7168 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4868 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R (R Z5816 u60 60) u107 107),Z1210,Z1210⟩,⟨(R u71 Z2021 71),Z6733,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3261 u128 128),Z7423,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5256 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,(R Z6024 u116 116),Z1475,Z1475⟩,⟨Z2332,Z6831,Z2332,Z2332⟩,⟨Z3595,(R Z7645 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4042 u60 60) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5565,Z897,Z897⟩,⟨Z1706,Z6336,Z1706,Z1706⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z7019,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4614 u60 60) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5703 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1874,Z6592,Z1874,Z1874⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7246 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z493,(R Z4895 u76 76),Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z5842 u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2074 104),(R Z6754 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3357,Z7468,Z3357,Z3357⟩⟩,⟨⟨Z705,Z5307,Z705,Z705⟩,⟨(R u126 Z1536 126),Z6076,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2417,Z6859,Z2417,Z2417⟩,⟨Z3645,(R Z7703 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z4252,Z88,Z88⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5598 u42 42),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1754,Z6400,Z1754,Z1754⟩,⟨(R u126 Z2806 126),Z7061,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4695,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R (R Z5757 u42 42) u107 107),Z1129,Z1129⟩,⟨Z1914,(R Z6648 u116 116),Z1914,Z1914⟩,⟨(R u121 Z2963 121),Z7277,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z564,(R Z4989 u60 60),Z564,Z564⟩,⟨(R Z1340 u122 122),(R Z5869 u60 60),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2171,Z6780,Z2171,Z2171⟩,⟨Z3428,(R Z7520 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5374 u26 26) u42 42),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,Z6148,Z1582,Z1582⟩,⟨(R Z2452 u107 107),(R Z6883 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3741,(R (R Z7752 u28 28) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4405,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),(R Z5639 u50 50),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,Z6464,Z1788,Z1788⟩,⟨Z2836,Z7121,Z2836,Z2836⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4782 u60 60) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1169 71),(R Z5782 u42 42),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z1966 104),(R Z6712 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7337,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z635,Z5051,Z635,Z635⟩,⟨(R u91 Z1393 91),Z5960,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2279,(R Z6804 u116 116),Z2279,Z2279⟩,⟨Z3500,(R (R Z7595 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z780,(R Z5412 u26 26),Z780,Z780⟩,⟨Z1614,(R Z6228 u116 116),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6926,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3821,Z7797,Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3827,(R Z7813 u116 116),(R u1 Z10 1)⟩,⟨Z798,Z5509,Z798,Z798⟩,⟨Z1634,Z6248,Z1634,Z1634⟩,⟨(R u121 Z2551 121),Z6939,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4420,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5648 u60 60),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1814,Z6480,Z1814,Z1814⟩,⟨Z2850,(R (R Z7135 u28 28) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4836 u60 60) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,(R Z5787 u42 42),Z1177,Z1177⟩,⟨(R u7 Z1993 7),Z6717,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,(R Z7358 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z646,(R (R Z5206 u26 26) u60 60),Z646,Z646⟩,⟨(R u91 Z1427 91),Z5980,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6816 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3517,Z7614,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3947,(R Z7851 u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z5549 u42 42) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z6304,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2660 u116 116),(R Z6990 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z293,(R Z4506 u60 60),Z293,Z293⟩,⟨Z1067,Z5682,Z1067,Z1067⟩,⟨Z1846,(R Z6544 u28 28),Z1846,Z1846⟩,⟨Z2868,Z7188,Z2868,Z2868⟩⟩,⟨⟨Z476,(R (R Z4877 u50 50) u76 76),Z476,Z476⟩,⟨(R u84 Z1221 84),(R Z5824 u50 50),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2059 104),Z6742,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3321,Z7443,Z3321,Z3321⟩⟩,⟨⟨Z684,(R Z5286 u50 50),Z684,Z684⟩,⟨Z1485,(R u58 Z6041 58),Z1485,Z1485⟩,⟨(R Z2345 u110 110),(R Z6840 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3611,Z7667,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z5577,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1735 u50 50),Z6348,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2749,Z7033,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z319 71),Z4634,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R Z5710 u42 42),Z1108,Z1108⟩,⟨Z1893,Z6604,Z1893,Z1893⟩,⟨(R u104 Z2920 104),(R (R Z7255 u28 28) u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u91 Z531 91),Z4934,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1280 121),(R (R Z5858 u50 50) u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2079 104),Z6760,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3376,(R Z7477 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),(R Z5336 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1545 126),Z6100,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2429,Z6865,Z2429,Z2429⟩,⟨Z3663,Z7727,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4282 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z958 91),(R Z5609 u42 42),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1759,Z6416,Z1759,Z1759⟩,⟨(R u126 Z2815 126),Z7073,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4707,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5764 u42 42),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1923,Z6664,Z1923,Z1923⟩,⟨(R u121 Z3055 121),Z7295,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z615,(R (R Z5019 u42 42) u60 60),Z615,Z615⟩,⟨(R u91 Z1376 91),(R u58 Z5878 58),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6786,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3446,(R Z7530 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z754,(R (R Z5379 u26 26) u42 42),Z754,Z754⟩,⟨Z1588,Z6180,Z1588,Z1588⟩,⟨(R (R Z2477 u46 46) u64 64),Z6895,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3762,(R Z7758 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7822,(R u1 Z15 1)⟩,⟨(R Z805 u76 76),Z5517,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1640,Z6264,Z1640,Z1640⟩,⟨(R (R Z2607 u116 116) u122 122),Z6955,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4455,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1034,(R Z5661 u60 60),Z1034,Z1034⟩,⟨Z1818,Z6492,Z1818,Z1818⟩,⟨Z2854,(R Z7150 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4857 u60 60) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,(R (R Z5794 u60 60) u107 107),Z1198,Z1198⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6723,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7377,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z651,Z5230,Z651,Z651⟩,⟨(R u84 Z1435 84),Z5996,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2294 u76 76),Z6821,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3527,(R Z7628 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4002 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5558 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R u58 Z6313 58),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),(R Z6997 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z297,(R Z4558 u42 42),Z297,Z297⟩,⟨Z1074,(R Z5691 u60 60),Z1074,Z1074⟩,⟨(R u104 Z1855 104),(R u58 (R Z6565 u28 28) 58),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2874,Z7198,Z2874,Z2874⟩⟩,⟨⟨Z486,(R Z4884 u76 76),Z486,Z486⟩,⟨(R u84 Z1225 84),Z5831,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2067 104),Z6747,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3326,(R Z7450 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z692,Z5293,Z692,Z692⟩,⟨Z1496,Z6056,Z1496,Z1496⟩,⟨Z2402,(R Z6845 u28 28),Z2402,Z2402⟩,⟨Z3619,Z7684,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4197,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,Z5583,Z909,Z909⟩,⟨Z1744,(R Z6364 u28 28),Z1744,Z1744⟩,⟨Z2766,(R Z7043 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u71 Z324 71),Z4648,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1119,(R Z5730 u60 60),Z1119,Z1119⟩,⟨Z1899,(R Z6624 u116 116),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z7265,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z550,Z4971,Z550,Z550⟩,⟨Z1326,(R (R Z5862 u50 50) u60 60),Z1326,Z1326⟩,⟨(R u121 Z2115 121),Z6764,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,(R Z7488 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5350 u26 26) u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1556,Z6116,Z1556,Z1556⟩,⟨Z2437,Z6870,Z2437,Z2437⟩,⟨Z3674,(R (R Z7739 u28 28) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4306 u26 26) u60 60),Z141,Z141⟩,⟨(R u84 Z1001 84),Z5627,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1763,Z6440,Z1763,Z1763⟩,⟨Z2825,(R Z7080 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4720,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5773 u42 42),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6692,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7301,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z623,Z5035,Z623,Z623⟩,⟨(R u91 Z1385 91),(R u58 Z5906 58),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,(R Z6791 u116 116),Z2207,Z2207⟩,⟨Z3469,(R Z7562 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z771,(R Z5392 u26 26),Z771,Z771⟩,⟨(R u91 Z1592 91),(R Z6196 u28 28),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2487,Z6913,Z2487,Z2487⟩,⟨Z3799,(R (R Z7766 u28 28) u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7830 u116 116),(R u65 Z19 65)⟩,⟨(R Z809 u76 76),Z5528,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1649,Z6272,Z1649,Z1649⟩,⟨(R (R Z2612 u116 116) u122 122),Z6967,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z269,(R Z4464 u60 60),Z269,Z269⟩,⟨Z1047,(R Z5669 u42 42),Z1047,Z1047⟩,⟨Z1826,Z6508,Z1826,Z1826⟩,⟨Z2858,(R Z7156 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4862 u42 42) u50 50) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1206,(R (R Z5802 u50 50) u107 107),Z1206,Z1206⟩,⟨(R u71 Z2016 71),(R Z6729 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3258 u128 128),Z7407,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z657,(R Z5241 u50 50),Z657,Z657⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6016,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z6827 u116 116),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3550,(R Z7641 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,(R Z4018 u76 76),Z35,Z35⟩,⟨(R u84 Z891 84),Z5562,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),Z6324,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),(R Z7007 u116 116),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4590 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5699,Z1079,Z1079⟩,⟨(R Z1868 u116 116),(R u58 Z6577 58),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2878,Z7231,Z2878,Z2878⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4890 u50 50) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5836,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u104 Z2071 104),Z6751,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3352,Z7461,Z3352,Z3352⟩⟩,⟨⟨(R Z702 u110 110),Z5304,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1530 126),(R Z6064 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2412,Z6852,Z2412,Z2412⟩,⟨Z3635,(R (R Z7695 u28 28) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4236,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5593,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1751,Z6380,Z1751,Z1751⟩,⟨Z2771,Z7055,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4686 u50 50) u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,(R Z5752 u60 60),Z1126,Z1126⟩,⟨Z1905,Z6640,Z1905,Z1905⟩,⟨(R u121 Z2960 121),Z7274,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z557,Z4983,Z557,Z557⟩,⟨(R Z1337 u122 122),(R Z5866 u60 60),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2128 121),Z6775,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z7510 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5363 u26 26) u42 42),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1578 u27 27),(R Z6132 u28 28),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2449 u107 107),(R Z6879 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3735,(R Z7748 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4376,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),Z5631,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1773,Z6452,Z1773,Z1773⟩,⟨Z2830,(R Z7116 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4745 u50 50) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5779 u42 42),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,(R u58 Z6705 58),Z1957,Z1957⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7325,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z629,(R (R Z5045 u50 50) u60 60),Z629,Z629⟩,⟨(R u91 Z1390 91),(R u58 Z5942 58),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2249,Z6799,Z2249,Z2249⟩,⟨Z3488,Z7577,Z3488,Z3488⟩⟩,⟨⟨Z776,(R (R (R Z5406 u26 26) u50 50) u60 60),Z776,Z776⟩,⟨(R u91 Z1598 91),Z6212,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2535 121),(R Z6922 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3806,(R Z7780 u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R Z7840 u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5534,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1657 u128 128),Z6292,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2623,Z6978,Z2623,Z2623⟩⟩,⟨⟨Z288,Z4484,Z288,Z288⟩,⟨Z1058,(R Z5673 u107 107),Z1058,Z1058⟩,⟨Z1833,Z6524,Z1833,Z1833⟩,⟨Z2863,(R Z7170 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z436,(R (R Z4869 u76 76) u107 107),Z436,Z436⟩,⟨(R u84 Z1213 84),(R Z5817 u50 50),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2022 71),Z6735,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3263,Z7427,Z3263,Z3263⟩⟩,⟨⟨Z679,(R Z5266 u60 60),Z679,Z679⟩,⟨Z1476,Z6028,Z1476,Z1476⟩,⟨Z2334,Z6832,Z2334,Z2334⟩,⟨Z3596,(R Z7648 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4044 u60 60) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,Z5571,Z899,Z899⟩,⟨Z1712,(R u58 Z6337 58),Z1712,Z1712⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z7020 u116 116),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4616 u60 60) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5704,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1876,(R Z6596 u116 116),Z1876,Z1876⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7249 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4899 u60 60) u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5852 u60 60),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u104 Z2075 104),Z6755,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3359,Z7470,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),(R Z5308 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),Z6080,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2418,Z6860,Z2418,Z2418⟩,⟨Z3647,(R Z7710 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4266 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u27 27),(R Z5602 u50 50),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1755,Z6404,Z1755,Z1755⟩,⟨(R u126 Z2807 126),Z7064,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4699,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5759 u42 42) u60 60) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1919,(R u58 Z6649 58),Z1919,Z1919⟩,⟨(R (R u121 Z2964 121) u122 122),Z7287,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z599,Z4990,Z599,Z599⟩,⟨(R u91 Z1368 91),Z5870,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2177,Z6782,Z2177,Z2177⟩,⟨Z3430,Z7521,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5375 u26 26) u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1583,Z6160,Z1583,Z1583⟩,⟨(R Z2453 u107 107),Z6888,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3754,(R Z7753 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4407,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5641 u50 50) u60 60),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1790,Z6468,Z1790,Z1790⟩,⟨Z2839,(R Z7126 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4797 u26 26) u60 60) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5783 u42 42),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u110 110),Z6713,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),Z7342,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z637,(R Z5052 u60 60),Z637,Z637⟩,⟨(R u91 Z1421 91),Z5964,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2280,Z6806,Z2280,Z2280⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z782,(R (R Z5413 u26 26) u60 60),Z782,Z782⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6232,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6928,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3823,Z7799,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40785 ok40785)
