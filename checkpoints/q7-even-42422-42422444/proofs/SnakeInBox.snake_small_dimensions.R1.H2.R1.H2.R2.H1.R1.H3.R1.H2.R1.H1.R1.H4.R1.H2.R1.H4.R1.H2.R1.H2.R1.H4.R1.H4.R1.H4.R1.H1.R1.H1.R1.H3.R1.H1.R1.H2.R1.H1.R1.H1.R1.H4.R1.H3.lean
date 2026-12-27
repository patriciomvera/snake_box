import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s41125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 882806692772347936) (lf 57349)) (node (lf 88521223348365) (lf 136348502523990) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 8412616123096857378880) (lf 12953526453) (lf 12953526453)) (node (lf 5839167571) (lf 6124994647185017716744) (lf 5839167571) (lf 5839167571))) (node (node (lf 9740205138888510980100) (lf 3244337) (lf 7453277332776530870314) (lf 9740205138888510980100)) (node (lf 10773348927598900822020) (lf 1035913683047989276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6644342851) (lf 1080976068271849548) (lf 6644342851) (lf 6644342851)) (node (lf 1576312102422495310) (lf 7305793433487435923464) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 7674755370644922777670) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 7822239241346715402292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 927851487757353094) (lf 1103492968507588616) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2040039) (lf 7305766414088694906892) (lf 2040039) (lf 2040039))) (node (node (lf 10256777031044682629126) (lf 1116994971498381370) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607917) (lf 7527172402059630149686) (lf 132504104607917) (lf 132504104607917)) (node (lf 42336231399437) (lf 1103512761730449446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7453223278585886048278) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1204357) (lf 3260685) (lf 7453232293481722200100) (lf 1204357)) (node (lf 6375858207) (lf 1117019160485757030) (lf 6375858207) (lf 6375858207)) (node (lf 32438948806682) (lf 1116998268757917760) (lf 32438948806682) (lf 32438948806682)) (node (lf 48384216547396) (lf 6125039683181291503624) (lf 48384216547396) (lf 48384216547396))) (node (node (lf 1155085) (lf 3293511) (lf 936849889374634032) (lf 1155085)) (node (lf 30239724199971) (lf 7822230229749414133804) (lf 30239724199971) (lf 30239724199971)) (node (lf 55530236715075) (lf 8486529211176512684116) (lf 55530236715075) (lf 55530236715075)) (node (lf 6913024067) (lf 5534689831825006821388) (lf 6913024067) (lf 6913024067))) (node (node (lf 14026940553) (lf 1026915279751708683) (lf 14026940553) (lf 14026940553)) (node (lf 130303739125925) (lf 7822320306140008218676) (lf 130303739125925) (lf 130303739125925)) (node (lf 396360752573218824) (lf 1103472078591655956) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 60480320978986) (lf 7674521155976508391444) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10805747849) (lf 954873081494143048) (lf 10805747849) (lf 10805747849)) (node (lf 12550856883) (lf 8634031089679745056822) (lf 12550856883) (lf 12550856883)) (node (lf 1062963875027697860) (lf 134703731900490) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974899) (lf 7305793441184017317910) (lf 974899) (lf 974899)))) (node (node (node (lf 1409359877) (lf 3211543) (lf 7969885242734605287460) (lf 1409359877)) (node (lf 12953329823) (lf 9150359765465805717532) (lf 12953329823) (lf 12953329823)) (node (lf 11732417495893935505438) (lf 9150503904843137646664) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232641372183) (lf 6272640657369000624136) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 7526974222789667537028) (lf 3342681) (lf 7969930285327948841008) (lf 7526974222789667537028)) (node (lf 12416508041) (lf 7822284272944942678060) (lf 12416508041) (lf 12416508041)) (node (lf 117111747289283) (lf 1080990361923141718) (lf 117111747289283) (lf 117111747289283)) (node (lf 55531914428452) (lf 828744804203675660) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 14161191059) (lf 981883680853491723) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 8412670159695316156468) (lf 7449468971) (lf 7449468971)) (node (lf 13490495625) (lf 134702523695130) (lf 13490495625) (lf 13490495625)) (node (lf 15906726093) (lf 7453232284685629177876) (lf 15906726093) (lf 15906726093))) (node (node (lf 32437673631771) (lf 1026932871938015243) (lf 32437673631771) (lf 32437673631771)) (node (lf 1499191) (lf 7822284280641524072506) (lf 1499191) (lf 1499191)) (node (lf 14027448523) (lf 134703462727750) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 7305658335394219212826) (lf 2040053) (lf 2040053)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 101166210596902) (lf 11074183301)) (node (lf 2886000675) (lf 8633913981795782049820) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 8634058121173113978952) (lf 35738356162593) (lf 35738356162593)) (node (lf 1777865) (lf 7231916385199915925512) (lf 1777865) (lf 1777865))) (node (node (lf 1187979) (lf 100064618266635) (lf 111063023206474) (lf 1187979)) (node (lf 58826892337187) (lf 8634031084182186917932) (lf 58826892337187) (lf 58826892337187)) (node (lf 1630279) (lf 9150639029324633423974) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 828753600296828940) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295408787) (lf 981884783653765174) (lf 14295408787) (lf 14295408787)) (node (lf 62126769446959) (lf 8634103146174271488052) (lf 62126769446959) (lf 62126769446959)) (node (lf 129206509478091) (lf 134702523777060) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143666995246) (lf 7674737328758622568468) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6862900449933387776138) (lf 1053958870097805396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322647) (lf 1035930175722405946) (lf 135802505322647) (lf 135802505322647)) (node (lf 114912858317001) (lf 7453115184498247565320) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 7969903251635556663322) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548869) (lf 3293443) (lf 101165807943712) (lf 548869)) (node (lf 86321998758028) (lf 1080983766396960858) (lf 86321998758028) (lf 86321998758028)) (node (lf 16711622837) (lf 9150485886046581620800) (lf 16711622837) (lf 16711622837)) (node (lf 6107586627) (lf 7305586267904576503816) (lf 6107586627) (lf 6107586627))) (node (node (lf 1187977) (lf 3211583) (lf 972878685991010346) (lf 1187977)) (node (lf 125905692565667) (lf 8634058096983858167836) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 9150621000632472748108) (lf 13624713411) (lf 13624713411)) (node (lf 12913148743045081579550) (lf 882780300064096264) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 2214731785) (lf 819749699509993516) (lf 972891875030270032) (lf 2214731785)) (node (lf 1417261) (lf 7379535397975390371892) (lf 1417261) (lf 1417261)) (node (lf 1035941177349128326) (lf 1103512759717183496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974501) (lf 7453376395475658784780) (lf 1974501) (lf 1974501))) (node (node (lf 12282224791) (lf 954868679756480519) (lf 12282224791) (lf 12282224791)) (node (lf 16174686353) (lf 8412616117599299239990) (lf 16174686353) (lf 16174686353)) (node (lf 43985633099788) (lf 1103500667370799146) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129789599792) (lf 7453232285785140805654) (lf 62129789599792) (lf 62129789599792)))) (node (node (node (lf 1204359) (lf 3211535) (lf 7305703376888051138596) (lf 1204359)) (node (lf 10671579287) (lf 1117021359509012586) (lf 10671579287) (lf 10671579287)) (node (lf 102816351084699) (lf 8634103152771341254720) (lf 102816351084699) (lf 102816351084699)) (node (lf 117112149942421) (lf 7231844327605877866504) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 81000833945388945089052676) (lf 3244363) (lf 7453340386469849055280) (lf 81000833945388945089052676)) (node (lf 10847144912193109417990) (lf 9150395803058917769260) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734412161093) (lf 8634112170965712289876) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772459235) (lf 6124985642184786214924) (lf 15772459235) (lf 15772459235))) (node (node (lf 7674638256168252833928) (lf 1053936880133685292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 8486403092794760036404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 110514274869385) (lf 1103490770289606676) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407546245291) (lf 828750302298767380) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14564139157) (lf 1026930672914726923) (lf 14564139157) (lf 14564139157)) (node (lf 12550824083) (lf 1053942375477067830) (lf 12550824083) (lf 12550824083)) (node (lf 1062963875027648652) (lf 134706147819630) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 64877763379250) (lf 7453376400973216923670) (lf 64877763379250) (lf 64877763379250)))) (node (node (node (lf 2483134469) (lf 3326231) (lf 828755801064947750) (lf 2483134469)) (node (lf 12953329821) (lf 8486313007608072929308) (lf 12953329821) (lf 12953329821)) (node (lf 12953575611) (lf 8486457146985404858440) (lf 12953575611) (lf 12953575611)) (node (lf 66526426882121) (lf 7231871349203642138632) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 139275) (lf 3277151) (lf 891820490707484740) (lf 139275)) (node (lf 11879620745) (lf 900814489246040108) (lf 11879620745) (lf 11879620745)) (node (lf 125908377215173) (lf 1117024657037197398) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 7674521151578461880332) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013756563) (lf 1080962874132037643) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 9150539922645040398388) (lf 11879702699) (lf 11879702699)) (node (lf 14564270217) (lf 1103512760925143066) (lf 14564270217) (lf 14564270217)) (node (lf 16175177901) (lf 7305703368091958116372) (lf 16175177901) (lf 16175177901))) (node (node (lf 50031738707987) (lf 1117004865827602439) (lf 50031738707987) (lf 50031738707987)) (node (lf 65424633159703) (lf 900822185827434554) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040714443) (lf 1103512764549021776) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 7453250302382673575962) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3211559) (lf 7305793449980110340134) (lf 1105927)) (node (lf 11476983971) (lf 900805693153017884) (lf 11476983971) (lf 11476983971)) (node (lf 4362469408) (lf 8634103157169387765832) (lf 4362469408) (lf 4362469408)) (node (lf 52232909840411) (lf 855785093397463048) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1695889) (lf 116557292929035) (lf 1071971072872398928) (lf 1695889)) (node (lf 90068884532267570048622602) (lf 1026915279752052780) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 56630151028807) (lf 1103463281693196296) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 7305676342096147333132) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12147990677) (lf 1116992771199516683) (lf 12147990677) (lf 12147990677)) (node (lf 11216124835161333678096) (lf 8855473082258443518004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 120410416439491) (lf 1103496268921569316) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503516619794991923246) (lf 7969903248337021779988) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1286173) (lf 1117009263874179079) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 8634058113476532584506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16174948559) (lf 5534689829625983565832) (lf 16174948559) (lf 16174948559)) (node (lf 991320) (lf 7453223284083444187168) (lf 991320) (lf 991320))))) (node (node (node (node (lf 286731) (lf 3211529) (lf 7674728328156437577760) (lf 286731)) (node (lf 2214846487) (lf 1053967664244621323) (lf 2214846487) (lf 2214846487)) (node (lf 16711688377) (lf 8043735284817523802176) (lf 16711688377) (lf 16711688377)) (node (lf 14295916691) (lf 675614717204676616) (lf 14295916691) (lf 14295916691))) (node (node (lf 106507) (lf 3195205) (lf 7674737340853250474026) (lf 106507)) (node (lf 15369347237) (lf 8855464061865049227292) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 1026937269984608340) (lf 14161600707) (lf 14161600707)) (node (lf 1769632) (lf 891787499318853640) (lf 1769632) (lf 1769632))) (node (node (lf 5436088337) (lf 954857684640038919) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 7379562419573154644020) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 1103472078054785036) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040049) (lf 7969903243938975268876) (lf 2040049) (lf 2040049))) (node (node (lf 12416376981) (lf 981890280943468608) (lf 12416376981) (lf 12416376981)) (node (lf 3691421747) (lf 9150485880549023481910) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323595) (lf 1103492971191943216) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194289) (lf 7453277321781414592534) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1335435) (lf 3326223) (lf 909828290805055524) (lf 1335435)) (node (lf 35736342749213) (lf 1117024657037197323) (lf 35736342749213) (lf 35736342749213)) (node (lf 102816283967642) (lf 9150666030031676768320) (lf 102816283967642) (lf 102816283967642)) (node (lf 9002984002601856041108) (lf 720650713478463496) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 86321394720901) (lf 3211601) (lf 7969876242132420296752) (lf 86321394720901)) (node (lf 12282355879) (lf 819749695953223724) (lf 12282355879) (lf 12282355879)) (node (lf 55530505150469) (lf 1035947767908483158) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363))) (node (node (lf 3422724115) (lf 1116987274916986924) (lf 3422724115) (lf 3422724115)) (node (lf 1062946280693858444) (lf 7822338320538517733428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564270279) (lf 134702523662358) (lf 14564270279) (lf 14564270279)) (node (lf 131407411765419) (lf 6272631656766815633428) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14564139145) (lf 1053952273028038728) (lf 14564139145) (lf 14564139145)) (node (lf 29140413874196) (lf 8634058111277509328950) (lf 29140413874196) (lf 29140413874196)) (node (lf 6376005711) (lf 1103492972534120516) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 7674755344256643710998) (lf 2007219) (lf 2007219)))) (node (node (node (lf 4630814725) (lf 3277083) (lf 7453277330577507614758) (lf 4630814725)) (node (lf 12953329821) (lf 7379517370382741323804) (lf 12953329821) (lf 12953329821)) (node (lf 105015911309487) (lf 981894675970048072) (lf 105015911309487) (lf 105015911309487)) (node (lf 1549304248486510664) (lf 6494019600652427411464) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 647185) (lf 3244399) (lf 107764488323140) (lf 647185)) (node (lf 1351817) (lf 8633977040986658373676) (lf 1351817) (lf 1351817)) (node (lf 125907840311429) (lf 9150612001129799385178) (lf 125907840311429) (lf 125907840311429)) (node (lf 65428391780423) (lf 7231817308207136849932) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 29139004465157) (lf 1116991671687872523) (lf 29139004465157) (lf 29139004465157)) (node (lf 11745452199) (lf 1053941275965440052) (lf 11745452199) (lf 11745452199)) (node (lf 58829174300739) (lf 134702523744288) (lf 58829174300739) (lf 58829174300739)) (node (lf 8855504637150434525356) (lf 891813891221798932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421711769747) (lf 116557292945492) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957911) (lf 8633977048683239768122) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843434569) (lf 5903588682303826657288) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798679) (lf 909828290133966874) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 581639) (lf 3326247) (lf 882796792738512934) (lf 581639)) (node (lf 1351717) (lf 8412634117704157593628) (lf 1351717) (lf 1351717)) (node (lf 869299194036617376) (lf 8855473093253559795784) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 120410684874907) (lf 936849886690279432) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1302663) (lf 136348502523915) (lf 7674755366246876266558) (lf 1302663)) (node (lf 102815948431523) (lf 8634058105779951190060) (lf 102815948431523) (lf 102815948431523)) (node (lf 56630687883331) (lf 1103472077786349576) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 7453277316283856453644) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14295670933) (lf 102263641784378) (lf 14295670933) (lf 14295670933)) (node (lf 132503030849709) (lf 7379535399074901999670) (lf 132503030849709) (lf 132503030849709)) (node (lf 8043708269824413548682) (lf 1103478676869480486) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 936830092662407188) (lf 16175194319) (lf 16175194319))) (node (node (lf 18143888187405) (lf 125353386082390) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 9150611983537613340730) (lf 12416639157) (lf 12416639157)) (node (lf 16174948557) (lf 7231790284410349322248) (lf 16174948557) (lf 16174948557)) (node (lf 1999084) (lf 7453232291282698944544) (lf 1999084) (lf 1999084))))) (node (node (node (node (lf 548899) (lf 3326217) (lf 7674755349754201849888) (lf 548899)) (node (lf 4228112411) (lf 1117018059967332363) (lf 4228112411) (lf 4228112411)) (node (lf 32439015923739) (lf 9150539929242110165056) (lf 32439015923739) (lf 32439015923739)) (node (lf 1744981) (lf 7453178234893030866952) (lf 1744981) (lf 1744981))) (node (node (lf 1155211) (lf 3162439) (lf 8781559999676346351658) (lf 1155211)) (node (lf 125906229502117) (lf 9150620974244193681436) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1117009263874195540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 8781559980984648679432) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879456909) (lf 94567060389932) (lf 11879456909) (lf 11879456909)) (node (lf 26391299260428) (lf 8486367063997741006900) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933703852101) (lf 1103490769752735756) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 6493929535256949604372) (lf 1925227) (lf 1925227))) (node (node (lf 14563942551) (lf 1116998268757737483) (lf 14563942551) (lf 14563942551)) (node (lf 12282405043) (lf 954863182332723254) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 1103512762401538096) (lf 130306155323589) (lf 130306155323589)) (node (lf 16174948529) (lf 909828289865531414) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1597603) (lf 3277077) (lf 7453367401470543560740) (lf 1597603)) (node (lf 1297071879269629968) (lf 7822194192156302082076) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356244527) (lf 8412634141893413404744) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232775720983) (lf 7010501413119470108680) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 95118293049477) (lf 3342673) (lf 7969885249331675054128) (lf 95118293049477)) (node (lf 12416508069) (lf 9150404810258172526636) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943859833552900) (lf 1053967664244621398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8634112179769926238370) (lf 7674512144379207122956) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5570224147) (lf 954862086109429812) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 8633995059783214399540) (lf 4228259887) (lf 4228259887)) (node (lf 14027399365) (lf 1103469879971020826) (lf 14027399365) (lf 14027399365)) (node (lf 1062978719843958954) (lf 7674584206371291693076) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 972878684649324680) (lf 1117002666804314123) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1098979476296319124) (lf 9150620988537844842550) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7449731147) (lf 1103512763743715396) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 7453205266386399789082) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13221568645) (lf 3211553) (lf 891813892429758502) (lf 13221568645)) (node (lf 12953329809) (lf 8412535038512355262492) (lf 12953329809) (lf 12953329809)) (node (lf 12819292335) (lf 1080973869248593992) (lf 12819292335) (lf 12819292335)) (node (lf 1777877) (lf 7453250292487068925960) (lf 1777877) (lf 1777877))) (node (node (lf 385055) (lf 3342703) (lf 108863999950918) (lf 385055)) (node (lf 1515657) (lf 954857684774584364) (lf 1515657) (lf 1515657)) (node (lf 8412634141899923931268) (lf 8855473108646722584676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 531485236082262054) (lf 7305631306099873546252) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 10182981046450943836164) (lf 918834388870463542) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452263) (lf 8634058110177997701172) (lf 16040452263) (lf 16040452263)) (node (lf 99740291233317385855918090) (lf 1103492970118201376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929839) (lf 7305793440084505690132) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 120407060603027) (lf 1026937269984591883) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802102669463) (lf 8634031091878768312378) (lf 135802102669463) (lf 135802102669463)) (node (lf 12396576851988690042896) (lf 6493884492663606050824) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 7453367395972985421850) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1630343) (lf 3260715) (lf 7674755353052736733222) (lf 1630343)) (node (lf 55528894341157) (lf 954848888681562140) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115221553312) (lf 9150666034429723279432) (lf 106115221553312) (lf 106115221553312)) (node (lf 120410617757850) (lf 7231979435594699227144) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1695903) (lf 1035913683047514123) (lf 7969885260326791331908) (lf 1695903)) (node (lf 129204361715875) (lf 9150638997438796218412) (lf 129204361715875) (lf 129204361715875)) (node (lf 98531217821732469624815622) (lf 134702523547656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023753) (lf 891813890684928012) (lf 15504023753) (lf 15504023753))) (node (node (lf 117110136283269) (lf 1053944576715079738) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460909) (lf 7379562420672666271798) (lf 12953460909) (lf 12953460909)) (node (lf 8634058124478159274122) (lf 1103492970520854566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 7231844335302459260950) (lf 16040943791) (lf 16040943791))) (node (node (lf 17594132365324) (lf 128652189450326) (lf 17594132365324) (lf 17594132365324)) (node (lf 136902151184567) (lf 7527172407557188288576) (lf 136902151184567) (lf 136902151184567)) (node (lf 14027399313) (lf 7969660047360073564168) (lf 14027399313) (lf 14027399313)) (node (lf 2015422) (lf 7231916398394055458848) (lf 2015422) (lf 2015422)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 891813892027105312) (lf 90117)) (node (lf 720662262378037388) (lf 136347495612427) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526453) (lf 8486403099391829803072) (lf 12953526453) (lf 12953526453)) (node (lf 6107603027) (lf 6493929528659879837704) (lf 6107603027) (lf 6107603027))) (node (node (lf 1188989884648439812) (lf 3260721) (lf 882806693443436586) (lf 1188989884648439812)) (node (lf 11611185315) (lf 1080949679992782876) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 1117004865827684428) (lf 5033746499) (lf 5033746499)) (node (lf 12913148743045081579550) (lf 7453367386077380771848) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 2214731789) (lf 810742499986800684) (lf 7969930297422576746566) (lf 2214731789)) (node (lf 8633913991695816810634) (lf 819754093999734836) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8486430125394151096454) (lf 1103496267042521096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892553) (lf 7453340366678639755276) (lf 1892553) (lf 1892553))) (node (node (lf 10256777044239291965446) (lf 900825487650652224) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030833297) (lf 7822320307239519846454) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535388872717) (lf 1103478677137915946) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 7674584207470803320854) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335429) (lf 3293453) (lf 7231889378995314442276) (lf 1335429)) (node (lf 10805829787) (lf 1117019159478976523) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 8412697187890150195264) (lf 105015911276715) (lf 105015911276715)) (node (lf 48384216547348) (lf 6493974564656153624584) (lf 48384216547348) (lf 48384216547348))) (node (node (lf 42333143932933) (lf 3342663) (lf 972878686393663536) (lf 42333143932933)) (node (lf 56628540203047) (lf 8043591158634331406380) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128323) (lf 8634103163766457532500) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024035) (lf 5682263784414951669772) (lf 6913024035) (lf 6913024035))) (node (node (lf 11879587985) (lf 1026915282369413164) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 900818887292551220) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 1103478675661520916) (lf 114912455614661) (lf 114912455614661)) (node (lf 60480320782378) (lf 828747003763834900) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12416458901) (lf 109960223178824) (lf 12416458901) (lf 12416458901)) (node (lf 12282388643) (lf 9150539923744552026166) (lf 12282388643) (lf 12282388643)) (node (lf 936861435992506508) (lf 134704134553680) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 7674728322658879438870) (lf 811091) (lf 811091)))) (node (node (node (lf 2483101701) (lf 3227927) (lf 7674755351953225105444) (lf 2483101701)) (node (lf 1319071) (lf 7527082315773431414812) (lf 1319071) (lf 1319071)) (node (lf 11732412989545260630046) (lf 954873077937373256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1777753) (lf 6494001586253917896712) (lf 1777753) (lf 1777753))) (node (node (lf 7527046280383705464964) (lf 3162463) (lf 8781623053369664536624) (lf 7527046280383705464964)) (node (lf 1515687) (lf 9150449846254446313516) (lf 1515687) (lf 1515687)) (node (lf 125907840311491) (lf 1117019159478976598) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778552356) (lf 7231799293808627335180) (lf 6778552356) (lf 6778552356))) (node (node (lf 10403111059) (lf 1026919680147488820) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 8486457135990288580660) (lf 4228243495) (lf 4228243495)) (node (lf 14564335817) (lf 1103489671180615706) (lf 14564335817) (lf 14564335817)) (node (lf 15906726061) (lf 7674593213570546450452) (lf 15906726061) (lf 15906726061))) (node (node (lf 50031738724379) (lf 1035940071326973963) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 9150449853951027707962) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448519) (lf 1103500669518282826) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 7453232287984164061210) (lf 2007269) (lf 2007269)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 1071957877524906022) (lf 13221666949)) (node (lf 11476967587) (lf 9150422815860589019164) (lf 11476967587) (lf 11476967587)) (node (lf 4362584112) (lf 8855419050058031251528) (lf 4362584112) (lf 4362584112)) (node (lf 2040025) (lf 7305703361494888349704) (lf 2040025) (lf 2040025))) (node (node (lf 1187975) (lf 105562176487435) (lf 1071967774337515594) (lf 1187975)) (node (lf 58827831877675) (lf 8855392013067104190508) (lf 58827831877675) (lf 58827831877675)) (node (lf 43435608825923) (lf 9150666050922397696102) (lf 43435608825923) (lf 43435608825923)) (node (lf 16040911015) (lf 7305658327697637818380) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 1053942377691824182) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 8855464075059188760628) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410282221763) (lf 1103489671851704356) (lf 120410282221763) (lf 120410282221763)) (node (lf 110620845065368920025317422) (lf 7969885233938512265236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8043492070650799079562) (lf 1053958868151468043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 1053944574500323386) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027448525) (lf 7674476113383164837896) (lf 14027448525) (lf 14027448525)) (node (lf 8121139288) (lf 909811793433018394) (lf 8121139288) (lf 8121139288))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 7305766425083811184672) (lf 155655)) (node (lf 87971467526284) (lf 1117012562409111563) (lf 87971467526284) (lf 87971467526284)) (node (lf 16711622837) (lf 7822338327135587500096) (lf 16711622837) (lf 16711622837)) (node (lf 6107586579) (lf 7453160220494521352200) (lf 6107586579) (lf 6107586579))) (node (node (lf 13490069641) (lf 3244351) (lf 7453340383171314171946) (lf 13490069641)) (node (lf 125906229436579) (lf 9150566931048665137180) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 9150639015030982262860) (lf 14161584323) (lf 14161584323)) (node (lf 14564335777) (lf 7453376393276635529224) (lf 14564335777) (lf 14564335777))) (node (node (lf 3288473609) (lf 900814492534374444) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 8412553066105004310580) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 1103463281961631756) (lf 1646665) (lf 1646665)) (node (lf 2040037) (lf 7674737324360576057356) (lf 2040037) (lf 2040037))) (node (node (lf 819742003734659206) (lf 954868683179196480) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132504104607889) (lf 8486403093894271664182) (lf 132504104607889) (lf 132504104607889)) (node (lf 42336164282380) (lf 134702523875376) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129789599792) (lf 7674593214670058078230) (lf 62129789599792) (lf 62129789599792)))) (node (node (node (lf 1335431) (lf 3244303) (lf 7453277329477995986980) (lf 1335431)) (node (lf 12819095707) (lf 1117021358502264843) (lf 12819095707) (lf 12819095707)) (node (lf 104466155454634) (lf 9150611986836148224064) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311307415701) (lf 7305631303900850290696) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 81000834017446539126980612) (lf 3260747) (lf 7305793455477668479024) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 7379517379178834346028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505183301) (lf 9150621005030519259220) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 6272559594774731063308) (lf 15369789635) (lf 15369789635))) (node (node (lf 1204243) (lf 1080958476085461003) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 8633977045384704884788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311039013063) (lf 1103492969312894996) (lf 119311039013063) (lf 119311039013063)) (node (lf 130307900137643) (lf 7305631310497920057364) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12416458889) (lf 1026930675532202056) (lf 12416458889) (lf 12416458889)) (node (lf 1482805) (lf 1080963973643943990) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 1103489673596534846) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 7674737329858134196246) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630618117) (lf 3162395) (lf 7453250308979743342630) (lf 4630618117)) (node (lf 1319069) (lf 8633886960198017777692) (lf 1319069) (lf 1319069)) (node (lf 12953575607) (lf 8634031099575349706824) (lf 12953575607) (lf 12953575607)) (node (lf 66526426865737) (lf 7305658325498614562824) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 139271) (lf 3318163) (lf 909834889216999492) (lf 139271)) (node (lf 1450149) (lf 8043681230626878980140) (lf 1450149) (lf 1450149)) (node (lf 117111478853765) (lf 8486529214475047567450) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074083391570215076) (lf 5903651734897633214476) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161240211) (lf 1080962875944468532) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 981883680853770292) (lf 11879702695) (lf 11879702695)) (node (lf 7969930299079227113608) (lf 1103472079396962336) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676941) (lf 7453277320681902964756) (lf 15906676941) (lf 15906676941))) (node (node (lf 85231410240267290920763402) (lf 1117004866834595916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531458844581576742) (lf 8043681238323460374586) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 16040714439) (lf 1103512765085892696) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 7305703371390492999706) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 73735) (lf 3227943) (lf 7453367402570055188518) (lf 73735)) (node (lf 12013887651) (lf 8412616103305648078876) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 8855464086054305038408) (lf 106115691389105) (lf 106115691389105)) (node (lf 50033349713947) (lf 882806691161735176) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1302667) (lf 9328836615) (lf 7453367415764194721854) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 1080958476085805100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630687899719) (lf 1103464381204840456) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 7453250294686092181516) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14295474325) (lf 1116992772475125814) (lf 14295474325) (lf 14295474325)) (node (lf 11216124835161333661712) (lf 9150620987438333214772) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 129206509461699) (lf 1103500666968145956) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194347) (lf 909808494898135060) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143888236565) (lf 1117009264881107028) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 9150566947541339553850) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027432137) (lf 6124985639985762959368) (lf 14027432137) (lf 14027432137)) (node (lf 16711884985) (lf 828753601639006240) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 548875) (lf 3227913) (lf 882793494203629600) (lf 548875)) (node (lf 4228128799) (lf 1080989262411497483) (lf 4228128799) (lf 4228128799)) (node (lf 2039993) (lf 8412670166292385923136) (lf 2039993) (lf 2039993)) (node (lf 14698569923) (lf 828747002958528520) (lf 14698569923) (lf 14698569923))) (node (node (lf 221195) (lf 3227973) (lf 7969885246033140170794) (lf 221195)) (node (lf 12148056197) (lf 9150611967044938924060) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 1035944469373567060) (lf 15235342531) (lf 15235342531)) (node (lf 1704096) (lf 7674755336560062316552) (lf 1704096) (lf 1704096))) (node (node (lf 5436219409) (lf 954857688062918700) (lf 5436219409) (lf 5436219409)) (node (lf 26391299309604) (lf 7822284277342989189172) (lf 26391299309604) (lf 26391299309604)) (node (lf 48933703852103) (lf 1103473177566429196) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974473) (lf 5903633724897170210836) (lf 1974473) (lf 1974473))) (node (node (lf 14563860629) (lf 1026926274868150283) (lf 14563860629) (lf 14563860629)) (node (lf 3959857203) (lf 7822338321638029361206) (lf 3959857203) (lf 3959857203)) (node (lf 114912724082829) (lf 1103496269726875696) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191877809) (lf 7674638250666331865110) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597579) (lf 3178773) (lf 936849888569327652) (lf 1597579)) (node (lf 10625612834976808796176) (lf 1117024658312331376) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 855786745484361882) (lf 7822338331533634011208) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1098995421161226388) (lf 6125057697579801018376) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 95118293082253) (lf 3244369) (lf 882802290296651824) (lf 95118293082253)) (node (lf 15503646887) (lf 8043600165833586163756) (lf 15503646887) (lf 15503646887)) (node (lf 97926090784102505085681668) (lf 1080983764853276758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331))) (node (node (lf 5570207763) (lf 900818890580885556) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 918833285802065972) (lf 1433647) (lf 1433647)) (node (lf 119310502125705) (lf 1103489670912180246) (lf 119310502125705) (lf 119310502125705)) (node (lf 1071986469458690250) (lf 6493992585651732906004) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 828750302433935496) (lf 1053952271081603083) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3557064724) (lf 9150566945342316298294) (lf 3557064724) (lf 3557064724)) (node (lf 7449747535) (lf 1103496271069052996) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7969930271034297679894) (lf 2023651) (lf 2023651)))) (node (node (node (lf 9463472261) (lf 3293467) (lf 7674638259462424887334) (lf 9463472261)) (node (lf 12953329809) (lf 7527091322972686172188) (lf 12953329809) (lf 12953329809)) (node (lf 12819325111) (lf 1026930672914841672) (lf 12819325111) (lf 12819325111)) (node (lf 1549304248486494280) (lf 828755799051681800) (lf 1549304248486494280) (lf 1549304248486494280))) (node (node (lf 253963) (lf 3260783) (lf 909835988728627270) (lf 253963)) (node (lf 12416589961) (lf 8855337969871575646252) (lf 12416589961) (lf 12416589961)) (node (lf 125908377182341) (lf 9150621008329054142554) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 7305604284502109274124) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801187861) (lf 1116991672963498036) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 1080962874132316212) (lf 12819226795) (lf 12819226795)) (node (lf 58829979639883) (lf 1103486373048336416) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 909828289731313684) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 116554004594699) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 8855337977568157040698) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843418185) (lf 6051162634893771505672) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 936849887898239002) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1122439) (lf 3162411) (lf 7453376409769309945894) (lf 1122439)) (node (lf 55528357404707) (lf 8486421093999130017820) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115624272048) (lf 9150620998433449492552) (lf 106115624272048) (lf 106115624272048)) (node (lf 14698561738) (lf 972878683709308936) (lf 14698561738) (lf 14698561738))) (node (node (lf 1433735) (lf 819740903416971292) (lf 909831584642318398) (lf 1433735)) (node (lf 129204227498147) (lf 9150566939844758159404) (lf 129204227498147) (lf 129204227498147)) (node (lf 56630687948871) (lf 1103473177297993736) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 7674638245168773726220) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516339626117) (lf 102263910219834) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460911) (lf 7822257256844736544822) (lf 12953460911) (lf 12953460911)) (node (lf 8634004080183119200394) (lf 134702523793446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 972858889681436692) (lf 16175194287) (lf 16175194287))) (node (node (lf 17594132414484) (lf 125353654517846) (lf 17594132414484) (lf 17594132414484)) (node (lf 12416639157) (lf 9150620990736868098106) (lf 12416639157) (lf 12416639157)) (node (lf 14027432081) (lf 7305577260705321746440) (lf 14027432081) (lf 14027432081)) (node (lf 16577847487) (lf 7305676353091263610912) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 909815091967901728) (lf 77978150488493595035746308)) (node (lf 6375596059) (lf 1117018061242564708) (lf 6375596059) (lf 6375596059)) (node (lf 34088820293674) (lf 981890277923536960) (lf 34088820293674) (lf 34088820293674)) (node (lf 48933972369429) (lf 7674539163777948139528) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 1269899) (lf 3211591) (lf 882806693846089776) (lf 1269899)) (node (lf 125905692565637) (lf 9150638988642703196188) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 8412697198885266473044) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 7969930263337716285448) (lf 7181475939) (lf 7181475939))) (node (node (lf 14026940557) (lf 94567328825388) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292645) (lf 8633941016587685855284) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 1103492968776024076) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801099) (lf 7231799298206673846292) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12416376969) (lf 1116998270033264704) (lf 12416376969) (lf 12416376969)) (node (lf 12550840499) (lf 8043735279319965663286) (lf 12550840499) (lf 12550840499)) (node (lf 114912724033677) (lf 134702926594110) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367919390896) (lf 936849887629803542) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 1297071879269613584) (lf 8412490002516081475612) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 35738356211759) (lf 8486421118188385828936) (lf 35738356211759) (lf 35738356211759)) (node (lf 48934106488855) (lf 7231862342004387381256) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 112711552835717) (lf 3178841) (lf 7674755358550294872112) (lf 112711552835717)) (node (lf 1368229) (lf 7379535393577343860780) (lf 1368229) (lf 1368229)) (node (lf 97926681115943860034904068) (lf 1080989262411497558) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 954862082686615563) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 9150503893848021368884) (lf 7449485359) (lf 7449485359)) (node (lf 114912455598217) (lf 1103472078994309146) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071985919098699946) (lf 6494001592850987663380) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 972878685320429704) (lf 1117002668079775816) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9002839869819446395028) (lf 9150639002936354357302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6375989319) (lf 1103492972668338246) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 7305649328194964455450) (lf 1859763) (lf 1859763)))) (node (node (node (lf 10000375941) (lf 3244321) (lf 909828290939273254) (lf 10000375941)) (node (lf 1335331) (lf 8486322014807327686684) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 1117002666804428872) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 7674611221371986198536) (lf 14564368585) (lf 14564368585))) (node (node (lf 647199) (lf 3252619) (lf 1071965575314260038) (lf 647199)) (node (lf 828759099600830600) (lf 8043735273822407524396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670170696942895236) (lf 9150621013826612281444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911075) (lf 7453205258689818394636) (lf 16040911075) (lf 16040911075))) (node (node (lf 10182981059645083369476) (lf 954863185889493046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16040583343) (lf 8855419039062914973748) (lf 16040583343) (lf 16040583343)) (node (lf 99740291233317385788735498) (lf 1103512761327796256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 7453367392674450538516) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120409073885339) (lf 1026937272601968724) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841255) (lf 8855392020763685584954) (lf 105015642841255) (lf 105015642841255)) (node (lf 101553901283135817486237712) (lf 828739306377019400) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023655) (lf 7453376403172240179226) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1122313) (lf 3309867) (lf 7969903258232626429990) (lf 1122313)) (node (lf 55528894275589) (lf 8412670146501176623132) (lf 55528894275589) (lf 55528894275589)) (node (lf 1597507) (lf 954875276960628812) (lf 1597507) (lf 1597507)) (node (lf 120410617757850) (lf 7305766411889671651336) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1695919) (lf 1116978477548142599) (lf 891820484667686980) (lf 1695919)) (node (lf 129205167055019) (lf 9150666019036560490540) (lf 129205167055019) (lf 129205167055019)) (node (lf 98531217821735768226848774) (lf 1103486371437723656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892581) (lf 909828289194442764) (lf 1892581) (lf 1892581))) (node (node (lf 7822230220957683957892) (lf 1116994970222804999) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686289) (lf 7822284278442500816950) (lf 11879686289) (lf 11879686289)) (node (lf 1679437) (lf 1103496269055787046) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7305631311597431685142) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521223397525) (lf 131950455947350) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515703) (lf 7822320312737077985344) (lf 1515703) (lf 1515703)) (node (lf 16174948497) (lf 666607517949919240) (lf 16174948497) (lf 16174948497)) (node (lf 1949886) (lf 7305703374689027883040) (lf 1949886) (lf 1949886)))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 909828290536620064) (lf 155653)) (node (lf 87971467575444) (lf 136348770959446) (lf 87971467575444) (lf 87971467575444)) (node (lf 136902151184565) (lf 8633977051981774651456) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107619411) (lf 828744803935240200) (lf 6107619411) (lf 6107619411))) (node (node (lf 1188989885118226438) (lf 3309873) (lf 891813892698193962) (lf 1188989885118226438)) (node (lf 12148056227) (lf 1116978477548617756) (lf 12148056227) (lf 12148056227)) (node (lf 3615931174303144902723) (lf 9150566957436944203852) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 1576312102422429726) (lf 7674728314962298044424) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 3288473613) (lf 810742494416699403) (lf 936857580453101638) (lf 3288473613)) (node (lf 8633913990596238000266) (lf 8486322028001467220020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035937878814244998) (lf 1103500665089097736) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712081637) (lf 7305793435686459179020) (lf 16712081637) (lf 16712081637))) (node (node (lf 84023517546408279781031942) (lf 900825483422728203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 900819986804178998) (lf 12953460881) (lf 12953460881)) (node (lf 43985633099844) (lf 134702523826218) (lf 43985633099844) (lf 43985633099844)) (node (lf 7584202832) (lf 828753600967917590) (lf 7584202832) (lf 7584202832)))) (node (node (node (lf 1597573) (lf 3326221) (lf 7305676355290286866468) (lf 1597573)) (node (lf 10805829783) (lf 1117019160754192486) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 9150566950839874437184) (lf 105015911276699) (lf 105015911276699)) (node (lf 46734747664404) (lf 828750301493461000) (lf 46734747664404) (lf 46734747664404))) (node (node (lf 42334217805837) (lf 3162443) (lf 101166881685552) (lf 42334217805837)) (node (lf 10846928735012479320070) (lf 8486313016404165951532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505150531) (lf 8855464092651374805076) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181459523) (lf 5903624713299868942348) (lf 7181459523) (lf 7181459523))) (node (node (lf 14027071633) (lf 1035922481624170540) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 8043681235024925491252) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125765) (lf 134702523645972) (lf 119310502125765) (lf 119310502125765)) (node (lf 58830449360938) (lf 7305604288900155785236) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14563942549) (lf 109956934729739) (lf 14563942549) (lf 14563942549)) (node (lf 12282388627) (lf 1026920777310191670) (lf 12282388627) (lf 12282388627)) (node (lf 1062963875027697804) (lf 134704671424600) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 7969876227838769135638) (lf 811059) (lf 811059)))) (node (node (node (lf 4630585349) (lf 3277079) (lf 7969903257133114802212) (lf 4630585349)) (node (lf 12953329823) (lf 7822230220953321111580) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405487) (lf 8043735289215570313288) (lf 106115691405487) (lf 106115691405487)) (node (lf 48934106603593) (lf 828753600028393480) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 7527046286980976582794) (lf 3211615) (lf 891817192172601406) (lf 7527046286980976582794)) (node (lf 1368201) (lf 7527172396562072010796) (lf 1368201) (lf 1368201)) (node (lf 125908377182403) (lf 1080992560946430038) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676933) (lf 7305586270103599759372) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 1026919677798285323) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 8634031088580233429044) (lf 7449468967) (lf 7449468967)) (node (lf 119311039013001) (lf 1103490770692259866) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177957) (lf 6494019607249497178132) (lf 16175177957) (lf 16175177957))) (node (node (lf 32437673615379) (lf 1053954470104891403) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638307581975) (lf 7527172404258653405242) (lf 34638307581975) (lf 34638307581975)) (node (lf 16040730831) (lf 134703731163210) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 6494019610548032061466) (lf 2007253) (lf 2007253)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 7305766428382346068006) (lf 13221798021)) (node (lf 12013838499) (lf 9150449837458353291292) (lf 12013838499) (lf 12013838499)) (node (lf 4362584096) (lf 9150566955237920948296) (lf 4362584096) (lf 4362584096)) (node (lf 16711885001) (lf 7453277314084833198088) (lf 16711885001) (lf 16711885001))) (node (node (lf 1302673) (lf 109960223064075) (lf 972891881070067792) (lf 1302673)) (node (lf 90067113590792198824411146) (lf 9150539918246993887276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56629748359235) (lf 9150666053121420951658) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577781959) (lf 7453232280287582666764) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283283) (lf 1116992771199516679) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 9150611980239078457396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 129206375243971) (lf 1103490771363348516) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143666798638) (lf 891794096388620308) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 8043618172539944263818) (lf 1080980466318344199) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361651925158) (lf 1080966172667199546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595533) (lf 7969624018563054534664) (lf 132505178595533) (lf 132505178595533)) (node (lf 991350) (lf 8781559990880253329434) (lf 991350) (lf 991350))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 7453340377673756033056) (lf 548871)) (node (lf 1302559) (lf 1117012563684425818) (lf 1302559) (lf 1302559)) (node (lf 1581241) (lf 9150503900445091135552) (lf 1581241) (lf 1581241)) (node (lf 14698586323) (lf 7674521149379438624776) (lf 14698586323) (lf 14698586323))) (node (node (lf 1646729) (lf 3350935) (lf 7453367404769078444074) (lf 1646729)) (node (lf 12148121765) (lf 8486529180390187106332) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 9150666036628746534988) (lf 15235326147) (lf 15235326147)) (node (lf 1769680) (lf 7674737322161552801800) (lf 1769680) (lf 1769680))) (node (node (lf 5435957257) (lf 900814492802809900) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 8633913994989921583156) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453701) (lf 1103466580496564236) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876169) (lf 7969885229540465754124) (lf 1876169) (lf 1876169))) (node (node (lf 10805764245) (lf 105562176667712) (lf 10805764245) (lf 10805764245)) (node (lf 8855301943827497320592) (lf 8633977046484216512566) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 43985633050636) (lf 1103489672657010736) (lf 43985633050636) (lf 43985633050636)) (node (lf 7583957040) (lf 7453250300183650320406) (lf 7583957040) (lf 7583957040)))) (node (node (node (lf 1597575) (lf 3260687) (lf 7674638258362913259556) (lf 1597575)) (node (lf 12819095703) (lf 1117021359777448042) (lf 12819095703) (lf 12819095703)) (node (lf 104466155454618) (lf 9150620994035402981440) (lf 104466155454618) (lf 104466155454618)) (node (lf 1098997070630109380) (lf 7453205256490795139080) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 81000834017453136398098442) (lf 3342667) (lf 7453367408067613327408) (lf 81000834017453136398098442)) (node (lf 12282290339) (lf 7527091331768779194412) (lf 12282290339) (lf 12282290339)) (node (lf 55531042054213) (lf 9150639019429028773972) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 6493920523659648335884) (lf 15369789603) (lf 15369789603))) (node (node (lf 1543675923) (lf 1116987274648551468) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 8855337974269622157364) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027399367) (lf 1103472078725873686) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962059) (lf 7453205263087864905748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14563942537) (lf 1035937874518523976) (lf 14563942537) (lf 14563942537)) (node (lf 3557179428) (lf 1116992771199778870) (lf 3557179428) (lf 3557179428)) (node (lf 5436465227) (lf 1103490773108179006) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 7969885235038023893014) (lf 2007267) (lf 2007267)))) (node (node (node (lf 2483200005) (lf 3195163) (lf 828759099599880230) (lf 2483200005)) (node (lf 106113677893777) (lf 9150395794262824747036) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575599) (lf 8855392028460266979400) (lf 12953575599) (lf 12953575599)) (node (lf 1549287205854937160) (lf 7453232278088559411208) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 253969) (lf 3342687) (lf 936856486981271620) (lf 253969)) (node (lf 12416491657) (lf 8412616112101741101100) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 8634103167064992415834) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 6272586616372495335436) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 1116991671687872519) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 1026919677798563892) (lf 12819243183) (lf 12819243183)) (node (lf 1663051) (lf 1103473178908606496) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 7674638249566820237332) (lf 15906676909) (lf 15906676909))) (node (node (lf 85232590831888008332066826) (lf 1117004867103031372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 531458844581576726) (lf 8412616119798322495546) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1071971074416656582) (lf 5460866824533992112136) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121147479) (lf 7453277323980437848090) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 188423) (lf 3260711) (lf 7674728331454972461094) (lf 188423)) (node (lf 15235113123) (lf 9150485866255372320796) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 9150611991234194735176) (lf 106115691389089) (lf 106115691389089)) (node (lf 51683154083914) (lf 891813890416492552) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 1433739) (lf 9060401163) (lf 7453376422963449479230) (lf 1433739)) (node (lf 102816082665643) (lf 1116987273641639980) (lf 102816082665643) (lf 102816082665643)) (node (lf 47834057990211) (lf 1103466580228128776) (lf 47834057990211) (lf 47834057990211)) (node (lf 127008828350631) (lf 828759097855049740) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12147925125) (lf 900822189384204346) (lf 12147925125) (lf 12147925125)) (node (lf 11879702701) (lf 9150639001836842729524) (lf 11879702701) (lf 11879702701)) (node (lf 129207314800843) (lf 134701181026340) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090799) (lf 8781559987581718446100) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143888236557) (lf 1117009263874179083) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 8486529196882861523002) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178579145) (lf 6493920521460625080328) (lf 132505178579145) (lf 132505178579145)) (node (lf 1121531563521802424) (lf 7231871362397781671968) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 286739) (lf 3260681) (lf 7453376406470775062560) (lf 286739)) (node (lf 6375612447) (lf 1080989264223535204) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 8486457142587358347328) (lf 1531963) (lf 1531963)) (node (lf 14698569875) (lf 7231817306008113594376) (lf 14698569875) (lf 14698569875))) (node (node (lf 352267) (lf 3260741) (lf 7674755355251759988778) (lf 352267)) (node (lf 15369412773) (lf 8634112140179386712092) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 1053958868151484500) (lf 14161633475) (lf 14161633475)) (node (lf 14497218720) (lf 7969903241739952013320) (lf 14497218720) (lf 14497218720))) (node (node (lf 9731940489) (lf 954857684640038923) (lf 9731940489) (lf 9731940489)) (node (lf 26391299309580) (lf 864790090273521716) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535120453641) (lf 134702523580428) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040009) (lf 6051207677487115059220) (lf 2040009) (lf 2040009))) (node (node (lf 10805764233) (lf 1035933476472012864) (lf 10805764233) (lf 10805764233)) (node (lf 3557187603) (lf 8412634131997808754742) (lf 3557187603) (lf 3557187603)) (node (lf 112713566560397) (lf 1103500667773452336) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177937) (lf 882806692101259286) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1335443) (lf 3195157) (lf 7305766427282834440228) (lf 1335443)) (node (lf 1297054836638056464) (lf 6715389547731715719196) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1564735) (lf 918844280918343752) (lf 1564735) (lf 1564735)) (node (lf 1098997070629994644) (lf 6272631650169745866760) (lf 1098997070629994644) (lf 1098997070629994644))) (node (node (lf 112710479126669) (lf 3260753) (lf 7453376415266868084784) (lf 112710479126669)) (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681079912863791333380) (lf 1117012562409111638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442819) (lf 7305577262904345001996) (lf 15772442819) (lf 15772442819))) (node (node (lf 1812127763) (lf 900818886352863243) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 8412634130898297126964) (lf 3288719403) (lf 3288719403)) (node (lf 13490512009) (lf 1103490770423824406) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458690218) (lf 7305649324896429572116) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 972865490509791368) (lf 1080973870792310856) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101716973625493) (lf 8486529194683838267446) (lf 101716973625493) (lf 101716973625493)) (node (lf 5302214727) (lf 1103500669115629636) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 828750302701420570) (lf 2023635) (lf 2023635)))) (node (node (node (lf 10000343173) (lf 3326235) (lf 855785095410728998) (lf 10000343173)) (node (lf 1319057) (lf 7822239228152575868956) (lf 1319057) (lf 1319057)) (node (lf 12819325103) (lf 1035937872303800392) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 7231889363602151653384) (lf 14564368585) (lf 14564368585))) (node (node (lf 385035) (lf 3285391) (lf 936857586492899398) (lf 385035)) (node (lf 1515697) (lf 9150485875051465343020) (lf 1515697) (lf 1515697)) (node (lf 8412670172896167502018) (lf 9150639022727563657306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65427854647335) (lf 7453178237092054122508) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 46732801122309) (lf 837769595577647158) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040452267) (lf 1116991671688151092) (lf 16040452267) (lf 16040452267)) (node (lf 99739700883462732043010058) (lf 1103489671583268896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 936849887495585812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 120407194837147) (lf 116557561380948) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 9150485882748046737466) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843418129) (lf 6124949611188743929864) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986667575) (lf 7453340374375221149722) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1237127) (lf 3195179) (lf 7674737338654227218470) (lf 1237127)) (node (lf 55528894275619) (lf 8633995046589074866204) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115624272032) (lf 8855491107652069310536) (lf 106115624272032) (lf 106115624272032)) (node (lf 14698561690) (lf 101164197330952) (lf 14698561690) (lf 14698561690))) (node (node (lf 1695879) (lf 85770967367708) (lf 7453376426261984362564) (lf 1695879)) (node (lf 129205167038635) (lf 9150611975841031946284) (lf 129205167038635) (lf 129205167038635)) (node (lf 98530627489893313900199942) (lf 1103475376321282056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 855785093665898508) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117108525670533) (lf 1026922976333217803) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174686383) (lf 837769592020877366) (lf 16174686383) (lf 16174686383)) (node (lf 8634058124478226456714) (lf 1103489671985922086) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943847) (lf 7305604289999667413014) (lf 16040943847) (lf 16040943847))) (node (node (lf 17594132414476) (lf 126450683002891) (lf 17594132414476) (lf 17594132414476)) (node (lf 136901614297269) (lf 9150639005135377612858) (lf 136901614297269) (lf 136901614297269)) (node (lf 132505178579089) (lf 7453151213295266594824) (lf 132505178579089) (lf 132505178579089)) (node (lf 2015470) (lf 7453250305681208459296) (lf 2015470) (lf 2015470))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 828753601907441700) (lf 1106053)) (node (lf 4228112407) (lf 1053968763756265483) (lf 4228112407) (lf 4228112407)) (node (lf 34088820293658) (lf 1026926274868330560) (lf 34088820293658) (lf 34088820293658)) (node (lf 46734814781461) (lf 7969687068957837836296) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 1400971) (lf 3227975) (lf 891813893100847152) (lf 1400971)) (node (lf 125906229436549) (lf 9150666010240467468316) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336097181763) (lf 8634058127770183745620) (lf 42336097181763) (lf 42336097181763)) (node (lf 6778806339) (lf 936823495592640520) (lf 6778806339) (lf 6778806339))) (node (node (lf 10805715081) (lf 981879285827190828) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 9150449850652492824628) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166948361) (lf 1103500665357533196) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 7305586274501646270484) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14563860617) (lf 918844284206678088) (lf 14563860617) (lf 14563860617)) (node (lf 12148170915) (lf 8412670160794827784246) (lf 12148170915) (lf 12148170915)) (node (lf 130306155323533) (lf 134703329247300) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 101165136855062) (lf 974947) (lf 974947)))) (node (node (node (lf 1089541) (lf 3326229) (lf 7453376408669798318116) (lf 1089541)) (node (lf 10805829789) (lf 8486276978811053899804) (lf 10805829789) (lf 10805829789)) (node (lf 35738356211743) (lf 8633995070778330677320) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232641470535) (lf 7305649318299359805448) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 112711552966797) (lf 3227993) (lf 7969903263730184568880) (lf 112711552966797)) (node (lf 12416589991) (lf 9150422824656682041388) (lf 12416589991) (lf 12416589991)) (node (lf 112713432342723) (lf 1117018059967332438) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778798148) (lf 666609716973174796) (lf 6778798148) (lf 6778798148))) (node (node (lf 10403094675) (lf 98961818288139) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 954862082821095476) (lf 3154468903) (lf 3154468903)) (node (lf 14564270277) (lf 1103473178505953306) (lf 14564270277) (lf 14564270277)) (node (lf 16175177963) (lf 828753600833699860) (lf 16175177963) (lf 16175177963))) (node (node (lf 972878685320413320) (lf 954875280248963148) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1098977826827436180) (lf 9150666024534118629430) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7449731143) (lf 1103496271203270726) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 7453223280784909303834) (lf 1728691) (lf 1728691)))) (node (node (node (lf 11074117765) (lf 3277089) (lf 936849888703545382) (lf 11074117765)) (node (lf 2617548835) (lf 8633895967397272535068) (lf 2617548835) (lf 2617548835)) (node (lf 7084410014100092207262) (lf 8412697192288196706376) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16711885013) (lf 828759097586614280) (lf 16711885013) (lf 16711885013))) (node (node (lf 647215) (lf 3187075) (lf 936859785516154954) (lf 647215)) (node (lf 1400875) (lf 8412670155297269645356) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 9150639028225121796196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007367) (lf 7305649320498383061004) (lf 15504007367) (lf 15504007367))) (node (node (lf 10537312403) (lf 100064618528822) (lf 10537312403) (lf 10537312403)) (node (lf 1450033) (lf 9150566944242804670516) (lf 1450033) (lf 1450033)) (node (lf 113813212455107) (lf 1103473179177041956) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856897071) (lf 882786897133862932) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120409073901723) (lf 1035944469373550603) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 9150539925943575281722) (lf 105015642841239) (lf 105015642841239)) (node (lf 12396716465226540220432) (lf 7231754255613330292744) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023607) (lf 7674737332057157451802) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1188959098322862084) (lf 3178801) (lf 7969930279830390702118) (lf 1188959098322862084)) (node (lf 10773132750418740527108) (lf 9150539909450900865052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 7453340364479616499720) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7600842271574581133446) (lf 1116978478555529244) (lf 7969930296323065118788) (lf 7600842271574581133446)) (node (lf 129205167022243) (lf 6863008549512073887796) (lf 129205167022243) (lf 129205167022243)) (node (lf 98531217821735768159698950) (lf 1103489669972656136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974503) (lf 936849886958714892) (lf 1974503) (lf 1974503))) (node (node (lf 1237015) (lf 1116994971229945914) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 864791189785149494) (lf 16174686381) (lf 16174686381)) (node (lf 44535388921925) (lf 1103500667102363686) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 7453205264187376533526) (lf 16040911023) (lf 16040911023))) (node (node (lf 88521223397517) (lf 131950724382806) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622839) (lf 900825484362317888) (lf 16711622839) (lf 16711622839)) (node (lf 8855378520966094717072) (lf 5903633718300100444168) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16510730430) (lf 7453277327278972731424) (lf 16510730430) (lf 16510730430)))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 936849888300892192) (lf 286725)) (node (lf 87971467575436) (lf 1035947767908483083) (lf 87971467575436) (lf 87971467575436)) (node (lf 1515701) (lf 8855337980866691924032) (lf 1515701) (lf 1515701)) (node (lf 5839151171) (lf 7231799291609604079624) (lf 5839151171) (lf 5839151171))) (node (node (lf 1122437) (lf 3162431) (lf 909828291207708714) (lf 1122437)) (node (lf 15369281699) (lf 8412697168098940895260) (lf 15369281699) (lf 15369281699)) (node (lf 13356277955) (lf 9150611993433217990732) (lf 13356277955) (lf 13356277955)) (node (lf 1576312102153994270) (lf 7969876220142187741192) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 5435957261) (lf 819749699241558060) (lf 972886377472131142) (lf 5435957261)) (node (lf 8633913991695749628042) (lf 9150404814656219037748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1035941177416278150) (lf 134699301978120) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175112393) (lf 7453367388276404027404) (lf 16175112393) (lf 16175112393))) (node (node (lf 12282159251) (lf 918839882200645643) (lf 12282159251) (lf 12282159251)) (node (lf 16174817457) (lf 8043681236124437119030) (lf 16174817457) (lf 16174817457)) (node (lf 360330306353922060) (lf 1103489672254357546) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 7584202800) (lf 7305658333195195957270) (lf 7584202800) (lf 7584202800)))) (node (node (node (lf 1138823) (lf 3162383) (lf 7453250307880231714852) (lf 1138823)) (node (lf 12819112095) (lf 1080992560946429963) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 8486529200181396406336) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311307530437) (lf 7010483398720960593928) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 80999653353768227677749252) (lf 3195211) (lf 7305766433879904206896) (lf 80999653353768227677749252)) (node (lf 10847144907794593103878) (lf 8633886968994110799916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042021443) (lf 9150611997831264501844) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 6051198665889813790732) (lf 15504023779) (lf 15504023779))) (node (node (lf 14027202705) (lf 1053936877918584843) (lf 14027202705) (lf 14027202705)) (node (lf 130303739076749) (lf 8412616116499787612212) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512069) (lf 1103489670777962516) (lf 13490512069) (lf 13490512069)) (node (lf 131407546245323) (lf 7453178241490100633620) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14563844233) (lf 1026930675263766600) (lf 14563844233) (lf 14563844233)) (node (lf 12550824099) (lf 1035927976699150390) (lf 12550824099) (lf 12550824099)) (node (lf 1062962225558880396) (lf 16443179102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 882787996645490710) (lf 679987) (lf 679987)))) (node (node (node (lf 1409392645) (lf 3293463) (lf 909817290991157284) (lf 1409392645)) (node (lf 10805813393) (lf 8412526031313100505116) (lf 10805813393) (lf 10805813393)) (node (lf 106115691405471) (lf 8412670170690432434248) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526426882133) (lf 7010510420318724866056) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 7527046286980775231620) (lf 3244383) (lf 909831590682116158) (lf 7527046286980775231620)) (node (lf 12416589989) (lf 7822320301741961707564) (lf 12416589989) (lf 12416589989)) (node (lf 117111747322053) (lf 1117021358502264918) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 7453160222693544607756) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 1053941275965161483) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 8855392017465150701620) (lf 7449600047) (lf 7449600047)) (node (lf 14027399305) (lf 1103492969715548186) (lf 14027399305) (lf 14027399305)) (node (lf 16175177933) (lf 7453250299084138692628) (lf 16175177933) (lf 16175177933))) (node (node (lf 50031738740763) (lf 1080976068271767563) (lf 50031738740763) (lf 50031738740763)) (node (lf 65425170161703) (lf 7822320309438543102010) (lf 65425170161703) (lf 65425170161703)) (node (lf 13893198023) (lf 1103500669920936016) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 828755800259641370) (lf 2007221) (lf 2007221)))) (node (node (node (lf 7231862348606289805445) (lf 3162407) (lf 7453340380972290916390) (lf 7231862348606289805445)) (node (lf 15235063971) (lf 7822320292945868685340) (lf 15235063971) (lf 15235063971)) (node (lf 35738289045536) (lf 8486529204579442917448) (lf 35738289045536) (lf 35738289045536)) (node (lf 1794139) (lf 7674638242969750470664) (lf 1794139) (lf 1794139))) (node (node (lf 1433745) (lf 112159246352395) (lf 114361558089808) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 981879282807259180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834058006599) (lf 1103458883646619656) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 828755799320117260) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537312389) (lf 1116992772206690358) (lf 10537312389) (lf 10537312389)) (node (lf 11216124826914795126800) (lf 8634112153373526245428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 129207314784459) (lf 1103492970386636836) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143398363182) (lf 7674755343157132083220) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8043618172539877081226) (lf 1080980467862077524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925142) (lf 1116994970223034426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027448521) (lf 630578720930889736) (lf 14027448521) (lf 14027448521)) (node (lf 8121139288) (lf 7305649331493499338784) (lf 8121139288) (lf 8121139288))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 7305793446681575456800) (lf 155659)) (node (lf 2214846491) (lf 1035953265466703883) (lf 2214846491) (lf 2214846491)) (node (lf 16711688377) (lf 954868679890862144) (lf 16711688377) (lf 16711688377)) (node (lf 14295916739) (lf 7969669054559328321544) (lf 14295916739) (lf 14295916739))) (node (node (lf 1138699) (lf 3178821) (lf 7453376411968333201450) (lf 1138699)) (node (lf 11611185285) (lf 8634103132980131954716) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 981901273039814740) (lf 13624729795) (lf 13624729795)) (node (lf 14497218720) (lf 7969885227341442498568) (lf 14497218720) (lf 14497218720))) (node (node (lf 3288604689) (lf 918828887084204043) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 9150422829054728552500) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964805) (lf 1103469879031496716) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081609) (lf 891789698342109196) (lf 16712081609) (lf 16712081609))) (node (node (lf 10134659209) (lf 105562445103168) (lf 10134659209) (lf 10134659209)) (node (lf 1466419) (lf 8855337975369133785142) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 1103490772168654896) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194321) (lf 7305703369191469744150) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1204363) (lf 3293455) (lf 891813892295540772) (lf 1204363)) (node (lf 1318945) (lf 1117024658043895920) (lf 1318945) (lf 1318945)) (node (lf 104466155389082) (lf 9150639008433912496192) (lf 104466155389082) (lf 104466155389082)) (node (lf 1098997070630109332) (lf 7674566185375712411656) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 81000834017453136196747268) (lf 3178833) (lf 7674728336952530599984) (lf 81000834017453136196747268)) (node (lf 15503515811) (lf 7822239236948668891180) (lf 15503515811) (lf 15503515811)) (node (lf 55531042086981) (lf 9150666041026793046100) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 828743704692031500) (lf 15772475619) (lf 15772475619))) (node (node (lf 1812111379) (lf 1116987273641295883) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 9150485879449511854132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455614601) (lf 1103478675795738646) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962027) (lf 6125057704176870785044) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14564139169) (lf 1035937872303685643) (lf 14564139169) (lf 14564139169)) (node (lf 3557179412) (lf 8412697182392592056374) (lf 3557179412) (lf 3557179412)) (node (lf 5436465223) (lf 1103490773510832196) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 891795195900248086) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4630683653) (lf 3244315) (lf 7305703377987562766374) (lf 4630683653)) (node (lf 10805813393) (lf 6863008536317934354460) (lf 10805813393) (lf 10805813393)) (node (lf 12953575583) (lf 9150539933640156676168) (lf 12953575583) (lf 12953575583)) (node (lf 12691900403601495457864) (lf 7674593206973476683784) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 385041) (lf 3162479) (lf 972885284000301124) (lf 385041)) (node (lf 1515685) (lf 8486403088396713525292) (lf 1515685) (lf 1515685)) (node (lf 117111747289221) (lf 8855464095949909688410) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 828747003226963980) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 29139004465171) (lf 1116991672695062580) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 1035926877187522612) (lf 16040468655) (lf 16040468655)) (node (lf 58829979623499) (lf 1103478676466827296) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 882806691967041556) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590957989897410068490) (lf 116554004594695) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091763) (lf 8486403096093294919738) (lf 105015777091763) (lf 105015777091763)) (node (lf 1712209) (lf 5534653800828964536328) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 891813891624452122) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 319495) (lf 3309863) (lf 7969876236634862157862) (lf 319495)) (node (lf 8338730055520019054755) (lf 7822338307344378200092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 8634112164368642523208) (lf 106115691323553) (lf 106115691323553)) (node (lf 50033282596890) (lf 909828288926007304) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 1695883) (lf 126452897726475) (lf 7674737351848366751806) (lf 1695883)) (node (lf 129204361732267) (lf 8486484153190006341676) (lf 129204361732267) (lf 129204361732267)) (node (lf 56630151012419) (lf 1103469878763061256) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805726941383) (lf 7305703363693911605260) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14295408773) (lf 918836583665713163) (lf 14295408773) (lf 14295408773)) (node (lf 106114751783085) (lf 9150666023434607001652) (lf 106114751783085) (lf 106114751783085)) (node (lf 129207314768067) (lf 1103512761596231716) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194343) (lf 7969930269934786052116) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944730714125) (lf 1117009265149542484) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719541) (lf 8855464078357723643962) (lf 106115288719541) (lf 106115288719541)) (node (lf 114912724066449) (lf 828743704423596040) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007277) (lf 7305658338692754096160) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 7674737335355692335136) (lf 548883)) (node (lf 2080595991) (lf 1117018060974129252) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 8634031095177303195712) (lf 34638576050203) (lf 34638576050203)) (node (lf 981901281160872082) (lf 7305604282303086018568) (lf 981901281160872082) (lf 981901281160872082))) (node (node (lf 614411) (lf 3342661) (lf 909820589526040618) (lf 614411)) (node (lf 15369281669) (lf 8855473069064303984668) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 1080980466318360660) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 909801897828368392) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 954857688331354156) (lf 10805715085) (lf 10805715085)) (node (lf 24741830492172) (lf 8043645206227906461748) (lf 24741830492172) (lf 24741830492172)) (node (lf 48933166964745) (lf 1103489670241091596) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664420122824) (lf 6124994653782087483412) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 12416458903) (lf 1116998269764829248) (lf 12416458903) (lf 12416458903)) (node (lf 3959873587) (lf 9150503894947532996662) (lf 3959873587) (lf 3959873587)) (node (lf 130305886871693) (lf 134701986332720) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057660081) (lf 891813891356016662) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597587) (lf 3227925) (lf 7453340379872779288612) (lf 1597587)) (node (lf 10625612834976808796176) (lf 7527046286976412385308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356244535) (lf 8043699260418551283784) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232775721031) (lf 6493992579054663139336) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 112711552868493) (lf 3293521) (lf 7674737344151785357360) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 8633895976193365557292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 1035953265466703958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442787) (lf 7453151215494289850380) (lf 15772442787) (lf 15772442787))) (node (node (lf 3422740499) (lf 918833285130780683) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 8486421107193269551156) (lf 3288719399) (lf 3288719399)) (node (lf 119311039013061) (lf 1103500666028621846) (lf 119311039013061) (lf 119311039013061)) (node (lf 1071986469458493610) (lf 7453223277486374420500) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 972878685320429716) (lf 1117002667811340360) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1098979476296319140) (lf 9150611981338590085174) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6375989323) (lf 134703328510020) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7305631313796454940698) (lf 2023603) (lf 2023603)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 882806693175001126) (lf 11074084997)) (node (lf 1581217) (lf 819740899860201500) (lf 1581217) (lf 1581217)) (node (lf 12819325087) (lf 1053952271081717832) (lf 12819325087) (lf 12819325087)) (node (lf 16711885013) (lf 7305676339897124077576) (lf 16711885013) (lf 16711885013))) (node (node (lf 385031) (lf 3309935) (lf 972886383511928902) (lf 385031)) (node (lf 1450121) (lf 9150503889449974857772) (lf 1450121) (lf 1450121)) (node (lf 7822338331541218279556) (lf 9150666044325327929434) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 531485236082262086) (lf 828750301761896460) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 10182836931262867980292) (lf 900819990092513334) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226791) (lf 8412697181293080428596) (lf 12819226791) (lf 12819226791)) (node (lf 99740291179273090748661770) (lf 1103490771094913056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 7453340371076686266388) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 102814874558611) (lf 1026937272333533268) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 9150503897146556252218) (lf 101717107859607) (lf 101717107859607)) (node (lf 62127843385361) (lf 6272523563778688778248) (lf 62127843385361) (lf 62127843385361)) (node (lf 2040055) (lf 7305793443383040573466) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1368199) (lf 3244331) (lf 7969885243834116915238) (lf 1368199)) (node (lf 29140078338053) (lf 9150503880653881835548) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624206496) (lf 9150639012831959007304) (lf 106115624206496) (lf 106115624206496)) (node (lf 14698496154) (lf 1071957875511640072) (lf 14698496154) (lf 14698496154))) (node (node (lf 1433759) (lf 1026906486007955484) (lf 7674737355146901635140) (lf 1433759)) (node (lf 102816082649251) (lf 9150620983040286703660) (lf 102816082649251) (lf 102816082649251)) (node (lf 98531217785703672605851654) (lf 1103478674856214536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 882806691430170636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136348821) (lf 1035930175722176523) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607919) (lf 9150422830154240180278) (lf 132504104607919) (lf 132504104607919)) (node (lf 8634058123378647646346) (lf 1103490771497566246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 7453178242589612261398) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944663597068) (lf 126453166162006) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526455) (lf 9150666026733141884986) (lf 12953526455) (lf 12953526455)) (node (lf 16174948553) (lf 7674512142180183867400) (lf 16174948553) (lf 16174948553)) (node (lf 16510730430) (lf 828759099197227040) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 7305658340891777351716) (lf 1138821)) (node (lf 6375596055) (lf 1080990361923141643) (lf 6375596055) (lf 6375596055)) (node (lf 34088820228122) (lf 1053947873035206720) (lf 34088820228122) (lf 34088820228122)) (node (lf 48933972254741) (lf 6051252706886319079432) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1663115) (lf 3260743) (lf 909828291610361904) (lf 1663115)) (node (lf 8412526040113556504708) (lf 7379508371979579588652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734143692867) (lf 9150566961834990714964) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181492323) (lf 972852292611670024) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456905) (lf 1026915282100977708) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 7527172400960118521908) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852041) (lf 134699570413580) (lf 48933703852041) (lf 48933703852041)) (node (lf 60480320979018) (lf 7453160227091591118868) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14564139159) (lf 954873081225707592) (lf 14564139159) (lf 14564139159)) (node (lf 12148170899) (lf 8486457137089800208438) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 134703463465030) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 7453340372176197894166) (lf 974931) (lf 974931)))) (node (node (node (lf 872488965) (lf 3162391) (lf 7674737337554715590692) (lf 872488965)) (node (lf 10805829789) (lf 8633850931400998748188) (lf 10805829789) (lf 10805829789)) (node (lf 34638576148527) (lf 8855355999663247949896) (lf 34638576148527) (lf 34638576148527)) (node (lf 47834326425623) (lf 7453223270889304653832) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 6346382602072256233604) (lf 3277145) (lf 909823888060923952) (lf 6346382602072256233604)) (node (lf 1450151) (lf 7379562415175108132908) (lf 1450151) (lf 1450151)) (node (lf 117111478853827) (lf 1053968763756265558) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778798116) (lf 8781316788803793485836) (lf 6778798116) (lf 6778798116))) (node (node (lf 12013707411) (lf 98965375336500) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 8043735278220454035508) (lf 4228243499) (lf 4228243499)) (node (lf 119310502109321) (lf 1103478676064174106) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726117) (lf 7305658332095684329492) (lf 15906726117) (lf 15906726117))) (node (node (lf 1269787) (lf 1026932874287022156) (lf 1269787) (lf 1269787)) (node (lf 1098979476296204436) (lf 7379562422871689527354) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7449862223) (lf 1103500669249847366) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 828753601236353050) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 13221601413) (lf 3326241) (lf 972878685722574886) (lf 13221601413)) (node (lf 2885984291) (lf 9150404801462079504412) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 8486484168583169130568) (lf 1581121) (lf 1581121)) (node (lf 16711885001) (lf 7010555456314998652936) (lf 16711885001) (lf 16711885001))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 972888582535184458) (lf 81605370723245044590002182)) (node (lf 32438747504683) (lf 8486457131592242069548) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670172896167501956) (lf 9150666049822886068324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577847527) (lf 7453223273088327909388) (lf 16577847527) (lf 16577847527))) (node (node (lf 12147925139) (lf 100064886964278) (lf 12147925139) (lf 12147925139)) (node (lf 35737416622125) (lf 8486529193584326639668) (lf 35737416622125) (lf 35737416622125)) (node (lf 120410416455883) (lf 1103478676735262756) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833839) (lf 7453376399873705295892) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120409073868947) (lf 1035944471856726100) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 1026922976333447226) (lf 105015642742935) (lf 105015642742935)) (node (lf 12396716465226540187664) (lf 7305541231908302716936) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781943) (lf 7674755346455666966554) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9740205138888510980100) (lf 3211569) (lf 7305703380186586021930) (lf 9740205138888510980100)) (node (lf 10773348923200854310916) (lf 1026906483659030556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 1035940071327055948) (lf 5033730115) (lf 5033730115)) (node (lf 52232909938719) (lf 7674701293364533772296) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1187857) (lf 1116978477548142603) (lf 972885277960503364) (lf 1187857)) (node (lf 6862972516324592599178) (lf 7379517383576880857140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113812943986883) (lf 1103490769484300296) (lf 113812943986883) (lf 113812943986883)) (node (lf 16711999689) (lf 972878683977744396) (lf 16711999689) (lf 16711999689))) (node (node (lf 10256632915856606773254) (lf 1116994970222805003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751766673) (lf 9150449851752004452406) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388921869) (lf 134701315244070) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855513644349823500462) (lf 7305649325995941199894) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86322065875085) (lf 136347495612423) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 8043681241621995257920) (lf 16711622839) (lf 16711622839)) (node (lf 1728595) (lf 6051207670890045292552) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 7674638256163890004000) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p41125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21d443d86cd11b6237c4658805102620a443f88230036020406f83670156127427192a38ba243ac876912921e1475e7e18fcd1daa3f24037834301220c348eb52a1839e4a7e90982eaa53b3964085918ea5371d0c19652998ed61fea909d21310a14a5e049806f06860f147c88e0b1f1a3b1c085841704c200fc175887711b6204c03e5223824a17f2437d22310dd4a5682d83c51f3122b644688ac8bdb17b42d0529391ba212a91dc337020a45f4186923aa523024408283110092029a947c12d02fd4a3601b84dca51704f401d528987261ea2943c22501f94a1601c84dca3e347c41755283a38e4a0603782a6a4ff044c2d880de905b20b406f522980de48a293ec6610d2949ee09385c301f949e630087a8a39b4734055437386e603f293bc37501f949d616a84749073235441c527388c208ca938c11b0415491e44c880e901701ac04b880b248d49be8cd889aa4db0fec1f2526b8af617f2934c69f0e4149062419240a4cf001c03e51b1a362037a932c33d22f9498e0939260914f237c4535261813a0d2407e4575813e15d292fc06b01be209c46e880f0102001c8c0525d870603f28d9c0df236606022bcc09f0af1496e28d85d8a4b3021492bd1eb0471494e10c809324a549561e2918ea4a704d41e291e6a4a30bac00a81caa49f1f543d4524d807e02aa925d1e910ed491e2d6806b0906491a924c06b248f145427b48319062037a922c0df104e23744078080a48701ac0c052418e3a156a91fd1e9116548f641380de8c7b18f43d45181a3020a9a91dc0a7241b4834437523380d648ca91cd1e9110114062438500a46f042491ac06b010948ce021807ca463042419b918ea45f01ac8d1522d88c20da28c7c06b2382232c43782a5002a001c8c751c180d6205c42391c0a36346c4154522b83d208d28cac0df232a08e2914c135042e025420b83c50396485c913d1b5109d466600d80df2332200a912c8cb10f5224e46d88929147223445152239196214a8e6d1cd01bd488641480dea25f037c89785d8a43f037c2ef912fa25e209a90ed1eb0465486e0358101014e01fc90cd1e9103d485e09a817e85cb02541725215a36a216a909c8d510f1484645c888d1049483e43d920d9196208a905c09902320c8c8ed520984ae1a52903c473034611da902c52d0bf9480e8da8876905f20bc06f514387260eba439c87322860d92900c3930841475e13091d722f90fde1fb8472a3ff094423b51fd859611ca8fdc4792357045c8d54835906a237c40851f9872610728fbc5c501f947d608a8a48a2ef03940759176a3e70e4c1d651f181be466443a51ef91ba21ca8f6c8db10d547ae42d91e991b6204a8efc06f23bd479e03680df236606128f2c4890b51478e167832aa3c321d48dd8366a3bf010403e481d91be20728bdd17b06cd4776413887301be071c17551db80ba02fa8ecc09500de09848e291d785ce21a48eac8df10e946c68d8886aa3a7094423c51d180de47128e7c20f03da037c05491cd904e237440d51ad820a0c441b34a498132014c05f480d947a292413c8a8c9017228c06f880d10612006433886f1002202c40788a12359472e41580dea35b46b4040489d91b622728e4c8672389471e43788cb1141471613082a6a387120c32084fca38301f4002817ea37f029c1b291bd903a46ee46f887ea373027c8dbc5c101f946be8d780dea36b236c42151b3908646c646d882aa35f20b489e817e910b202c44251ad801213da8d5c099040245da8d4c8dd107d469e0369192a34b01b40218109234701f48bcc0df22f2203a8d0c8d510a1462e8c58866a33f085c0bf519d91ba219a8cdc8df1099226646e8898a333237c414519790ce237442b5195a2f2215a0f2c09b03c9464e06f88271002464642b8234908b211446a886ca31f05fc03e918d907e462e46e880ea31321648c3c8df106945fe04e917ea30b202c43751838d361c7a8c0c86f01be202c417517f86a60c0a0f3c09b03cd45f613082a483cf050c0f3517b81be21f48bcc8dd104d45de02d80bea2eb026c0f351738f961f928b8c76f0fed45be129838508f145b63e587e2a2d31f1c8b4516b8c02188a8b4c39907710fe63ec87c107f21fb28b3c24702d608128b2c4070f8a0e6c0b883b8a2c71f0420787eca2c31f5c3fb515f84a21a521c5c42d085e0e9c180437787160ddc07e515d816a093c103515b84da0d54180515986a60bfa8abc351060145563a584cd0b41182e301860b22a712cc00d888f11ba1ffa8a8c645229f1804310514d804200dc26b514b885a10c404e826306a60c028a4c449085944ae247912aa28f027c2e3848f0af145163e38401076d450e46e887c910f2374443514180f2140289fc89f227b2354422513b8a061b7636e86e50f7d44e61cd83b681df03bc07a803aa26f01e42e38500a26b16b42ee48c391ba230a899c7c10fae1fb2898c5d9113244be46e88aea25b1f5c3ed8716a257027c2e38570a24f027c2449126a253170c03c8523090e140a893c58f0b8215c214ec5c30a5e1402145c29d051600ea892c7af0fe1448e13482fea243153c391511f8f5e44763a787f0a237153c33751198bce17e407e51178296078a3f3c7cf0fcd445630786110075444e3d083aca2230d8c3c6510f872e10dc20d510d84d20d4415b466d8c0a19b2885c3630625) (q (ReplayFast.packedGroup 6 0x1f14318462d8f8a18b2319c7c50c650ee63e383b8877f1f1c1df43b78f8e0eda3f6c7c10fd9222604d911683c7026c0f141e181360782282c0790a09141e03c850690f71f1c89c4875891e44da439c077221902161ad91f6810302140409067215221ec8068fd52116222473e884b1eae0644863486790e60b9a425c10f041e0984049833700de04bc0f5804123be203c46e87ff1096219c00d887501bd22260cd90c690f7065c8634875839a47148be86a10c121064429c7d30f51204e3a587f080fb487403e450190ee236c40991da89c737d40f78de0810302140408fcd20a242040498219082e0d0c13082eb10f6232c429909f032e3ff406f81911e95037e049812f03d6072a040c4e3010a02047e4904b1cb2086406f8ff508c214047a38191210d21ae28f925890531ad401d4501821607ac90e91de81bf065c843408189c602142808829010238647dc80df1e4e06447e8408184c2025419c80750432105c04082eb10ea237c444886b03224a5c802486b882e086419c921690530ce47268fc31fe2042c10c841708c247747a0819120b5037e23082130216495c8ef408186720254130841705d621d446f882910ee236c4358813100a0864037812f111607ac716810b0082037c8e2801b010216ac366847b09ca142c2819014a42f4a5c79651dd83d621341194501812a0ce427180850a0209840cb818d23ba236c43b82eb082e3f428eec8131cde3d4c8edc10b23bd208e2ce87f08a0302140cb905a89c7138c16c909e89c70214280882309c529263a7832a90470ce404a8261032a29244118ed51f720c34173887511be21fc879482384c20ce40cd8efb200a041418681ed1045475e8eb81ed03d63ada8ebcedb03de3cb2411c095082e0bac43d88cb1046222c00280a6a1e70ce48794a4994920b647e84a4984c2025419c841705d62924445812f05b246ee0c78f52949304540f48a4906120b648dd51c9a00a07ac7a951bb90ea237c43f8339200a43ce087846106c9222e04a8219082e4a7c0e54501a0963f0c0ca8ff108c2043c20b83390a02416a426c09510ba216446a88df10f221349284501812a0b34810825f061621cc17543b5a37621d2042c085076a1402284d037059a431a280c2d9218d0ed61da8fcd20a242047c880930432105c1a18261078a4ab417543b5816a0ed4271c2d9210d12763a785a0876b0ce41da8f77078a098404a806f22fa21ac46d887705ce0c2c7de82cd1fa10ed613080950672105c175887711b621ac037833922fa0b6494a42a7843201bc1e29216816b0b6482d4085893a138c83390a91faa422c73e8f9f218e142410b810b04c2024c19b806f054e3d5c1da82a71eae016c10b810b04c2024c19b806f03d208048068851246601f40428501206e0114285811b016a43ac878851521da121c36484d890a3085c08588439026236c42d82348a03042c28082e71057214443a4501821601f402290eb01320c24061857b0b3643c441390f2854f04d4085826101260cdc037804123be203c46e87ff10ce477400d82a70b5611ec27790ed00f21402284c21702160984049833700de210c806888b03d207ac7ab83b5876a476417386cd10ee21d446d88df102620a443f807d010a037c1b3804509d24a8a1dac10b04c20cdc037809906120c2c81b805d017e031c07180e902360ed487891d711b620ac06f85af21da476c280c06f0a02142440786cd11ba47228edc039006e0a7c8aa817a8a0301f404280450a16140487551d780de204c4358085054e142c28a86cd0a0e43b2413d27f0b62209c46e8857115e08e41b185dc911704d410b8093039a2134428c8df10b208d2421c135042e042c1308093066e210c173887711b6204c8ef81a31ead210e08b810b01260264184830b235640dc7ab805d23be02fc40781e911ba212c0e6483f81264a82271c49d111641448258e4d1f863e2419c8095082e086409a883f252a21440e781cb09c63fc4230884310ea237c44484409087025419c82eb04be19b6167902089c707a403580950672045c8eb887711b6210c271866d0301138e085806b0672138a8ebc09501320bac174825f0612476c81044e390ee21d446d88df108620a4271818090a3042c0358417012a0ce4427885111b62354409887923ad499e035807c907f0864085806b082e0ce490b883f11ba203c03580952382232c43d91d7a4ce0baa445c34311164a541e28f771f22382c7c680930432105c13082eb10ee21d446d88df102622248eb8f7d252f118422051d78216068c8ef8f1e91170d0c4458e191f9a3ddc085821d231d222e1a1806f01264a9410c83431116420224ec49d23ae4a5494b9051209639347e18ee50672025420b810b007e0c34174887b1196208c05381ed03de3fc494ec1a31e814a5e1e292971eed475e24e91d7093a024c10c929d20a2412c7728339082e0c3417492ad90ea237c4448442a53b0864049806f06864a7473290811f223bc420b8261026a040401f82eb10ee21d446d88df100a21ac414801b0556037c955c47b09de1b342d592a9a16a4a9e03c8508a53b0d0c0378093253a4a9620b826105d621dc46d886b22f94a761a1821911174a747c6467da36a222a271c67d01bd127683390a91faa422c73e8f9f1e0601bc19b809304c2042c10b8135007e0c3417391d910ee) (ReplayFast.packedGroup 6 0x437c963851f21b94b467b6850100ba494408b8261066a3d4c09791db0082203c40891ef230e0b9c1758309017e07a495c4f6d8a02017408b810b04c20cd423681a3032e06bc7b68869230a475440b82e723b648d47ad83091ed2147c061859b1ecd3db69288117044e042c130806f066a025415291d107821b34967880f102247bc8c382e705d60c2420a80bf08ba07a41ad8f6d025e010495c4f6d9e3e3db410b88cf0b7e3daa967c10b23b648d47ad8f690a3e145c7b391291ebd1406928903124a2045c085826100de0cd404a81a3032e4b2c2808f371f0207a4184812f23b6010410b80bf101e1ffc467802500be46742d5903923a211f4966c6cd254e40f27adc10b23b6499c0228f5aa597098419a850106163cdc09791db0082203c40891ef230e4b1617592b9a3e6055a280c10b04c20cd495682e70a023cda8e0c35b0fe9219e433810523823b6c95c8de0a57f11f427b52b9820a06ac77d51c190ce470408980ff016a4afc6808e932572017496292c98612208c06152c5816a4afc0668261066a0b9c43b91b5258a39ba3b2c7651d314b1e41180c0a58b068c6fa812f032e06bc705907b1d294ae6130806f1c7e0c2c46a92c5257237d2962c3351c7e0c2c1738877236a1b340898e93019a0254097804d1cde201423d81971c1606042788e8b0b864a9a961c41501f6117295fc1a100a6044c07f92bf06120c2c06192c3059a41aa961cd671046410a95fd2bf01694b062ce80c2a57f098419a82e710ee46d40668195035a06ac7a98f9921be04bc95ec1810c72438295dc743065549fe76d830d24fd219e43391c103424ae60d18e6e90cf219c8e0d1c11c59478619a91e105cd129e13083350616235425382e6a3830b648024867816a219c8e08e6ea56f121c29384daa56b22bc2ec51c19bea470418592b3859e38fa952c8cf115e177292bc7410fe147060978261066a0b9c43b91b5032e06bc7058e95042e41ee0c086391d2d129e130887710c620dc912806f012a129a433d07b10cd41ae185906aa0f70c2c16c906aa0f3448c422911690cf020443380b4a0d70b4481844a7809a006c13f81590d42129c35e486784c202544339021886a11927f8c6c909b50ba620a845f08b902d692b8ff1021e020405a8e4d05d23b9418681ed007e3e260538f41a492207a174c2e920b519b68f4923485d3043c19a8435254a3d0402d81911f1206a483d82e9061619b2174c20f255a470481082e9101e499c91a80450a16147c28b906b20f241cc364859b090e1362174c135235247bc46e82e90faa10641e552b18236166c06152af890e136a956c25f00864932952c10f041e4a8e0f592a180824a7e4219266a51f012412f920f814e483c17352578102495c82d84351dca4a3c336529da31a499a94bd24b00fd4a3e082830d045e025412f927f88ca219a246c48d09161efa193c05d064e167c061527b861202fa932c21b119d47068e09117244a44f41738815000e499a92dd267231a445a92bd05b016a39340859251253a408402e81171af2065c7c4925703d202fc92cc3270fe1495e020812f042e499c40788112352461c0bf815724a70e441d6525182160cd4021830b04be49361738877249347a4933524384fa49064318876a47b07bc1f551bf820a012418891bea47745e48ed52318ba61612916c4a90c4148762988506a437068c7a35027859e409a90bc1e9017d477e41185fc87d704bc44543e387c61edc1f551dda38e13da413c113104d469e10d91a690d701ac4354867866a219a8dfc091237d4766048923aa39b02448e6518180de46028d8c06f2361473e08191ce8c171824305513b80f244ea405c5b5101520060388800a34b08448d2488b867e222a8e2c10d24b5470e2d885dea33f0ce4916517d812e49028adc34324a545662db91c2a2af024490d513984224a3a46fc07924f52376108924291b7084491848d98b5e492246bc0912499235619e91d8810701ac041407f80d601fa0e5c09303950a9603782a48157024405540af812202ba173c09505cd073604981cc839f024c0e744f980e213e227bc07109ed029e04880a68aaf025c2ab44f580e213d227ec07109f913ee03884fa855701bc15542a980de0aa20c2c06d030906060368180830701b40c1417f80da05fa2aac0970aa9156604b85588153024405440ad812202b2175c09505d5156e04b855a85d30254174480591b6201245ec8db1179218e46d8862906f236c41b48cf91ba48f23ffc8dd0ffd233646e88ce914b2374452488d911a2362465c88d1199230644688c09173223445c4897911a225a464c8cb11ad21964658864917f2354464489191aa22fa42ec8d510b9200e46f880290c3237c448480991be218200dc8090035201e403801a900b201400d48039006006a3ffc7ff003501f6084806b00f944de035820f021601040f5807ca24701bc9325117826a01b48cf40df841e037a886c09d22b542a604e9156a11702748ac429d80f20a722b8c09f0ae1031e04c80c68187026406143bb8f8e0eea1dec7c7077915ce04f85728aef027c2bb42b780ee0ada183c09d060d0bfe04e82fe860302741804303813a0c0a833c09d22450c1604e83048c5f1f14317450380f2140a0c5c0750315030604c80c0817f026405f40c581320312365c7c30d9518d63e286348c63))) (q (ReplayFast.packedGroup 6 0x47bc89191d105d60e5c3e983cd0126409e09a902691ab046c19e826100de00f402290ad0b36030c18482e711aa21dc8ea86cd23d24884894923509d242d2813c33d04c201bc933880f233a233c3ff92ab23a13c7e084820f204e3e440c88f4b0082083c0498f1ea04f04d4049902700860b3c8155027867a09840379267101e467446787ff23a216ac2d7847b217913c67e69081032e068c7c88f4b008213c2403c181227a201a278c093042e409c09a846d044e0cf4130806f20f20f0484c8083101e46a48ce92e10ffe06048e880fb08f613c485ec6cd2551426623682271b22142c84c81e924264b0c84b5099a17a06bc02f9098a12f423c84b50bd822e03040d7859b213342f428e90aca12f045c8ef508f8f2a1fc2813d0bb1e3f043419e806f24ce203c85f88ce894f0b6404084a720963f2472c83370126042c78f8f4703223e3410b813503463fd484b9026a11b16ac8ce806f25021b34279908f254e44a423d908d008a1ffa84bc06f04ba48cc02191a5101e204440185ab2352467423d8181250213c436692a7211d3c7e7e48435025e010478f8ff503d6476c40788112526461c821c0df02ae3f661c9841a9e3f3c7c84a811b1f92042c049833700de026411381971f1a085c8ed880f119e3f6484c85bf212d3f662d5835b01fa01e484785bb212d3c7e0858fc901260cdc0378f1f1fea083c8ed880f2592233a78fc10b1f92024c19b806f2592065c7c682172475129e78f811b25ae098419a82d9010210d4962810f094e38649778f2700b606447bb88db04220f0c7ad83090186166c7ec804524ce203c8f7841d05d5129e78f811b258a4b5c25392cb0322016c107811b24a23d6c18480bf018607a42cd92eb24a2043c821804510a2499a821c2cf20713d6e087811b04c201bc19a809505ce23548f0887723aa1b343c091e92442499c91a85ab008a142c27485fd0b36141c87a4f37808a499a78fc2d91e3e4bc470c4f1f9e6e045c91580ff01ca039c96b833505b20204253820f24a23c7c0d48f5b20864116407881525c2217422f8238a08748d428f82cf20893d6e92882cf20853c7e89b820f01fe03940738335259e3d6c0be8f1f25ef21ac28f845f243a48d27adc20f022e3d6c0da513781ca039c19a913723b6117c90ed2e1101d3d6e07f80e900de0cd404a8f5b101e467446791d10b5e1b3490e8f5e9eb703fc07492351eb6142c28a8f5f25eb121c8a052f380721362915c5011f713cde96b826100de0b640408435258a043c79b8e191fbe4bbc793805b032206a47bb8fe10422147c97492350612205405f885d24553cde96292d7094e4bcc02d805d1e6d4bce965819103523da418480bf03d20b3c928810f1f02410c82288512203147c91a4f69841e043c130806f066a025417388d525d221dc8ea86cd23d2488491a85ab09d2142c28391009e3f3da40cf8f1ea59f212c7b352c5a5ae098419a82d90a0238647dc92510346065c0d78fbd1e4e3ddc967805d0082476c0968309101e204405f91ef230e07a496252f1a4a20b3c7de52ef84c20cd48ed880f233a47bc15282eb25db0e5c20e52eb859e3e02974c335012a0b9c8f0887723aa47a491085d124694b2e1678f37a4a24b2c0f58f36a42b18e411a921503014b960c091a910654b5e05a8fc2a17f16c485f52cd8c820612964c5b1212d41ee0878335012a0b9c8ea922121ba16bc29a90d2a0d7140405a906b20f5485e30f8158a0f7043c1078261066a0b9c43c885d25ce3d4a253c501021e083c05a826100de0cd404a8081094e039c072811502363a4c93f92b3105e233c912885705d60ba411c4f6b83d205ea253c081016a1404253805b021e083c130806f066a0b640d48e951ed63a4c0c88e0b026a340402d92c904c20cd41738877236a41ea7b5c095256620bc467922510ae0b9c11a8309242d129e1078261066a129c08a811b1bea3a4c0f5812f25ae4b92253cf6b094d489e0c09227039920ae107882a9ed7043c107826100de0cd404a8053033606c47b582e706120c2c05f80c303d20b3479b9045025e4ba4821859b2072013c30f81591066467446787ff23a216ac23d84ef25994ba618480c30af60c2c0378335012a209c8234f6b821e083c0378335012a21dc43c91d5236a47b442e922123a216ac3668f6b25ce3da478f8135030218ec7af852f0a0d3dae1078f6b25cf07ac11a4f6b9ece16c47b552e581ca039c087820f00de0cd404a927f08ba117c1198857119e4ace2d88e96a4ff0f041ea90791c153c468e0845c894f37d40f5812f094e4aca433c487254d140605a8261012a020421a886702161404788927ea5c7499c01f8efaa5c309848ce91ef25bf0a9417583c125b3105422e4f118a02219c08580b504c20cd478881a31df64936186803f24993c462808867016a4b64085826100de0cd404a8197035e4b3c1868eb71d8e3c44097804123b6085c40788cf235246743ff85ab0302474423d863b25bb1b349538f08a59f098419a88d505ce1b3443b91e9259d4b6613083351df63d4c18691db24960b9a280c50110ce4b6480252db8d9a4a9a96cd251059e3fa296bc4152427072c90982eaa5ab10540e5450190ce02d42808080a5a347a403f4f6d890e140a280c10b04c20cd4280805d1eda4b448d58201034a0c24173887723d248d4969c1171b42) (q (ReplayFast.packedGroup 6 0x3f962df85b11fca1e4c7ef4481867a098424080e5023e046409181271bc238b474981ed041e42fc7058e6f0322427c6fa8415025e484a85fc20f069a0cf4130809500de04d49098415217e11741e09117227a4acc41650bf88d639ba85ec34d20f20f0473790bb88d61172240c33d04c20b5c2408f479c1639bc74cc191213e37d420a82eb10f2468406f81971c591206737833d090237844158e2d03da3d1c1638e3e905721340d184e2890311ac1a6833d04c2025485d8e2d090220ac1738309071a3a5c8d385bf0b623a643c98e92890311ac85d8e2d026a085c19e8261012a01bc0f4904303d6482c1848df51c7e0b9c02d887723aa03048da9221222e060495983c907863a4c2cd8e8300a2201430384810f5142ee10b834d044e21340f4902b044e0264680834d0b564acc07e8e93003a4b1a85ad1a9232142b60f781a11ea5427e116834d08d60f5422e508d8ed61cda815c33d04c2025403791cb105e47b491292de909b089c237834d067a098410b81352426105422e83c120f114267e1833d0102142408f81190246386473e8e2d1bc2414420b81ed1099142604085091117222c70c4f7d80de44e442391852245222e1698fd08a133f0c19e8081111614248288f7d215a0cf47a382c905a640c27bec0a1067a09840f691d71c5a403420b82eb10ee46d4153818f1ef9142613090810a1239f491e92292119142619e8f4720561422840c0a1067a09848408e7d09c6105c1758877236a0a9c0c68e0aa103427c815c33d04c2105c175887723da065416992952245222e7e1833d20564204828888b215b39f47168417109b213411a488b9f86020484f8261111648a409790ad05a646ea856c2d31f3142068158fc304c2420473e888b245204bc846ce0b031a37d2840d02b1f8642047819229211942068158fc301020b4c840820120d7431c130888b025e3d4a815c0811f860cf4130902b05ae41aa84fc2d3218d40ae81581e91f860cf4130809500de420473e8de1082e086404c82eb10ee47548da9221054e16ac705909580ea4a1a840cfc3067a098404090811e06105c1758877236a0a9c846c1951d8d420619e826123ea0c241738877236a065416990c7054e3e6283dc219042e3e7a835ce7d1c5a105c0f582eb1bea21dc8da82a71c16064473750518432083c8065045a36a0a9a821c1e923ea02fc716805b03d637d2815c081069e1fea3cbc7970fe1409e34c86c091ab040446a4fc99f92203c9338005000e222a7e4c417067e4a4c8f78fc9002a0baa7fec46f069a046402e832301860e347e6c7470fe13f2620b821903953f0e82d8f9185aa02027c6c3a10861111e22380fc9ed3097c173924104fd3d6e3578738835711f427a40818356020484f4f378276062a042c22d00ea021278fc23501523bc640e8858810306ac040908690a300fc0f6807c9097006427a484387c20f743df45018d521ce205ac837103d02060d58fd1016a098419b8081061a0b9c43c885d020a140410784f183da08d2040c1ab01023f42253d235247e1762040c1ab1df6140405a81ab0102129c737820f09e2212c08783371f3208b442180e70236437497b885090874944818805b021e0984037884321ba3bc405f80c303d2166c8658045253d3bc66d092589087016c08792e9061202fc0f4884310a3064c86f48438a3e210c91a484b89e2016c928820f021e0cdc818884b01ce039408d90dd25ee437c4289267246a011428a90cb21a61b2431592b690a3043c19b9044909713c402d820f021e212c7ad8309017e030c0f4859b10a23cdc865484b841e025419b806f21ba3da418480c30af6209c87044f190963d4a253c4a709e2001428080b50356069c778820f021e437c7c6830923ea07a478f4f8d84c20cdc1738877236a4af2253c1ab09e23bc427881ab0a02129c1078135021e069c86f8f1fa42a4382278c1ab20d5129e28080b5035607a40f591f50612129c2788ef1831e3e62278c06f021e0254107833704c20b9c8ea92210b5621dc8da813503022014276847b21a60a7483d9140894f3d4c0d5c4a7035641447e690811de2024c78f8ffd041e040c7c68e65007e13c47a58191204e3e427c6cef120a20cf47e68ffd03da040c7a382cd20553d1e187928e9e3f42047e68ef105b2399427881a31e9513c60f7812f007e0404130833d24ce203c40891ef230e0b9c175830f257106ae2538081016a0cdc0d5810f09e23f2476a8261061a0b9c43b91e905b23c7a278cfc309e23bac01f81ed041e043c21a807d24ce203c4089293230e410c7a381911f1a04d446d910f0395410e097904289e30cdc130908d007e13c2846d251059e3b7a825c5c325e913ce130806f24ce203c8d4919d119e1ffc46e91d10b5611ec27992dc9f873f0c16c8e589feb160c0544fc384c20cdc16c810f1bc20c340f6882b05cd13c608781ed061a483a0d5c0b5066e129c2788fc91daa3ee4130830d020a0b9c43b91e903563c7e70c88d5807e499a278c0b5094e14047758ff505b23964082833709e2065c7c644f1807e499c4089187101e46a4049806f042e04d492d8181119e0f0c9649095211a097490d81ef075a055a05acfc3016a412a253c08105b2129c8288fcd210239942788ffd1e3e235485d50998b86450246ac109041e024c19e8261086a2354933880f233a) (ReplayFast.packedGroup 6 0x1f743fa4325892612443df41c1812a0cfc20b91f0810302040e082d5210d0a9e8c592808383070406680cf01fe3f0c04083eb0212043408082a71a8e3ee47ef8ed5064a3c9c02d8201258d0c9604c8041064a0d34237822711be4b847ed880f0106145c3458fe0864b3f541928f77032e3f42192c3c5025a448c422817e854f07041f5810101020a9c16a8efa854f07041f58109019e3f0c04082a7064a0f841a6805b08de089c8d5820103464b841919031101e069402192d301050c9615381c107d604247e180cf01020f8413091ab06120b9c43b91ed224606340d19295218d0a9e0e083eb1f8602041538109064a0f8616a9004864b043416a8f5321ba0d34113809911be033c23792e1101e0104041850b025e20cc03d8261019a0c940f4884d242605647cc84151b42434c30c845d0a220f841ee84f321950c961a6809901fe1a2c0dc8f570bc6031419288d089e7017c2cd848d09ad0a9e0e083eb021a04247e182610192033c03782a7201a3cb480c8417025e0104175887723d247b4402847b0106474428584e50d9a138c80a42a783820fac08680c9019e3f0c04082a705aa3d4c0978041218e0984037841705d621dc8f491ed100a020c8e8847b0a16139436690d309c7170c28142a784c243c420b82eb10ee46d41538fb1032e43721f5c081111607047e1808107d6138c27982d71bc2040c7168e6f032220ac70544f389c60b5c737805b029a064470581a31c5a04447498135069a11ac1638e3f04c2033406780ff24fe41e41e184f32426105422e80f91d2e1d948da91ed0302474431c86410d9a3a54745852b0a0d13ce0f4904301820c242cd82e71d0621dc028886309e523466d087f08c130c9496044e384c2033c30488d109c637840818e2d109a3d1a468c2d311a23bec081900491a30b4c0ca8efb215a21347cc46098192033406782d71bea182476d8e6f019e033406486091c5a0444749812f04c2484c20a834d00de11ac74c82c71c1638fc7be804d0782117407c8e970eca46d4402818108f618e43208e951d1614ac8a0476581a2033c07f887711a20b9c184838d0f021e4c3b246099cde34047fe8e3f009a089c09781971c1609840379079217a0f241e1841505d620fc43b91ed100a474435086090f510fae0408fc303820fac69582d71cdd34ae06782d303223b1a1f5cfc3010207040678d2b20d63f0c13080810382033c69582d31cfa0fac6fa4ec784c239f47058417054e480c1754d2b9d8e47247638e6f03d242040ca82611a563bec8fa830905ce21dc86390451f313b1e76382d31db737d40f58e2c9d8f065c1698d2b9cfa382c1e290788a131dc43fa44f383d202fc18483af04f907060e08f91210d120612e923323160a920e2c399076d07067e18081090207040e284f31daa00fc19e826124ce203c8f7850889e707147e88119069a0cf423582c71f7a48cc279880f041a4b82279c34d067a025403792ad24660c24407838d119e3f947f141c5838a086c107901b1a560b540e2820d069a0cf423784f29a570b540e2821b1a563b1c8238dc51ff93b1e10d820f203534ae107820d069a0cf4919880f25c211bc80244ef8b6616bc87190d30dc2149c28141c589de34ac0e248518b62233a0e2c1c5086a0d7477d900508c62142695c4ef038a0d3419e846f044e13ce970880f25c50716130833d1e0e0bac20a909f1a560b1c130833d1e0e0b9c2798edf102a21747f481c5046913ce19e809500860c3c7638edb026a13ca76fd23324ce00fc76f4d2ba13e11ac1a6833d044e4b8422e82c7101e0f0491990791f0113be277833d1a56203c13091ef05ce0c241758415102a21748ce912307820b548028f0325463d4a781c34d0232016c05f81e90466117c1c68f0308b93d5e03a822d01f93c0e02d9177018607a43a387f1046a3562695d23305aa0b2c81844ef869a0cf42378227243a48cc93382d5008240c47fe920b040234aa0e0c1c109de0202284c2e7061e3ef41638fd089df0b547e844ed807e146c2c1807f0947486405443cd9172177a0e2cedf03da3fa20e0c4811f860cf4130809500de0204276817d09de086482883cd1e0600fc933880f102247bc40e918705d60b9c0e081c5061e063405487ff206e3d5c2bd847b02b2186425190eb00ca1b2426e43cd8432414419e82610a1246ac7ab8041079a499a277c0811f861204276833d04c202540378f9f1e0e0bac20b8f03007e499c4078811102a4674467881d230e21748e884ef1eae0634278900c89df4a4c2774f07867a0254037887723aa47a48f6922124ce48d48e885ab008a00fc28584e90d9a3c1c7b68f089f3f02047e1848109da3e7c8638f9f02fa3f2487050398e821ce27e4c33d04c248cc1e6c80f233a47bc89191d105d61f4c20c83cc9f3f0cf4130809500de105c7e482eb03d221dc8ea920b23d247b4910923324ce48d48e885ab008a142c27486cd20723db481e44ef825e07bc3ff81cd0152056435084ef0c12128c24244ed867a09842768f9f082e3f2417581e910ee47a491992671f0200fc86f44ed867a41ec8c783c5218e04d427690e1858e40da276c33d231e0f14130809500de010c919880f2352467446787ff030247442d5847b09da1b3495390eca1bf482c763450986120c8c956903689033f0c04085090902222a85fc7770fe9)))) (q (q (ReplayFast.packedGroup 6 0x28340e18ece92d71f4c34f87a892c71f6c8b849618f92256e21a87f692b3174c3c249098fa647c2479c90d12d610344ad934311e6070c3e089591211256e99e8960921b10344869343269223cc4b1895b12be3f1e3e6900492c71f1499689610386256604c809d01363f1c76782e3014a258c92b8958a6a3095c23c534f8ea61fea846c73d21194d3625786bc9e531d143f84f239e523c8c0f68eae921b2424206930f0f9e1f8c3218257123606ec324808d12194cfe3a3933ea6971954316495592aa4d263e787e4a68f0e441d753458132026c10453438132026c99d534184f247ca99fc09f013217c42d2533d813e026c33b533b84a2081a99cc54f0e3d4cde0a68208a65b027c04d932ca66b054c1d7533384124cc60a683aea65f1a6c171854f0e494cb63068678a657181488d46db8db61efa994c5cf0f094c9e1718420a63b0e5c98e508d813e027484653258d361afa991c28d065d4c861648478a63f1f1c3f8531d8386107298dc30f08414c66017801f0f8e1f140bd5317807e01fc90c88d6a62b0e5c1d753138132026c988c24b040d4c3e01780eb03154c363018622a6171dac3cd530980be030a983c2e308354c16135826d0f7d4c0e04a8335105d4c06037825d0ffd4bfe09a91b2a5fb025c2db88cea5f70d0c11091ca9ba304140878dd0a5f3100c97bc16d077d4bc608c831d01854bbe115842703c14bae09192e9844e03f2971c5cb0a0d4b7e3cc85c30bf94b7613182fea5af089c1a6846f08b94b4e34d86c0937f4ab407e809b08612676969899d095a26fa969c4af0952269a967caf319ae4b2e1b18462a5933b6c27a52c5824a045c75c52c38b5e145476d84faa5830c2c17252bd807e15fc05452b98cd2155277dc30d1df54ace38e85568397085c09a81caa42f013c90b52ad813a0d4c07e52ab8e821cd2954c10b24cd4a8e30f864c906b147430f883500fd4a5609681351d4520d641a8158a51f05248ba51b380da46ca925d24b05c94a1e186927f84c20b9292ec25f061e0b9292dc6b10fbe1efa928c0b706590ed619a8365076a0b92926c33504be0c2c17352418452050c0c550f58b8e43d291ec22b084e0d4c22e523b884e422a915c7d907ea1fb2914c0a50b19487605e820aa4371a4434992138cc217f2907c0530185480e12b8690a3e31a643d451e58d321afa8f0c37908f1475e0b483b8a3930a341db51bb8fca2fca8d5c17108060ee28d3c13d03c1464620583b8a2ef131c31a51378c1a18b2894c73d0fe143d62478502a1e3180431250ed8122025426fc279062d135626a802509bd43ae08d80c2a1c7017c2ca848909ad43863dd86caa1bf183431750dd8936162a863c7a50d7942f61cd8430a163183431950ad87360ef2264c4c90c6942ae14a83bea13f02340de50878bee1a52840c399077541ee26686caa0f30bd4218506b8c861a32828c6470c45411e3548732a08b094423a50438ace19ca81ec1db0ce940de1c38478941f188c3cf87e2940f1e7435e49f582ea18ca4eec6ad0d5600ea4e1c60d0ce525de3da867291f30dc492e48ef8fea107e3d587f083eb024c04b81f50bfe107c3378a06883f27d40fa87b50fea1dac3b887730ff223bc047809701220254309841f0cee15cc2f88693044e095407e441f8c2a1ed43fa87710ee61fe4338822b135e03f40f085fb084e1a4c7b68eea83eb27d4477808f0126025c50789dd03ea23e47c88a070cea107c0ea89af0ff5107e21a81f511f2024c04a867503b6107c4bb49af8ee61dc407e8ffd0b0f17ec34941f5941e27744fa8097012207d42e785f70be226bc4e184a90b0d40363b980fc83eb1a4c1178093012207d27fec24f1fd308fc07e4a0f8f8a283c4fa4fe3845e1a4a507ca0f0fe1288e0b5862e943f0d8c18a49f5812e02547f18a0713ea19dc33987af0f6a1fe43fa87531ffa08ac1ad88ef011e025c04880950eee03f43f887291dd6046c50ecf6d0d2527d650f8fe913ba287480687f50ea61c9c4fa8a2320631f043f8501b82a607da4fac7850b9e1a3432187e30f9a27d280cc73f0fe1287604b8095143a40643a98722a0331fd4806c7c90fae27d451190058c8e1f8a7fec72314393fa67f487c90fae1f945114fe98c1a19cc3e287f90fea0d6c2e4877f1fcb1c9c3f84fe38126025c337860513e93f8617a87349fbf1f0c3f84fd5835208127e8c7cd0fc53f263e287f09f870bd4215438187021e6a7dec26306013ee604b80951f3d3ec61bc8472941f025c04a87450e7a283c50e8f9f8d361c927ccc5c90efd3e46301866e9f0301bc450889d230a3df68e5801125013dde04b85b9119d3db604c811701f93d4e243852522813d1e02f80c09e5b15d48f285789e4f01b43209159227e0612783c1f1014d3c0e35787329df704142c0804b23993bc602285111dbf13dc76dd24700fd3b5676390b90a3a42aa763c5110a2e42c274cc05301813a5e1a787931d2717143bf4e6f8452050c0f04e0b8e9e169a695c791071923460538ef10469222e0a4839b03c101f6230821300f9218e1fd818a909b08741e2817e87870cf413091db101e46748f7912305d60f0c1e2841c9057042c19e8261249920a609e822303f607823b2c1070096160c05545018e7e1402377c1e103ca052c33946e9808601fa279c6b71051124e37486ef0f7d0fae1a6838c87c3) (q (ReplayFast.packedGroup 6 0x142c03c8075079234d47d6851d280e3e821e4d4091be2142c03c83c91daa363ca034f63861a424a1e4c3371be2042c6fd821f21ae463c1e48f630c72104c3f28a009ec701e49fa8f6291db16ec034821f0c8223b4a0bc10b066e233c8d9880f000a499a86bd0d71be3142c03c8073282e37c49fac1a30d2137e6a0594069be3142c03c80731be633a46fc850f280e37c27b7c07927ea3dbc7b1851f1ec13dbe28b85151edd4fd603c807327ea37caa04c50b00f201cc16a90e52812505e7368e7319f2143ca038e6aa813439486bc50b00f2502486b8d9f0a3a501c8645409a1ca142c2888517283a501c86750e580f2505ca0485170a2a4392a04d0d70a3e4352a02cdbf0a3a36ba87dcdbd0a3636ba7b5c2d5219d37eea0490fb1bf63daca02541f84c24602a0dc2790765501628585110a2e5074a0d9404a83b502c6da541b8a2e144428587f113ce43faa02c5170a2a506487251d1867a474287dcf6b21f650229f4d3e90bf9279e07a80e30b324f5c2fe498b93160d8c4f35107945e0d8c4cb5105821601e403b901f1dc6010c1888f4111ad43ee28580f501c601e48838dc10a3a147c87d9405220950660d18694a82f01e40398e6d1ce6144c73854099ed65022a0ac31122f5504e00e90eb28231d243f8540f866e097418891cd015613a440f940da3da4a02720c07700e60cdc19a8e4093f727ec4c683631231502e016801d0f8a1f0c26d540980e601e47488e9f0a1e3a242898e9d1a0e142ca03c0f501c6501684787f10b3217f27b5cdfb00e63dac0d48e74a7ff196467c93f31cd54ed64ce89bd0956275a817c7dd276a450c4be4f6b9bf640bc7b553f981ea038c3ca85910bf940be288807927fd3dae9fc8dfa850300b400e850b09b61aec084807900ee01d401485151f2e41641088fb7205e010c12e923310222054404885d050208d41d58f6aa807401c28a9002a803403c28a9010a7ff06a486c53f98a1619649fc50b385aa42ca9fcd3f9035243429fcc02d003a136c26b88138f86204a9f6c64b0fd14efe3d083aea08301e403b9077277e41d27b9d0410a3e40fa7b2c07900e637cc28f8f632796142c9fc4dfb80f237ec7b24f5da11e17f26fdc50b1bf6144428b85151eb93dc632c93f29ebb4fb47b98f711eba4ff69fc93fb8b321fc29fcc02d003a4fde32c84d69bd701cc03b8deb066e37b616a8deca7eb37e42898df69bf701cc6fd53f3a78e1fc209cc311239904de19b806924424eac40186d50d9e04dc09c87a8a39f024c8e753f18686495279cc2cf1e714fbe3f4892ca7db00b400e87c50f86136c69353eb807e468a866d0d51fe314448664fb7805a00747f840b583e202d2769ced31f6e07bc76c4ed383e207ac76953e98e1213629f3c5670e654f963a780bd0b514f8e12e93aaa7c303d40168e76a7bf120c2aa52ff842e4bfa9eec6030c414f6e1e291aea7b309e436153d7805a00743a386c509b102d605480b502b139de3a3873d0ae51e461a283371cee1e4472e53d5a79239b276fc019000e3b7a9e9c39112d54f46022807f279f12d49e6c86110214f2e03c93cb0a2a146c7ac53cb80f201cc6f9850d1be14f2628a851b21914f1e016801d0d8a136a9e2c74d0fe14f0e919880f0546233a9e0c41322653bc623e8ef0a77f01e403b80730a26147c72553bda4720d9a9ddc86109650616155884503094ee60ed8204a76f04b48d953b580ee01d422983a107d94ece3a6829921c20eda9d8c7d123e14ebe40a889f0a2a13d4004807ea75b46340c153ab866e4602400c80125014ea63dc87bd04dd4e9e23e850f09e94e9612e93a3868a4a029d0c5d925a34b44459539f804a00b40198039222a18c2281c5cb0a054e76357873aa73716549ccc4890ae14e5e3ee87f6a72b0cec08291caa72719a40e75391812a024c72d84271c354e3e110834708854e3610b813503094e2e08b81fd017d4e2624b87bea64f0cf41554cc5828e062a660c2590be61a4a659c207041604f48ba4bab8b921cb424b857295071f2c3e687cf0f922eac6608a8319661fe43fa843508a61d4c3ba8be5198a1e843ce841d0e3e06fc2a6867695071f2c3e68cc10f9e2eac993843508b2116c2298be513fa27ec3e487f50ea61dec3ba8a8301f932062f98aeb9ffa1a4a541ccc50f424c1c575938919021d3c54153898f3a4ce2993c7c90ff12a0e2f98cc50cce2a0c9938aeb016e3cb42d24a83837e070c8ae8a82a70f070c993538580ea01cc12b81b4a7071dbc9c0c7db0fe94dfe31a860f09b10ff63ec83fd0fd94df6256937b8d361af29bcc79f0c454dde1f99168a6eb1f7422587f8a6e712ac35e53718d7e4dbe3ce87e4a6db089c956536b840e081402d80c2a6d31a6435e50c7a18e0eba9b3c75526cb1a7c38f53638e9e02f41965361880e02340dc528d80424a329afc65921bd3d6e04f809d1eb54d761ae8786a6b7391482b851120b14d6613886bea6ab4d544795357813202743a68299065d4d5604c809d06f20a341945353851a0efa4aac65d0fd923ce479917112aa2602153c2a700fd4cb6206913291e7103480288f2a2e31034802c7d7121b198c3f648f3a68623cc486840d126224048029171267a28328b8c931268624041cb81c322e24c9c5165171a67e027c04c809d0a021d042d287390bd61abc38b50058132026c4e680a5267a) (ReplayFast.packedGroup 6 0x20dc4274de380e601e473681af1bc61a4a6f5c1f11e3d378e03980791bc638ac6f58df2816b011c08180b49be704dc03980791cda142c03980791d2201d4704821100ee392c67f82d51cc6043c79087f11bbe011c7454deb80e601e467f908e9bc701cc03c80751c121a2c3c8ce910c723a3a290c7b90c65139603c80731c5238bc2868e2a8793143472742819bc614346ee41399cc2143473341378a420a041e48dfb00f201cc09c813709ca1e440d78e2a8f2301cc3c8868b1bd60b547114deb8f221a2c3f58df30a161fc46e8c33700e601d46fe88270b7601a471d8deb27f237443668e2d1f0245623c8c1a91bed139609b852105020f2403c80731cda39ac712850d0d1639c209bc1390a420a046fd850b00f201cc10a813719f239b473585bb0a1a39c427287911e42376a3c8c82501ea038c039806900520244081804b10621e441a1833d0bfa39a4729857b015207a40f692ef1c25139603980791cda01d470286410b76139209bc1390a420a041e48dfb0a1637cc09b807900e63a047978ddf0096040c10a822f0d26423c74587f09e5f08bc3498f219c761fc2745c0f501e6038c03c807300d200ac2fe857b0e9e1d042c883011d16395c2db833d239a3c76186830f1cc60b1c71e4e3b81ea038c2ce94130bf904de1e48dfb045e0a042908e3b0d2604e46f982150a1603d407980e300e600ac84782cf05aa17f43a787410b3a0c0469481370c8237646eb8dd306162462719c22f00e601a471988311ba2040c6ec4e33866e38ca78dc5bb045e228c27e86cd1bd53c6628580f501c617f43a28e409e2f01d40398e070a1a3832720c50b276938ee29083c91be61fc26fbc073279637da6f9c073035233a209bc3c90fd6040c04882810a4204e46fd82151a5216ec0398df3059e0b5471d8e6104ba012409b4df39bf60a042908139059e14340818091042a34a432085bb045e142c07a80f301c601cc01582d51be633dc7338e3704ba423c3f885fd1bd61d3c3a086cd06024604719c33d1ca137ce08180910b76085403483371be537ae07a80e30fde1a4c84785fd0e961c5a694c50b01ea038c03a807300d233ac7038dcf0a1a012c0818e0d211e17f416782d50af637fca078e028273148414083c91bf6142c03c807700ea01cc7258e451c0239242dd821f0a1a393c3458e2100a301cc03b8cf301ea03cc071806900561fc484785fd059e0b542bd874f0e8216747198e4306023754028810f1c8204e2290c3c900f201dc2908d2920b206a479f4d298a420f2403c8deb1a52367c3f84d2980f206a469487f09e2b0f1446d4deb9bd6146c29083c91bf6142c78a900700f201d478e8f6127f21a2c86b8f5f1e56025c2db82cf27e93c566f580450a36148414083c91bf6142c07a80f301c601e403a8069005643347cb879527f21a2c10f85fd21a6400c3a78741012e16dc0848301210a0cf48d14f13901e499a6fac311015523c63f488f09bd7148414083c900f243240d48f588a4314446fd8281079237ac32086430cc614826f6c683119621226f5c0751f2a06a478d4de98d164002140c3c90a1600b400e828127ed14863f48a0085030a041e481a90a41209e03a8073042a087c6fe4521879237ac24d86430a420f241408dfb104e37ac6f48641043e16ec03b82d51bda3c4c2cd85951e863d346fa8f669e2701dc0348eb91d523ab42c78eb7012e505a6f6c5bb0af637a410f82d50c8201dc0348091020237b42c782cf1e2a3cec7998f1324664f0c9d64f15820200fc048807700d2505c9338f2f10220c4440e80aa9e2701a47a58f3322b2491c9194ded9bda3d326f4c57b00ea3c842cd868b1d423c4c10a8de905aa3c626f4c07500e637a4080803f00ee3c5c034940f059e3c526fac09700d2505a6f6c101007e01dc7a18069281e3ce26f5cdfb104e16ec140807500e614546f4864100e637d46f580751bd2087c2bd80691e6a4a940898dec9e6b175c79a4df58122025c6e685951be93cd60398deb00ea37a410f80691be71394418482785020f246fd80791eaa41dc7b0807900e637cc86b87eb00ea3c7410f85b1021a01dc79f850b00d200b400e88272126472c41891e923da22e47a484d90af617743c087170d9a0b3c940825d1e693d263648f48904f01e428581af1e56209c7b253f5a34a3cd2413c07900ea3c740398df321ae087c08680690af6209c75a85951ebe19cc97e860d101e3edc7a4d2331e69209e03c80751e3a01cc6f990d7043e16c40868069012200fc8e688271e914eae12e82a4a1af01dc03c8f3f066e3d2616a8f48a12703d403c8091012e3ad49cd8f5ea0ef0a04803c1a907913dbe171910e9eab0f24285940b27f90a06140850b1bf13b1ea0587f085030f2403c8073050218ac6f78f510a2a3d52140c073079237ec285807700ea01a414085bb1d8e3d547388f9b20ba087c3208fb7034a40cc80380430212499c40788992352060c46e800f002e4f0c27e4ec7850201cc1e485151bde06943494df190921396465868685030f2403c8f5121aa069403980791cda0a0480143c987924394a0c8f6e826f4eac27281368793142c03a8df10792144428b941d1d8e501c7d24ec79bf60f2428594091be2144428b90770a1637e4476c8ed1d8d41de03b8df920dd0f266f8850b00f201dc1e490770a3a37e483443c99be2))) (q (ReplayFast.packedGroup 6 0x233c04a80910126421477c8fcf05b60c7c91d48e180ea01e47cb807720b201a41f190c506860f1447091ae931704dc03a848500e605340dc448587860c9c09b850b01ea038c03c802d003a0b542428ddf131642e428f90b727d201e46fd8eef020201042bd8e051022499a702c10100f201d47c78077209e0104014881d015202ac16781e903de40a47e5830f1c1241fc24092ef078a429a4c5cddf0a161214a0583c3026e0c9c0208e05025a262c6fd904123b620448c385511c57167c3f8455181c600b400e80c109ae07a42a84e178b1e449c709d0df09ad262e702810b0082142c03c8e132082476c40788112352207440482cf1ee6262c785851f1e19262e12e802d003a262c188857b04fe1aec26c4e1381ea038c016801d27d2163c2bd810b0082499c4078811235220741679105066e384c4c5c079005602a405581ef1bea0c24186898b1f7648ec8124e1380f201a47878f09043e4bf2702c10b008201e428580751f5a147c7d592671022205c40e88851bf63b14702857b01560c441678f7e9c0b01d403c80771f0e0cdc07a80e3005a00742fe84d90f021b241b383111efd37eea0580f5212d377e0d783c293f70c44053498b80f201d47bf9035025a21323c8c6430fd112161938079026e0f0c3c881af0909247e16783bc92270d8c234479185aa01e40a6850b01ea03cc071802b1bbe06bc76a86350f2238ec3ca85fd0e961d3c3a0830104ae27ec4c5891f122612b432290f8931701e44c586451ec63c326efc1af28091e4603c81af280a1fc2352c0f301c600b400e93d7071a1d3c3a684d8890b121428f851d21ed121687c851b22050f0e03c83c32006121416a8ffa8c0f186426b449f843a4fc2242c13700f201d41e18f7b025a01dc7f79003064e03c401491db066e203c8f791a9109a402c24281e9093e3b6476992ef03c23fcc20a9286893f04dc19383c300f2400c24281e900ea3dec09680771fde476c40791a9109a205c44283370216038c00e80bf061211941b2448580f201d47bd812d029a01dc7f791db101e46a4426900b102220248c3881d0216010428581590c32121480b8607201e12a424f80a91db20b3c7f39301012e239c2c990148c0f01e4016801d09ae15ec2cd80a91db1121603b80791fde042c28580e3005a007401585cf0a3650047db84d709b63f9c2bd86bb04ba02a413f8ed906120c2c05f8ff3247608121e1c137064e0104285807900ee01d408487910786121430380db04223e1c7d58f8f0a36147c8ed8fa11f5a204440a88191012217445c823b0cb201d403c80771f0e00b400e8fb709ae136c7bf857b0d7609742ee836304fd181e193813702124a822a8c61902b112161e18327021204dc020807900ea0b546ef8f9687871e441938137021203c4071807900ee01d4014801d03d207c40f583c320ea3eac7858fdd042202fc0f08309082a1214905831d207e4244919825d067a492a242c02901e2078420a807500f23eac03b9075216e38248ed9255101e43bc8f792ef24fe42421e1c13703e207a4193810900f2038c03b807500d2007428d8e0507863e5c7c38ec51f42030405f859506120b547d48f8f1c12025c2d691db101e205c467888504620d921e1c02903d203c409b83270a3638140f081f100f2038c03b801d078641647719069018202fc16a85950b3e413c83980970b5a12146fd8427203e419419c91a4890b0b548f143c3842204dc09681e900520c9c28d8e0503d607c4084804100f201a47098ef905aa3bbc70491db24aa203c4088f0123524bbc46e8ee9012a0f0c6fb88cf0c0e154435284849c271e441938e1301c6007406080bf0e9e01e42ca90fb0fe1384e071801d018202fc3a7850b1d8e1682704c07900520cdc1a1833d214e4bbc83f4e0583d607a4084807901c601dc03a8069003a3b4c7e08fcf1eea3f5c06082110b2a3f6c16a80970b5a3f2c8ed833722f1377e108929e8f231e44108807500f208547d74791864e04dc08480410f2223c6924885a8f230c9c084823500f204dc193879103e201d4762812d00ee3b8c77c81090082142c6ef89e71e0a147478687eb27f20b3c78492671dba23c423f9301101d377e03c8d190fe11e460f581e901e200a43c881e301c6007406085931bbe1ebc3394ddf8a163c823c8c0790a163514790432780f201cc09b850b00ea33fc7368e09025a1e441938e2b042206048da885b1c0a3a3470981031bbd384e039807900ea38241088cff046a07c46efcf211bbd3816039807900ea3824108812d030246d442d8cff01c60074088823503d207c47028dde9bc707c46f14dfb81c6007418f80be9bef025413088029bc7040c054432780f201cc19381af1d1d0c9e03980790a160c9c30c861f1d024f1c6fd432780e601e403a8643029a03c40148de31bee377c1938e1703c607f40da432780e601e40a68de31bee377c67f80e3003a0c9c702c0c1223a02fa193c07300f201d4704812d042e060442091871bee377c0f48159009e01347408e3d01c60c9c6fdc07300f233fc3f84df780e601e403a8e09025a37ec70b821725ca37da6fdc04700e601e403a8e09025a01dc72580f10052078c8ba81e902b220cc41b91a9103e21340c08e7b019a109c0538f1d1cad378e32190df13a11e46039807900ea38246f187909bef011c0f781589be7) (q (ReplayFast.packedGroup 6 0x38444138dfd00ee3804675850b13ce38ec69442818c8601d40398051090a0c9c285802d003a0a0415087eb05aa380c1e486c509b2167c3a782cf1b9e37fc18893ee8793014428583271d8e0a02150c50b064e01441408485026e010428a87eb00ea01dc7c5940b005a00741678f8304ba0b547c9810b066e1fc49eb86c509b21c5c2bd859f0d9a3b24940920d1be90a0603a8f170a2214547d1413983fa0302028c55100a2142ca058f7080d3011c0818dea80a323b42a88485026e0c9c41d813900a206bc2728281025a19641e4847d009e01a472087c31e321fc2034c21100e615ec2c9806901a216ec6f58de680d301dc039806909ce390c1508dd889cf0844096807700e6043c6f58dd509ce379a1e4c21100ee01cc7248e611d120cdc08786410b7646ca140c50b00e633bc1e44051864e1544476813909ca20ec24281af026e04b403b807300d2014447385b509060a047248e291cc239e419b8211021e4f6a140c12d00ee01cc034804f05023884713884d1082200c12e82cf1c3d0a06027812d00ee01cc03482811cbe390c4268841100609741678e3685030844027812d00ee01cc034810f11d2391c2308339050123a60878211025a01cc0348337239646bc40283c504ba0b3c71c48e780ee01cc0348e2d1c9a399473e8211021e0cdc2308281931a08e2028c3270aa223b409c84e5107612140d78137025a03cc03b807300d200ac0288e2d1c9a3a0c732821108fa013c08783370502466c40e88031bee097472c8e3f11ce48ec17f8e19082a07ac0e548e786120c7c7838de091c7084408791b280a30c9c242855111da04e4272883b035e04dc47184e5035e01cc32c866300a2084410f8e3080a3239c3f884830b6a142c079807700e600ac474857b1c161d041808a0100a238847118dd11c6101462da8051090616d40398069054238cc6f386411e35280603b807300d2392471482a11bb923a628580f501c63d72473c0730fde1f0c67e85a71c81238e2da812d0a1601dc0398f211a0e33bc6798cf709cf087c320810f066e46ca272c4e5012e01cc27385930b3a34043f844e78a1601cc47386591e4223a42548cfc89cb025c048850b00e6339c6f083c9a7f21fc2140c84109ce488209cc32711da0f24039883b02720cdc2a88485035e13940878211026e04b403482810472263420688e2850301cc4768327050216bc2dd8e9c850301cc476883b064e04e42a88485035e1394230845f14020a041e48337021e084409b80f101c601a4014801d1bbe143473c8de9046a07a40f580bf1c2a0c240f092ef082a395413082e5244a4c0a6f4c211025a01cc034885b131a46d404a80932272395470a8de5878248f26efc1af09ca11841e48337021e0844096807300d23a1473f847d009e377c4c692211bee396c11a8073005207a40f592ef1c35377e22f80f301e201cc9c883fb08b9280619388ed079201cc41d8139066e154424281af09ca043c1088137025a01a404881f1046a263642d8857236a233c273c4e703010f2603b807307923922476c551090a06bc19381370a161444476898d1bf2280416a8ff8940301dc6fc8fed025a476c40791a90786404a4c6c8ed064e144409b84850a1601a4500898d008204b40848df9253a0f0c8594a0191da0c9c2888137008204b4285807714020f0c6bf940720e12806084929c93a3024404b8ee491db0c9c09b855111da12124c6c211021204b48ed8337101e47a48d4919d11ba13ac2738f7c91db196428585110a2a06bc47682d50082038c03b802d003a3ffc85790530212084426d8fb70d7640b4919825d253e20440f481f110123bcc93d827e91db19640d782cf02160104933880f233a46a4096850b00ee23b4a05898c91db1454288906d202240ec19b88ec931b142c9f948ed91ba0974275928091c3185c3df4551826e04b4242832700ee154428b851511c241f416a90c123b6203c8d483c3221123864708551064e144428b807720de43fc7b588ec91c3142c19385510a2e1444a0e94068aa304dc2a883270c7612140a688e1045e4e144c684131402192c4e8862f0f6a11944c5c4350ff123d62098a0091c3053403a80730369154609b814d00ea01cc0da85510d1920ee16a84848aa30c9c09b812d01e2038c0398029003a3a7c10f85bb0c820f0c424824b119623d4341866703c638740f786691bca3a542c980c0890b01cc2a8850b090a439473883270a1a4ffa150c047012204b41088de30206207c40d91b5100a233c150817e8aa32384084810b02020c9c28a85110a161544850909b1dda37ec7fb455191c2042408083270a22145c28580f501c615443cc85fd1076166c6f490ce90773b5c3458efe8aa3142c03c83270a2a433447081011dfa04dc03a8f9b025a01dc82e8da300820b2c819825d1c56038c016801d09b2030c2a886bb061220ec432c86504fd238609b804124ce203c8d483270a2a04dc03a84851f3604b41e190e6890b12143458073026e0534352c0750371121609b814d00ea01cc0d943c3843e19040c0432780f20c9c1e1848513161a949e4868b21a91a964c5813700f2121419383c300821a2c86a810d1e261214193813700ea01e47cb812d0a160f0c4c5868b21aa043486c821f0b6223846cf8ddf213a11bc35287f09bbf01e403b905900e601a4015835d066e) (ReplayFast.packedGroup 6 0x11247244e9f9c7638e474f4ec98bd61a3274fc7f11c921eac22b87f50b9215e474f84890be602dc2d44ec7a77e1f92762d34717753b0e34c82a09d3f15e401692ac9d3b054c54a4e998d323a461c888529c773a4471d4e958fae1422748c5c90bca0df43cd4e8b883e142271dc37d1c7238ec748831f1d1615e4244802d0b5217d49b68e989d170c7c2bc802d05da027c74a8e8a9d3310b43d8908e9d2b17d416881289d2338e42bc802d0662027c17680b71d1703f473dc4571c45399e3008e669c7339ec71c4c8186a632049564e7f8c0241425f6cf9f0e462fbc3aa8bec9cf7027c2b1855f017a39fc7458209040e19d430a8e910662098c0308e7a9d233a44091823d24c13a2e73f855f0ac607640ea8e8a9ba337440dd4e8b817a3a2c74a83309d17027c7454e959d220dec9304e91805603cc1834e8b84c60a3c73d4e7f83b639fa71cce391cd13a2627586d69d0712b48a84e7fa23e19d273ec52d228139ee18380f3007539e62f5865f0d1929867ec8a609cd3449433a4e6782a64142732c5eb0b51398e0a993469cc3054c3114e5f89a20a6e14d86ca9cb71e941d74e399c76157c04f8e389c8f2a740a98cae9c73391c71c855f013e1fec72483550be20c1c349802b1cb3088c07e4e5784e20eca72ac7a52669393e0a983b29c9b0a44365493380a224ca725c08d036909a61348351060d39263fd87f90fb634da723c0e701ca0c1c01a81e09c871f5c3fc4e3f827a05ea71ec7131a6d38ee2138e229c730d4c977822b005203f2719c3550ff538c65a08f9f168938be3118e2d8f4e0eba714c7250f4a1a6c2108b0a9c4f1c9434d8b649c471fc4710c7ab0ff1387e25689329c3b04349d048d18206234270dc2152429070610c81c090d704344354e1980de4762140c10f0501385608693ae9c2302449ca4e0f89564da2706c06f25f5382608482349c0f16c43434e05821a4b0a701c21f1e4d202e086880a87931d0c1e44df5809237d2700c21b272537fe0838ff49bfb049c96f4dfb869a4baa6fcc0471e0d13b608384ec9bef04448e14de3821e467a513c5b522f9284e0389158942300fc8ab47eb8b5a1faa193c119064d25560238de2882310444aa49e3880242aa304c11b0c112766036913891af040446b49c7873610aa4e0c73f208d24ae0b49376924f1cbc886490f86a2419a482c7490e7a1d1c482890f01d203140618975004a15da487c7490e7a1d1c48285750ae625d401280c6920b249c4d980c28caf243c39e86570e7e284c4828743125609e44e049c580ba0a7a4e0c091012a0c5c49549b98aea15cc01c8495207a0c124d9c023004a0c0407d857293531fd43fd87b5084e19d24d2c6d31001264e3d1866e930f076c33b497583b625be33a87bd0861252604980952401249e07380e9060200e42b9490f8cae24140488095121e289c493874509be2842487c9050cae243c04b80950dfa07d449ec69f0e49243e48789490af61d4404b80950e4a1a7c49e49498e9a1d247dc8a12924f289c3a48926927709e49b8492184f21afa48ac7b70855195e482890f012e024432b868d0b9e162232bc921121e195c48a894912de1cfc49d8661136525be04b80910cc224dc4d44949921e025c04884af0b152456048809513c61d0c39f891509be276232bc643121e025c04886550cae24dc4dc8fd1134925160a683b292831954346493584a21a4a490c097012a1c8c9b38753270207d2487c09701220254490873f0e9a1d143a589c5138e243c39193670e4a1d4c0fa87a50fb61fdc18a843506c6261c983893492432504048809513821d3c3a387411242284c508831506c6264c0498097012a1c8c9b387250ea607d43d287db0fee10842248974928343b44a287430e9e25024a2c90f0e8225124a3c3a107c925167dc892692833ee44e24935889225ba482cdf7012e024448289351bf224dc4a4493d8df607d249dc097012224de2e98588920b1c344a28905126e1d046fd4905812e02442c4870d128a24f404b8091120a24dc2c5849b095e37f449d4905920a37e44a48783012e02543a08723128d24f64a08093012e19bc302893c9bef24dc3a587411bed37f632a91369bf73ee44a34905920a25246fcc73d0e8a37de4a38fb91289241648289471bee07d47dc86fb128937de4828947012e4d9a482c091012a1d0c18a89049bd711243fb4de988964e5a6f3d18b24cd37863de83e89bbf463403f407d808201f26eec39b0859375623e84f89ba33cdc0de4dcf8236031269bc5c906aa1cc43bf48019dbe2002699c261264d34a6030817a940312bc96949fb92a6286c48089cd02a612bc69349e788620c6c8a5498d995612bc6444551807e1542476c25d06860a92474c1151d31239e306867490771efc24688278d6600ea3f5c47f0afa15523cac6e10a05167e13490a88aa304047c444e787c21172272c7410d6a1594399448580824aa21e4c2f506550c9e18e805f017d0a861c887a8826f1b4c9d14051826e0144193850b0542145c03a85151f6614447d289e71a6e1fc2150c07500e6142c6758e0f0a26143c70694071c0d0a060f889fa826f014419381370a160a04150851107920104345807501ea038c3f88f2113ce3de47d38ec3021208543ca926b1bd50f2603a940b1a650a86140807500e60144242832719d61fc4345807500e6))))) (q (q (q (ReplayFast.packedGroup 6 0x19d4546c7b50ff129768c19365194128fe51b88ef0ea64e0c2a68b4526ca2d0a51bc709146d283e0a9934702a62ae4555864b141d28de7348f0f01de28dc5468a4b147e2a3c7a58a5c951b23bc3a98e690a9a4e0c8c19365151928de51b8b670a9a3d9c787871102a63c1c7624f6791de1d4c78790312306054c7b39347176d2d9e9c18f8916ce1c448b98b6c9f134e0c2a68f890fc23e2e3eb87f50ea6460c5af4f898be21a343218f0f27062c145b28f87a6fa1c4c5974f8388d20c640f883b29eff0e1c2394f7d8fbe0fa27bdc6710f7d3de63c8868c9eeb09e47274f73870e1e6a7b8c5f10d253d9e0a98f669ed7054c7634f67941e3d962f8906a9ec708bc2344389871249da55bc2b324d929c63eb87f4946f03bc3848a371e1e29c455b8ca395c22e847a58ca2956f3c3c2a68a75156e3d368c187530fea1f5c7a1cba31e962b925a0c27907592ade9c1854d19423d8c6534a75a70629d48c187530fea2ab63e487e494eb328452c8b9c94e31c2451b8f0f270615345a28b4116862c0452c8f5f169129663e987e4946f03bc55b9383155a3d0c51b8a75147e2a5454784af04f2409a51bc54d1e1e2adc9c18a59270629c47908f4d146d29c65468f631525296630d8f2114e228da30dca8d14b21a7c3e9839105421f8c30d83ae9e872adc5218a4b1e42291a55bc9751d1626e2556cf0f01de3d945568f0702a615347b38f43268e393455b4f678e223372783c1531e0e283a556c0ef1eca3c3c2a68aad02a63d9c79091830ea61fd43eb9347172d3d9e0a98b95156a02942c584a9268e2edc3878b88956b4d1c55a4aad82a64d1c556941b141e191c5d24f658a9a2ce49c184150a9a028c9c18b351e422d7e5af8b651ec71a7c7b0c7d70fea1d4c38f4b3596762cd47afc7d71eb3275c3fa40a3966e028c8b98b5e966f45cc59b4aa5a2e62a927aac279264929c65388f4d94a63d2e13c92529e9312bc7cf858b061e28027a1c71119153cfe24a9388955b2ad47908aac81473e7c25791830682162c50080a50146097c921925c9cd3076c7344f358b9203f278ec7df128d2d863da867496732a9c5b08b391c9b12bc5dac0a50b1528761c88f1c81df39340778bb51e6a245422b8a1c9e770d741954a1d813e3a2c2b9802d01fa23e42fd8a1d06592c163f3916d16093ce62e0868c9e6b039c07d83710ae60cb401280c09e5f12bc793c1531c593c8634d934c9e3f0d742334bb58e122ed278ec27107593c6e2e085c90f353c6630a81df0ce93c5e2a68f9e972b4d1c5ca4e9d8f6e4522733c5c10ae52f9613886c2976b0b7472680ef0a9a3c3c818938317ca2ed47cf8e67195a45cc6544e679f3e399c54d8e631775399e7cf93831e0e3e7c50791731d392ed69c18be5176a399c6514bb5976a24f46504bb5927a2a347318bb497cb2f94785cf0b1f3e45cc5b34f0f88a63c363ee87f89e172d8449e8b5e9c5b38b43124f09895e43c2783c6430c8e192c34685f718ad399e66e8cb91cce2a3a782c6011e0312bc3104ef3891e171c2b940ef83b619d44b78615092a0bc42b980ef0172059c1044e4d870225d447b4e238912393248ac9150ff123de73d88f693e30e4430287a893af1d4c8c148f7870223dc21889b18f621fc247bc8f703c600dc7458578928710ac11581e291ef3f7c818855f0702027c2a68e7b1c4611543f887ab0fea1d4c77985f10d1a19844d891831286275c47b8a171cce27c2779c8f924a203f276cc78f0fe93a7e2c785c10c5a183c30685789c9319243f14e3b8dee1c5a71cc0e90af138a62bc85c10b51389e04f862d0c5e122494549f5899e27d25f7c8290d212a4602889b6930701444c149b180a226c21c0ce39070202f45488bef1c4e45d49884e27806a00dc18380fb0af12fbe07b80f91e012fb60a6914297d306fc9004be59c4e2db2548c3811c7238ec5484be3829a188a548ca9111dd17be2f780fc97b7173c3c640f5805a03d2585c22f08c92a5e2f8868c95230bb405e809f0b9215e4016848927ca2a442138e489523081c0928fe89513126c9bd40f581ea15e2530c453272d1a9e3d587f4870338e474f8b0b070229845448e2904d2451c16e854d1e0a2a445ed86a7152e1c8c39287550f3a1f9454c4a97953a45cc54b4bdb97b6264c391872503861d5434b879d161a46ea5edcbe917ee2f6c301815320a22f92548cf9f1522264c39187250eaa1a5c5868bed03862a32548cca515223c1c5f74a899c5209a48a382dd0a9a3c145448be31e123b647798a8a9e133bcc64f4ed98726054c39286970f463b625f1cef317d52a267cf8ccf0e461c943aa8697161a332a530ce391d3e2c2c1c08a6115112f663028c9494c32f6416e8a61086a39225eccf0505ba2fa45ec8bf50c06054c5f186228d4f1f6c35386f697c7191c5f14a899c723a7c5448b0a993b190c3114be983864802544cbe915123274718c15322850e0671487fb06a60c1c01c857901f217941c084e69c5317241aa8f009327264c3924b0b9c723a7c7ef8b0a961b1f6c37b4b0b85ba15347188b0d1f3e38a45858b570386291a586cb0d16b2292c783c1c31f213c163eb8e430fea0d4c2e48f01860e00e42bc4ef3a6de1c92777c649192d3ba6323864b18ad3b96323864b18b13b8e3228cc69dbf0f9c76ec2290286078a76cc3b10c4a09c424d86ca9dab) (q (ReplayFast.packedGroup 6 0x49e283ec1bf040941de2a685a2a0eb10ac839c435259541962a683630632028488592d30e3a126c8328788a0e31a6c3d4506f8e8e40c2836c27920d30eb43d286bea0cf0d8c96584351d2a4582832c5cf0b45414e34d8720a09f157c33b45ef8bc217ba823c0390c2d410622a916106aa271a81fca530c412cae5c68ad11e962caa7b0c4ad27b926e62a78f9f13723d8281dc7c10e2240d63a887f0a0670e44816c605249d409e5b38431006a409a814c325254d409e01c8617260932760a68c9c9837180460d491f923e0ee2812c40710f5405e1b19016a03f1f6c3fb50178f12118c3a9843522c126d602889b4a02b101c8eb489ba30e226a7b0c54f22361e8c7b050138a9e4d9a808c7551d153f560d78fd48b3f114c2cf438b88920e2a807c14d0409401e2549150927b174c88840ef8d3e24f43d482dd01dd3ffe20681bc9f9f3f3c3374ffba6922e0a7fcc4a922a232d27fbc60322353fd6011803909ad264e2a789929fe70b7405083169fdf130c3654b9f8f9e1f2c5cf4027885a10bc01383a71f753fb602889a31fa226da352c0730d49009e04d80271f6d3fa67d5842a9fcf00ac13782f701f93eee7dd8fae8bdb026c0188b668147028c2f642878d5a0a1c3654fdd82d6459c98482089fb717245384fd7852a0ef27e7c1bf1d393f2e34f87550e413f063e787cd16053eee07983009f6f10b4217809d1f553ece04d809d085d3ebe7d5803b1f5b075c5b34fab874e0ea401d4247848e082c08a81b49cd30e8422987dd1cd210aa5bec7cf0f9a2df21c5c42f085a02743db838a9d3b3a747d04fa9889211d2714ce290b4d3e9e1a48300871711241c5842f1f4b0d543fb49278856249c3df4fa382b2462411a4fa188921fe27cdc4890ae53e5e0b58f938cb618d27c7c6430c692ad62ff87a7156939263e68e489f171d543c24ab78fbe2ada7c4c1bf223526ce4d983ac9caf053472b4ab5a66218ca2cfc7d9074210ac2cf8ab49ecf10d411784669e9b0d8c7c14f498142082278ec0a1266d3c2e0df8f078742114c2164ed58742114c2154ec58c3e1fa274ac7530f0d1e261b187889d170d8c3c34e7b84f24792666c2bb128d2ec60df866e947f3b5451f4af195e233347a58bb09cd3167c9364e5b8f9a1f92726c05b017d2c161388318920b028c58289049c4f05ac31a4b0581461f1430686751f9a2c12654caf91e962eea651c37505b52ad61ff8946920b241455a4ca19e962eca640cbb3187b3d2c5794b958b3e10aa5b3c431085a2d7e1a9830096871f147e64b398c1a18b486f848900c6136259bc14d268d23de1fd88f6966b2a243164b05960a15cc01c802d004a19647134b058b822ad632c868c94eb0e84228842a94bb09c49924a4b8e923f224f8cf3b08c525be32d862e9077043c9f140f58fbe20ea051c71101ea028c9c18f0f12dd028e38880a28703181456c40a38e120e0407a80a3270627c42a688ef0ea629724f8cf0f0aea14243e487e5193e329c5d18c990d3627c2523c35d1ec528ee3028c98870303d45a4938322e62d0a07ac711014628ec3a380f5120a0e0251dca47014615d428487b70f9228ec2bb803901f60c042a68431037e1f947c88cd4948f1c4438480a3120a292c3a380f507031a4c1c08a469497028c48285750aee03ec01c8a750602292a552c603152b180465a4a4b8a121f243db854d152a1a342188643037e292a54ac5090f6e3c3c9c1854d0d1a10c432181bf1f222c145ae4a75814628ee51d857491df1d1c47743818e8e3a2a07ac747014603d404f83811cf63a2c47c4a4b8fc63e445254a3b8e9228ea539c4af27b92966124820a94a712bc2568c3c920b17044824a4b95e63d546684a4781ea027c2bc8f2d004a045c3f8938b017e1ec4218842d047e320251ec06509b528ee1be8f1a937306fc16e843091ef0acc78e438191ee0e049b149b3871e10aa482c5f10ae91d1625786248c37396c38f40ef871e10c2051c54d01de1fbc3a487450e8e028c9c18f0f120a186c4b7cca917422964656461ba706186c53a8f4d194d186e5a18b0114b22d22051c0ef0e8e1d143a487ef0a9a4e0c48289a90146186c4b78a9b22e62a524b7cf07191633747268af88c372ce452540a381de1d243a389a90fde2414051896f13661d1c3a2854d0c362a4c7a48a768c373c3c9c1874727c2027c2a6861b1e9228ea4d4c975137217244d44a3b94e62964529461b9e1e4e0c3a28a0f0c3526ce9c187490a9a26cc5208af712ea0b7449e49b3a7c2027c4d993830e9215347cf917305ba25d451e49b38e8a1d245078a3a92df1fbc3a3890527061d143a4854d136625ba507c1dd12ea26bc4d449b393662cec7a48b64936726cc7a48b369367291c4ba82dd1e1525be5528aa8920b1f5c7218e950fea15cc5d584950cea10943df40a383d203bc78787470e8a241432b87490a9a028c0a9896f1366506c5ca496f82a63c3c55a8f9f23060b743a9896f0fea06fc3eb81f3045e283c51bc5f724f9028e9c187470e8a28dc0518f49166e2cd251fc4491229028e20a80a316bd28de9c187450e9228dc7c58aa8946f1d249c18aa4936702940a98f190a9a406c0df858903f219d44b7820f0222125416e859f136615cc49e8315062e05ec2d593e31d5103be3848a3f146e3c3c0778ca311de1d4c9c1854d14b907760ee8457151f) (ReplayFast.packedGroup 6 0x241e81d890707420e6c38a8ae1124226e448e8af0937340c41c787bd03b619e42cb933292430e841cd8920923b180c48e492196a2180448e490792420e841cd838f0f7a40f438a8907137226f44e5c6030d364f742568ac921222aaa4ded37d153d26e67aa86030d363d84591924f15fd241e4838f5526fa2c92490c7b11f9a0e841cd838f13221a6c4908ae315b22abc3ea87150e022b1c56f89a98eaa3a22490c69b1352248459e902d160126d67a58b8293531a6c4908b3e93231ef481e4939a4221772493cafb04f22dba48ec621095a2caa48cc3631ec5241e9be8aca8e1f198c8b146ff88ae074c21646b9895a3102133c4af04cd167e22a87730fed125e7a58ba281df4794616402d805a26a424b87ab0fae1fc43a8859f14761f5c3ed87c90dfe03bc53993dd095a1c4c62040ef98fa32ac2a7911b037e03ba2cfc7d70f5642cc64f8f051969125e01684970b3e1ae45728a7315ad1ae624b802d0b3e28ec37f869b0d720eac3878a73219a240e76a845321511c3e51d8c9918fa424488d8f0b17451bfe6568f0119151ae624b802d0b3e26a42f686b914e62cec4e587c70fe2409c3a881d301451ae651d8b4918fa1f1c7c490268b3f26a43e0902703a617b42cf86b90c062f6235cd0310ea21c3c81f89e10145167e2cf86030c0a26e463d459fa0621d4438789a90f82409c0e981bf0bda167c310899d0145167e051911b1379125e01689a92076327c8498cb484cf12b461b40a3935e1fd2016c9a90bda15ec01680a30f561f5c8598a3b04ce09441c5844908ee074c2158349060200ac5d0893484cf1f5c3ee87c904ce2be455c83178d360a82133c9a90fae15ec3d590b30fba17b413c8267037e074c337854d062e126c24b904f1e96259a24bc4551c6610aa18bc62125a632b2133c7d70f563f343ed85ed085a2d9c21a845508ae00ac4c840a39f4200b40518267062e2b949ee84ad15aa092c1c0c5eb24f90c5e51d89a91f5a17b413c8317037e074c337854d0ff21fd422a875307021fbc24b85eb15222e8224bc69303fa16921c0c1d31f9a43c43df86970d82126c8278a29132e41945174317935217b42168b6708624574813845508ae00ac16e92ad0fde2e8418b80a10fea17242d2426793523eb42f687c10b3e409c87887bf0d2e24841c082671232424448342678f8217b47d689a9204e43c43df869703a6249c22a89210702125c4da86b90046099a1c0c6030701099e0df866f0a9a39e426d904e814700b44d480a3193e2bcc65a82790c02188c640824b029a3b547f9820a814726a47d685ed0f82167c81390f10f7e1a5c5788f5515662b6c83f8ae6805b247413380a31f4200b2051c7ab0fae1f6c7e68b6d15522dac5a28b6e805b247413385ed005a2d24554894f14762c749ee8623093612b40a68b2f01462dbc1b186ff037e074c7c8854d209e11543fc46ff885a3d9c102402d93523eb42f687c1204e06fc0e990f1124e11540168aa71542240c9bd86ff1f2100b63e085ed1f5a26a481390f1124e115421a87bf03a606fc837802d14122d4c5a3860527ba19bc37fc49b0a9a413a016c02b005a24e435c86ff1c3e4f72504c5ed136a4b2c58d8b45163126d60e98ba10fea1a4c3bd8ffc84cf099c496c2510892100423a42678f8e3f3413387d70fb626d4514892d145e2d1451049b59412074c0df87db0fae1f1c7e685ed136a2b9457c8afb15ee1d549bd8f91093615348278455217210aa4daca0903a617b43ed87d70f8e3f3452e842b05ba26d4672934f20a526d64da836308d208bc3fd869306aa3a4a51dc603147529763ed87d70f8e3f3421a8455132326445d08fe294131f6c3eb87c71f9a17b48a5842d16ce0ef421a845508ae00ac0a68ba10d2608bc4c8930d15c9264623289b51861099e3e38fcd13523eb42f6902721e22644493843504ce265c496910708c5099e3e385ed1f5a26a481390f1124e115485787bf03a62e8424b8faf04ce43fc1de4497891a125c82749b5985e2d1461649918f8e1efc7e69041220a00ac01683010d7210ac21a86ff00a226d448592cb130524764d48fad0bda24745ae8b4b167e1f0483787d70c022d6c81390f113222a8c58b8363202e188423485cf095a08bc34a865f164924762bd89a91f5a17b43e390b3204e247487889918892249e49387f6923b26a43e38fcd14ba00ac079891d132228241809074a1671f5c3ed8cd521662bcc6698b458eaa42da52ec9a90f8e3f345a2910519aa327c65a86010c46053452e83bca20b074c2f6904123222e8487fc1fb0d2543c60e987b50c2e00b42468495209e3e9622a8fa50855413e5d085a303fa1a4a5d0c5f30bc603f25a2c7c7085a409c21a87d7259e30924d4c5ed03b610b45b381dd130e115401589a922ba413c07e4b37966e2eda570cb4517423d2c57050ef849240da413c6b1104d43b60ed842ca1cf1304319491f829a126c31a417782ee247a872c285052600ea051c747014540de2069036a1af1f343e78ba4a19f48442ec50a985ba42a439050cd967643167a58b96a183229440d50b985ba414a85bd3250f0e0c2c82950b399ae3f3464250af82e60a4c1de50a98ea61ff2853c27925a6187c1d9500f837e403a849cf0519092e5641688bf0d05251e1d08b95128d419683291829f5b00d47d650918722493a83fc3910faa))) (q (ReplayFast.packedGroup 6 0x4e8e83787f8a20f1a3409286909e573cac69c81f11a193cae0f781eb1a1d3c9675a8f2b03da3c9276bc5bd08fa143c8834ecf9dae07ac76753a18a1e11f413085bd220d3ed60f78fb4a72b286c498827912a5220e42e888289d301c427488cea7270e4c1d85391806613629c5c13503014e2609a81cca70b4c1417f53778456109c37748f18cce1a1211dc8f104754d965348fd114d948e691c8364a32b0ce48ca534f8c761932291c52320954cde24185b509ed4cce01f807ea6631f3c993c7cd17094c4607280f90bf94c0e32c8690a60317047cd52ff95aa029462052eb80424baa97dd19b10b10ed612f830b07694bae01b84d8a5cb1b3412e9280a5c307b402480a8912f225c41252df8e8640c2967c5c7091e4a9a966cf8109ee4b26009801923014b1e28985d8a4071cfc90147698b7e1da27bfc40d1efd4b0e2b386789e733ce433952b182e20efa954c10b277a01fa942c065250a0a7a950c065053d4a7e654803b02be0ee24a0c5f712810fbe1f987dd07320fbc22583e7031a11d294ec7e30f3a1afa945c683039a466c462528785ba3f6293fc56f0ce549ee13b91f287df0fbc8b4527987de071283dc69b20f61afa93bc065162d49d63348fbea36f088c04d8125236d49b611181e0a48b01ac922526b808204bc0f58109039a402403f5251843e18e47a1524f8b764e9a925c5af0c764e9a924c09d06a203f2921c5b5090613d2181c12f041e0732136c30305fe09b43995225842a382241ac0411069485610f92cca41f11f4287920d8c3e12ca901c6a90e69478e3b58734a3bb1ca43f851db8e4e15ca8ecc10b00fd470e21c8462a3771abc7f051afa68e259a8cfc7b5207946462a68732a31301444d1517d8e6215ca4b7c16b12dd459e20681baa2b309c48f251578c8241828a4c64111b941ee829827105ba0caa7f0c7431fc10a0602382809cbf02f47054dfd8e9e397a6fcc74b20f537d60828df4921b14b46fe47d9820637e21ffc7d907fe24324fdc7c313f544e603793c2a24b046c963510d80da46ba695c34f1a5513be2d684eea2130cf497051078da6477409b50ff84223d0a70ac51b008a01fa436c86d102a499c003928091bb385428a913d11ba005c00292c886df0dfc1b780fca19b1f5c3fa835b1c85429686690a521fd44163ed877d0fed43fe2098bbaa1e33a5c3fd50cda00a42945dd50c58ea61e1285cc06309ad42ce0c5839f077142be3218694a15304948fb50a59cb62ea2849c7f706aa3e94217814903c541fe12c906ea0eb1964317446786c6119a806c771201941be227844d01f9419632c9202a09f1cd448786f6a07f026404f85a6a077061c1f4502d822a030a7d7cfaf1831409e156826ea013466c40846f18de21efa7f9c3a522e90dc6197833106e20c1a7d7cc090c8a30823b6c76d1f5e1e6a7f1c2e30625282650486470c962ff27eec30b08c53eee262860f0c653d8e04d809d08612c5e04f8f6283b3076458b4faf86920d3c39a4fad86920bfa6ffc04b1bfd3e761cd83b89f1308ac8ba4f6785c648027b1c48900753d862bf91ce9e8704b40c04f0b86a60c1a711ce231551125624a85709dd3190497f4e89a806389254aca3b152a327a73cc1d50ce939d63ef83a30f7d38ce020807e9c4f0e4c9834e23961e0b8c5b6416382c600ea654c39d073e00ea1d1c3a31951387e02f92b099530e9401d4c8f80de505a46dd0611cea42947ce88db201108f61058209047a45d2640c0bd0b49306e0b483be97b3443c5ee4b3f97d6443c5d94b2b827a081a0e0c26103812c6e2e9878c96333ff407e80b319652c5e30a8674888f0bd44ba84470e860bd405e8291065d2c068f78856888f0bd435487430e721cd42e48e230ae11116222844695e31d0c3f84ae381660dfc1964ae1a07a261c56fc6130ae52b6e1288ab388922a9e93a847695472d4c3248b2c95432a2431a4a5da6922e62361c27109361b0a517ca2f0c96191c5644a2f95b219245634a299dd2312c3248c9494132fec3248c0e93eb27d4325864718a127d66478649188926e62c887f092af009c321893384961a42485c64302ed17b69208204898f0c442a842478f064a92016caf704f22daa015c2ad07d1009e0168a09004e00ac3fc87b5144500ae3e28fcd00561ef42128fdd0c5900ae123862f005607ec348402b88ae11545b3802b05ef26f434642479c4e114c22b8fad03161f147e68629049606d4123920f041505de1258694804f282401687c50fe21d440bb82f70f7a18bc31689f50982166401381fb0d290bde2f686ff0856131c17b83550fee1ed431689f509823eea263c9b9145105de01687c50fe21d445048177098e1ef451144c788ae115422985ed145200ac5b3893303f618d4263890a92671a542f5890b926601444ab8f4b121528a65d0868c9413196401649e18afa38724e5c4870a0926f62f485fb137d05de016839b02ed26e6015830092c7092c349491d88a6258a016c7e90059241e87283b6892f180c60d402d805a241c24b891c8d7312bc35c44978f623f341d0839b0f7a40f424b89b91902180c4de8f0115ad26f69ee84af218926e659d8a7316b9247601689070f62247481a449795ca125c5a449218352082a48ec3a107360e3c3de903d123a32a448e8f431902092c1c08f55139524765ae8b6d16aa2c1c51d869b249d) (q (ReplayFast.packedGroup 6 0xb3c16a86cd14724a8c6ba4a398f821f144849281055209746b1861f2692313a484c345066e366227cc07d026212dc2c282f7007a1f0c3e094170106203c44c919d0e2e0b0c16782d50d9a13e46bb8d651b1e217e12e8835866e4a0227ccdd509f613e46ba80dd00324a022c2c2f7007a126c2c28909032e412c42f8835101e145c8d48d3524a23702484c7c50f8613542cd857b0936242428b904b10be355c68c8811103a2552484c7c50f8613542cd858f0af6020c407881111322074825890912aa28e2484cd192486346a2c2c5850a3e42bc41ac7c50f8e310c591824b02a629a22c2c2f7007a126c2c2885f101e36f428b88348b0b1f143e184d50fde501c02f88750b4912de09882f700fa00f425b858490bf1f0c3e2808324ce147c28b81011b7a36bc0998d18906b467444c87c30f821c5c3668e05248613ec27c80dd0b7616f400c9281106a37243718d7a906b1f143e184d50b1e37122c2c7c30f821f146ce871709aa1b342c28d9f0a2e38140418da3101e163ca0945858d9a501c37086e700be01946d48d731a2a35849d281011bcd12de098807d0f8a187c28e8c42826301f41e3813119f233f430f8cf105ee1f0c3e087170d9a00f43e287ef07f60b0c16a8cf319ee01bc19b825d250221a4438881d114612dc2c285191a0620d46738331062237d42558adc906b170c08d85fd0b26340404b847f100604b40978ceb248233b22c2c7c5188512de67e8cff282e3752098c3c719e20bdc03e87c30f821c5c36687c509aa15ec67c82c305aa33cc67b833704ba4a044348871103a228c6fa8ce700be04c495b8cfe878f0b3c67c41318f861f14098850f0a2633f468181338b361352098c7c30f8a375427c8cfd08f6136a01ec7c30f821f1401e80070082011c027804d19fa339c678871709aa4adc87182bb05961b342cd8cff1a0233cc67b8d030b6a0cdc289928309f501f60468643274205340da81bd07f64c3c2c282c3059e0b541e386950a16046c296853900fa013c098407d99fa35546ba8d8d1b5e042419b89a500fa36e40428daa8263187c42f8cff1aae363c6b28d770106042419b825d0902203c4088835233a218400b813302624a0448484b690bf187c08d85e1010633bc6798cf119ee097476b810f1a12021467d821308c208cc32688c110bd178640a88910c990f1e046814d0c864e840de858505aa0b3c161870307f606d4987850b05ee29ec69c811b0a7217846ab8d551a9e35346778d4b0c3e013c085833704ba3b5c24080831ab6205404288911aa6193c1e387e48bc3046c0f4930f00ea142c3d687b10f5e07ac686857b0bc2164c24c8d3b045239bc0a18fe7007600f469f808319fa340467f8d3d2486350e44c888e9a7f203c408889910c234f46d792431b6134f630f920f096611fc6dd4d3b9a8633b46a2804f241e4f340414d0d82361fbc6e780c106120cac01e92411a8634f469d825d1a1a020c6764d0d901e205c44c88851a1a490c6a38d371dae352269cd3a1215d34366c78d4521e648f46d64a7b8c8614b434a4a45a59e1682406c59509b91f662cd8f468b0b142c04693a1029a190c0de83fb101a010404188151122204440e880f1132161410581b5059e0b543ec92411e5528e66ab92431ab11f663f783310082142c3e187c50f8e1f6430f864f148a29ec49d8a388fb31f6469c81011a1934e62858d171a36149c9218d189a1b02a49488d0c8fb3142c6b38d632486149c3ec4d0d8a1636346c885390a4e490c2bf8dbc901b053410587c30f821fbc3e38cef19ce1c0c16782d503e233c41988cf7101a0c448b98a408fb334646b292911b1d16162a693a1029a023432181bd07f606d4920850b0082020c4089187103a4e840a6808d0c8606f479587d9025e485c34a85cf1a1a04042c280a89a1b14e468b47d99a72343416782d50fb234ec1888d3ea8330adc16d54139132490c6d05403821a38529d0c24b0e06500c8b987c10f8e504a8e0c57f1c390bde81b871305ed40de12b9036a3131f043e287c7189e2cbc1bac15314d90bde71087c30f8a1fbc8e083fb23120bdc37e941901f60dd41a9835706b6141c3cd8d731b52367c2f884d527415066321940b0d1a1e3c27342f78c86502c3d8845105ed4706321940b283246248e054198f6203b47b1845ca817090c34851c1a816190c3d5868d0bd2470407e5417a82e36bc6ce851705b233f2a0bc50f0a3a367c16c8cfea8272d543e087c51932054c542540f836a0b640db53a19b0a4e846ce540b8c8650262fd9404a80f1f0c3e292aea80b095434a54038f8a1f1c5408b4f02a6324aa00c04f241d4ffe35787349d3b088c74e53fd8d5e1dd439a4f3b886e443c23182dd1e754fe621b8462a0f70d7483d53f785c6442a9fac44908e5256e3a9895aa5e7008c97953f3821648ca9f7c05b018d4fa63ba8de8a7c3133431653db8eea29c207ac3a301e94f5e035810b066a20b28dfc461067246fa91cd23924654f3e32c86349f4704b41088fa2a05b014c81653c380ba43aa7dac0630c593dee7bd84309d9f4f0c7da8ece8d3b0c4400c800910d220744048df504fe1a7425286bca79704f40a08674a78f0fc40e250a9813a0d5485453c383e23b3a9dfc34305514ef63988300934b16f44d253b5808a11fc2c093cf275f040403f53ad86aa0c1a9d3c5c30a0d) (ReplayFast.packedGroup 6 0x3ad26f1c7851bc523b687e8ea9078a0d0c47694571d4a042478a848128d54fc61658ea691db211c8c290fd1d520f1410693f111da042ca35cea705963ab28c6d18d246951a687e8ea900de08348d180931d4608a41159468a60b4c141835469a4aa3ac2a33c5b7259e3adaa32c10b28bd518e75d8f531d69515e112822328ad5186116822b28af515c75043d387a63ac26eacdd51d65517e8438dcc8d0f18dc9278687117e227aa2ec2c31d51516e2958874a88b042ca22545986765112a2bd1171d45515615e8eaea8a73aec7a98eb2a8a3043492246f38de6513e2e592a6a89b08b40c5544b80860ae2a24c1232129511e2d6847f0aad511615f8eac85830b0475742ab9d5a061616a8eae802b087403683c5030a472c8f391ed002a0aaa0c2c00f002206129c6c2ab108a4e32a21ceb7259e3ad291cc335061648e417482e4a84b1904a12521f8b62487aa20c50b01fe3ae4090943fa46a373285dd0bb1d5d0ae675782b91d4d50f638c8306859b0b3475348a1913e228489e9185030200549404e0d80e6047c07e40139d7a004c31b94371d75004e75e90f31132062407f84f500260024757807f07ae0f548f48ea91c1a3ac2a1dc2130672233a7f3c095067e472a0c4c189286e3f9ca1cc1971d5d50de0cf8eae831306740c4518ba3160aa2931c337067a3ab49318eaa83130654a1581891d7150d6192829c9fcf06f41eb8fe71d5150c6a1592c4a77f1b849674fe79b9a0f0406885ab1d76342c0de83d907a20f5475881891d7216bc28f8eb5246a40a440786cd277d06260c381891fce04844314fe7831201d41e08ebb1a163f9c6e681bd07ae0f641e88ea928623ad419294338a5a42629dfd19d277d50c606880dd0b56145c2da85bd1d6e3afc04f80fd06aa3aac130942f854a462c91a542d891e0a72a15c5b11d7950a675783d71d51504e19b85af00e2044c2e48ebd1d6e025ca098ea5042a472c44e94290a2606c475d5429a486190431b8ea12843067475d5413812e16bc0389417282622748e5821f2841483ea0b8ead0226010c03f880f1132483c75f85c91d7a3adc92186410c6e3a84a13c1991d7550960c58ea0a84716ec75e5413a486504ca10c1951d41504e31d9412a83f043403f541d9d5a0b4c75754178a2a144c6e69413835a3aeaa03c3550b921cc469b85730072504418053cd87ae3aba1e9c3d31d5d00660378831230222b400c855a8ec3108c07483530636279c1c687190eee1e043b08ebea7430254a0f539d9d564d5691e8ea2a647085475e4f13855246c48ce80031e254c5e968926ea61f1b4c2de889d23da13dc980c019026d06c60d88eaea5a3044c1a2851513494a0e2c79300a2f70cdc0379181105e45ec12d826111920c2475587632476422c38c842316cd49be6e682cd859a3aba45bc8c9116d0a9e0018011054d495692a8ea0a433438c757520f9d5a0cec0898515134a471e75490fd85863aba879ceaf0337066c0cf8dcd0a2e3aea871d0e3032e3a92871c20f24823a8a85ec1371d69421e16c8eae9fcf066c75746db8dbe1b6a7dbc5270f293a6e059820a928f1f7422987f70ed6251a743ce9b1d0e145487e4e9b8a1a144474d4f8d872e4c1a791cecf1e4508ce08482329e67306453281531639371e4c68cda94f729ec6e34f2b80ca1372792c101262d3bae02d817a901b017c3e187c510193b5e031817a901b12244064ed3821a147c96885de9d9b48442ed4ecb80be501a728c01709e938de218822b085538d60a481e09c0b43941dd4de78d3e4ce251bc24b146d218e0de8863036937660e18f669baf05a49a24db98e9636e26e9c1c31d9525e617189789b8b026404e932292f3027c04c809d013602947758ecd0a9e070c4bc4dbb8caa421a6dcc4cd207d132632a84c89b630c3c1868f329b5b1d0c7ad4dab9ab24d526ccc09f013a4e726c8ced31e4935566aa8d911ba60c2c6ec4d91861a0c3c71b40ed81da03ac479845c9acf027404d8f8c9ab718ac26d4d59813a026c85e4d57942649bc7004d559bae38d41888e5089c743d427185a49aa70a3460d4521899a14846fc4d498c2619ca6a3cd4705e23fa26a3c03b03be3eda2afc55f0ce5351604e809f0a010a6e3a684d3053534fe17a83c91a7b0cbc69dc119018134e635682891bf10e561ca814f075d34d638188749a371f0c3d687ab0f821c5c15f86f69a1b486446b4a7994f22d22676c5151ac92b762b0873294f714546df4a79895e2cea51cc10d0216364a4e9c7a50759273e44c88ba8b0b4dbc35e44f9810612de92392428943164c08d85c10bf91216089836485ef0944348403d807a1034321814d00fa04c612b81bc80fb103412b82d708f100f601e807d010e04c4a0387c50f86136c24482d908f60bdc3e0871705a20b1416b86cd1ac235cc6c58d9f1b42097419b85b52502471c27e4131807a0b643e0807d05ee00f409887c30e2e0b4416282d71ac21b346ce804d0f861f143f787c70c3e32444e98b3d139e12ac250827504f235cc6c58c7b15b20cdc19880bd250229e4434814f100504c601e813105b23672098c07d0f8a187c621403d80fa04c425b858505ee1f0c3e084f9007a147438b86e70dc20b3c16a86cd1aea36e46b18d8d274a462c242403d82620bdc03e803d01062054448880f233a13e425b85850f861f0438b86e70dc2)))) (q (q (ReplayFast.packedGroup 6 0x3542d582c11d5201bc41691a1106222b40e0812b006a3adc2818307082a380475e45039d6e16ac04980d500de20c445691cb23d21c644e0837f0cd23af21bfc5ab006e00842ad8559090611fc2bd8eb51d6613642858529287d07062d5812b006a172c2e48eb51d7a3adc3348e0109061bc200cc2c11d5201bc0a18ea30126051406a812b006a10d410c86ed0dea140c8d080190b56172c2e488311d6a3af475b88ad0cd2380424184170e5e156a00cc50323421bb437a81431d46086421a82c11d52024c0a3814501aa00d468581c10d9a124c75a88551d560dfc38c87311d7a3adc2dd86690031215610c80d5025600dc1308417274247440e785b510d2199c75b91d50af21c6417541c18dda1bd40a18ea30126035410c82c11d5201bc01b8145028e215441888ad0a06468421a812b006a3af40e08eb70cd2380420b8eab06fe1c64455c55b090620120e0cea3038221e633a8578838301bc38c873103823aaa42acebd0b762016a278eb48a0700dc0a281470dda20540a18ea30432024c06a82c11d5201bc37a882d005e00a400a85ab01fa3af468585b10b763ad424994410a051bd6014802f002a03fc64780fd0b8a3ae2376c1431d46086421a82c11d52051406a8029005e00d400a8ebf0dda03fc64780fd1d72170c2e08eb51d7a3adc36986690dea234c4558769144e1cbe38c837f1d551bd66478eb91d7a170475b866901a222fc34246ed9d7e1bd40a18ea30126035410c82c11d5201bc3978831115a20bc46480371d7a1bb43698eb5259e1414a198eb70a4e3ae433487eb1d651bb606a87690e321bb2397c5bd0b72510a37ac7db0de91bb60a18ea3043210d41608ea900de051406a80350dd91bd63668ebf02863a8c10c843505823aa40378147028a035401a8d0b0f7e1abc376c37f1d56098420b86ed05d61c7475b93a1006e00a401780150b5616cc2de85731d723ad42f790988ddb024c06a812b10f247548d09221039e16f42dc86671d6a451c75b437f885a0c1a160d3cd028e051401a8d0b056e0b0475a86ed0dea1efa160c147028a00d415b81431d4603541608dcd288a0f4c1bf46f18ab61054a1e437f9a160dfc1608dcd1d7e16f403880932896468a1e9c21b1d79035619986f11d7e00d406a83d30dc60ada1e9c0d528aa3ab419c83d28de700dc37946f1a8b20352375c51528bd0dfe37586f081ab033c199812b006e0084014802f006a0054754834506860cdc19e8ebf1d623ab475580d51c1a37341bf84151f56109c751872f0602279c47c8ea70efe3af440286150af23adc91990091c01201668586da8e5f3af4754833d1d560d1475f87311d6e1c641a18eb106fe109c7518415066e3ab400a802f066603547068dcd005237ec75280dd025600dc3348e01109e21548f488ad0ab600242418eb50f2a142c151437f9d520cdc7568015005e0ccc06a8e0d1b9a0d0c75880291bf63a9407e91f71d720cf475583451d7e03740678037006a342c183908b06fe11741d2872f0eea3af40a3944f1d42452475a40d59d520d1475f85c91d6e172c75a84831d7a0cf475583371d5a0d0c75880d701aa0ccc09580350eee0c04183831b082a109c7538ea304ba380442788050086517a8fbc3451d7e00542e292628e5f1fcc39787bea2b7087c10a8ea11c0f50e47524ddf842a487a46ec3450c821b4c9c6486d8b6616f42dc8eb91d6a3adc04f88de909b0d3c8fb42a3821201fa00ad45f002a21b475c88dd1d6a03e428f851b28a500564368eb9285600520d8c53310e900564368eb9041a0054758822d04563a8494a8ebd03623aec31c81811092232c70341b1909a06c46e6401590da3ae464782a3109a373400a915b1d4a43f4754806f041a0d0c416885d04721184a0e401590da3ae464788dd1d6a43f475480f9012e024c06a8eb71d46123c114822b1d423ac475e80150c7245042998eba909b21b475c8c8f21fa3aa4a2b80930006003c751822904563a847588ddf1099515e8ad8ea510da3ae464782a321fa3aa4106925f06860cdc91a881510ba118c11c518d917217628adc86d1d72323c15190fd1d5208348438223044e37347518eb101260d0c92f4c8f821a517a151c6cd11ba3ad41518dcd0a6a237475a80f90a0d0a8e64790fd1d520d0c1518eb1231a5182647c6cd11ba3ad407c8c8f10ce3aca647c04528d123764368eb911ba3a841128ea5022216bc1148ea30126083487e8ea900de08b47588343119e22bc75e8c8f1b9a14542ec857b105a22fc07c86850cce19a475b9245273201147594c8f91ba3a840ce8c8e9e2b14340d54c8f90da237475082250d1d237646e88ed8c823af246ec86d1d7223b475285af02222374a2f48ed90da3ae42d790fd1d52421c11182271b9a3a8c75e8eb1021a19048ad486da8be43f4754806f041a21b47588227045a08ac7528ea11d464a5475e810901263c546478eb511da3abc16a904b1d5a3acc19b8045234523b62df85b71d7e23b475b4c8f90da3ac41158ea30126089c75281091d7a08b4750929521fa3aa410685bb0c820f0c647913d1d5a205491993f09e2b142c29c852d1d663ad40228ddf078521b643682aa91db123c3ca486d91da3a841128ea502120834230823911da3a841128ea5021208a475180931d7a43f4754834300de083442b885d119e21b42dd86cd28ce) (q (ReplayFast.packedGroup 6 0x5fe00c8ea101aa087c0088eb50c8204ac8d941379f024b2427e402f82fe04dc75f80191d42024c0088eb501aa00a40178015069e1bd40cd80fd024e3ae42d78ee91d79066e09b8ebf00323a8410b809300223ad403680d50b5617242e288311d6e3af475c88a3058d05fe09b8ebf00323a8410b809300223ad403680d51d5a51940bf88311146066c2e485c51d6e3af475c82c78906190437584f483373ab4a3280191d42085c06a809300da05fc41888cb1d7a004475a80191d42190409b8ebf042e00dc68586890cce19a475b8fe50af105fe00894231d6904de87e8ea900323a8410b80111d6a035436985bd026e05fc756946503360f141e98eb082ff04dc0088eb521fa3aa400c8ea106920d347558eb104c20f1446e8ebc826f004475a90fd1d521b4c00c8ea1025600a4017801502fe04dc07f8c8f28ca051c07e8eb91d5a0f142e08eb11d5e3af475b846b25b2355a09bc0111d6a16f487e8ea900323a8410b809300da03544179185058e3ab416681371b9a001e00391a2858f006475090fd1d523abc0088eb50b7a085c06a809300da20bc8c286d3058e4e94753419b80223ad42de80191d42085c06a809321fa3aa436991b082ff004475a85bd21fa3aa436980191d42085c04980d5078246c40a3c0111d6a0064750812b005200bc00a80ff191e03f475c85c11d7a380c75b401182fe00443738ea88023006475081cf006e00bc00c8ea1028e0f1475880d502fe1b340cd90871b9a0f4c1e080151d5e0044756846b08ba237c75c8c8f00da4e84755923d1d46024c8c0925f105e097428588c91d4e1d848a04011a10e37340cd817f0d9a035401b94650022172c8a0850b054e497a008c0d528ca066c0bf86cd27423aac00c8ea1028e0f1475883c11d7e0da48bd80110126117c9aa43699d7e00dc3c18376802351948bd83690022503444043d3869a0d4c7568eab28ca4e820cdc19b069750ac75c419b806e16ac73e417f806e4a9c00c8ea101aa04ac2d585c70b863af475b8eb9043e025c64791b30b863ae464780191d4201b42d58ebd043e03542e38eb7012e233c40780370c72141475d85250a663acc70a8dcc828f006475080d5025600dc0a385ab0b8e170c75e8eb71d72087c04b8c8f23ce18e475d817f0a6214120bfc1471d7a006475085ab043e170c75c8c8f01aa171c75b809700da20bc8c286cd0dce0aa47544147806e4504285817f227a20548438dcd07a63aa40a38ead28ca48d20a3c015028e0d2c436819a87a7421c6e6817f227a205442391850a1603541e984171d5a03440a344178a1603541a8c35100fd0f4e8ec8351800e0a920bfc35100323a84095817e82970a9c8d8414780323a8403680d5006e052c1a5834d06923aa47588eab043a02540a391cb191e39f475c43b5908a34ca0a5c0191d4203540958037005200bc00a8d0b01fa383407f81231b9a3a94108817f221a44f40498003102a3a8c03f81490296142c89d435180320ae675081cf843e3af20cdc6f31d7d051e8f692db1a65006601b81cf1d7e051c4028019039e3afc1a78ead02863a8c1ad8eb106aa3aac20b946507a6035475782d91b9a066c0cb92351d4a203c23088870881051e00c81cf1d7e0d6475483551d5609841a78ead28ca0d6c75880fb02863a8c0a3814501aa342c36684931d6a21544379280839f006415c8ead06920d2c7558ea9039e21a41a886cd23a10d460e7886900320ae4756834b1d520d247558261217a006407d8037254d073e0a18ea300320ae4756834d1d620d24755841706963aa413083d301f60354095803723aa466c17581cf0e321c7433385791d6d0ae620c8ea902863a8c00c83571d620d4475584170572118470342b9a8ca0ed415c42cda8ca1b4c9f182cc883300dc20c85b30b7a3ae4a198eb488335194a2f83d300de050c751809301aa472c00c80fb006e106475a90f3261d106695391410d9a142c92f43d3828607061e98ea28033051c0a280371a16070400c8eb50dba4a9a1bbd4331d710b0675b86cd259d006600c8ebf005e00a400a81c101fa03fc1608ea902863a8c06a86d30b7a1064752820f06ed106607f9087258a505c4d28dcc86ef43cc9664019805e00a400a81c101fa03fc00c8eb105823aa403781431d46024c0a3814501aa04ac01b80351a161fcc3df8ebd0436106475b85b725fa19a4416882f106221f48d09185115a380420a84f7060e3aac9d091230d9a0f043bf845d0f02117c1bb83691d5913de38c86af11551066396887886ff0f5475741c185823aa427b81c11d5609842d580191d6201bc0a18ea30126051c06a812b002a106475a85c70b963af433d8eb71d7e086c3348f770e3a20bc4188503101e20fc8159185115a448c1bf89e3262a2d6220cc6ed1d720b0475484f703823aac13085ab00de050c751809301aa04ac2ad8ebf0b923af475b821b0dd620b48e591812342227436786d51c02490c20c863c8ab716ac0a18ea301aa156a376c4f703823aac2d580e900323ac41608ea902863a8c06a802f0b86021475a8ebf0ab73af4369821b274113de8438dcd02160aaa0e0c0191d62070475783d521c507062d582c11d5201bc0a18ea301260354416882f239620c48d09185113a22b40e08ebf0ab6171c2e08eb51d721b4c98085ab09ee236428994211b99156e0a18ea30126) (ReplayFast.packedGroup 6 0x471c03c80131d42001c07f80e7210e3734008801502963a9c12e817f101e20548f7919d10ba0a941e08eaf028e3ab491c8eab01a6117c2368ea5042208cc8d281e901260da2069d0871b9a00540a58ea704ba001c07f80e700f205fc407919d054a0f048f781471d5a48e4755928100263a84069923d2272085c751417f82963a9c8438dcd0086001c07f926682970b3c75740d380263a8400380ff210e373404a809301a63aac7518de5231d051e03c80131d42001c07f90871b9a048c7528211231e3abc1e0846b028e0254049939c828f004c750800702463a9410881271d7203fc07490871b9a01ac46791a3101e011491a91011d661454a31407980263ac400380ff210e373487e83771d51004e0088015031650a403c8eb5002200540c5800701fe421c6e68147039e3ae428a92350026203a0a3c1471d5a0cdc8438dcd00f23ad400880150316062400380ff21e620020a3c011002a062c0a3837f1d61051e0038011002a062c1e080ff210e37340a38ea9068612049f84147802200549e6818a80f350dc0088015031606241e0800701fe03a48438dcd1a1601e475c92c5024e3a940de8ead07ae0f541ec83d11d523ac4814833704261b3478940799d76004400a818b03120f0400380ff01d2421c6e68d0b0a3e01e475681231d4a06f415e83d507b20f447548eb120520d0c10986cd029501e684385cf000e0d74a1c8128800f001c8ad8ebc800f01e475c81c102fe3ad415590fd1d520cdc8438dcd28ca001c75980450a36491415380970581001e0e0817f1d6a0aac87e8ea9066e421c6e6946500d6121c00391cb012e3adc0a386cd054e06162858874828f05fc75a80971d6e171c433400782fe3ad40a39141028e05fc75a85c71d6e025c28286cd000d051e8438dcd0556142c1da4079830a124c0bf8eb50a06110475b8ebf02fe3ad42e1801500f2124c2ad84f7255a3aac38e90fd1d5209840e082ab066e00448e8886910e24754453888d05d61d8c20a87810bfa15ec2ac8667038e051a2adc4411d6e025c003817f1d6a124c281c6cd274d001e0e082ab21fa3aa419b90871b9a5194035800689ef3ac41108ebc892705fc2968eb4888305fc20cceb5058f14b443a41c19d7a0aac87e8ea9066e51948438dcd03820ddc758817f1d6a01e400a85b10b7e16dc75c8ebf1d6e0d6c8dc42b98a56087637092e28383004400a821c82ff004400a817f01b6070410ec189031505fe87e8ea902fe3ae40e790871b9a0aac19b821d28ca200428b8ebb26463a940cc82b8843b43f4754817f1d72073c1558337210e3734a328011002a07040c583c11e25073e36981ce838305fc75c81c1039f061475f41c1855643f47548ea1066e51942de88ed058d001e003918082ff138415590fd1d520cdc8438dcd28ca0054968817f0a2a16bc75f88010d9a0704755809d06aa03f403a8ea1039e106404b88e51c7a3ada0e0d0fd1d52421c6e682ab25a23afc270817f043a3ac41ad8441039e3a847ab809b0381110687e8ea9012a16bc8438dcd0a2a0aac19b9465083301ac20c421da1fa3aa413080950b5e421c6e6851505560cdca32806b043a10664678418843b421c6e68515055643f4754833728ca0874a174419901e48d210ec21d1d420f0490c44178a720f4e2c785fc878b1454a0f43518b5e143495f417f9d6a3aa40bf8ea7078a3afc968945e82ff0cdc0388c8f0b56004400a93171d7e172475b8ebd012e120c375817f105e233c8e59185101e227427a942507820d44937417f842a087c7528ea1210e05fc6e692431146206491a43c5866e0d742e48eb71d7a1bac04b8c8f0b56504c6e68043241e491410a8ea4876b519433643779d42087492a42d38d521b2a0efd19d101e48ca0c2ceaf28ba06147568eaf03be3a94a32878f0ea6173c00a806f066e0b641678dcd1d4e097424092330782203c40b91ef233a221494082d31bc61b3475892391d7a3aac06a8d371d6d0da69778ea285a71d4c1ad8de31d61077e3458ebb024a51943c785c505a60ddc755880f23de0da4754835903bd0dde8438dcd0b8a48d428e85171d663ad4370886686d300548ce91d122461b340cb8ea1078a3ac41ad846d0efe1c6488442d3a10e3734092878f0b8a005404e83552152425403c80511d423ad40d78ebb0c7648d492392431d6e34dc39886cd250637520efc01500ee1b8c92482bb0efe3aac75387192499066e2438fb682ff18dca134147a2ea3a8a06ac21525f900be23082388033049c426401180223ad4a118ebd238e00bc75281df1d5a004475a819b1d7e1b4c00c8ea101aa3abc0a3810905a5051e10f8641026d00be0ef8ead00223ad40cd8ebf0da60da400c8ea1002a00bc0bf814707820f1485d8eb086d3004475a80191d4204ac1a4834d1d563ac41e283b5242900be0cd8ebf03be3ab40088eb500323a840958415005e0d3475883c5271e19f490a402f80223ad40cd8ebf0da60064750821f0c8200bc75180d5005205fc6478eb9236e3adc4508a128337077c75680191d42087c0088eb50c820354095834f0dea46cc0178ea3006e00d404a80971d56066c75b42d385a63732166c73127590b1e369813683bf51940bfc0191d42087c0088eb50c8200bc75180d5006e00d409b86d31d7e05fc04a80971d563adc1aa819b8b921cc418381df0af1))) (q (ReplayFast.packedGroup 6 0x1cc03a81bb130603c4810843512ba10dc4b887f90ff61dbc6ee89c7115a1ed434494070ce540865858982933f01cc03a89a30cc206ec117899f130539060a6916a935b268c33083ab0c32007603a8073003a06ea4d3d347129d268e0718a9100a2396c4d1401d849600724cfc077133b40841f14997895a1af2071c7010e161c4489987150f8203cc071807700e601444d689a70d32456416d838d0d7a447432e899d1c82267a4cac749263d260e4c189950e2a265a4cac98322e62652879c775161926563818994a1c71d0c4d89078a1c3183444450d58f7e10a49c250bd8eea4e02850c659214142ee3e687cf12b942a6206916ea14305c48d587bd0c5d38ee15d8e3aa12b1ccc39c83552709424e1a98e0490a349044284ebb9d761e1246bc57f11ad421e474907f893a47d272cc09b1cb13bb683f8efd02263bb283fc105020e428283dc4870a5203a48a048b7941230843228c188ecf229c00a45bd9fe622dc3b344fb8b7a13ea3b3c5b306761e0c3b3504b8b5a15fc2ec9211015540ae88a86328b1b12bc2c64c118c0a3042814c7bf20471854309803aa0132ef4618843717ed39963a78e649fe716cc3c185de9f6f1fe4348888d0d193e066948ed70d953de6323916c9eef073c2e48fe085d71aa4175412981120954094433d81ca039c27387fa84c3098419e82e69e6b149487a4f298e861adc17987349e2b0bd494d4f13921e45fc1f24f118b9245f2774c09324c93b6e31c8c809d7f16b408880d5256938d611584251c693af607380fb24353aee2be871e9d7311242154eb78c92192c56c4eb580b213721efc3df10cd36c66d880069d67010408492669d63025419a91ca9d5f11cc83f847885d70a441754ead81120b6a55ac49b15693aae22c91049d534f843dc8df89d4f196c8bb4ea5820a46ca751c1c31c293a866fa91bd235918c63f486430c613a3e3ba8f029d1b007c9c84e858b9215c257ec2270ec500a601b802502f5007600e802900e63a12527cafd149e054c5b94e8780ca1b2495b4e8582f606e2740c283051e00ea441c10f06ca220c11c4e7da29a3b5a71ec6031cc1385621b92ec86870d0c19f90489c1b3ce434e4e07975619ca702c7b70f621ef49824145828a51320c3c16102de00ea07ac18701e913c610784f0911b04944464d49841e49aa38ec0450e39105e2e084168ac7158c6a44e03812a4f5a700c10325c137b6085923492af1aec4ab40278d76009a6f2c5b527bd378e2be94469bc316bc78a4dd58e9e4c7a069c12701a5354e2038d529b9b00fc9d74d5b8c6e493a181c1eb0605355e39e91e28cfb07ec33e41e78452079a3ecc11b0fb134ce22a909293f71f1c4fd43718e920dc2277c5ab09dd1db639e876c9a1737b47a14cb190ea412c2d24c8f822e3d1a09cc117027113c608184f09903085c9c54bdb914620649334b6d80be12242ca84d887a717041e94b59820a50525a8c22b25592c9e3da8de086ff0dfc74385170a26143c742437f86fe2c9c28e85191d192c9e87b851f1d010dfe1bf90f8944f4f5486a4a238e9e41ea318c7e50f3a1e8435e83af093605343184a1386c21d743c349e786ba2f6a126c385049a11e247cc7c31e5123be225847291db18344b748c991922db4472c4132009237e32c8a2291bb0ac4159877e87cf0f9c76e842c91a71f7478383a108a63b7a464ce5b16a122b63308ec8915744dc94189c291431f0c9e248978e9e3f22446c5c5029522067b8824304aa4034477437f86fe440a34ed1070bfa1a320f9c15303e50e56048806b02024faa13ec25d00de0c44024809110d21a7440e880910064a441ca827c90fb03f43bb86770ce61bbc3da87b91f4229843fe923d0e7521e6052831890df018c6ad486d85b6219e1ab82b6880b10143f6c3b70f6e1fb242ac699269910463eb841090a340b40d942d38e7e0b4a426caed0e2a2b22423c04b0966225c054484583821ee4961483f842208d2417c7db0ef61fd200ac5b9002920b61929140900b2c9c58f84af1641036e188830d2045034632688bb117a226442d84f501b6034411a48018b7618dc27a89cf0c991dbe3ed87f88ec73c443fc47618b8215c2397c5b70d051c7628e922523d60a8a37ac5b725711bce103805b04091bc676d92428ddb01ac19b91a28dd70b8c7e546d5880e05c431787bd0c1e184470246cf88124722344c13d03c519f609e822303c518f602d80c08b430fd48b4455ba1c20ef22acc739065e17249cd45038e824f9a182c03905fe0c141aa84e489ef1d0c17a832e89271dac3fb448199520ef21ebc39907e605b41dd43d587aa1f243fa405780c2015c0dc43d587aa1dbc1eb8a8288830a349e344198e9e0cc21ecc785230615f49bd43d78ea64ca47bc43d58f9a1f2c65843d1813e01dc1ac8f34876b0e847f9437f9d0e146c74743778e921d3c2fe43698a12502407e434b867a4e82175c74d0d950b063a99202857b1d0c39942ab906e0562153c135244d0a963238f04846717b40d941cf8e860bd439c41c18ace40e20c4c5a10b4e046c05f417f8e9e32020a5c35b25d1051e0f891be81a70d3c3c9838c80f30444428401588fe4aca009c7411e0500462ca9308800f471c7578007066e0b547564007800e0044a188011210e004c0038129002a3adca118418802b16dc75e40138022001c093834a8023) (q (ReplayFast.packedGroup 6 0x27d43f1440f8102103c4ce874110a61f7461b8c3918e61abc3ba873505ba1ff421a841b0f4a4d646014c3998720f82503cec70fca187c5034c398eea3f1c62a4c37933a214c30191e504e245cc60191f10fa2316a601c393278e2cba5fcd31f1645214e3a0885317f2300c60487cf14121f8a601d10f05ba4d249fe8c7297f342f45c548538c061a645e8839710a52f465c887cb14d71f8c3238b84933b2f544ce87e88e1f3f543f1440f881e42f4633440f98da1f2c1fe87e28103103c3888080881f1c3c2078c5d18a23112529c54f2305103e040840f1357313c8b9866ba7063122207c0810dfa103c25793dd26d230e2207c081188e31b47f6938318cd0ff663682678c8e314a040c40f010230dc5e28c330e020ff2040c0811356294c62282670cd5294e4d5840f14d6294a58fc701189129ae2a78f5e94a726ac040840f1896294c9b4870118dd26ae0408b1f188e31a462e854f0c0631ac88d81c326ce29ac4d58c66963f2f445e68f21178d103e207870f988230cc85d87cd1869103e040840f188a312c623854f0e1e3124562c7db1eb107263a987f4838f071c0e491988e1f4d9c626466ba6f63182207c081081e1c3c56284af26f619ac63b4ac598d23174301911b038629ac4d5c01d13561f6c9c0882f0ff20d6c5758ffd262217f408d8cb2933f4ca4575470f97a23c845e6440f881e12bc9b4937b18dd103e62e8c6918d6404c63340818e1e267c0408c3327b630dc1fec603163d0206387808127b6267c1fe8ac517f6311c62487d7037e103c8f282711876262c20e4ac587fa1c3c62692df20ce2b1a1fec70f27b62fe42578ac517f212bc38783fd187e4cb21fecbf9095e267c040870f27b606fc1fe936918050ff6257936927ba190c70a83fd17152fe6040870f037e31746358bf918024cb432193dd1f223ae4538499f8e1e4f6c4cf8bc498a331941528c5098770e3c1c983b7164119ae9b7934c810330ec9ed866b187617fc0408c33163e2f12040cc3b0cd63f743d7808125be47748b0908b006a411a4cfcbcd133e2f1a61dd0bd18753f563238bc89877414461d8fd49fbb1ed485f8494987719ac2ff9021095e4da43108c3998e6191c62a4b1f987230ec34c91e504e2102458f83930f521f4461a440988120efc64e87ec987f190c9ee4bf998d6419c96f8acc958b4da462f466b8cd61c3c3e087f10e4e29c24cfc855179d1c3e85e87168cd7267c87b90f925be020461b8c3f18662b1461d86030cd62fe49968643187230cc311814d23ca09c413c840f077e2c7a335cc391d1647943a9827104f21cec8848b1e810343dc96f8fdd21ee1c643879103178e3134563901717f631243eb91e504e209e42078b21076e4dd41c7839d0ff22e0c21a88670fa61074040866b23e1405e87b8c4906c6405c9b4858306323a2c13882790ea62c8439d910988121eec1db5103895e440c9b48acf27b22ca2881d3dd0c86440620491328e1f1f5c5668c6b20ce1c3c6004eaf803a4e8c1c28eaea1fb4da45e750f9933e1c5c87bc6af0eea1cea828cc4122e630ea4cfc99f20a21f048ee9160a18b18049d850bb8fc6191c61a5051933e1c5c817c7db0eea1fda810cc4718da319c7f6cf7918a53f7662e8c4518be099c9b44fd5989e45cc6244eb98afa43124cfc353133e1fbc3a1912d2709267e81887f10f5a267c3994e7f9f8e29a2706c56703824ddc33b46b9989e1ae46364a91803a408c93f803a947f27ac3da90431c191cb63dc87b30ce61cb43fa4a218e521fea47bc45311ed285e3df84f3803a13ca4f5c01d267a3edc3fa437586ea313a4e3c15f120d26de12a8692935b1dd48dd4907803a241a4d4c01d050a439435a902885830b7416049a79f421eac3da84490ede1fec48a86730fe228fc3a3940693471034238499f8eea1c5a4cecbc90c8e2f1a4c1ce790ec525d600e8975207a0bc4811497d898218b2456c42703c9058e3ef92a680e700740b98162803b0074039840f115a01ca4b8c69f1351259e23e84b292bb100c12b84748d4b06fc7ea407380e61a942a186431fd923d630291f08d4b23d435248fd88024d42039c07311f9253e14c833091fb2a4400e87e90c86482247ac40d003901d62018f9d034a3ea2039c01d00ea01cc12b866122cd22b633186a5803a01d40398257037510661cd8eb8882716bc27a43e38cce15c2079c74d1f91014621b8fdd221d007600e83fb00a101de3aa88c880a30074028807701e6104c4db40e38ea63a2a03bc41901c601dc00e841307c60074203841300ea01cc32d81b5029a4d244d3441980ee00740d1841909923e4c24d801d08261c0c9a48a2126d2285a20cc0e300ee007420983e3a69227aa190c0bd0831038e00e840700ee0c84071824b0cc201cc03a81b5029a00742098601268e41444a7432181e623d400e40f3a69201da071c077269201dc00e841301c503c6066807e81c723f400e84071cc6253a03bc95d00ee396c4b34077882600764c189a300ee01d40398661037608bc4ce801d21761f9200ec01d1346038c4f5865b0d4a05340b8894f235e05c44a7814d205d00764d180e3130601d403989ad003a253c0788661161606ea078c7c700ee01d421a83e312ce10dc4be887b138e03cc3f883210ff61ca47de401d8c32268c33086a5029a267c73f89a30cc21a9400e81690f8e) (ReplayFast.packedGroup 6 0x1ae4312440f803a283a118c2310102103c4728c4f26922aec4698b82881f08c420780812062311c4cf8b21130e4b7c56989b5158d261e3e0869d1866310c625869b1342261c62249a18c0a446c84881bf1e0e2e0a4cfc081188e1f0434e9031189a26848208a47133e1d42207c231081d2c16205900495c3076c783423191ca08c2569c4531daa1ca48b0499f803a29c43a98777133d261e4c38fdb15c1291e1cd86ce947f0e6c20391c8933b494c9a38271029a214e1908a4724390fce2798fe0854b101c7ce423181020ff44ce82a5147e08c462d8c5726924c944298b8504e20e6c1f942318c0228fc1188fc718ee2cbc34d83752122188c5c886430fba0e842298f0707f627ac76f42318c0215ec3e3839b223a3f1c63c8c0914da2b541b18913045e08c4569862315bf190c3484ad3829a01a458283bc947f1d043f887c710a618043e38fc723122cbc3118643268e28fc5c888d387f6234a429c85318b5267600e83fd01020a9434e87b10f563d8c37f8fa513391a7688e925712ad0a961fe82a518b630d42578f2118ae1a74429c85316451a760408ad326d23152152c3fd0e2e20bc15286430d392b4e1cd87c70fb620bc3ba86af105a1bdc16182bb10f50a967828fd11881072633a8adf0ced02060e4871101020a940e4801d267a2202568c8750ded2b364bb87f4957f1f1c8944a9f8ed61fd439692990f6a1f746ab923d0ce9260e2e7911083930724040896d8fae198c4f548458dde19da233c01d01f24c4457541c9839202044b682a5159a119c63c937517220e5c6278845223a2b5462d86010faa47c46398961217a31da422c7af0f56410c33987f5157e31da233cc791812313c4c18a6d108a1f243d089eb0ff210d420e84670c864de2233c153165e37540f5846715a9260e00e89bb153e30245c8843713062b545688f8d18ed2b462b3872d208619dc0e087b5247a1fe24c1d11d223e1eac4c14845803a30244dd884517221f743fa87f9086a0d6c22d8ba116161a4a422c3971c2a443c0df82dd0cea21142ff907118ed2b3e54187e2957f1d4c55f4acd81022aec04087e90c86191c4f587dd26922e1255fc54d23050a9604082a5157d2b2e4f5869d0f6a3ce255fcc4f15774d2455d8b82854b02044b682a50102310435c936918e61f6c4f586431e0a316a152c2a515771f743c889ea854b4d245c082a517092aae00e87db105e4e8a54fc7dd0ff2116422d899d9742258a4b6c3fd188d07260e48711133907264ce8bc7179a25b40408a9f03922f1400e87d7219a390c660844f27462e847ed8677126a1bba54fcbd3133a2a7c5df87c11c8610d488e8abb06c6118c5df4a9f979a26745e38bc5095e1c0487e41c9895e1f5c4f58643229e2f22040c0810e220722335c7b70f760e741fac4932116355a040c08103920fd47b28c4f22da19aa535c76b0fe90fd60e480810e1e0fd4426c5f112c51c3e3e38fcc8b431abc82743f59eca0fd463283d50fc50fd61fa8e3d26c90fd6597916d27062ca20bfc5f10e8e02f40bf837d1e364c2c79641c9839245c40e487c101020fd46268c470b422c8488e8ac704f2479458f45a181023754563906717f50fd60e480810e1e0fd420485a118ba318c5ff8b25159609e47458f550ea631843a08b8c8b4316846358ad320da2cb22d0ca6b0b422afc8368b108b43419c30187e1153e0e4c3808acf23e21f4442644098f8244721fac4090b4231746318bff15960fd45c3843725950fd61cc83f5263e0edc3a08271264a31822d0cacd0b42301c5698aab171e3dbc5fc8c74955748ac32183f50c06188c0a691688b4316841cb8603263e1d045558abf12c23012555c3970c0610dc9658ad10d361ea43ea8ac88b43180c2d087c116f2419c5554acd98d629ae6009067159910261d5830917a2180c204470f8f822f345e58bd3177e1c3c584911d15761c0413c8bce8e1f180c20490671575102614684088b4348ac64e85a0839307243878c4f26ea3fea387c1c901020ff43878a6b18ca300c5978c3715aa09e46288c3f187531463ed91e518e530ee61d87f6987f09e421a8c3f04924e4c624d00f23f130fe1ba9392987709e47aa91e518ee1dd46394c37965e319488e87ab186e30e64c591f8986f06fc0e18a6d017a4cea601cc790c061f1c9ba8b91072e447456a896118ee2fe63a0931e92c31a6c85b93070f521d4c4b04a6b839229ac5fc9375171d2fe63f3864718b129ae53583f7889637a43a9878706ba0fda535d349264e29aa5e8cacb1baa2c92555d11d15551c3e5ea870f0f9a2f225e7d1e5179d07260e4840e971b442c35f82dd0d2e1cd2207cc4f0fca1f3462141c98102103c4ce81c918ba318c6328bff18c2214c9bd8b2509363754565836305c6444418a8f9f0b9e028483b41c98102103c4ce83fd039231dc992827118122e345c8937b18064f1c5978f5515aa2f4430f83ae97a309c49e38b2f0c06188c0a68375049648721f9c3f3076d2e361cb8437221e385498382dd03862b545368a238e9e02f419741c9839228243f441c98392106e54187e48393020420783fd08361f744298a230e9e07247458a9f15a24c945c5c271278d288e42987e90c8e2fe2429c7fd0b09106e9a48b8d17a22e2c20d875327011ff67628ec688373a2c3c38a2315550ff663683fd0fd1103e2078c6507aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2012781c4570edd30466088c0e97531a4c57ecafd0ff1280620389b514012dd624d8b2a92c31f943cf87a10f9a1f3c5588ba9174a25845ba4b2b8fca1e743e687cf0d7a2e92157c25116562962137c2af04dd08ce206824904653b7e203909e9403280401a890695d720bc9c0877d15d53b162008e809d7300dc2b94e818fb620bc75741bd837606f4a2649c7880e271c7ce4e7f880e095c4ae8dd1045a459a73ac29325f109be178826e9cb3095c1c04e3d8fb627aa52bca550c8e295a70fc2571ffd381e87884769bf717e45554ddd86f22f3265dc5c50fe9329665286471975351e8708430837b06f409d81ba99671f8c591c7cb164532a671a822b02e7469c1dc407382e60a4c142807282e70edc1df8173136901ce03989b5077116f608985bc993b0e6c43d8fbd08552e9e030803a96471f343e78ba696432c843238b2298d31ecc634428b8c220a2a428c40d10a131d61cb938698df38d43fc4c6d8fb63e82428c16b0492082c4288204987f279c0ea876282ef092c61f8176973b19243258c9097132e243258b9c98d731443ee845b0cb20da2634c7b91c0e1fd2633c7cd0f962d3a631d44f0fe9318690185010eee15c262ec7cb18fd3166249820a98af02f41044c5188b21dcc9cb4c4b86aa4b72623cb250ce5311614a93c68beb0a942fa494f834a1a32356c74d129d059635586ad02c917d60c390748bcb17d42f280fc88b71f7422d87f898871f140b5824b0cb218d434a9411187f387c1054c3b8042030a61bc03905fd09b6136873688a3196490443e98386446a0bcc3e507d211447ab416582f2059261ac4870f291306267862f0c5a13040c344cf8c1e0a940c384cf0c69301e35987b90d62061c31745878b0e03f2601cfb50c5d30062e1882c97ff20bc755856c97fb09540a5416582ca00ea2b6c66128160dd45ff43a5874a40ea2b4c6610d1a502c1ba455f8ce6157c49a85690ada399a5f7c77d0ef603f21ebc29307ad2f3620693509347095c4d1426784ce311a5c7c0bd040d2dc60b8935e95a30de48ff4a6995a23c0a1f6cedd07d91976975801c82ff1974880407582fe1c44207906500e91b560e1866e8b3f196483a87b50823502c2cf836887ef196436a425383862dc20bfc07514d210440bf8c7904a64d245c74253a6ea29a20bfc07514d242845e6817f07ee29b49ba8b91165e0e441d68253081a3ec421a844917aa4bb40df81c311ce31921fbc3f714d12efe24d814d1f1d0fde1fb8bfc94d32efc9e0840f97de2f345348bbf00ea3c3c2074bffa80a03f2207c7c517fa2e4462d8b2f1e961f542078ad50bfe1fc418b874318ed2ff699887e497df29a48b2807494d32efc9e08a691812396c5fe4be58fba262a534cbbf278229a25e9c1710c5e18d43de849b17ca0eea5e4c2a50c5d29a65df8075178e05fc5348bc917aa26ec63281c31c2a2e445e8c7dd163f2c7c3fa4bc9a2e61f943d087cd07aa2f2462a81c3083a2f3e21a876e94d329b472d8a68979b31b472d8c5297974e043ed8b1e978f183486f8bef0ce92f160e1932a977f196403a4ba186da0dec07e4b8d8d264c443b149038fba240a5c2c44b01da291a5bcc77f0ff5279e7c487f891eb45d4103487d81fa124c74d463182d6092c32c820b0d2a387c31a456f93ce4f92207c62f0c62053420744198fa223d2129c253165d0c6e168823284a709e456a423195d6124c93880fc82ff01d4040c659126501d6040817f046211247bf405780ea11247d9839b26ea10646ee8403228a49049fa8fa91f3a0c6c02b826306920904129815f0cfa00ec180856f10f90dce1c283729357039c2fe4231810205fc224912d0ff105fe118871102fe26ac1184b518232031200ec01d20552cb600e8e58965300748144b25803a408a58fc01d1f6d2c6600e8e80830f00740c340f5803a03d243ec01d10f9223600e888c962f00745a84881803a22021c4c01d07111b5600e86d4890300742404aeb803a2baa413c01d104d0da600e8368962300748dc4b09803a49da00cc01d0031052e00e814a95a700746a34ac9803a39d24eec01d13b90dce00e8372958f00749d14abb803a3fa21b7c01d06dd291e00e906e941f00748db4a01803a4a7a4dfc01d201926f600e8b16888b007422240a3803a028a4dac01d195126be00e8ba0934300744de43a3803a0e8a4cfc01d163117be00e85ee932b00748724987803a3eaa48ec01d26d9242e00e926091a700749564805803a26fa3f3c01d1bf5163600e8f6c892700747fe43fd803a26ba145c01d051503f600e80fc86eb007488c403b803a00ea152c01d222905fe1188711010205fc15283fd165e0dd4787840fa68e2e421fec17f054a39fc7b58fc716450a961fe823101021f1c7e6840f0d72316c30082a4881f103c7e38492854b18940a682a489271f1c7e68c35225228a450082712049103e7e3916d0fce315448e8b8482ff0ff411880812626092c207817f09262a942c64027a82244a4013458d98821ae44698621029a190c10586950142173c2c64493803a0204118931302fe124c207880512161ec43d586ff0b3e1e441b4490ba82244a40138fc71452429c5644805964a2014591864727b9124e1258169157e2654856820b004e4f0c485417f803a103c7e6817f0f621eac3d689570dfe167c28484931aae03f4213915c91a7) (q (ReplayFast.packedGroup 6 0xb4403e43ff85a61c5a1c3d451248a040477e407d88022e6493c9145073a0e1c47e807d1cea2e648a2839f073a100443d83791f5a2f8c1ff871724f225825f1c2d3137a14025ccc40105964d42514d0590a2a4172513c35505fd278e39a8737013e13ca1c3c3870dfa15e23bdc06309b511d612c89be8807100c3bd847480fb40dc03e48f3876e0e742bc47eda03a3b841879048880b427484d85111cb901f603e840305a2071616b83bf034211e20b9ca29080901f603e92791cfe190c0e286fb196605ca356c74d0d5907163f6817280fb117c1d5807d052a07121fcd0b3037106f60de8474838b1fb41fc4173875601f422f83f880fb01f40b9840311e6071473f86431d6d25763e38d5907362ca2479c2950fda05ca436c7f1135e1d423f6c7e107e21c5a3c5cae526fa2bd2356c3bf02da21ec3e382990d5a0cac06080e726091dee1dc814503651c86020803f000d1b3e08482388af321b4239440b944e1dec7f88e7086df097413e8834869b1c2c03a417382e6100c9a8825707de39fc16483b70f6e36ac740868f1d2e1fd20b9c3ff12ba100c9a8825700ae05cc03a8a6d17aa204c45086cf18822b548bf816d05c6029469d8ee682e72574227840300ae05cc1f7864307fe4d4412b836f069a22844798e80869b0ffc201825726a2257432187ed00ae113c0b9836f10260d741a68cc319061d542e9878a869b0ffc201825726a2257432187ed00ae113c0b9836f10260d3420592e31d2e1dfc07488a11cea278c05f814d034e3a248b58a7d18fa174c2bc440b8806102c3008721245a29da390c60108062f8c367440b995631f43aa84eb0ba6436c48690e886df1c5c1b78a051d010dbe3ed882f089e4e043a9840b06de1804390937d15251c86767862286df329c4f78bdd0d360dbc390882b85c62b923f6c64307fe2574201935104ae2a74664882b195d0ffe201935107fe198c3f682c91cfd1dee9e4850d1cd515e67e981ed1df9102e04c81190ef50fe6464840b0af20fe2332c34f0efd15e638a8a9b0806095c72c935112ba322c367814d0af21c3466e4579a14232b47848cc687f3102c850857907f2101663b8ee319590fe6321840322c60fe420287b70772199473f4b5f8ba612a491445798af22a6c6568403198e095c9a8895d10573904367cf9d077e32a49058f228af3198c2bc466583424c822bcc40322c61edc1dc816d080a42a436782cb05760b4414280bf2146481c82f8e731dfe20ac5af9088881730bc2bc840b0cca44ca2bcc5790e1630a22bccc0502fe305c2569151183d14862908db9099a1d2c7dd8e2900ba007469c80bf01d2046c2bc9154948b02342f58a4497131c0c9674b0388b61f7499f8c5106d12b2622d87dd1e1e1fd442285c90ae6072452bc03703c1237e0b588de936f116c4178eab135e26dc07e495fa4b6209c56445ed8642288c1a49304870717b49a490a486e30e0c06083708bdb257c2f693490fca1f345918b990df24fb4998495fa69219643f287c90f9a257c58f491f86b21fda2f6c5ed1bfa1f922f6d349123e17b43f28a570fd117b69a4891f0bd9295e3e687a114ae3f0499a8b988bdb2e243f285ed16063f025c4c7e50fd22e243e6933126fa2e6248fc659123e05c45ba4a458a961d3c3818a44923f4d2432c87e50f9a247a2adcdb90a4237e40b0816f13b9120614a855a853312049ab829927660edc0b68e049ddf2c8c3f24dfd87e22c8a64bc659194905966dc817102c92dd65ba86349117027404c832e89030a643a783bd09021eec7f7448185324d5c1de84810f7637f20b9c88b02e531363dd839f073a1b2c26184d100752c86590864b0c922cf25cecc970c923132133cb9d04cd3b161c4879a9c9724b43df44cf9b7234e426793e0994b1d2c6dc84cd27c20a1c2674c11a59e152a24bc49718210a2e26690b082cb13340b28ca5051618ca218c4311c6e1a22702c4c31369237e125820b0172487446f865926fd17b612586610bda392a595c24b02d619641029241281d2c0e0a68ec6923f2c0c595891f1d8d0e0e3a480e707063814195456f8ade0c8275bc3f11965119e07b846682cb37e46dc81650a4127ee3e089fa9a7f4cf457549c78736271a5c2c449170925d699e897496b3044c7f94ae982222d6211bc111046d24b63db8ae880af24b402b48ad845622b2699c423212505161ee8144994b183c87345598ab21cd2376c10b0dd908ee084823a98df03dc6994bd384364a2a4fdd31913f51cbe10a872e9717043ca1d4079842a01e2343c5bb0d0d26963a18d3e868b0d144d24b598b5e4b1a11bc215046d2b4e7d98ad295773ecc55d49718fa225c21f8c3f108821bec38180751e36192c32493491e090c1e1b6830695d31ef463786749507123426ec06309b90fc637d83f08ef71dec56343f18dfa0fc2444c09116b10fc61f88a8311121c0c3f18ca500ea28a49be8eee942b4c945144889880e0fdc32c8bd314290fc638187db11120acc762839907e20f942258453086a3adc5c58ae89d6f01d4324864b14123adc5148c9106c64dec28c878c9d8b0fc45efc17122d12ba694e87e30f421f345ef8ae9260e32e24b0cdab1d8922263ed87c712c235641cd8f03080e271c80a887b00720094358914b0f7e2ca44444f1b8fc61f343e790a5174a4df4782c95f07ee2e62402c45708aa) (ReplayFast.packedGroup 6 0x22496b8d2b0fed191e033816d02e2057c18284070e2e13ce3358647076d0c16386830518c23fd42794067880e45a403343f599ba337c66d83f51f9512660e189928713198458f41298fba116c284838901fa17ec094417f82fe30aa1facc1b19b9019e2038067125a0ee20bfce5d176d021e2e487f480cf0fc4203935307ea2d14388870902fe021c4bc871309aa01d403382710cc9021e6438cdd17e22a4c6688bc51979019e389840726a60eec3de87b70f760e741cf850910ce15d428384990076021c0338b5105b52d161fa8057080e4d4c1f8817f1b8a4014415cc7f17be247c5a2882b196e3974257936917e63a8c6694e5d99ba2fc47b78af4982f305c3228e8b15d9305e655869f182d39066398ad5202231da0bfc3f5080e4d4c1f8817f12f20fda1fac40722d20fd26e3c9ef144a273442a8a1a920f47946e343f98cc21c5a1fac407200a390448383f50e2e023476f824307f139069a9866b0c8e0eea1fac407200a241c9a986610e2e191c1fa4e25950a29f47418a92920f101c9a980570f8e1aa439f8305120e3f5a706d1a71c0b08ac3c787fa92f328b44808981126227344bc8a0c9b8b101c8554d5795da45ac5724c61860a31842448500999b101c1df4b8d95fa2e3215ec2bd193e32b463e9013195532de5bb8bb715722ecc9978bba923f2e8c6568ae51ede2f72433c2b710ce247a659c42b13421a4a651ceb924d931fe5328c0d18422f0c6128bc5185d2d165208a9b15322d145494bdf99ca32346648a9d19ae2f145fb4a6994d230aa076c03b01da1fe2539cc31185632cc6164a6999a22a4c5f88ea3176d23ce80488f2936b08ac3fc43f187e211041c1874314e61abc3ed87750e0626d415f8a68936b0fc4146844107061d0c53986fb1b8a1bf4381807517be0edc9a987751d1e1abc3ed833109422db402d89b5091e1bdc162840a97bf0fc422083830e8629cc35787db0eea1c0c1618a68957f269402d84f694e70fc42208eee87e30fc437d83f1188a3bba1e2c0430789276e77a8ee11d82127c6ed490f9b623cc2470c48d11c1241e3de87b7212a1224496857101f21d8a3f1c1c50ae113ce4de82ff0ef227021f8c3f10dfa0fc43878907080e2f7c483892b07e21c4c487827109e6276c48384f315921f8c3e687cb07aa324c63f8a73196d253e2e48844928f253c34944f387e21cf44838399080e1f1c4a387dd211a243c142829309e60aec1d2490fa78e241e1f88abf0705191e142876b14d61ecc6ab908b0ff50fd684683f5006a241a1fac87b0e7a1dac1fa83bb02da069c0af89e3121e328c17f43f58f6e1eec1fa43f19c0a101c5ef8e050c8e0fc43e383990d5e0acc3ef8775161a1c0c1928b9d905e450250acee51739276e50a826685631f7422c82b107c9191e323840710f638143ee84531999191e2038e050fd238349e3916902be09c43ee83990f8e389401986470c2e1efc34b86bf13b63de44f94e258fba277e3218b1e8c8f277c32389f689e713cc01d8f3f0e661ce43bc82fe9c1b0f5c4958b289c0f1f343e58cb696532ca4786845b07c211647cc884496531f741cc87c708b60f8499e872d108a2ca469b8285204d375e3308dd69c0b0e0c85e8eee9baf27ac565940b0f6a19d492091a726c12dce496869113d60eec3da88290ce901ce6eb80728dab2e6c5b986d514a937f60b88db99d4e1c5a69ad1a710524c4434945a18e821f6c3ba85a100252a3639690431c1a2a322d0cd350b412a4678c8a90944328842154dab8d6a1f6c3ba832505762c325b3cb670d1234f607b83011c6d34ee16e8fca9a7331dc620854f18c932ce6178b45158532a66568ae517ba2e8c7b78c18985339e407e4c1f8fe216443394c1b97e20b8c57a482b90562f5a239ce2508e6400218dc1691836092c18d482b981a2e5c56b8f6f19151ab6656882b17b90c1614a82d280e701cc35a83050ac90c1e1a7838c8113022412a81ba85331cec14682990e9a15ac8e4839d0f6e1ef418386ac8ad734f4195455d8aba15ac6534aa5954a18925f1ce15193e070c53e473b85264bda332c55d0bdf47949698ce08ad712a42568c868abb12ac2568c7c897b24c4171898087df03dc07283ee88e71444801440381ee03941c643ef871a506202bc3ef00ad100699291e519c10af65528622838b1ddc3fd405780fa02342018c1f1cea36ac500807d0e1a42a40468057080217bc14680bf0ad612f42ae87b70fb60ee415e80fb03890af652382bd08e515765638cbb0aba168a2b5c07d011a42a43868e75140217bc146856a8bdf01f43e391450e761ef43db87bb06f22b1c27f8be3206915ae3e39034838b03e42ae81c4857b291c33287fa80af36ac2008e7500ae42a450082bd0f6e47248a291fd007217ba15ec6b500722b1c61487770ad60af2614cfa10ff22b1c8458c288bdf1fcc84585ef148d30a63bb85ef8ad617ba0e2c4bd0389307e389807c982f327c99c8c7c91e72ef454e8cd7263a2fda39dd3c700fa100438188f28acb159481c45ef8d6a1cea0e2c5ef038a168a602c4af195d2f8e25e855d093101f62008be300fa474c1648c1a8f171e2c57c4be3880601f22e5c5cb0fe9100e124816908052e669d29281066e430a514ca471c0d241e01c839d120d01f6850807c92c31b8c16d48fd945239120e2d20b23f501f603e8401038a))) (q (ReplayFast.packedGroup 6 0x6f2129c6431596094c9a48b930c962e02129c3b7269242945c38b8314a2153c301911b1f9e094a1dbc64b0c9229721d2c2f50ab10e7e1218692873b343446a439b867211844414399934a017c27b43978df63bba1c0c73f1fbd0dc6370912b13810c961f6842c863731f40528ae4860b087c68542bd993e31f48908cac85630bcc2ac42959a8a0a12149c9af08b21fe2145cc8719a2153c66e42858ef21ddc07e422d889a44120bfc54d0a0105c632a8ec882d305a45d687d1177105a63e987d519850596145852082bf2bb40528c8281db19148b540c78d2606bc3464073854a41d2033c0f701f2113c5bc405780ce1f6c02b839b1ab21f1c2038a3f138e405439d887b1f3a00e43588dab12ba2d9a02bc0670e02019c03980571256022699e83e1136e1dd4564405780ce015c37e808880af1f1c03380730566101c1cc8f7d0fbe0f9402b80ed074a057c41782b10df611041f88ac31856266c5e18c25185e031c9978c0c811301cc203844100ce1f7c1cc87c705663df41f2805701da0e940af8f13105e0ac41eb892b03ce1bec1f88089018e03844808931130228b45068a3307d6070c17183631f89031e1168f57135e095434a81930771022615987df12f2031c4af88270c2e122c24887030dee04a403a875307de3a2c0448af482bf1abc3ba8843161a124430b40ed80e6019c20386fb07e20fdc32c8171143618d4361908080e703b403387db080e015c8eb816900e503b607680671baa0fc402b86fb0fb6101c0af81651c7a24b45d4933d0fea158c069876f0ec608ac33a8615132a0eec0d3896082cb16840b28ac314ca2dfc5e18c2518ea30ba0b2c6fd0b4223cc0bf891f050a05948528a9b1d463352142cbe7157a3a0c1b1807508d205b6117838082bf03b40338dd50b42015c37e840707e20fdc95889311302266c5198a2d04e24fda076c15f1aa6019c203815f2392015c9a9814d07e224b40b6828501da2f72142c6fb154a1c0c094416d880e057c0b8935282bf057c0334165a6fa1c0c03a415f8dfa1f1c3f890bd0df61d42044c78526f6174c6454073873e2bf461f820480cf2c14039839b202a01cc51f808900e60e6c6ac8067080e271c1dc80390ac62d9a044cbf900cd01ce0448d53011224ac044816907e2019c044807300ae4d140af8407077e09c4200817e82bf0a543a58c4d077901ce0448d5300ce0224203807281df1d1c3b5908d0bca3b12044c0670e1e019c3e3911d011103b65d18be31831022604483d7165202243ee83f101de057c0b8816502da09c4076416da78e02220b2c3f107ae0e6403380570f8e0a543a581650d5227745168931144a266c8088a3282cb238436540ef880e45a404440ed81da47945128cc319560e24741807481db286c0b9408981de019c044856301da057c99e899481db03bc149828504e202241f880ed00ae019c99e8b71151a2c94539867524820fd448f85ef095a01d4330936081df0224076840707f22dca044c3f101da015c077814d02ca022413882bc82cb2b0c5328c2b16fe30b45e18c25072e070c8f2931b03ed022607783f102ca03b402b8407011201d4182864700ea38940b69369095a2f745d18ea3193d03be1f880ed00ae333413882bd01de30aa15ec647057a47945494305985630847418c18857b191c8f2816d97e22edc7518cd082cb03b46fe806681db101c0338295215603b40af816d0e962dcc99e81a513ba1a4c365858f0ce6211433b87b5136903b603381650e96015c386829507e203b40b6815f057a1b2c81f89dc857b053424d82bd154a32a215ec49b060a0af40a6831b1842306460488b722d50c6e74587531382480c2a682dd167e28ec3128bd90da90c166648caf22a231e215ecad515ca454457640ed80ce1d2c7eb84810f6e0e741cf84c309a203b214cc3eb0ff5019e033892b080e0c6c033c40700ce0e6c8e4887b052a0a143e382991a7a40d47ce839b128e0af422a89a08533019c14c840710f60a4c1428d5915210af664e87730ff50a6620390050f8e019c203887b050a0e6c8e48f9d16ce0a6421882fb1ab21fc43958729138e15b427f85e70b990a66203806710f60a541cd91c9050a3e745b387c722521c5a146cc99195613ac62741298aba1ae2033c407200a0c14033817102da101c1f88129051a472414c839d1b8e0dc43db817387121c5a094c17300ce4fbc1828171080e0fc402b8709057a0e641588ac912f204a215ec71300ea053415e89470bd238340e442bd8aba31fc552891e82e7019c182817102da101c1f887c702e60e643ee82b11592116c4bc82bd0e1a023433083751506152c1928a00857b311438b4173860a019c0b883f100ae05cc3868dd7105505ce1f8830500ae019c0b8814d076e2f7c02b83f118fe390415e8173182e1d545f98a991986334c5e28c88860b1f1c5788b0500ce0c1427987dd188a0e640af817102da0fc43e38dc713524f1a279c40709e60c146eb830500ce015c1dbcd350cea1ed45c6430580ce05c41f8815f02da0c141db87dd14d61c5c6e383888c8f2fcc54c8cd31d462ee21dbc64700ce05c40b6815f060a0fc402b814d080e29a40448271120e0eda332cc0519190fbe66b8a9d191a2bec5fb80a503863b421dbc6c10f461a643128caa81131984389808d00ae0edc3db839d07de219c79b8dd105b6) (q (ReplayFast.packedGroup 6 0x2a642fb805716d60e4c99a83af195605340b28db88e930e2c616805716d62f94218c43108c917de786843500ae2dac8f98271250e17da324cbed161648722fbc0e30e860e2c4f88c2c88b302cc32340e380ae2dac0718cdb005a47ca071c70915ee0e2c6168ce3259610d421b8bb901c64e5a218c22f0c910df61be84350ff20ec63d5941086fb0df45258cab08622a641d880571e1e2dac7318bb888630ec43a48a2513621bfc1fe43b18e922fcc1d8931f16d6092c32443b1949632ac54c89f71c622fca1bec37d0e923f243cd85f70be21e421c5cddd00ae0e2c66d802d26ea2ee45b583910862419436a83b087173f7c22c8cd3198618142188a990e7e1d2c6708c890a9e2f145f98bb10715116650484591986282402b8b6b086232ac36a86011cb2209c3114a0984ae1a4433086590f2110c64fb8af7141228542188caa942b186417b86610f2128269ba8bb910263d2c66d417f85ba05fc3374a018e12336a4fbc05716d5271e409895719b526f612588e88e0b1c1403a49b78d9213524daca5f02a62e8a4d4c47f0b021bd486080a8921f189c26d45858b0a243a015c03b074600aa4d2c12f0cd22f4a152c5a7155105d60ba82a4888f0d3463c80750df645cc63843a584e20e6688987e483831d34354844705ea0b4c1d281c1073126564ca8c55134a45cc62d49a593361c2c629499b8d7601d24cac6fb00e91ae61ab86b8932714543904617905e116c75580fc8487183489b8691178e441c34689c31e72122412180fd1cce0a1430b47218e4201fa4c1c071012e16d48e5495f866e4eaa02ec70912fa018402e895e92fb098c02b829e92f31c4c5c841cfa0f21eec0e7497792ee27aa4aec40d23c11c7e13c895c893b1e1424e871e92df05ac4afc24b0415257602b8b06928f05ac9e74943a4b24f0a49ec58322620d42495c1051d61247e2d6857d2389241e212928e920346a444c86410b7639441e148f5a4da19d2479cc010d2523b679f8e6691c33cfc2b848b79df2376c2888ef6910701ac0388e6c91033d446f785111e9d21ee8a18bd490cf00d4010829e908741642dd9060897b12f451641878c5a13140c3429b8f720a6c152482b96320ca2413cc730c8a32aa3feccdd05164d9a2fac6590bea0a94262862c8fbf05ac26693ce8f47438434490748f3f31cc57b8ce3127a32223c8cc73198632ac8038c888e77126c39bc27105a50ad615a8b248e57156c1cb47118d52140a387c5ff029a41d237bca9b02a632b236accab02a62a622d3cae502a629022c2c0071b620c447a24565838647e224ec5cf0a9a1272265c8751962169a25fc3a108a63f0a22cc5850ac90a4e22d87dd05250ac63a1816b1f2e23b44b784cb097e1ee430882a508b20ac21dfc0b9077d09a6785826907c91b0e00f803309b640fa35cc0fb06b6450437b446b849649f2124d23f246905760eb815d040906f605d8249154e1ae4235879105ae06f235cc66b01751ad627292ab05fa00ea2b3c56703aa19da359d34304a224d46608aab0bc628a222cc74308b208f418f87390e6a172424a444595c61112357c3790cd710348e946499892450a1dec3bb077a45d22f2c741050a2b722c2c5671385159632c84511d3e270a27bc6590d2902ee02b93490bca24ec1c182530b0a19ac9b88271016e3dac32440b78e820bd427b80bb016e159404c8987157638dc40282850ac21cda324c93b0c922aba335c383146a26b48b98a5a8b0b1abc2f2858504a60e0c3a086491d8e054c5278b9b03861f94900866b173d1abe12983830e82159c7478eee8b0b3b1c2c287e9029a187c24d86430c6a2952335c2dd27f9094e02b839704a619ac3578e5b13e62d343ee8ec702a63244358c659163d1abe72d8a7e8cd70e5c12984c28c8f116c3ee840f850a1fd2129c05704a6103c3248e5b1665103e02b82530b0a103c3238ec702a61f943e68c7a8c8f2cc47e38b32881f290c3fe8a6e84a7015c12943ed8f8a18346348e4a84a7191c2c284ab0c92094c1cb87e107da103a324c5851d8e2efc3f443ed8e060fb2323c58504a60e5c3f084ab081e1f943818c668c2f11543fd45ef838607da2f3c71300e9094e9ba82528b9b02342e6425384a6179c1cb8ec7029a1fa43218b7484a717bc81b83b704a61fa22f7ceef081a1f6c41787751b323aba2f3c0570bcb3f043f245cd824217f2220c6bb088109be359826e8acb1ad42b245878c1e25f20e3c093038d15b604d85868ac74cfc4404369a8160da22afd34518b115760888dde84df0e9c137455994ae399a290c20b027a3e2227fc77f0ff217244bb44f396c21fd2261d0d70fc912069a1855f185111d617a89a507322afc0108025216211643dd894320f111660e78f770ae1110625580748863196417b42478676091a1cbc6fb072d06d607e825503690f5e4de8c46872f1c341cb88a10c620f5a203c7f51d261a4a1ebc39711420f5c384824b0fd2190c5048a2f142a260c34a4401820e412a1fbc95924621d4c8c8439787020e5c5648f0f07ee1f943e68c5c87ef1f943cf87cd0f960f545408be107d232fa1fac7cd0f9627da1f8c4530ff10fbe300928887db1f943e687cb169e2a047b58c9287af4dd41cb43bf804205d411e43bd98760aba1ddc25126d50abe12882af11e90dc6354837121e50ee61228474876f103412b8661011a) (ReplayFast.packedGroup 6 0x7b47df47eb8502373215cc28720ba16c414082b9116622c48f488a7103a1fac8268119023e1cec77047eb85020a1c82e8339066a4154824890f1dc21fac82b8dcd20f639123f5c7eb1bfe199c33481e9115a3efa487c281022a37b472248cba806415a15cc281050e417407f85d90afe15f477090570232413419d82b8912f0a1c82e90610502003477081150232045c722904d112e2d64418906320b6066c48f9056912f39147f5828720ba0a0407f800380d622cc45791e900f2000c03f483185020a1c82e8b59277e418a006c28720ba41842d8828101fe03a4048800d1f0a01b410f88cf106222bc46585d90af6160c2bf905720b644ac33386830c7221367a9905e801b0a1c82e90610b620a0407f80e901ce03840068feb023a5124722904d007e01fc70e88190b0622e482b8b590573066c831408b9c8a00fc143905d0b620a048e0400d81220a1c82e90610b620a0407382b9114a01e40358001001a391408f904d0116416c2bf84010aae0c24188830d0e3240747de9048811701ac722808b10e90ae6140828720ba03fc40788af0bb2160c2bf905720b621d429493331c890a06143905d01d2142c140905f0a32144c82b92f520b10a06140850b043a0a04074906305723d4c82b46db83e242d487f42b9850e41742d980ff0a36391408f8115209a3b843c1858312721b6a140c50b050e417407f88fd20b2047c08a811d00e216bc286904d1dc23fac82b80910502207415c906306764884108879e85730ae4830479f833a3e1215cc11f209a04547708059050e417408e8feb0502206c8f7879f104a22e42d780ff042a17743c082b88f3f0a1c82e80e90af615fc82d879589123c442b984d920921c64364924d20390a0602c86db0af615fc82d84890502135c3158f3c8db737d4168901c8573016408a8ee1023a3fac08f904d0572416c24481a7033a3cf47c2812d0502207c8da848d87864182140c55b05021b2480e42b980b204547708091023a3fac08f904d050e41742d7807101fe03a40738d730afe120c168901d009237d4188881b239a22945c583350aae415482487190efe34cc3f986fb0db612344874287823604847708e4511aa1e7c83181211c8a04947f5811b1dc2049c82680ff01d2039c407881123d2229440e82870a16192415c905f109a3cf483088970a46415c3c786e10f2a43d43bf847b20b61c642c085b70aad225e2858e4500d600fc048935b108618ac0318b8b125641548248897203a37d4948857b03d207b48a692ef1f7d225e4db86c90af625f418480aa904f25f482442b98a3a145c82b819b20b10a1e15c905f101e2264413889720b20a1c29c905711cf356c83042878f3e418c2e7878f050d225e3cf9063091e14b43ca4827a0b6225c82c852d20b6225c4139058912f0ae482f880f1132490c437c63720c1209e82d879f20c60484722811b1dc2066c82b899b27690ae63cf9063024a3fac08d8ee101fe19244268f3d0572209a426c81510ba07c411a4827a0b2203c83087a59202064c7c2479fa0c2049c826833b0242391408d8ee1007e02440928feb01fe16fc10a922e8e77373472246d5884e4122324c21520c1156e26c886f0af6255479e43cb846a465c154420984120b745f4438b83b6438a176c4370c910a565f38c991c622d52143c785088d07e67238b6e838b0a543bf416d9f0206ca071c7c3223900b61c18c2f177610dc5fa401d803a22840e28a99005a32ac00e8cdb00ae2dac36a8e2d093612b44c68c731cca02840b681f8805b1f140718bf3003a015c5b5802d19a62bc44508cc319c2336c302869b2122240c5dc424385da1dfa016c01d0f8a5044143802d144a090a143c65511421c5a016c897003b071400e805716d61b540718bf3005a4d1c7348bb8805b071454c8af7003a32ac02b8b6b0daa3dd466d8e2d0e76393a00ec38b185a2bdc00e836319c6280402b8b6b005a41a200ec05716d62bdc1c58c2d038a2a6400e8cdb005a3e0a00ec3cb1912015c5b58a250e961334143855b04e20a5c4a2801c8ab70f2c2ad8c888797015c57b838b185a071454c857b10f200b466d870d0e121e7a1bec2dd086a26ca17dc435157507164fb80e317e63c3c1be83cb19a610d4661860501c62fcc5128bb902d20e443d2842d08561bfc0df8827109a0bec1d7814d038a08c2426c0e317e633844e3911b1911209e0718bf305ea2284670831719b51e961be84350f6e1fe21e5c43501c62fcc4c890ec86fb0e2c61680e317e60f2c66981db06fa338c9658af708ca08bc379897486fb0f2c66980e317e60e2c616837d11f22bdc66d827908ca08bc4a293b887970e2c61683ab104e32244268cdb08ca08bc1e58ce306fa00b41d687a50d8226342558dbb18e50f2e1c58c2d104e32244268cdb08ca08bc1e587f10f8a32ac3018adf1e010f2e1c58c2d25962bdc23180e317e61d0c670854f0d36460c3c189030b1241a45dc816906de0e441e5484d871630b43e188f919c64b2c9e28af6904f0e2c616884d19c64b2c57b85f788ca118c117835d243a395c19040e3871630b402b8b6b0bee038c5dc8749886e10c22fbca99071630b40718bb900ae2dac70a81bf0386334c4738e311955038e3a48a990bee33843ee805716d60e4c0718c89075e053436a83ed20ea334c3c8c5ff07d1038e071837d0e92)))) (q (q (ReplayFast.packedGroup 6 0x22d440e885d015608dc0548001009200fc03c901d1c8a0b24826835f015902ae0558f3d001a3fac00480e503d207b40f3402f850e41742c1802f20ad02ae143905d20c200347f585b1050203fc02381f10fd6415c017808ba19e02a2017c009050e4174074857b0afe4e6482d400da0c2000c07480e501ce16340918ee1209a003479e802f109e022c184830d0dbe41247df821b04d60bfc0f7812f25a9022e017881f01ca039c074858d1dc20474722803f00120a1c82e80ff0eca235c055905720b615ec9cc402f81ca039c074858d1dc204740c58e44801b0024830867d1f7e086c001800d04ca039407380e90b1a3b84048811d1c8a00fc091904d050e417483085b1050237341c3881106720cec19a881d20aa418c8248d3308460bfc398830911ae416a006c0e501ce03a42c68ee101220474722803f02464134143905d20c216c414080ff203a37341c3831110220cec19a881d20c6412446b80ab078a416a004c0030f7a199c33a800903d20a1c82e90610b62000c07281491c6a078482a8429044241240068ee1022a046408b8e45209a3fac701846110ba1b3a006c003001207a471a9055029203940f0842920924184110828720ba16c407f800d209a047c722806b03163f9a006c003001207a40a480e503c210a482480951c6a41541a19061044203fc0068e45023a3fac342802e801b0a1c82e90610b620a0401f945080131e547f5811d01aa3b84830814501b2003404590590012416a0a2c0ff050e417414090610b62035477087951fd604747228123209a20c43f5905700061a0c4058f85028a415419c84949063243c463480ba0c203a43208639109a41623f5c583219e37fa3cad061042a03fc11a8685a0c20854143905d0b62215c2aec8c30d090356143905d20c216c40018281022a046408b8e45209a3fac035855d028a4154230823710ae49f406a455d822e3fac08a80ff1f0a20fc42d91e90ab91cee6a48fbe8deb416c04b8b8a8dbf000c3dd87b70f7a039c6b98309061a4354824455d9c8a0a0491b44959c8a00fc048828101fe4912238c52722810b362d6905a857318ec131c18f1f09079e3448fbe81c3266c25a40d5886a11845c584711309000e83080e120b2000c77080d51fd60474004808b20b5002608e8e45007e0024143905d0b620a0470e8123209a0474722828720ba16c414080e90af6160c1e29057209212242b9871903ce243c43b41e7861a0cd403882e7249a096c80e8b09121e24ac10d821f1f7e050c7c240d580120244038828720ba16c414080ff01d2085406a807923964884457818b23aa1764722857b0afe160c08f905b20ae413402c85410f290356004828720ba16c414080d51c8a047c8268339066a415482482b9116622c444e88a7103a098c82d84830afe490c37a85550c823efc3338f85084e079a131c28720ba03fc0738731078a37d480e82631f7a0b341848427115a02b21e2c57b0b063c44244905685730a04143905d01fe35cc2ec85df0af615fc3c082b920b5035610a828720ba16c414080ff01d2062c45988c70bb215ec2bf858320b6415c478939880130a1c82e85b1050203fc8318009209a047c72280d520b615fc2ec818b116503568318009209a047c72281231fd601c4140828720ba03541e289451bed0f16004904d02463fac10a811f1c8a0a1c82e85b1050203fc074875d127a415c0c588b3118e1764342857b063f199c9cc418b8502243a06acfeb01220a1c82e828100f2203c39d4009812201c4143905d05020cec3c18b590aba22cc7f591e9023a1cea001c0e120b201c48308281050e417408c8117209a3fac001905b012e0024831833b0f061572004d05b022a3914143905d20c20a0406a800920ad03562d8804513c1002682d8483012e045c7f582150232413408a8e4500e20a1c82e85b1050203fc07480e70012412419a8eb11016157444e86cd0f0213d43bf86370a02417c29e80748013017c82d81171fd604648268115050e417400480d5063e1b244be40d59c8a0f1480e4009842a01c4143905d0b620a0407f880f102a206406a885d1172177c1b082388007045c7f5821502324134038828720ba16c414080ff0006203c40c91e9113222e4758818b0bb22d64824847b0af63c448314003822e3fac10a8119209a01c4143905d0b620a0407f8d73000617642ef8b590af61e0483182b920923ac4004889d03150ae67888d370dbe3cfa004c1171fd60454722828100120a8a0c5c281050e417408c904d16b2418c2d880ff0bb215ec5d585df0f02045c7f58215022a391407480e51ae613d446c86410d9a3e1469b90491c0622fc3428667092a15c43df80370fba062a001c1171fd60454722828720ba0a0407f8003023241340748d7306720cec19a905520c6412439882b90ae61fcc79f42b9822a391414387eb20b90386143905d20c2225c15c905b091e0384770811502323914826833b066a20c4831904911663c448f487eb8b2a232a070d061112e0ae482d828101c2207c41291e9117220c4826811f0e75038683088970572416c24780e10fd6391408f811d209a3fac19d833520c6412478887310af6451c6fa8955203a3cf49e58263174d2516459890fa3d237323f5c2b920b60364143905d0b620a0407f87eb101e206446188b90bb215ec478912a915b) (q (ReplayFast.packedGroup 6 0x16041c38fbf087e1b3c20184011151100e22f905b000a35cc2aa86670d1208ac82a8461209a1e5c201443f90b610068f488d4870f07b44d4435f826a03620f3c66101b2069c722805d0b5a079a006c2011dc203640d38e4506120d7c82e800d0a161494792858320ad0036006905b10ea0362006c35f20ba0c2400281a71c8a0804770803f01b216b4200805d0a16415c315800c86bf000406c8d730b8614ac1bb87f0840300040028d731c9a447431e41358cc221d2006c00d078903660d38e4520b2198406c905d11fa16bc086805d20ae18ac09a857b0bb207fe21488b2826b017482b810d000a00047a390b91dc212246e6905b103215fc8c640d98cc2416400281a70d163fac830813520ae18ac0c98f850c82036426a8e7d0d8a4c7a09ac68b1fd641840d38e4502124164288804500fe1e94407405d800a108ca01923f238900160f480051dc208040ff8feb1f7e083c02e9057026a4174088823510b647a4a018e4506be069c82f435f800a3b8409a8201215d04d602e9057000a3b841008feb03fe3efc10781e9000235cc09a8e45008a042411a885b23d201fc285935b04c7423c2e191de826b0014770805b000235cc09a85c30a5e098c06194110bf9098e6b98822826b416402e9057034e417c0028ee104023fac0ff8fbf041e016c0f48d7304d64134087823510b62274473405d800a3b841008feb03fe3efc107805b03d201741318e45034e0b5c0c7905f209a3e1408781351c364182131cd73021208d442d91e904c640749f982cda09a09ae30487f084c7166c6b9894280bb001477082011fd607fc7df820f03d24174088823510b647a402e82631c8a23f491b4263a0ba017482c85af000a3b841008feb03d204440d3905f0a26098a02ec0051dc2080402e8e45034e1a3a02ec0051dc208047f581ff1f7e083c0f4905d022208d442d91e900ba48da0e5c57b0b2a0b342ec405d800a3b841008feb03fe3efc10781e920ba044411a885d0a3e417c3158386800b0174002869280971a1440a400580ba3fac0028e450096415c6b981cb20be18ac29b87f10b321b1426a41cb83d2148c82c8517022f373440a885d244a418202ec0050096415c0f481fb047e09447df84e3042e0174345906120be3b6c420919b2712199c334912720b50176722810100d6024482e811700ba16bc2d6905920b6149c43a4117a0ba3914080881b101e4af46e6905b0a1621d447e405d842e46a494988cf222e072c199843f0782105422e9054800b1a0c002905d0096415c02e81a720be02840f4822f040e045c82c85130b5e098e1318211107e18ec27a8856822f14a40b5835e800b012c82b805d034e417c0f4853b031e06847c2816b1fd620fc42d91b5000a41641af8355022d00160259057031e3e140f4805d0a7606847f5883f10b2207442d91b510ae0844036816b0002069c17b905f012218ec0c0800511a202a4184857b2172135424488f920b617f42da80fb0b8a233c1c68149a0c60cec826404b8096017608186828097052482f826b1f0a069c025849b03d2000472284ed20ba1a2c7f58211107e234442d885923d220746e680a926b615ec2e19205121a0174826426b8292064c82f414982923e1436c826b1f7e14746e6881510ba13c40c68fea8db305247c281e903f63fac0c78e450e3a4182342c85d054f192411a4149829218ec82c804b03d20a9c054882110ba20fc341c24b1fd50a9e2c1858120ba0b1c82d4149809607a4341889f1042239c6ff80a920b241742bd858120b644ac33381491f7e085c15341499de6170c0f480011ae607ec8308feb22521c740a485fc8d0707a489e885d190220fc7df81fb1fd5128e6e68101094519b609d80571dd5193e19980fc8bc3020c722458d8a4e415a27ac899235213d400b818089d30444000863d094f15ec2ca905b0b5a129a271c18d1f0912de0d08e44892b01ec0dd44298cda3912211c0010af6160c0c1c63d1dc10366722859b1dc2163c82d80d90b6a120c08089d10af6108c27e88d50422203c27491a9114a060c2ab87d30d3e1d7c36c44239c8a040401f8bda801b050409f84871ae600321e2c0571dad0e1e7438815021248cc80e435f80c64abc04d813d13ba121c26b874b06be07fc37d84e286bf018c957848709ae1d2c02b8f8086ab18e483042ffa806206445c891f03cd0a0603680010a32147c82b8e4505a20b5c0cd81a1203a4134831816b1fd6044c2d9833b0f0608444448ee11e8e15ec2ca92a5012e416a135c18f1c89099643785e11b9908de83f85a283cf21d482d418ba80615f423f93bb102105262978e44828b150c82f411f939e193a08ec51701b1045e6408fbe822b145c31d80d9896e373206ac63b132902b6296905880bb0c2418683112092017480e40ab86aa4122017c1071d9a02a2006c6dd0a0900260cc8f848007160c423400180023b8408a8e4500d604648269061001a3fac10a828720ba00242d88003050203fc07280ab209200bc18492370736203c40a881920aa217445c8907047237dc7df83611dd102ae03582150b623ac48f49236805f000477081151c8a01ac08c904d20c200347f58215050e41742d880030f761edc3de80ff01ce35cc13582ff21aa108c7df9055012611848ca4001a0c200347f5828720ba16c414080ff012200bc2ec88b1115e) (ReplayFast.packedGroup 6 0x3020bec0051e7a15ec2c989551dc104fe1a7835b209a04fc82a417b8912016429d8e16828f199c8934141a85a416209fc10f24e5033609686411be20f0a053c5bb0b82027c0028f3d00020284023813f1fd61a2c1118b2d20be0ccc31b8141019a088410f90551f0a0d4c0a587e702864124826830d028e029c0f481e1082a065472285170e42203c8f7889910960b920a3d04920be001440f881b113a47bc6ad90570912449c941858f21be1c64901924d1e5640720a0d05f0122170404f80050002050408081051c8a413400c890b0d0e415c24491272506163c86f92031d69050631b85bb00e2472c5ca889d0cce356c8939056827f02442dd8071000a3cf40008215020607c48c982350666216c58891b504523e143208f4281bf001479e8047012216ec038812f043607bc09e905f0d163fac08184f111a2464c42c83090666466c0e680df0cce105416f8761186e412209ec0051e7a04bc2dd863717a6199c893905701b3356c44d921681ab000404e9061000a3cf444685c51fd62c5c08782151f7e07ac334823525f60c0a056cf85025a0f0a008c0051e7a00040a3846107363b8411c830900221bd442b40ab8c6e19043cf905e80c71bec4e5400d801a121c293805d973a272a006d05d20ae003402e8061835a1a4a02ece4500b604d482d405ba80648fc48f4055812e16b42be912e801b1a5482b905d001a092c29a905720ba417c28c80051e7a187c43a905b0afa08dc619400d9c8a500c17f88191172247c5c4905a800b003402a8f85000a063434a400581aa41642e1805b2282035482c8063001a0014248862d03fd016e06a80ac80ab018c82b800d20be015409e8fbf00b6017472280450bc2203c8d483551901017602e800d06bd017602a803701aa0a7482c405b828204fc01b80d520b2018c82b800d20be35cc285851901b1015606a905900c6415c006905f000a016c28c851d20ba391402a805702f618b4307943280b705f406a905900c600340028d7300b60174722805500ae05ec31687b50f7a50d4347405d801a125202dd06100b63efc006905f0c723b6c424913d118220543268619096e00140008dcd1dc2393431e8dd51dd5016e036806320ae003482f90610c72087c0c081a11c8a016c82e85b100b9016e00288290cfa068472284150cce035482c80011ae6170c596833300b644943f88ee101223734080880f25fa2e5482d85bf091e26e48ed906280b70ccc02d80611dc240740488dcd0202203c5ca91ef0b7e4974055906283034184006905f0c7205f406a90590d1e06ec2978994823b011415140d580c6415c006905f0a1e035430c811d1f0a4d3c45d812b9202418208ec0d500c6003489b861920ae417c28780050002063476e8feb1f7e063c7228045021201fc408881510c221744b384f10af6060a06ac00501aa3b8408e866d1f090476095800d20be018c82b850f09c218ec4ca85eb0a96068493e40d58256003482f806320ae143c08e905d0bd6060406a412b8002001431e8ee109c206047c2884302550606006905f00c6415c287818f1c8a3734407889911cd04ae002800d20be018c82b850f0c7606ac44f889104a6194208ec00d20be018c82b850f000a16bc211810700ba176472288b3031e22749258f8480c7003482f8005025641640c0905d0fb23b840d3905b00c63914437811c80c7018c095905903024174006905f0a76063c06ac0d51f09018e0959059034e00140c0905d0fb23b84031800d20be145c722818f03420b4416b8f8500ae3fac80e904d04220124188839b11a241540f68fbf1c7e08ac4e18688834f060482e812b20b2003482f8001034e391428b8001001a060482e81a71c8a12242c780050fb23b8409590591b9a205444882490c3214e485c4249801a417c100c86f0c99069e244858f224e14ec85c8b390e120f4a0c0c12b20b2003482f8005000216bc2898181116622bc8f481a720b608047708dcd1c8a063c0d08f851fd618ec10884f48403165431e418182564164006905f0a2616bc00281811c8a043410085d91dc215ec6e688151122094c4378650830304ac82c81810492003482f81a11fd62ba42bd808d2171092600281ff80ae00a20d3c00d20be144c002889d23d2490c31d82b91f0a39140c68dcd1fd613a477041818c324164006905f0a260604722810d03fe003482f8513040209947704181a0b2003482f8513057204ee2a089948257003482f8005025604ec7228529078a063c7c28355030241741408994830304ec7228487053904ee09d852320b904ee09d8ee1090e06042bf905b0b8e11c20c0c00d20be147c6e68819117204042ec85b120c104ee006905f000a1f6482e813b1c8a043428f8249040104ee00287d920ba04ac000863d001a417c29483c5031e32947c2828100e904ae006905f000a04ac09d813d1f0a3efc10b81a71dc21f641aa8181109222e41008e4506bf06843474201800a1f6482e80010c7a003482f810d0a3e072a0f3c50b0a52391408684a6834f121c293813b1f0a04f47df8217028204fc095800d20be35cc1aa8181236a44f442d881509e23fac0d08e451b9a147c06cd05d0b8644ea006c0d904021984006905700c618ac24392af21721d2c265400d801a069c72282011dc200fc08081e720ba1a2c7f59061042a0d7c82d85b708fe))) (q (ReplayFast.packedGroup 6 0x3b8483085930b82417c0028f3d273644ac2b8905720b211ec30f850f100101ce0398feb016a4182039c54d019a01cc83040cd819a123c14e80cd06be415c2e3905f000a3cf482e80030b0607bc7df81951f0a418408385b10c7206ea066c0050262415c0bd80cc8263416482f81951f0a001479e906101eb494489f8d5a819b416482e81951f0a001479e90610b5e087c06640b58a9a01cc0028f3d20be040c10a81f1000608d40bd885b20ae22746ad814080e73914080802fa0be416c04f80051e7a39140208001005e417428f85b100fe203c40a8819113246a44668891117249442ec8f850af6022c03990571ab64164779912b259e1c6433386cd0dc2019483180fd06661da2045c89920b6171c2e4905920c618dc27d86d10fca1942039d05f005e4174722851f0b62001479e804100fe206445c85d90af6205444893990cce437c03984d510ea41641cb86370ca101ce722905f20ba147c0028f3d008201fc40788c30b62149c82c86370d0101960028f3d044a08a439d8fea805f417c0028f3d1c8a0104933880f113200bc82b8d5b058e4162017c02f0002105a017ce45005e407400087810f3217c43c7904d20c6042c19d93f3102e22148d683671dc20c24984402f8d920194002853900e63a3401740739ae64fea017c4d525e601ca00bc52320b1000e05a904d01163914001801700ca001479e802f025e3efc0968f850d9203d45088309061a209a07ace4500ca026c82e8d730a1623f428f84871d0e417c28292410c4e03d205ac2cb002d022e1688017802e40740028f3d005e04b47c2804705ae41340ca83111fd619244684017802e15447224017844239140028f3d005e04b47c2812f1f7e08a400b800320ba041c02380a100021fb44859267101e204444c881d257a416c12485c720b2418420981ed0c6e3fac034c19920bd00be001802f20ba001479e804701420004034905f016a045c0458e4509463734508857b10220c248c3815902ae18641d5820104421fb41a481310719080636492848117000c05a835f011506162448e132255022e82e806920be02d408b80051e7a011c82c808b02b220f446082008117022c2bd800300b202d424486190a82135a045d05d20b216bc034905f016a045c08380051e7a011c04541178a26061482c40b580d2417c001905d020e001479e804720b615fc0548825117202d472281170a26416489a82d7033641343c19062822f001479e804720ba416c2bf81070152209445c85ad0bb102d628f84a280d3417408380051e7a011c0348e45016a416c7a092bc816b01a4722800320ba041c00280a10502416447e8993101e46a408b8feb20c20f0c00440698c86000c24d905d020e001479e80590a7e06b47f5819d1f0a099482c80b520b61224108804700d23e8c2bd8606816b041c023857f015202d440f91b521fe18fc3104265800606b47f5819d1f0a084482e80051e7a0a0416f4003a0ba001479e804720ae13b46ff8e45103e206c41b91b5114a000c285850d0a32416482f82ab043a21d40ac815720c6416c30e8de30e3606b40ce8feb1f0a276484890fe8007417482b8dff103e20dc2768e45000a3cf4023826520be000c30c82ab02ae0ae40069058857337fc40f8893113a206c2c1809100e211f41a884b50ffe09d48f242ab800a3cf4096879e800737fc40f8837020e011c001801702b109966ff881f106e041c30f9217002e000a017d05d020e001479e804704ca417c01790570a32187c6ff8003103e005c155402f8f02417408380051e7a011c1a982b9090e099482f878120ba001479e8047030a41842d8802f1da615ec722912b00b214a4709435f8a5221d215cc265000a3cf4023905d20b216bc82f85130f02418431b89951da61504722426584ca1e0482e8107000a3cf402382b920b214cc43a8353a0b615fc2d6893901510bfe0d68fea85731e0482e80051e7a011c2d782b920ae160c286802e8573417413280051e7a06b47f5819d1f0a084415c82dfa0b615fc03442b9800a3cf4132819d1f0a04b40d68feb0a7e016402384890e12156c26d881f0c320aaa132c78120ba041c0028f3d008e3914276905704ca373425188190afe22e482d828120b216bc2ef42818a4a21d2132d05d1c8a13b482b8781020e23f40c2848720b613bc95e857f127109262858001030a23f43cc83d28443391480e84c72099083e2c780a703ff1a2c7f541ed800a3cf40f88116837702440028f3d000204b410f91b31e860ccc4208b2d103a25547f541a78d16417a0c6cf8502fa08440028f3d031a415c0c7c58100d106367c285230307455c82c417d8422001479e81030db5037e2c9817d1dc2207c410881d0122040c8da885d09e23efca1680de830343fc7c240dfa0b201c40028f3d000241844218215015648847a183331f0a08a458840a7a0b217040008d7301be060472285450bfa41840538ee100a65044061418181be41642e080051e7a000403d8109028e203c40a885d054e07a40f88ee101821f646e7802526b615cc83089011f0a08a4737924116220bd453a4147800a3acc79e40dfa0b208bc0028f3d1f7e04bc0f5820f01be391402081090302216c42c91e9233601fc0e6814726b50606117905901be391408480051e7a3efc10792e681bf3efc002800120c2037c7708053040a) (q (ReplayFast.packedGroup 6 0x4c0068e4508fe00046b98899114a230c6ad85550e5e41642bd858100ca170c064c5fd01923b82042c12f03d619a490b8df30605004e008905720c2002482d80051e7a000419980cb00263914032807b20b2170c84c85070066124407e808520be02d49cf87010c3e08a47df867b0cd227d464f40858026391483080cb00ca000403d90592132009419985c3006603f4004905b1ae606740428fbf031a08ac770905506720b32042d061019e002482d80051e7a07ac33483032526215c153407b81564182032c52f0a8a416431b905e8027032c83080130a5a416431b8144802701ec0088009000235cc032935b0b86141c00b86e1240a1b948318013105a0d1c1a090551a664122032c01100f60ccc002905720c208bc000808520b2170c84c803301fa01940d94085800a3cf402780cf00fe203c199800920b616dc0008ef112021b347c28085209a019406885c50f26071403a40d1a0c61d7400b844680cb002482d822924ea0192065c0cf000a3cf40089057009e002482d80cb1f0a034472280d701b241649ad86f081b30ccc00085c32132141c0198f5720aa1b841a3906281af001479e801120ae013c004905b20c216dc285807f101e205444c88910356416429592a320bd03560ce905e81a3032c7c28073010b000419c8335067641548249063013a0212065c0d70666002482d801120ae11fc0028f3d009e41842db8215012e04b487f88071082229c0658e4502fa3b8406a80d120990356029825b0012416c164901d04be412418e92f1060215ec38c855681a3002482d8339066a0cec82a904901aa418a065d13d102a051a00bc7990f1e0522008c0111f0a001479e9061002e43fc8da885b01960344067883e81a341840088f85002e001479e812d0012416c2db8215012e46cc47181090115005e32080168097026c000833301fa1714831834706821b5482a40118022391408480051e7a032c0258eb28023032c004905b20c216dc0028f3d033a417c0688011134a3efa008c09b002e4184065800920b616dc10a8097000201c416882d7203a413408780112326415419d808520c5034631b8016819b010415191eb1c11032e0028f3d03d207c43ec8ee0816b001411781b6814f07a40e58f46801b01ac28e810922f20472005c70900e9000e0028f3d03e2000a004c0051e7a002c0048feb016a3b840f8800328b602d477080091fd6001479e81f10006003482b804f0016029c2bd80df1c8a4d6c25140b5816a165c6b987f0816b00247f5800d20ae001479e8001016a417408880d101f216ac83080cb042a08d40f481eb11d203047df8e450042500c06681e281a300247f580b520ba04440069057000241842d88215019608d40f488e90182391401294030ae2033640786670ab9032e00690570016216c8f494031c8a032c0d890588197003482b885b23d2500c722889d20c202ac6f040c9a82240b205ac0091fd6002ca2d80a68013002c345800b20ba002409a90588013002c004800b0192003482b80b51c8a500c40791a9091903260028f3d025a002205ac1ad0015022e722807385ae4132017c3c30c82212445181aa801b002c0028f3d001a3b841409059005e4174001810703e23fac0d68e4511fa1c84407819902563e12017c00b0502083a006c00b0a7a017c00085952612122426b80f316d9002e00280731dc200bc029808b0016415c2ca85290309002e00681e90116002c7df90610436001479e812f20be485c4199293039a199c8a390bd259d003604580731dc200bc0298005000203042c985950c6a0032045c0731dc200bc029906120be001479e800120b218dc04580c10af6164c2ca905d20ae37846a194008117418482f90590c6e00bc0028f3d00163efc09781e901b2415c0bd905d022e04ea017d06100163efc0398ee120be1534722802f20ba164c16390590a2e022c0f4813c811718dc0028f3d0fb2094c82b861f023e356a005c00b20c1003e14283f2801702d482e80731dc2417c2a680051e7a00bc06480cb03fa3fac10a80cd022208d442d8857236a22f49288f850452050c00590570b2a045c045809f000203f406885728017044410a823510b622f441b8857013e15340028f3d0002146490b800b001e022c3278078819703240398ee10a9a02d482e802f20be001479e88e90b2a415c31a861f0a32023453340c980e63b842a680b520ba00bc029905f0b62027c0028f3d000207a4474857b0b2a415c027861f0a3203242ec88b3113a46d444988bd1ab6494425984bb0ca641647c2847b0176171c7378163074605e2064c0b520ba417c0398ee103d2153401788e90b2a415c28c80051e7a013c2bd91f50b6206fc06580c90222044c7f5904d032a0c749058f852092407431c825f060a182c337402f9c8a043401740b580e63b840008d730b82164c05a81e90182373c0128af10ae502d605a867100e63b84830859320be04c473c822311d21f647f58e450e3a415a098c0b5000a437c00080731dc2164c2e0905f1e7a2c4409880c11b9e1f64012905704a615cc30f92df14f904c605a80731dc241842c985c120be027c2a681fd03b23fac10a80cd0ae603447228109005d034638c833300a640b401d830905de096c794904905ce2c0409f40cd800a3cf423d8489091e415c82c861f0a1e18dc06840b580e6) (ReplayFast.packedGroup 6 0x3fac6b982d1203a004484b8ee08023001479e812d00da002482d847f009e025c00b88031082004200bc00920b611fc2c080051e7a187c027802f097204b413a815b002e20ca017c0051e7a223c00bd1a900234944830400d80063fac006819500063fac00690591c8a004428b80688023001479e80410022002482d84f920b1004682c801110de417a008c0031fd60664006d05900063fac7c28011001a18ec0d6905e801b004400680051e7a3e14096800920b6416424185b500e2000c7f58097002e490c0178841114e20746f285570cce1c6483086691f7e012c0f481fd1dc2011c0548105015e200c826830904b60b847d390488097000c7f58223043e001479e812d0012416c2da809703ca06b482f80f50a26415c82e82d70fb2012c8268ea51dc100be82c8f85000a3cf4096848c802f001479e812d113e44f424640119f0a4164004905b000a3cf47228041002200bc00b9242805f391482c80031fd623f428b81a68023060c7c2400d800a3cf47c2812d0012416c82c85b50af6003482b85811dc200449ad802f20c1005e44f88a3227a20640788f428023001479e812d0012416c2da80031fd6014c4748139035a07a47df905f042e143c31d921709ea20ca006cf85001a41742bd905900223b8402f8e4520c2087c00b810500e5005e0018feb00be39140d6905f0c7614ec0028f3d025a002482d85b500e2025c0008f43236646d416b8017209a17f470885c520c5017e004905b00be045482f405f800607fa008cf85001a41742bd800920b641642da80031fd6001479e8d730fb207f47df8217002241344de8e450082042c0d385170c7601fc27a880e8023017c135400d8af6002482d80031fd615fc2be8ee120ae017c647813903d23efc10b80051e7a04b4004905b001a21048cd81cd0cd24182006c0051e7a04b424690588007001479e800120c20854006905d00060444770806520ae01ec2bd8f4703d208d442d91b50022416406580ac802300340018ee100ca415c03d857b00be0044243806309b101ee006822f00f601b40358f851c8a0674347407ba0c2003482e81110012416c2db8215012e001479e80851d7e01e48e5922123264a9442b91b523aa07a40f582391f7e029c82c80cb11fa3e1403d93b6814f00340018ee100ca415c02f905d001241840028f3d090e02d47c29251014e417c8318f530f0603e482684630dde0c9c17d40b5800200340018ee100ca415c02f80bf061202640a18edd1cde00ec5698415084e096c1729048810b019482b8011010a3e1406480cb186a418c19d80b52099032e006905d20b2032c47e851301a9032e004905b090647a444e800d20ba04440028f3d082601ec7198e44819300340018ee100ca415c02f809920c2417408882150012416c0028f3d0002216c4598235047244d40f481eb06c202fc7df904d063a0c8c0a18edd07ae4ea43394085801a000c770806520ae418482e8111042a021482680b520c6029c8da885b046a08e40f483270686118a053c0051e7a04b403290570022029c83040b5801a000c770806520ae017c6b98341209238ac9784085800a3cf4096806520ae0044830800d20ba0444004905b0b6e085404b824720c602142ee88b3236a029e1e18c3520b102160028f3d025a019482b9061001a4174088821506c208e40cd885b20b246d41e14065802200340018ee120c24174088800920b616dc10a80970afa016c72280650a32143482f9059033a0b5c7c2904d00da091c10e906280cb126c08885d9116a217411a801383d2421a008d061001a4174088800920b616dc0028f3d0a16004c82c801120ae013c23f857d00b6176472288b30a66224c906905e8023004c82c850b001a000c770906120ba08540028f3d000214a472280cd03ce0042009c50b001a000c770906120ba044410a800920b60004241808520ae019482f86370826227c44e885d00250216004905b09064184006905d022216dc2be805b0bb23914459807b113a104a032c50b001a000c770906120ba044410a80010a7e10a442d80139166029c11a401183d23d1a006d061042a002482d80051e7a004482b804f00260034032850b0a8a14ac7229059021201fc8f4898280cb004482b9061042a002482d80051e7a01940c78ee080cb0034009801120c20854004905b000a3cf405a905900ca260c06491b50109032600980051e7a004482b804f20c20854004905b00ca260c44e91e900fe490c03d8e44816b00046b982628157170c3f8808b8b3a0ddc8754085a6b60674055818080cb0424087808a801b417c00890570012416c0028f3d0c3e41840428fbf0192025c2db82150026003472280b5019e01943338edd0c6a265428790590b8607a40008d7305ee423c16b85fd209a397c087919313ca26241b189108193002482d80970022415c83085b7042a004c0068e45000a3cf430f847f0a1614bc400905880cb002482d80970022415c83085b7042a004c82f800d1c8a001479e861f019622ec064850b00ca1932064d05f019622ec0028f3d0012416c830801120ae02147df80970b6e0854009800d1c8a187c23f80011ae602d4067872f0c9a231428788a720b215542e1857b0b020322067c229001235cc31b924120b2170c84c85070922496c33983b48197002482d80970022415c83085b7042a))))) (q (q (q (ReplayFast.packedGroup 6 0x29c438b40858b821714566402b80ba1a443318057005601740428a8d00b62a7c9e586910cb2198473e8d2907fd021602e8693010a3dc42f180030f6a1eac60f400380061dfc3fa40858056017434980b50fea171404281c8816b1a4c34887b50ce6015c014c0291ccd021602e87f900061fd4115856d0efd00a632c802880570174348869300561ed43d5919f0ce6170460f841f010a1984057805d0d261ed433985c11cf24cf43f983fd135613fa057c05b067a3d72042c6930b821a4402d8a9f0e4e0cf4909402b80ba1a4c99e80030fea171401586730cea39e42b68375080e1c9c3f890310f861c5a015c05d0ff21a449e5805b267a184c042822b03b600ac3b140858f5e017434987f50b8a000c33b80671fca101a015c1a902ce064c015406780b62a7c7b881c880bb4cf402e806703f619d433b87b5010e0012033c05d2796016c042806715fa1ed447a406780ba015c9e581a1267a077405787b50ce619d405a868d220e068c50784550ff6019c14283d1115634a416d40b5834a0172057c05d034a27aa02ec05d010b3c341f08f0f08b64cf4125894f17f9017602e8085016a0214057805c816b089c02b805b153e1fd43da86730cea241422e80fb120a158c1258ca2815f4cf43b88bfc810b015c02d805d153e4cf43fc87fb0f6a1eac3b887730ce619d4249890524da00dc7e6857280bb017499e80af0ff21fec3da86730cea088c12a8285016a390c11187fb1a6e1fe43db824b0e2e17ac2158084816b390c06140af84aa017499e80af111a1fcc3468389016902be113843500ba016c3fa87b50cea48f405e80fb08aa1fd43da8675248219cc3d58a7100ba02bc02d935f049649b406081ad0d1a26e42e640c18042092c02b822f0186173c34581b90e2e0b3c2f5825301820ca4063858508ca2b0a063cf3303f2444415240c387f21a3205ec7f50f6a29c499e80bd01f902be99e80670fce02bc53887f50f6a02f61fc8f38815f4cf43f988e502e5019e09187f90ff61ed41a786730b92019a02ec05b0e12017409188a1060e0a6202ec7c3045e016c02e89c312ee19dc339868b037e088c3da86130ff21d8c631923d03b614043f883830cc6015c33081af035a030a02ec22f00b64cf402e8a710fea1fec02b92cf0f6a089c33a81bf247a480c1c1935f0496095405780bd01fa283c79c80c7083e1984061c6c50816313c59781f314d902f612580fb08aa49b401b88130ae502be1258227035a1a3450784551026021202ec7090b9201743bf87271fbd019e99e8b2d02962a3a02ec8a10b92039c00187b50cea4904866877907064b3c1ac835b102615cc7cd8037004a030c02e868d00ce076c38680c7035a3bb420589db25fe29b2033c24b24d90176384870d2445016e12b805d1bba269c348869300b6019c9c084f30ff6113c5c281e1198217ec2fc8035010a48ec90180b480cf016c349805d134e02bc0728cc100ce42f404281c880cf1a4c05785f900fa3304634805b134e039442281210bf6039c033892d0d2201749ba877f0e4e02f43e18659134610343f987bf0c2a33140b640bd815e1a4c2fd85f90d2202d63318716815f019c02e8ddd170a268a056ca8d1ee21dfa033c05b0d26017499e8793024e00645558067151a486a02dc693015a47fc3fc87fb069e049c02d40ad8d261a4402e8ddd267a113c5c2844d0462049c056405d9bba269c07d80e901f202bc34985c10bc6171402e8844815f20bc07c8ddd26ea269c12888450b821724043868d0ff6015c3da87ab11ea1fc4236846f006a06b42bc8021006a1b1c14f40ad8352474a055c0631bf61a5203bc07716dd01960328ab8814f37e41cb408b8bd2072470280858ab21bba041cef921a6220c80190d9210a427486485b7042a3bea03dc057165d01ce1d0832480e317ec4df406d8d561b2a034ca7d150a401c53b40658e3e2eda031c259048a08b441780fc80bf081c379811b011501763fa83bd00b71ed4240405385220702017cb53005e3f1c5a3402f805e252c567805316c62a8c12989470c62126c158937b1191014e0298acf0df22a8a029d17316d1012e71480bf1c720622017cacf02e22a8a00bc0bd0412288a009c039004a0a7a008c10b249a010c94b400d8bfe19ba004c36305c61e1c18987e50f1a1d5c3ac879d0f42244c3928315084201247b040058926000e3fa835b0ff10006000800d0b1a001479e800320be187c0088e450012416c00680010082142c0c5852d20b9000e000853100190006000802f20ba004c82b80111c8a000c7f5851d034d00060028f3d0022391402080830012416c000801320ae11fc0028f3d00223914020881110c20382000c02f20ba003400b9141004a004c82b800920b600046b9858101563b82017c00920b6004c82b847f00223914086851b0afa266c9e840178026415c0088e45001a002482d85c300b64172009c00d090e0172008c01720be003400980031fd606547c28355000a3cf4096800920b6004482e85ad012e066c16b9063209a0cec08991b3043e4182009c00d0a6a001479e9057009e002482d847f002241742be801720be187c28c84b3112a20e40018feb005e30cc0ca85a31f0a04b40099216805f005c0028634802f000c17f401180063fac0d6800d0a46000c7f58011032a3e12008d05f20ae003429785c30006) (q (ReplayFast.packedGroup 6 0x43c3e68b4a821f015c08287e516b9041638a834c81ff00f469240fb8dc21c5a07bc467055d0256375809481eb12bc4e986c081e3479437e801c81d74d9c04a40e186c6037e74a9202802f053400b40978936127204ac6fb0039024e59d8a4d014a2aa2047c08f0fca1f2c0fa90bd011e024600487e8811f015c32b9031012e023c47f8093012207dc0a6935f13da406c075408f81e2037c497808f1332024404a8a1f14621c2450c84df01d5037e07880df01ea0e2c0708a2a81eb03c404b40e181e23ee44508a18812f025c50540df81e2037a04bc0f10126025c07040f3a0f20bd41d4842f08ae003a078c7c101e21fc2047c08f265a197c03e865720610386079866e811f03ac1d586570fe21fbc3e289ed011e23fc049809120364c7c4a8408f811e024c04a80f501ee015c4a880fb14562bc43d680e11eee1d0c17a844481f703ec7dc8a1881f7228407bc92f01ee28ac07a805712a2024c7b3844912fd03de49783811432015c9ba89511e9625a207ad1ff06ba024404a8379062a24ba079c605140503c602b865681bf015c06f895081d7015c4a840e1a40225fa06fc94912fd036e8228003089e0ef206cc0390e861adc17987351d0a1ce206bc6350c5a4ea40ba40598c6a01645e440d590ea42642d140c78e2a111a056c7e507323f02004c0c720ca0022025c4cf0fbe012a004c0c70706190c0048c431606094a004c0d500ae031c1c18e5b0c86035c04c809f262624fc6b388eb13f227f44b991f3001209c448d80ad04a6382c54489f281af190c5e8838281ab0e0c3ee8e5b0c86263c58f40d184aa17cc27b40c79cb6015c066838301a2031c13389f30fca2ffc70340c7818e24fc59087e517fe319a063c45b0fca4c949bd8ec70f9609c430f80c713aa324c1fd882f0c2e0acc5d08eac81a3033465c8c95140e2322067c81304a5033640983968097161c0b284cd0e9605bc89b804a8197190c1d280ac8193015c01740c7967a24ec56c40c38e060072060c03909ca3e9a05ac33504be4b02057c743008d02b675483968117000c4f34089964605a2042c28304dd00be0178b6e810709745cc40718cc22912034c7e30aed019e075846680bb0b74885405b98120d8c56a4047a6e612ac34b83f6806f34ec215402b8fae0fc2014d10b05823a2a003c2791e9900162b78853093605348634003800e000c9c0877d0ede20bc99e80050cea08ac0144005800e000c9c0877d0ede20bc99e800503ba00a64d7802a800b1ebc002805b000e000c3b79381105e1f6c99e8bfd01121a4c3b1822b137219da003c005005225b402b80030ede38f432193810efa42f441787db2706016c99e81c915920fb4115923d070603f43b180071e32011c339944d0c2600dc2e7868b023604840d9882b0181011e001882f217a07243b787db000a2b2402d822b0ec64cf49c0877d01fa001c1c1923d07da31a4496802912da015c2b98f9b1ef600e4012802b0f861fbc1ba811b02520cb46938d8d1a2e0a7c06d82a4800b00a400193810efa1dbc41787db00b64cf40ec8d3f000a4ee402387bd0cea39e461f80fd079e0f7409081b2808f00a400187db267a20bc0028d3f008e01742c9820a80bb000c01493810efa42f43b7882f267a07241158230808f00a400187db267a20bc00293b91a7e07640f493810efa42f43b78e3d00b6270c33b8673045630fc3d780fd003226bc1ba83c11d36046c09088f322fe017426a8075056624840008405116e220419b80470106386484185111ca5017637d80028053000c37d805d2796015c00193810efa42f43b78e3d105e1f6c9c1805b267a069432c8693005219dc339822b247a1ebc07e87630032046c0ed8d29065221b2014c0031c7a069434990bd00ba1f6c01487af0f7a26e4476402980ae000c9c0877d217a1dbc71e87db00b64cf433a822b0ec626bc81e802880bb000c9c0877d217a38f441793830d9a4cf41e0845b0c2e03fc00380370d1626bc0908375159201d40f4805d09aa06a40c9816700ce19cc43a8473080a237414388db066e08541e54067856a2c9a02ec0030cb238f201bc0030ede20bc9c0933d00572ff434940078246049c3494003800601743318690800700dc02e8693010a1a44330800301ee001c988877f0ace02b2003c00303ba0174349808500b62a7c7b8806703aa022a001c03700ba1a4c99e8071015e4cf401b805d0d261a44330802b26be021402d80b500061ed43ee86730cea490438b80190cc2015c00382d10242173420b85910d95001e69b81b3059e001c16986cb0efe164475e40078942173c24d858f04a6001c0348a6c800f094c19480c704a60ca4003858501860c6c8a88ad480070174349808500060e0402e83f90d2102d602e8693010a1ecc3968002815f00dc99e83fd0056017434986910cc202bc3fc87b50ce6128410540af806e4cf4015805d0d2602141ad8230806f00ac02e80372772082c3fa87b50d22198433987ab0d2602142c980ae806f01743fd805b0fea1ed433a822b016a139c0f080370f6a19cc3d58693010a307c20f8e771d7902d6538805700564d7c02e86910cc21fec1f0805b0fea1ed433a923d0456490433987b70d26173c321845519662c4420f84a1024e04840d980b511421cfc1c180c08187057c54240c1859e031c2c28d56817b2be43aa8afa816b) (ReplayFast.packedGroup 6 0x52c5db8e7b26d2215455c849b00e22e5a0a5c15900061f5c54a87db003a025c3e487ab24ae0e440a58855266a2a4c330893282973b0c64341478fae000c54a87db003a1f743e48bad1d8632f204bc147012e1f741db4147828e1f741c1815b2259052612b8692828f025c38981470be21d1c99f8f7307723dc20a3c7dd0706056c03a87d70fb600740a5815902521af48a88cbc812f1f741c1815b00061f5c54a87db003a015c3e487ab028e1e0404b8b6516ba232458e80771d162aa488e8a531675025e1c1801d0296025c1508bb6812f0e0c00e814b1d86000c1c190a517662dfc3aa8e8b20264da455c8097172d051e3d58167223a1f5c3ed87dd02b20e0c0ad8167029200740a581470be205b403a8997176e398c4b18a9282db05643eb87dd0706056c0a48713028d05261c180570291059e3eb87dd0706056c0ac805702ce05265b28149005d059e3ee83830fae056c0b383b119ca337c332937a82cf1f5c3ee838302b6051c3eb87dd0706056c0ac8167214a2edc9be897882cf1f5c3ee838300061f6c00e815b02962a54748414799be051c5de415b8e12000c02b87d70fba1f6c00e8a9502b6339401793d31779056e409815b0fae059c0b4c8a115f1059e3eb8003152a1f6c00e87dd0f92000c0b381691766404c5cb41698d3e0a820b3c7550006015c0b38b5c82b7000c3eb87db003a1c2402b815b16ba01dc464881302cf379c59d415b80061f5c3ed801d0fba056c8528bb32026204c5cb415b80061f5c54a87db003a05643ee87b70722204c4b58c8b02b60edc330808d185e4b2c99a83af086a00b454d814d085a1bfc12581d710c5056e663900718ed05663eb87db02b61c24556801d193232bc0b38cad12e205620b3c15b02c71eac80c415f84ae2aca0adc00300ae1f5c3ee87db0f922ab400e8a9516922e8c7618ca682b31c3462741579c1e32120a5c6990d3e33720a4cf871191051e7a58afa828b0be44f140cd97e209e4587406d819a01b208ec11b0a42081a08ac44f15a101b6004806c821f20bc3ed85f3158d01b60de84c280d310340348e9d1f5101a6206837327e900a6169836308be00a4745875313821c34244811d086a000c034402985a6126c1b186a900da15ec6fc8e8b0f1a1d4c2d992030a0600a416e831500920d8c3a9920305ba0c544e0854d152a043c8a88114821f27a464f92cb122619bc1a391ce80db015c169849b06c6142c036914d16362cec63e9151021d01b639f806d1d161d4c4e08003259610d403441438fa20fba015c02b183200240a2402b80561c0460a402b828a051c0a181450056051e0048c1880570514015805716262f041c98003181e125c9d841458296304c0a28c190292051c60a805708122c4c73d8ac08293051c60a814b182605245fd8e0f1815052e0a2870b1831051e380814682931c540a3cc19028b4d245bd41438e16304a036c4c500d9032e1d280a680131f943f487c90f9a1f2c00480570282032c5a781431699032e3f48009217a032a0a1d02f105e000c40987750f8627041b883db11c1032e3f287e900121f2c3e683f50c8e039c0658c930c9615a44ca40cb8fd205043f280cb1c0d05060a087e50f9a1fa400480570f9642f45a741418fd2002485e87e90fca1f2c3e687a10f3a0ebc321814d0d7a126c30f8635192504fe0df8f48811f023c8a9413d811e464a09dc08f107504e604786ec80f3023c03c4135811e4912098c08f27c504be04792208247023c8e5401b811e006a08fc08f230103fe07f8da4823b118c6044117838605fc90041158e1a023c354836308c6244c10989ff132a1e347458b1b022217443a983471906488490189c10e22207416e854d196a442c18a82711c0237e47c88c98821f0d8c087808f0d520d8c2318913042628144ff878d1d162c6c08885d10ea60d1c641922124061ad440e82dd17ce442c18a8e012401043e3c6870d052e265416985d309a2320a063c29b030e18ba061c0c30256043c0638cd6821f04ac2f387070e0a3192082c7090bcd030e09580c281b3039c074899e818704546ee810518ca045408780c301af045c13880d717d60e4c1d7811704e21d0c61280d717d6036416e811d06623cec5d9811f1516054c7e48c9e823f283422c411d941a0dec88786471765036606b8beb0e86283495d837b0c8e3cec5d940d78e1a334417a89ad07923b5405b836d01b20adc4d6801d016e321417a8a0d26d2215424d8c9f0cb6035c23a4117a3e6047417a8bea8187041408a810f0186045a08ed1f324a62fac76a8bb2822f228466891e5003a47cc5f5925311ee2eca061c10519aa319408b82dd0185045e0828c65114233441388cd50d361c0c00e93690eaa1e1c75d835d1492321208ac105022a0474632870d020a2bcc6128117021e33446508af304f2017476a411d822a045c08781231276047c08e87530e1a3a2c611411d94c224ec3869349175d045e082810f023a045c3868af319a22fac612827906c63f8c8f28cd5217a007208bc10f023a1c34091893b022d04ae1ea87e48247396c57340c39f96030a08ec1050239047e03a91730df6317a08ac10f020a045408ecc65019a01d208ac70d022a334408bc70322e6332a08ac115037a2bcc13c91e5018504563ee8fa1022a2bcc9a08bea822b24ec381917315dd043e082805716ba))) (q (ReplayFast.packedGroup 6 0x1c5c366809d0dc21b9c041851d012235d442f919d101e4fca041c5c300d600646ca8dcb1afa042c19d808306de21a48f68d1d114e046c2508ecb0bfa370c6da857b002a16e46c48123041a234a04ec00b00321f0c3e2809d01660302063c0fb0f561fd42e280f30d16002c710801300321f0c3d887c10f8a1fbc38b801f0dc61b343ba8961018e363c6a78d710a2216ec08482151b1a0d2c26a8d830be6166c402833122fd031e3d587f50eea1b34345810b018e352c6b28d5d042a16ec19b81370c82067c69640c782161eac3fa85c50f8a033c00580ff023617f42cd93f3101e4674063885f0a2235d207fc0190fde0cc407f83111a26343c68c833704ba08542dd811e81ff1f0c3e087c50f1503ee0798013001600643e187ab0f821f146b687f51b2e1c5c00f86e30d9a37046bf851106de36dc0998d1e81e71a2c6778d0701a608543e187c10e2e1b340098cf1003233dc679836f0276339c2db84a11a01034e1618cf8818f00646c7885f1aed03066ca8dbf0a2236d426a859b1a3a36941b782c31af902ce00580190f861f1428e85171b5e363c26a859b0af63464188839c813b33c46b285171ad502666b5851d25ea358a048c01919ee14746c6403184f22c72009c2cf0062367467c87c30f8a1f1c29c89b7147a15ec03a801306120e7203dc33723164762018ccf9008a00c46d480191b160aec000807b0a5a002c28e8da510ea368434585b91b4e354410a813880f700646c5810b1b521f0c3d687ab0f8238ec6cf850b068900c600c801f1b1633e46cf80450a22002c8ec8543101e369444c8d5b1b4d007e3e187c10a5a03ea00cc0b30d4e031c10e82d51b3e0b54063800b0a2a368c063800b0a220b54018801f0f32346c00c93110af60e7403acd9d0b363452018c2cb0612031c018807505ae01ec84c88750a464e9c01286cd0122339c6788cfd1a0243ac2bd82bf043a33cc68480c1274a33d43b38868812301ec2918091018e426401281270fde0b543cc821d121a132c05f81e9013a02641288d508133049c3d58098813b049c3d5823b08be02661f587f6812301140218d6280f7007c06387c30f820b543cc87171a363a04069407580ea0b546d1407585ae031c00587c30f820b5415f809100f61c5a018c0310612026403a82d505ae027467c80c700161eac87d821d0fe9027605080c70f861f143f784d50996367a03ac3490142031c00587c30f8a1fbc27080b30202144428a80991b6635a415f84d50b4a48cc244880f09b6467401193bd00e902661a4801f018e1f0c3e0812705aa1e641c68e810e2d00c6018830f05aa3612018c2d51ac1007e06387c30f8a1f1c018809d003e00cc04c84db01e60a7c07f814b021a345a0a5c0c70f8a1f0c3f786c30f82051e0678128821b358c1878d8681ff03cc3e280c70f861fbc04e87ad013e1ce4005892312524df448b40f38fde03fa063c7ef018e03cc07fc2cb111503ce16a80c7013a1fbc3d6809f0e721ec47b18099003e00c43e187c10f8e0a7c6c28d151ac21c0c25e830f22e6249203acd7b00ea4e946e440eb9b4e190469840cb88c621aa063c7ab071102e60ca85350a9206846988d9f1b4a18ec07f40b385aa0b5c67c40958f562b1a048c6cd19f200046b0810d0a2a48cc6cf880f0dc246749d28da880fb1f14067407b85aa1f0c3e287ef19f21e643898da30016147c28d85151b4a36746cf84d51e6a3b2c2d240759af637243698dbc80b733cc67f86d31a1100a66d185151b3d002e1a680290122002a014c0750016002400580570d5200a457f80cb019d00a69a4800b80f601d4450800b088e01f46048ad512322b5403e800b088e016c0798271017230240148c77016602545ea40b380fa3024005844715aa02e402d80c7029a03cc138802918ee02cc53693b91a7203aa079c00b088e01f460491f325960c4c1be8bd4818f0ecc56a887b016629b413880b9188201f4604800b088e4d1c1d78b910f4e2b847838c65037e446c0148c768173204c03a40b3816601d405c8c77000631944ca8605022d02e60598393266a313c38c807503d20ebc0a681651882000c83a879118c902ce5ea80b31e1e2e42059c00b00fa111c60480b315aa0e4499a8c4f00b6196403a81e924a609c47548c41014a118c18a843505ba000ca0587a3085d02ce03a8391266a313c0f489bb0e9a196426780c700460bc4144856a80fb01f459780b914da41946278153268e02ca05cc0b9070201d205ccc7715b62f540058447137601d400188a11026319456a8c411a7203dc05082e3062a162437585bd224102ce9ba8b908137027404f9038801f0bd43a180b3065e3c541bd828f001e073c04f80f2801f0bd43a180b3065e0a3c78a837b0136003a059c099016602e4079800f83ae074c00740cf801203bc067814702964c4c1c190bd11421f840b9414b8296051c20d414b8fca00241c1806d0f9a1f3c5be8b23156241cc817414781de00245358382819f002406780bb0985006e35186a110ca006a077caad012f015c3eb8071012e2cec5aa815901de2d94803870d165d03be03880570fae025c59d87db003a21540ac4097812e1eac92b4071955a01c40b1809680e3025c3d980710ed61cf439981470be215843b6839f01dd051e03887130fae051c0ac807502524542038d12d0fae1f6c00e81590fba) (q (ReplayFast.packedGroup 6 0x1eac76c906b002200643f7879b0e26002c10e80150052004c53d4015a0d6341467c8013835e1a4a008c011002a06bc009868c802b0264009927d0015004601f80190026005404c800b0122004416d8703003228e403587c30f8e1ebc91a880f102e2214020845f08f242a433582411b4600043c183371b520d9401883091b4e19cc43385b103c63ba46a04041902e22141388019147201043e087c700020cdc1b28043008a45cc58e40458f861f041cc906d1855010e3e187c1003a4dc46134041901e4674138806b0f820d84020822f0002010c00e93490551010e8b987c30f561ec43e087c708ca479421a8b6507ca494c5db404186c2203c6d18d5100f2369a01fc0190026005451c809100220264020803f066e48d440b888506ce0c243e087c70f86015201fc019147235ec6a68043008a00fc6ba8d13101a48d46bc88190b5a0f32021c07f103222e46fb8d7e8083013c11780190026005451c809900160244008805b0e0601bc020807f2552205c19c888508ca0daa020c0410086068c690406f8f861f043e3830900de015603e8cdf124e0152037c7c10f8e00bc3e18d5d04f2337c8b98cd880b70b3c02740558f821f1c01787c319be015402d8f4b00f5016e020941a80ab1f0c3e091e519bd013e3e087c7005e006400980151472026404880110f861f1416d8001066e48d440b888506ce0c240678cdf0182096c7a5942e807b033c6574015802a33f4048801119e60cdc03780131a06026401e8d010afa013c6778ebf1a0d013e00a8cfd00aa33a402780131a0600f4680857d08fe0044679806f013233e416781af032e33c46828ceb04ba187c096808e80ab004c00a803d1a0202446818cfd002233cc19b806f0226026467c81a3032233bc675821100a901260678a78807b026400580130e06005460880990cc2002a018c5c9013e025200ac3c70022026400580190a4e020c02d8cf319fe1b4c0098d030b5e14f416d870319e2024419b806f02261f0c3e280310a9a203469b85c9091235546738cf504fa01244af803d10fe22c40978365087a176467d857b06b613742af8014807b09748ea8809013a0982018c0131a0616bc6828091002233cc19b806f022602646808483016600f42098ce9113a068c0c88031024502ce682863b016a33aa041c099001600442938cff19e633c412e8091106a0dbc4388ce71146020a04cc0910022004c3e187c10f8a142c04c8d0319e6044c19b80b319fa13542bd80c719e21c5c12e86cd106a0dbc434887123da339c45388a31d96203467f8d010b5e120c4c18de509fa19fc68340c781320f1a059c099078e004c04c8d030a1a33fc3e187c10a161c5c3708d090b661b3428c8d050122044c0088cf300320b6c678819f026233ac10881af19dd026600980990a1602cc1678da281671f0c3e080130e2e1b340088d7b003228e404880b31ad10266285809100221f0c3e2851b0a2a02646ba8d7709aa3b2c743819b0af6344c6ae8d8106761e0c75040998a2a146c04c82cf1b3a1f147438d9e8133024419b851f0a36142c008801300321f0c3e082db0e2e031c04c8d631ad63b2c0cd819f1a2235bc6b68d2d0b66087c1ca40c78d9a006451c80b383be217a048c011002600643e187c10f8a364c67b8d7114720244407919d0166142c28d85151b1a363c743819b0e2e357c48492e4816702cc009801919ee00446b880191b2628e46c581a90322068c6ca8d2f1a9e127c10880ca81670064691807d0166004c00c8cf7002235c43e287c70f82006451c8d8b081a3ccc231849f1a5e067c05ac1970d2902ce009846b0015024691a8019280636343e187c50fde142c28a84d51b1e3b2c265403199d608446774011802600441618da280230b0c15d80190026034c51c80910f861eac3e087170a1600c443980c71b1635846c280b30dd2004419a8da9101e205c38c835923de22143bf87f9016a121407c82e8818f006415d809101a6004c51c803110e635846c5830b1b0900c600487c30f821c5c3e0801d1ac200646c582ad0a161f0c3e380c701ba035c1b180311855037600c88ee81af142c6b086e9101e22948d4804301ae388406e8da70b6204d206ec3df1a62087c6d340d78032362c3c18da90f561ec43e087c50f8e1ebc19c833506c2366c6c28ac300562c741ef84531a6e34c41348bc31b4e19cc6d0871901ae450c9288de327b9031e37488191172010c3e187c10f8a1f1c0178caf19be09e495480dd10aa176a060c7c10f86337c3e287ef0f8e4a844e28d9d0b521992048c0d300261b9c04840b380861f043e38783005e0cec3e187c5255209e40678cde813b460c13f40918e060b0c048409999da35a2048c0290015020e40693371a010056678801919ee339c18887ef06621f0c3e2928d0f821f1c76b8253054a33a2009c0130a86004c29c87ab0f821f1406785eb163e4c4c4fd89ee8027388400980190f861f0400580c70e2e1b340418cf71a0a33c40488cfd0a1e33fc2e186e10dce3424679885f06de21a467388a7023612842fe8d010af6005467a891d0d210246678801919ee1f0c3e287ef09aa166c2bd86c319ce37d42f185f3103e502c8f680fd10be0d5c67940838f861f0400980c70e2e1b34005809d0b8602643e187c10026031c38b86cd013a170c97a800b1c42031c3e187c10026) (ReplayFast.packedGroup 6 0x27c5f88ca702a64d1c7878bb6807300e4615807115ea011403e8cde808b01e466e804517e2015c5b28a1b18d62cdc2cf407980e22bd401c8c2b00f201f6489822f260501c600180690cb2502c3d18007197a18140388bf1008a005466e404580d22a4c0018007197a181402283e9190d01c602b8b6514363c1c00a8bb719ba0e444b58bcb003901a6001800703d201a403e863080d3286c65e824b000601146438ca700d201c41458083200e002c75e8568810703bc0018007082228dc284812909aa15d47c886a5219501a60478bf0808b011400f86310ac603bc57a80391856337c965895b0121011601c8c2b008a03bc00f8af500d2337c03fc98b259501a6549805716ca000c0038045013e2fc4653815301de286c208804b8c864c32022c659008a2fc45498003000e070c01c8c2b0d2208bc70a846517ca2eda022c0030cb2502c3d18a1b09822a4c02b8b65007230ac00f83a70ac62bd466f83632596011421a8bb708664d1c23482dd03e20c5201cc06900722a4c02586b28073057c5f8809f0006001c0af81e900d2377402b8a1b002200e2034c45f1bba01a403f8a9300ae2d948328ca702a62bd40af8bf100060272034d06501062a4c04a87771436027c0348bf0813f015c5b28e31194d027664380a50bde001a041c25714364dd44ae8082812b286c6f48095152602647e487430105026607787f4812b057c5f890651bd22edc07787f7086a4c74013407d952601f40b58655001632f4302801f190e02540218cdf0ba601c4643866719ba0a2c88d813f0b110256643800b0cce286c1df8095047a0284525801519be0a2c49b4095806a197203ec09500fa18ba04ac16b1525023e00180ef082a286c0478c2b012a010c00a801f19be1ff408a801d01b22aaa04ac251126a1fe465d811d1709023e077845f1316023a048caf51d16337a047c05716ca10c4615408390a2103482290a901de113c207405180a247ca03fcc2b008243bc3a8407d943601ee3da8b1e80e3003c57a8071185601ec21a92cb00f101ee02087f90f6e288203cc04719bd01c6224805716ca3e843db807114423f2203ac6290ef501be1bf854b001500a64728c21005200660048018805330844c7802900de05c40048383056218c2037c0cf1841005e8f9914304e2005a014cc2100de00a460e406f80ae2c5461080cf074a1caa013c003000d0006000802680db0004600406b8002285a030c0010bd9013e000869c8097000492b4047800244a2021c0012821010600087f0807f00043df403999ba2d945498bf11bb22bd2019c039006617d200cc057003209c4056401980320e0c35480a7019d00660678019017605ac32c894711be05da00cd349001639245d2401580022bc2003c8e50256001a009c81d025d001e0618019000e334466b8013190a12ac00a937b015e335200cc013190a001c66884ab0002001c668912926f6335200ac05716ba001c00c8cd0800f001c3a68013190a005466a86a90e1a0bac384800b09360fdc66b4015802a001c37d801d05221d343aa926905ba4d74195400795e61c2466b8007184a0d8c0098c851636030a003c0c30a1600fc3848013141a001c07b80412622046c1de4041926a001a01fc03f000e2cac0618013190a3fe464f403f8702001c76a82dd08a6030c0098c85272e32d43188753200e0af2009c0131026000402b911d15e62d746688e7b1eaa00742d08cd480270004003869d10263342003c007009e030a003c04311ca04ac0038cd10e7e3f22003c04311ca04ac01f8cd715160104009800715e61d0c0258c85008e030a025c8e50256010c506801080870104472812b00862ecc1c88a8b19aa4cd464f804b19a232d43ea805ba68e1c3c18b404b8256239401f8a8b0082010c5d98391266a327c32c8cd519ae012c64293470186053483a93cf196a17fc24d909124621c6c4ac40558ba6002a027c12b11ca32d45458041193e2a543228e60808b1f7435840438fba04ac4728a0d151601047878beb1c621ac464f404180ae04ac4728b5c807f1c2409588e50186334437e803f0cb2327c7418cb4807f1c2409588e519a2030c00e8e0f152e3212009c013025623946124031895a002a014c0090175008e1d083e6803f000488e4013a6ea004a00cd06d15e5004e0369171002633445d9805716ba377461e40138e1a002c03691710026321402b8b5d1516325c64f8cb502a603b2009d17100da2a2c00988a115e6419464f8b5f0e1a002a009d1710032004c66b80bb199d004e009801f004645c464f91711516398c5d94023803e006400980bb175e2a1c7318c9a803f01b400c917119a245c406186fd1686055c00e4019a2e201b400ac70919ad004e02b917116b62d7405d870916ad004632c84c10d6e00d40118741281603442f28285028a03f2000c6a700020b640084001803e002c00c8d8b002a368c089801300221f0c3e08717058a0b4436686e1000235846cf833704ba16bc289811f1b4a06b40ce8d51042234c200fc0150022152405c8694802b00442a385c50022048400980191b161f0c3e0800b0bfa0b4400f87171ac2367c16286cd00020dbc42f8d1500ea21c4250847d0a1e228c6d08da50b6a067407584fc80271e3c00880611b46369400a80131b3d0056008819b0a6a367428c800a8027144c08240118022)))) (q (q (ReplayFast.packedGroup 6 0x1a0b5c00905ba1a6c7cf854f0293040481980f6821b22840049053001f003c00040079e2e001a062c755007102f69928000811317fc88d803e80ef031400e80090d32015c72c80bd02564dd4086808902f61af436b803100ee004406740bd801200740628ddd1cb2479413c805702621a649ba8091011205ec35e86d7006202f4008816a818b4dd46ee8057003a031404780830012052442a9065031103169ba8ddd0189052607f941b01f5050607787f6822b0454090c04522d503e60419142818b002434c80c50012019435f406f846e01ba052c0a5016503160419346814b029405a4093a68e0272041c25711ca41940c680c50126054c041807f008a009c6ee814901d601a49ee409380ae06340c28435012503165e68385031a419403c81211bba1034041814d004e03bc7d480f902f20dcc2e5882f029205040628d908107053404140f981f203940bf414981de052466087f90bc62e120c6d375029a296412886930d5e01042ce902d0465062e017805501f506260678f4b018d022e04582048127060c06c81890316024c2f185eb198204ac0878a47003a4e9c086825702f6402a0bfc257148e0612049c18b0312060c06c817f010a024c6e7802704ae0614227844901ae05e46e9418b8306052406c4189830603649ba80d3004e08bc042818508924c7406b41878b9e49f402a41858ff24c0c07741838306010c017418382fe023c0c0ce8b0ea641cc3fd417f804e007c042800301ae070c07d801511924cac086400b8ba2002a0bec5d7001505ee275800a82f3199c0f240758cce45d2003c679000d014e0ed80068067122c03a4025804a00ca001c01f01f6014c0008043005e000c0038179202600720bcc0fb00a6000400180070a9e05e4562800882f300e407d8043005e014c00087550006379c003405382f226b43a18053003a00249b48fc9009105e64d6801d01c602dc8ac800882ef1dd43ed8dea82eb1d349c08009003a1d541ec4173a68e04020b6c8f70039017613c8e8b0ea601749ff416b803e030a02cc0fb1cf603fa023c393072202ba021c5630086239402387090012015c07d80ff04f20162023c04702d603bc3fa88e50006001c000854f0e12275c004416b8006001c4728709001205ac3a9876b14a600020b5c9410fea002c47287090fb60074707800882d303ec13c80fe82cf4dec000416586c62c6c00541638df6002201cc6fb003900260048038819b002406640938012024a05ec00901790196004806480ef002403b415b80120a920acc0091369055e00481f8803b002400e414b80120a520a2c0091c450506004828c827f00247d7413b8012249a09cc0090b4d04de0048e46826b0024356413380123cca098c009272904be0048a3a825b00244e6412b8012254a094c0091299049e00489648247002447d4121801227ba08fc009146504760048c9882370024664411980122eb208ac00917cd04360048b54821700245e14109801230c2082c00918f904060048b9681ff002456b40fb80122cea07bc009190503ce0048c0c81e3002464640ed80122722075c00914ed03760048a9c81b7002452040d980122c7206bc009161d034e0048b06819f00245a440cb80122dfa063c0091745030e0048ae48183002457d40bb80122b0a05cc009126102d60048bd68167002455e40b180122fda057c00916ed02b60048bdc814f00244c040a3801225ea04fc009157102760048bbc812f002453240958012298a048c00915d9023e0048aa8810b0024526407f80122a1203cc00914f901ce00489e8804700244ab8813007100060048001004630bc02b88c926ea0edc0058cc720ca32b437b80ec80b30024078402380f2016422987dd0002000c01182c300e5016600480571192000454d8bbb00b2398c656407d80120e445a0803880b300245dd807d0072331c3ea8003000e1814000805711920e4403c8a2d075e47c40a6801d1e9620bc3ed8af90cb241d463780852816331402c81b480fb00243848ce500fa05a203cc00900022a6c001800717ea070c02b88c90726385420e8be5177500b612680da8003002403c807f185e204c016800300020204077808f07760ef40e8808a811f00240408cad0006001c03c807f185e204c047802d00020394157902d016243ac08c915f08ee190c225930d029a08ca03fc00900f21c24672802d15f200045fa836300fe4fe45dd408f801201e43848ce5005a2be41178251122630ba03cc00900022fd402b88c9005a2be49a08038805b0024001800700ae23240008bf5072628b43578079114230bc01c8431005a185c66384190039000600080431142023a000c00915b630bc5168af9012210d404a8039011e0004321845508ae028c3db89a10d190256004870925963392048c00915b630bc02b88c90082024403f8bbb07221fe41d787b5012e053436286328123002457c8057119228b401c808f0002190c7a58bbb0fba31441b4408f8012015c4648f0f177600e45168041009e322c3a89347029a0234417801d10aa4da474c8ab519590236046845708aa21f2046c9150ff61dbc121407f8fba0024450870915f201fc672403f8c1a001a00cc3a1007d002600c870d028200242614083811a198470f407981ca0362038c361238501a6254800a808b1914005403980d22a4c01c805716ca) (q (ReplayFast.packedGroup 6 0x3c200ac0070086015c001802f023e450c0a6805f02ad001e00a8ddd002a001c00088a1001200b4013854f23061d4c0ba8040805b03cc001805701f600b48f9914304f609d40a68071006a00ec3a481008077000c076805701f604b401387dd0c2e00743aa936926ce3e2c3c3847f0aa6044c0e38c38806b093c74d402d80ae03ec09680032286053402f803a802b001c00a80030002009c016803501fe450c01f80910c0a0fa404080da807f0534013854f025e04e488d824b037e080c0508066806b00b4013800100060b8c9008e27086a0094890872301da03cc2a98439143e244c93d91ce805b015c06c8027000203ec2a78003082a05140478723259610d40124015800e0052012c7530eaa018c3fb40158006015c0008027002a0b8c01a80fb004a126404240258006105401640158106000c02b9143011d00360218057001a0362003c015000e009401ac0f900050096001841500ae010c013838100ee40bc9f4843501a64bb40e1802d0109001e003800300ae010c06c800d0012023c386810c800f001c0128035007e03ca01ac02500920d8c39f8d45000610548a191f327f20534138870d02ca00d4080404981fe00fe06287850e1a0152012c00300ae002485e801d1cf601649b4914310aa126c220814d1f26030a003c00300ae0e0400490bd003a450c8f9814d02d209e4072936909364f3a001c027004a015c0248085007e015c07d8003000d01260278025000600fc02480db01d601fc02d800100d2057c00e8e7b0012025c386816480d305dc3ba8097259610d480f405b8c0a153c7e79367012e00745e792ca809300fc0248039007e3c3c07a8001009e1d5434f8de70291013e012803f0086015c08f80f1005e046c06e860501ea3c3c000809d22360e440df896b003a1f6c0274025807e3c3c02d8057004a036402b81e90305009602d80030086009404f80cb03020272033c1870b1100960f48025025a01d49a3814d00bd0096012806700ae000c02d839103d2010c0a08435075e055c0ad92cb0265019e02b800300b60e440f480430ea6019c03483af02ae056c09987891226173c02a822f24f901a60f4805b0ea6019c012c0030722010c1d7814d004a02e402f4025829a4f3c24d8f4b2452002401284c900a9019e001804301e203fc03a80f30f12244c2e7822f09ed017e32c807b20e9016e0af803f804e02d400180b300ae029c02180b1007e0254052805b00be1c3432a8009019a479443c801d06c602ac085405f80aa48a42c4849b088215342a78009000214041698c4b1381016e01f8027016a015c06b80ad00da04bc02d80690c49016e001803f00ae02b404a80d70166393c38680cc807f02d400180b3008602c4016810b259610d40b2808102821d4c3c485cf08d500b6206802c800f009c02b8043005e03d4318805e8007005400180b50002010c05880270a9e4d9c00e87db0df63d6400440038002001c7878057000600fc0218092807f015c00193470202009c2a7803f26ce1d4c9c0801c80334d1c065400780ce000400c805b029a001c0138fc90a9e1d340048f9f05ba196483a940b0f7a351a02dc057000603dc08087d51f92016c3a68008803300040218ed505ba006404580f08033000478381bf0fba019c04480190d2e240a045cfcb02d9019e013800700ae000c0008f0f00821d3400480750a9e019a03ac03b02e5019e4eb8098807f153c02b861b000500ee082815301d50086013857b0042000401d854f12de251c05090dc804303d42bd8015029a092c10582050d261a4487586610042019c03a403b800200f40a680f1049641f47fb402581e205341d5811f03d2055c0129075279e17fc3dc8611007e126c2698bb50a9e000439f8117007602c201ac7dd004e191c35482d301ce03a4127831f04da1ce45138035011503161c080c50001003602580fb005e023c0948363024a007442a936923ca3a2c3c68a13019e126c22084a5096215f4139875b0baa009c9a581c70019049602580fb011e009c85e932f0001012e35d812b0096043c09280d8821f01dc087845080c71f6c00e404b819e1aec0958027024a03640418077021e018c0258694824b023c0c0802e80bf00042a780cf0c06446c0df9367003a1bec0928008809f001c020804f163e1fe44178aeb0d16115402f40f587020122072c0db1e5e030a036c09502a602b2027c0e5047e074c9b5404980ae010401180270012051c0779313009e033c02489df27b9013e0208007004603d40ae806d001209e4929804f018d057676a84530e524e5a0a3c0070c61049625787451e3a162a01dc03b05fa278c39c85c907c504360c59110811b015c06c406d800e01b40468957001103d6021875100810236013800701221814036800101721c240608041102603fc2a7911b26ce06fc00e876f27022bac417845508ae2fbc092805f86ea017a036c007004e015c0478381001202443028f0f217a027c029ce990039008e00387410045013e027827924a603d4080400f813a00bc09d9252800f001c76a82dd021a1d4c5304007803e020407787f50ea64c4c58f88a10082009c00384550012003c34d87190086092c2b4896302ba051c26a85c5289a017c046842503524ce403690c921a23e5432080f6800f007c48a82dd001e015c00188a1001205ac029842d0f7a) (ReplayFast.packedGroup 5 0x450c0a8814f23e60e4c03990bd023a00743e8801b025e009a00dc7a923e2006a011c46327f210d478680c6802f023402b80030305003e321800e800b001400180570306000400b869b00121a7c01c40178006005c03c8027025e047484880c7004602b45f28564802f005c3d38601075e000c0a9807e802f000c00b815300fe42440ac8023012a050c00e87030df6011400480310c41008e22983a1000223dc01b801c802f000c31186430046005c03f402380ae000400293470046052c08c8453000e007c0128e8b0121008e3118643002f0484007cec9000d001602b800301b2025c0158e55000a00ac014805701b218048488f0f0195001602b800301b204cc8a1810a8007001c009800f00060f040f4805701de005c06b810b004617dc21a8005156e1ef41c783ad217a09c4030400581c6002400e91e504e20012011c057015a02cc1b180a301ae15ec965891304260084066800b8df61c3400e8a1322220444005813c8043084c1d983130632055419f81030152110c443881a802f01043a0874f0e960004006800907264d0406180170075003600688130011005e00487030122431400e401380460102007c0430006001c08f829312c5000e00784150005003e01680210086001c0098109013a005c00482ed0756003a00bc09d0212001c07180510181004e003802d0042004c01580c705da030c1b1910f1e960b7409a80df0011004e0108007005a004c0178017017500be0108013019601f4009802d004200bc000870d008e09c4169849b007d011e01091f3005900fe013813f27b900be01f80bb0dd600747aa8162802700840168047004e180c0098035005e3dbc4b5801d0df6002434d9091012100ee018937a805f027c171802f221500d600f8006805f0c24375803900c9004e3018021000e15ec0f48001005e049c01a82dd24023f640df8219087200ec01f809f06c609dc18a91111d16041c05485b3002500fe00b800680774e4c885814d18ae027a01ac00723e609c4511809f01c20192017c00700021d0421b9253221e4d1c03892cb009a0b747b493fd00a500b60108043021602c4057802d075607a401780b3006a000492980cd0df6404400e40358166001c3a0803500ba058a01ac0b3015e028c00e8e7b00121c342318e8b0f1a10ec21e875b02fa04f4234402f933a001a016c00706ba0d8c0598a1d06410086010802d00ae035a016c0210007010401180028043015c06c80d3086e4bb40df910f05ba00840038b8f26c608bc78f402181b2034c021802f086e4b2c0474015800e010c0208c6d0e9601da003c043000e000c02b802f2286010c00380150042))) (q (ReplayFast.packedGroup 4 0x5604d80108027000c00480011542000c00787bd000e004c0b8816f0066502c870842d002e3d8c22a8014802f183c0b880e9017e03540438cbb00dd0056001800701a203f2007c00700060024005862f0b0e18b460181610936059c001800702e2010c3a0800f1eb61c5a007c98700d5002e32c8002800b001437d8057000e000c00f8043001604c4087400b801202f4003801f000a05dc2d04005a06e001c0018c9700ed000e01a8003000a1e0402b80071026012c00440038006020c0058007002a396408a80ac80170e4c1d780830005001602180071026001c02b8003007a0024020801f0e8204ec00092d31cb200c2001c0350086000c002803d019204dc005800902361c34090400b8086001400180c101ba3dd401e40058016003c05d80170006025c01580051e4e3dd4727849b0e6e0022007c0170756000c0058133000a450c08584bf0031002e001800f0246005c003857b003600d406d83632596244c109801d04f2002c004401da3e6494c010400f800a005c00d81531e4e126c1d98e2f04e20b4c004800f0061006e002801b003a008c1388007016e030c077846312b63a2a011c01d0036005c0018079000a494c06384bf1f06030a00ec01b002e00141ae8363018612fc1e48a1d018d006e001801700f202b40118363000a) (q (ReplayFast.packedGroup 2 0x1400080d10cb2161c0078f550171003600480070e9e000c0b880d10cb2161c0068001001e2a2481f400f905e1964a0587db17de301c07e86b9203d00366d68010800b001c02b8005001a035a005c007003e001c001800f0f660054004800f00061ed4000800b1669003e00186590006003c3dc80070026) (ReplayFast.packedGroup 0 0x23940038003192e010c001800702e21c5c0058003000e05c4004800d0b42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41125 : (runProg 6 (evenMask 217) (s41125,get4 s41125 0) p41125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h110 h111 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R Z7445 u28 28),(R u1 Z3 1)⟩,⟨Z689,(R Z4614 u107 107),Z689,Z689⟩,⟨(R u84 Z1431 84),Z5592,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2086 57),Z6751,(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R Z164 u20 20),Z3547,Z7637,(R Z164 u20 20)⟩,⟨(R Z888 u20 20),(R Z5024 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1669 1),(R Z5722 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2422 u48 48) u63 63),Z6856,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4116,Z7818,(R u7 Z335 7)⟩,⟨Z1072,Z5317,Z1072,Z1072⟩,⟨(R Z1813 u107 107),Z6006,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7002,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R Z515 u12 12),Z4416,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1223,Z5443,Z1223,Z1223⟩,⟨Z1931,Z6446,Z1931,Z1931⟩,⟨Z2878,Z7209,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3376,Z7495,(R u65 Z21 65)⟩,⟨(R u7 Z725 7),Z4702,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5623 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6780,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩⟩,⟨⟨Z247,Z3649,(R Z7692 u28 28),Z247⟩,⟨Z928,Z5198,Z928,Z928⟩,⟨Z1715,Z5774,Z1715,Z1715⟩,⟨(R u57 Z2521 57),Z6884,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4231,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1109,Z5353,Z1109,Z1109⟩,⟨(R (R Z1844 u52 52) u164 164),Z6114,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7048,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z583 76),Z4476,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1274 121),Z5469,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1971 u110 110),(R Z6546 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2941 57),Z7265,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3424,Z7548,(R u1 Z37 1)⟩,⟨(R u76 Z790 76),Z4935,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1577 u63 63),Z5661,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2207,Z6806,Z2207,Z2207⟩⟩,⟨⟨Z295,Z3732,Z7723,Z295⟩,⟨(R u84 Z1004 84),Z5237,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1743,(R Z5808 u107 107),Z1743,Z1743⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6907 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z422 65),Z4283,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z5376,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u116 Z1860 116),(R Z6254 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2806 126),Z7101,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z602,Z4531,Z602,Z602⟩,⟨Z1341,Z5511,Z1341,Z1341⟩,⟨(R u71 Z2007 71),(R Z6642 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7325,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R (R Z7594 u28 28) u111 111),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),Z4975,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z5683,Z1614,Z1614⟩,⟨(R u112 (R u76 Z2286 76) 112),Z6831,(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩⟩,⟨⟨(R u71 Z318 71),Z3915,(R (R Z7756 u28 28) u111 111),(R u71 Z318 71)⟩,⟨Z1030,Z5273,Z1030,Z1030⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨(R u116 Z2645 116),(R Z6961 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u76 Z470 76),Z4340,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1191,Z5404,Z1191,Z1191⟩,⟨Z1900,(R Z6362 u28 28),Z1900,Z1900⟩,⟨(R Z2847 u63 63),Z7153,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z646,Z4574,Z646,Z646⟩,⟨Z1386,(R Z5554 u107 107),Z1386,Z1386⟩,⟨Z2057,Z6725,Z2057,Z2057⟩,⟨Z3071,Z7384,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3325,(R (R Z7450 u28 28) u111 111),(R u1 Z7 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4638,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u84 Z1435 84),Z5596,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2100 57),Z6757,(R u57 Z2100 57),(R u57 Z2100 57)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3608,(R Z7648 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨Z897,Z5032,Z897,Z897⟩,⟨(R u65 Z1692 65),Z5745,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2427 u63 63),(R Z6860 u111 111),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4196,(R Z7843 u111 111),(R u7 Z339 7)⟩,⟨Z1076,Z5328,Z1076,Z1076⟩,⟨(R Z1817 u107 107),Z6026,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7016,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u76 Z525 76),Z4429,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1227 84),Z5448,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6478,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7221,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,Z7515,(R u65 Z25 65)⟩,⟨(R u71 Z742 71),Z4714,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1490,Z5639,Z1490,Z1490⟩,⟨Z2171,Z6785,Z2171,Z2171⟩⟩,⟨⟨Z269,Z3665,Z7699,Z269⟩,⟨(R Z942 u20 20),Z5206,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1723,Z5779,Z1723,Z1723⟩,⟨(R u121 Z2538 121),Z6888,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z386,Z4240,Z386,Z386⟩,⟨(R Z1123 u94 94),Z5358,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1848,Z6142,Z1848,Z1848⟩,⟨Z2749,(R Z7072 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z588 76),Z4491,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1280 121),(R Z5477 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1976 u110 110),(R Z6566 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7272,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3430,(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨(R u76 Z796 76),Z4947,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1583 127),Z5667,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2250,Z6810,Z2250,Z2250⟩⟩,⟨⟨(R u7 Z302 7),Z3754,(R Z7741 u28 28),(R u7 Z302 7)⟩,⟨(R u84 Z1008 84),(R Z5249 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1752,(R Z5814 u107 107),Z1752,Z1752⟩,⟨(R u116 Z2602 116),Z6912,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5380,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u116 Z1864 116),Z6290,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2813 126),Z7121,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z618,Z4545,Z618,Z618⟩,⟨Z1361,(R Z5523 u107 107),Z1361,Z1361⟩,⟨(R u71 Z2019 71),Z6686,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z7337,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7605,Z88⟩,⟨(R u65 Z849 65),(R Z4993 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5694,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2310,(R Z6839 u28 28),Z2310,Z2310⟩⟩,⟨⟨(R u71 Z322 71),Z3935,(R Z7762 u28 28),(R u71 Z322 71)⟩,⟨Z1047,(R Z5279 u107 107),Z1047,Z1047⟩,⟨Z1771,Z5958,Z1771,Z1771⟩,⟨Z2651,Z6975,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z478 76),Z4363,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1207 u20 20),Z5409,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1908,Z6382,Z1908,Z1908⟩,⟨(R Z2851 u63 63),Z7159,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z652,Z4581,Z652,Z652⟩,⟨Z1391,Z5562,Z1391,Z1391⟩,⟨(R u112 Z2064 112),Z6731,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7405,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3352,Z7463,(R u1 Z13 1)⟩,⟨(R u7 Z710 7),Z4679,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u76 Z1439 76),Z5609,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2119 121),(R Z6761 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3633,Z7668,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z903 84),Z5044,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),(R Z5755 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R Z6866 u111 111),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4213,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,Z5340,Z1088,Z1088⟩,⟨Z1822,Z6046,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7023,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u76 Z575 76),Z4438,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1239 57),Z5452,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1953,Z6510,Z1953,Z1953⟩,⟨(R u116 Z2911 116),Z7242,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3390,(R Z7525 u28 28),(R u65 Z29 65)⟩,⟨Z761,Z4723,Z761,Z761⟩,⟨(R (R Z1498 u94 94) u125 125),Z5650,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2186,(R Z6790 u111 111),Z2186,Z2186⟩⟩,⟨⟨Z284,Z3690,Z7708,Z284⟩,⟨(R u84 Z948 84),(R Z5213 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1731,(R Z5791 u107 107),Z1731,Z1731⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4248,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1128 u94 94),Z5363,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u116 Z1852 116),(R Z6194 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2761,Z7083,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z592 76),Z4498,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5484,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u7 Z1986 7),Z6606,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z7278,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3446,Z7582,(R u1 Z45 1)⟩,⟨(R u112 Z800 112),Z4954,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1590,(R Z5672 u107 107),Z1590,Z1590⟩,⟨(R (R Z2267 u12 12) u48 48),Z6818,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩⟩,⟨⟨(R u7 Z306 7),Z3821,(R (R Z7745 u28 28) u111 111),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5254,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1757,Z5826,Z1757,Z1757⟩,⟨Z2630,Z6924,Z2630,Z2630⟩⟩,⟨⟨Z457,Z4307,Z457,Z457⟩,⟨(R u71 Z1167 71),(R Z5386 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1883,(R Z6310 u28 28),Z1883,Z1883⟩,⟨Z2821,(R Z7130 u28 28),Z2821,Z2821⟩⟩,⟨⟨Z626,(R Z4554 u107 107),Z626,Z626⟩,⟨Z1370,Z5528,Z1370,Z1370⟩,⟨Z2036,Z6716,Z2036,Z2036⟩,⟨(R u57 Z3032 57),(R Z7356 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3506,(R Z7609 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z5006,Z864,Z864⟩,⟨(R Z1653 u94 94),Z5699,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2339,(R Z6843 u28 28),Z2339,Z2339⟩⟩,⟨⟨(R u71 Z327 71),Z3967,Z7782,(R u71 Z327 71)⟩,⟨Z1054,Z5288,Z1054,Z1054⟩,⟨Z1779,Z5974,Z1779,Z1779⟩,⟨Z2657,Z6986,Z2657,Z2657⟩⟩,⟨⟨(R u76 Z482 76),(R Z4386 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1212,Z5419,Z1212,Z1212⟩,⟨Z1919,Z6406,Z1919,Z1919⟩,⟨(R u127 Z2859 127),(R Z7164 u111 111),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z663,(R Z4598 u107 107),Z663,Z663⟩,⟨(R u84 Z1422 84),Z5575,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 Z2070 112),Z6740,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7417,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,Z7474,(R u1 Z17 1)⟩,⟨(R u7 Z719 7),Z4687,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1464,Z5615,Z1464,Z1464⟩,⟨Z2136,Z6773,Z2136,Z2136⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3642,Z7677,(R u71 (R u65 Z221 65) 71)⟩,⟨Z908,Z5049,Z908,Z908⟩,⟨Z1706,(R Z5759 u107 107),Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z6873,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4218 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5347,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1829,Z6074,Z1829,Z1829⟩,⟨Z2719,Z7042,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z579 76),Z4463,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1265 121),(R Z5464 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1962,Z6530,Z1962,Z1962⟩,⟨(R u116 Z2923 116),(R Z7251 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,Z7540,(R u65 Z33 65)⟩,⟨(R (R Z783 u12 12) u48 48),Z4927,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1555,Z5657,Z1555,Z1555⟩,⟨Z2196,Z6797,Z2196,Z2196⟩⟩,⟨⟨Z290,Z3696,Z7714,Z290⟩,⟨(R u84 Z998 84),Z5220,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1737,(R Z5803 u107 107),Z1737,Z1737⟩,⟨Z2556,Z6896,Z2556,Z2556⟩⟩,⟨⟨(R u1 Z402 1),Z4274,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),Z5369,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u116 Z1856 116),Z6234,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2770 u125 125),Z7090,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z596 76),Z4507,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1337 u94 94),Z5501,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u7 Z1993 7),Z6626,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7301,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,(R Z7590 u28 28),(R u65 Z65 65)⟩,⟨(R u112 Z804 112),Z4960,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u127 Z1597 127),(R Z5677 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6823,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩⟩,⟨⟨(R u7 Z314 7),Z3825,(R (R Z7751 u28 28) u111 111),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5268 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1761,Z5854,Z1761,Z1761⟩,⟨(R (R Z2635 u52 52) u179 179),Z6939,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R Z462 u12 12),Z4328,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1174 71),Z5393,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1895,Z6326,Z1895,Z1895⟩,⟨Z2829,Z7145,Z2829,Z2829⟩⟩,⟨⟨Z632,Z4567,Z632,Z632⟩,⟨Z1377,Z5547,Z1377,Z1377⟩,⟨(R Z2052 u48 48),Z6720,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3048 121),Z7371,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3522,Z7618,(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R Z5012 u107 107),Z882,Z882⟩,⟨(R (R Z1658 u94 94) u128 128),Z5705,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6848,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4103,Z7799,(R u71 Z331 71)⟩,⟨Z1062,Z5308,Z1062,Z1062⟩,⟨Z1789,(R Z5990 u28 28),Z1789,Z1789⟩,⟨(R u116 Z2695 116),(R Z6994 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z486,Z4408,Z486,Z486⟩,⟨(R u84 Z1219 84),Z5431,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1923,Z6426,Z1923,Z1923⟩,⟨(R u127 Z2866 127),Z7194,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4608 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1427,Z5587,Z1427,Z1427⟩,⟨(R u112 Z2074 112),Z6744,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7436,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R Z7446 u28 28),(R u1 Z4 1)⟩,⟨(R Z699 u94 94),(R Z4615 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u76 Z1432 76),Z5593,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2089 57),Z6753,(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3548,(R Z7644 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z891 84),(R Z5026 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),(R Z5723 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u48 48),Z6857,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u7 Z336 7),Z4190,Z7823,(R u7 Z336 7)⟩,⟨Z1073,(R Z5318 u107 107),Z1073,Z1073⟩,⟨Z1814,Z6010,Z1814,Z1814⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7003,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R Z518 u12 12),Z4422,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1224,Z5444,Z1224,Z1224⟩,⟨Z1937,Z6450,Z1937,Z1937⟩,⟨Z2888,Z7210,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3378,Z7504,(R u65 Z22 65)⟩,⟨(R u71 Z733 71),Z4703,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1484,Z5626,Z1484,Z1484⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6782,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩⟩,⟨⟨Z265,Z3651,(R Z7693 u28 28),Z265⟩,⟨Z935,Z5200,Z935,Z935⟩,⟨Z1717,Z5775,Z1717,Z1717⟩,⟨(R u57 Z2522 57),Z6885,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4232,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5354 u107 107),Z1114,Z1114⟩,⟨Z1845,Z6126,Z1845,Z1845⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7058 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4478 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1276 121),Z5471,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1972 u110 110),(R Z6550 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2945 57),Z7267,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3425,Z7552,(R u1 Z38 1)⟩,⟨(R u112 (R u76 Z791 76) 112),Z4941,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R Z1579 u63 63),(R Z5663 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2242,Z6807,Z2242,Z2242⟩⟩,⟨⟨Z296,Z3750,Z7729,Z296⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5245,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1744,(R Z5809 u107 107),Z1744,Z1744⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6909,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z424 65),Z4290,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),Z5377,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u116 Z1861 116),Z6262,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u126 Z2807 126),Z7102,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z609,Z4535,Z609,Z609⟩,⟨Z1355,Z5519,Z1355,Z1355⟩,⟨(R u71 Z2010 71),Z6658,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7326,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R Z7596 u28 28),(R u65 Z70 65)⟩,⟨(R u65 Z843 65),Z4977,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5684,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6832,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩⟩,⟨⟨(R u71 Z319 71),Z3923,(R Z7758 u28 28),(R u71 Z319 71)⟩,⟨Z1032,Z5274,Z1032,Z1032⟩,⟨Z1766,Z5866,Z1766,Z1766⟩,⟨(R u116 Z2646 116),Z6964,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z472,Z4356,Z472,Z472⟩,⟨Z1197,Z5405,Z1197,Z1197⟩,⟨Z1902,Z6370,Z1902,Z1902⟩,⟨Z2848,Z7154,Z2848,Z2848⟩⟩,⟨⟨Z647,Z4575,Z647,Z647⟩,⟨Z1388,(R Z5555 u107 107),Z1388,Z1388⟩,⟨(R u112 Z2058 112),Z6726,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7385 u111 111),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z7454,(R u1 Z9 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4643,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u76 Z1436 76),Z5598,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2102 57),Z6758,(R u57 Z2102 57),(R u57 Z2102 57)⟩⟩,⟨⟨(R u84 Z186 84),Z3609,Z7654,(R u84 Z186 84)⟩,⟨Z899,Z5034,Z899,Z899⟩,⟨(R u65 Z1694 65),Z5748,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2498 112),Z6863,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u7 Z340 7),Z4206,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,Z5334,Z1077,Z1077⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7017,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R Z545 u107 107),Z4430,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1228,Z5449,Z1228,Z1228⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6494 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2903 u52 52) u64 64) u184 184),Z7222,(R (R (R Z2903 u52 52) u64 64) u184 184),(R (R (R Z2903 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,Z7516,(R u65 Z26 65)⟩,⟨(R u71 Z745 71),Z4715,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5641,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2177,Z6786,Z2177,Z2177⟩⟩,⟨⟨Z270,Z3666,Z7705,Z270⟩,⟨Z943,Z5210,Z943,Z943⟩,⟨Z1724,Z5781,Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6889,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z387,Z4243,Z387,Z387⟩,⟨(R Z1124 u94 94),Z5359,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1849,Z6146,Z1849,Z1849⟩,⟨Z2755,Z7075,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z589 76),Z4492,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1288,(R Z5478 u107 107),Z1288,Z1288⟩,⟨Z1977,Z6570,Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z7273,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3441,Z7572,(R u1 Z42 1)⟩,⟨(R u112 (R u76 Z797 76) 112),Z4948,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u127 Z1586 127),Z5668,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2256,Z6811,Z2256,Z2256⟩⟩,⟨⟨(R u7 Z303 7),Z3756,(R Z7742 u28 28),(R u7 Z303 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5250,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1753,Z5823,Z1753,Z1753⟩,⟨Z2611,Z6917,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z431 65),Z4304,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z5382 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1866,Z6294,Z1866,Z1866⟩,⟨(R u126 Z2815 126),Z7122,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z620,Z4546,Z620,Z620⟩,⟨(R (R Z1363 u28 28) u155 155),Z5524,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u71 Z2022 71),Z6698,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z7346,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,Z7606,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z4996,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z5695,Z1637,Z1637⟩,⟨Z2313,(R Z6840 u28 28),Z2313,Z2313⟩⟩,⟨⟨(R u71 Z324 71),(R Z3938 u107 107),Z7770,(R u71 Z324 71)⟩,⟨Z1049,(R Z5282 u107 107),Z1049,Z1049⟩,⟨Z1773,Z5962,Z1773,Z1773⟩,⟨Z2652,Z6976,Z2652,Z2652⟩⟩,⟨⟨(R u76 Z479 76),Z4364,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1208 u20 20),Z5410,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1909,Z6386,Z1909,Z1909⟩,⟨(R u127 Z2853 127),(R Z7160 u111 111),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z653,Z4582,Z653,Z653⟩,⟨Z1392,Z5564,Z1392,Z1392⟩,⟨(R u112 Z2067 112),Z6735,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z3117 116),(R Z7413 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3353,(R Z7465 u111 111),(R u1 Z14 1)⟩,⟨(R u7 Z713 7),Z4683,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5611,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2126 121),(R Z6769 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3635,Z7669,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z904 84),Z5045,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),(R Z5756 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),Z6869,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4214,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5342,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1823,Z6050,Z1823,Z1823⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7038,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u76 Z576 76),Z4447,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1242 57),Z5454,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1954,Z6514,Z1954,Z1954⟩,⟨Z2914,Z7243,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R Z7526 u28 28),(R u65 Z30 65)⟩,⟨(R Z779 u12 12),Z4724,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1499 u125 125),Z5653,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2187 u110 110),Z6793,(R Z2187 u110 110),(R Z2187 u110 110)⟩⟩,⟨⟨Z287,Z3691,(R Z7709 u111 111),Z287⟩,⟨(R u84 Z952 84),Z5214,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1734,(R Z5793 u107 107),Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4266,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1129,(R Z5364 u107 107),Z1129,Z1129⟩,⟨Z1853,Z6202,Z1853,Z1853⟩,⟨(R Z2766 u125 125),Z7084,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z593 76),Z4499,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5486,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u7 Z1987 7),Z6610,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7283,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3447,Z7583,(R u65 Z62 65)⟩,⟨(R u76 Z801 76),Z4955,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u127 Z1592 127),(R Z5674 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6819 u28 28),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩⟩,⟨⟨(R u7 Z308 7),Z3822,(R Z7748 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z1013 84),Z5255,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1758,Z5830,Z1758,Z1758⟩,⟨Z2632,Z6925,Z2632,Z2632⟩⟩,⟨⟨Z459,Z4308,Z459,Z459⟩,⟨(R u71 Z1169 71),(R Z5387 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1885,Z6314,Z1885,Z1885⟩,⟨Z2825,(R Z7131 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z628,(R Z4555 u107 107),Z628,Z628⟩,⟨Z1372,Z5529,Z1372,Z1372⟩,⟨Z2042,Z6717,Z2042,Z2042⟩,⟨(R u57 Z3033 57),(R Z7357 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,Z7612,(R u71 (R u65 Z115 65) 71)⟩,⟨Z871,Z5007,Z871,Z871⟩,⟨(R (R Z1654 u94 94) u128 128),Z5700,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6844 u28 28),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4064,(R Z7784 u111 111),(R u71 Z328 71)⟩,⟨Z1056,Z5290,Z1056,Z1056⟩,⟨Z1782,Z5978,Z1782,Z1782⟩,⟨Z2658,Z6987,Z2658,Z2658⟩⟩,⟨⟨Z483,(R Z4388 u107 107),Z483,Z483⟩,⟨(R u84 Z1213 84),Z5421,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1920,(R Z6410 u28 28),Z1920,Z1920⟩,⟨(R u127 Z2860 127),(R Z7167 u111 111),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4600 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1423 76),Z5579,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u112 Z2071 112),Z6741,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u127 Z3255 127),Z7427,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R Z7476 u111 111),(R u1 Z18 1)⟩,⟨(R u7 Z720 7),Z4688,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5617 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2140,Z6774,Z2140,Z2140⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3644,(R Z7689 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z909,Z5052,Z909,Z909⟩,⟨Z1712,Z5762,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z6874,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4220 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1103,Z5348,Z1103,Z1103⟩,⟨Z1831,Z6078,Z1831,Z1831⟩,⟨Z2731,Z7045,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z580 76),Z4464,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1268 121),Z5465,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1963,(R Z6534 u28 28),Z1963,Z1963⟩,⟨(R Z2928 u128 128),(R Z7252 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,Z7541,(R u65 Z34 65)⟩,⟨(R (R Z784 u12 12) u48 48),Z4931,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1558,Z5658,Z1558,Z1558⟩,⟨Z2198,Z6798,Z2198,Z2198⟩⟩,⟨⟨Z292,Z3725,Z7718,Z292⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5223,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1738,(R Z5804 u107 107),Z1738,Z1738⟩,⟨Z2560,Z6897,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),Z4275,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z5371,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1857,Z6238,Z1857,Z1857⟩,⟨(R Z2771 u125 125),Z7096,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z597 76),Z4508,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1338,Z5504,Z1338,Z1338⟩,⟨(R u7 Z1995 7),Z6630,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z7313,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3471,(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨Z811,Z4961,Z811,Z811⟩,⟨(R u127 Z1598 127),(R Z5678 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u76 Z2283 76),Z6824,(R u76 Z2283 76),(R u76 Z2283 76)⟩⟩,⟨⟨(R u7 Z315 7),Z3854,(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),Z5269,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1762,Z5855,Z1762,Z1762⟩,⟨(R u116 Z2640 116),Z6940,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R Z464 u12 12),Z4332,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1175 71),Z5394,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1897,Z6346,Z1897,Z1897⟩,⟨Z2831,Z7146,Z2831,Z2831⟩⟩,⟨⟨Z635,Z4568,Z635,Z635⟩,⟨Z1378,Z5548,Z1378,Z1378⟩,⟨Z2053,(R Z6721 u28 28),Z2053,Z2053⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7377,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3524,Z7619,Z141⟩,⟨Z884,Z5015,Z884,Z884⟩,⟨Z1659,(R Z5708 u107 107),Z1659,Z1659⟩,⟨(R (R Z2347 u111 111) u125 125),Z6849,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4113,(R Z7800 u111 111),(R u71 Z332 71)⟩,⟨Z1064,Z5310,Z1064,Z1064⟩,⟨Z1790,Z5994,Z1790,Z1790⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6995 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z491,Z4413,Z491,Z491⟩,⟨(R u84 Z1220 84),Z5433,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1924,Z6430,Z1924,Z1924⟩,⟨(R u127 Z2868 127),Z7195,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z679,(R Z4610 u107 107),Z679,Z679⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5588,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u112 Z2076 112),(R Z6745 u111 111),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7437,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R Z7447 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4616 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1433,Z5594,Z1433,Z1433⟩,⟨(R u57 Z2095 57),(R Z6754 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3550,(R Z7645 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z892 84),(R Z5027 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1680 u161 161),Z5730,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6858,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4191,(R Z7824 u111 111),(R u7 Z337 7)⟩,⟨Z1074,Z5322,Z1074,Z1074⟩,⟨(R Z1815 u107 107),Z6014,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2703 116),Z7009,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z519,Z4423,Z519,Z519⟩,⟨(R u84 Z1225 84),(R Z5445 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6454 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7217 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3380,Z7505,(R u65 Z23 65)⟩,⟨(R u71 Z736 71),Z4704,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1485,Z5630,Z1485,Z1485⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6783 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩⟩,⟨⟨Z267,Z3661,(R (R Z7694 u28 28) u111 111),Z267⟩,⟨(R Z938 u20 20),Z5203,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1718,Z5776,Z1718,Z1718⟩,⟨(R u57 Z2524 57),Z6886,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4236,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1118,Z5355,Z1118,Z1118⟩,⟨Z1846,(R Z6130 u28 28),Z1846,Z1846⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7061,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4479 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1277 121),(R Z5475 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1974 u110 110),(R Z6554 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2946 57),Z7268,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3427,Z7553,(R u1 Z39 1)⟩,⟨(R u112 Z794 112),Z4942,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1581,Z5664,Z1581,Z1581⟩,⟨Z2244,(R Z6808 u28 28),Z2244,Z2244⟩⟩,⟨⟨Z297,Z3752,(R Z7734 u28 28),Z297⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5247,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1746,(R Z5811 u107 107),Z1746,Z1746⟩,⟨(R u116 Z2598 116),Z6910,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4291,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z5378,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1862,Z6266,Z1862,Z1862⟩,⟨(R u126 Z2809 126),Z7107,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z611,Z4539,Z611,Z611⟩,⟨Z1358,Z5521,Z1358,Z1358⟩,⟨(R u71 Z2013 71),(R Z6662 u111 111),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7332,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7598,(R u65 Z71 65)⟩,⟨(R u65 Z845 65),Z4989,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5685,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u76 Z2288 76),Z6833,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨(R u71 Z320 71),Z3927,(R Z7759 u28 28),(R u71 Z320 71)⟩,⟨Z1044,Z5275,Z1044,Z1044⟩,⟨Z1768,Z5869,Z1768,Z1768⟩,⟨(R u116 Z2647 116),Z6965,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z476,Z4361,Z476,Z476⟩,⟨(R Z1203 u20 20),Z5406,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1903,Z6374,Z1903,Z1903⟩,⟨(R Z2849 u63 63),(R Z7155 u111 111),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z649,Z4577,Z649,Z649⟩,⟨Z1389,(R Z5556 u107 107),Z1389,Z1389⟩,⟨Z2059,Z6727,Z2059,Z2059⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7387,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3328,Z7455,(R u1 Z11 1)⟩,⟨Z705,Z4644,Z705,Z705⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5606,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2115 121),Z6759,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3613,Z7661,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z901 84),Z5042,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),Z5750,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),Z6864,(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4208,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,Z5336,Z1079,Z1079⟩,⟨Z1819,Z6038,Z1819,Z1819⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7018,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4434 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1232,Z5450,Z1232,Z1232⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6502,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7232,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3386,Z7517,(R u65 Z27 65)⟩,⟨(R u71 Z748 71),Z4716,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5645,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2183 u110 110),Z6787,(R Z2183 u110 110),(R Z2183 u110 110)⟩⟩,⟨⟨Z271,Z3670,Z7706,Z271⟩,⟨(R u84 Z945 84),Z5211,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1726,Z5784,Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6890,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4246,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),Z5360,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u116 Z1850 116),Z6178,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2757,Z7076,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z590 76),Z4494,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5479 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u7 Z1981 7),Z6574,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z7274,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3443,(R Z7578 u28 28),(R u1 Z43 1)⟩,⟨Z798,Z4950,Z798,Z798⟩,⟨(R u127 Z1588 127),Z5669,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6812,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩⟩,⟨⟨(R u7 Z304 7),Z3757,(R Z7743 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1010 84),Z5252,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1755,Z5824,Z1755,Z1755⟩,⟨Z2613,Z6920,Z2613,Z2613⟩⟩,⟨⟨Z440,Z4305,Z440,Z440⟩,⟨(R u71 Z1163 71),(R Z5384 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1871,Z6298,Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z7123,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z621,Z4548,Z621,Z621⟩,⟨(R (R Z1364 u28 28) u155 155),Z5526,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2024 u111 111),Z6713,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3021 57),Z7347,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3503,Z7607,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),Z5000,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,Z5696,Z1638,Z1638⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6841 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3939 u107 107),Z7776,(R u71 Z325 71)⟩,⟨Z1051,(R Z5283 u107 107),Z1051,Z1051⟩,⟨Z1776,Z5966,Z1776,Z1776⟩,⟨Z2655,(R Z6982 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u76 Z480 76),Z4376,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1209 84),Z5413,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1911,(R Z6390 u111 111),Z1911,Z1911⟩,⟨Z2855,Z7162,Z2855,Z2855⟩⟩,⟨⟨Z654,Z4583,Z654,Z654⟩,⟨Z1393,Z5572,Z1393,Z1393⟩,⟨Z2068,Z6737,Z2068,Z2068⟩,⟨(R Z3120 u128 128),Z7415,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3355,Z7468,(R u1 Z15 1)⟩,⟨(R u7 Z714 7),Z4684,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1447,Z5612,Z1447,Z1447⟩,⟨(R u121 Z2128 121),Z6771,(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3637,Z7673,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z905 84),Z5047,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),(R Z5757 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6870,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4215,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5343 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1825,(R Z6062 u28 28),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7039,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u76 Z577 76),Z4450,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1245 57),Z5458,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1957,Z6518,Z1957,Z1957⟩,⟨(R u116 Z2916 116),(R Z7249 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z7532,(R u65 Z31 65)⟩,⟨(R (R Z780 u12 12) u48 48),Z4922,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1553,(R Z5654 u107 107),Z1553,Z1553⟩,⟨(R Z2188 u110 110),Z6794,(R Z2188 u110 110),(R Z2188 u110 110)⟩⟩,⟨⟨Z288,Z3692,Z7712,Z288⟩,⟨Z958,Z5216,Z958,Z958⟩,⟨Z1735,(R Z5794 u107 107),Z1735,Z1735⟩,⟨(R u121 Z2550 121),Z6894,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4267,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),Z5367,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1854 116),Z6206,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2767 u125 125),Z7088,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z594 76),Z4502,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1328,Z5494,Z1328,Z1328⟩,⟨(R u7 Z1990 7),Z6614,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z7297 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3449,(R Z7588 u28 28),(R u65 Z63 65)⟩,⟨(R u112 (R u76 Z802 76) 112),Z4956,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨(R u127 Z1594 127),(R Z5675 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u112 Z2279 112),Z6821,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R u7 Z309 7),Z3823,(R Z7749 u28 28),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5256,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1759,Z5833,Z1759,Z1759⟩,⟨Z2633,Z6926,Z2633,Z2633⟩⟩,⟨⟨Z460,Z4316,Z460,Z460⟩,⟨(R u71 Z1171 71),(R Z5388 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1893,Z6318,Z1893,Z1893⟩,⟨Z2826,(R Z7132 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z629,(R Z4556 u107 107),Z629,Z629⟩,⟨Z1373,Z5530,Z1373,Z1373⟩,⟨Z2046,Z6718,Z2046,Z2046⟩,⟨(R u57 Z3034 57),Z7364,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,Z7613,(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,Z5008,Z873,Z873⟩,⟨(R (R Z1655 u94 94) u128 128),Z5702,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z6845 u28 28) u111 111),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4086 u107 107),Z7797,(R u71 Z329 71)⟩,⟨Z1058,Z5301,Z1058,Z1058⟩,⟨Z1787,Z5982,Z1787,Z1787⟩,⟨Z2659,(R Z6992 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z484,Z4399,Z484,Z484⟩,⟨(R u84 Z1215 84),(R Z5422 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1921,Z6418,Z1921,Z1921⟩,⟨(R u127 Z2862 127),Z7181,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4603 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1424,Z5582,Z1424,Z1424⟩,⟨Z2072,Z6742,Z2072,Z2072⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7428,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R Z7491 u28 28),(R u65 Z19 65)⟩,⟨(R u7 Z722 7),Z4695,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5619 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2145,Z6775,Z2145,Z2145⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3645,(R Z7690 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z910,Z5054,Z910,Z910⟩,⟨Z1713,Z5764,Z1713,Z1713⟩,⟨(R u57 Z2515 57),(R Z6875 u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4222,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z5350,Z1105,Z1105⟩,⟨Z1833,Z6086,Z1833,Z1833⟩,⟨Z2735,Z7046,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z581 76),Z4470,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1270 121),Z5467,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1966,(R Z6538 u28 28),Z1966,Z1966⟩,⟨(R u57 Z2939 57),(R (R Z7254 u28 28) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z7546,Z35⟩,⟨(R u76 Z785 76),Z4932,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1559,Z5659,Z1559,Z1559⟩,⟨Z2200,Z6799,Z2200,Z2200⟩⟩,⟨⟨Z293,Z3727,Z7719,Z293⟩,⟨(R u84 Z1001 84),Z5233,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1739,(R Z5805 u107 107),Z1739,Z1739⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6898 u111 111),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4279 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R Z5373 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u116 Z1858 116),Z6242,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 Z2800 126),(R Z7097 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4514,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1339 u94 94),Z5506,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u7 Z1996 7),Z6634,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7314,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,(R Z7592 u28 28),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),Z4962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1600,Z5681,Z1600,Z1600⟩,⟨(R u76 Z2284 76),(R Z6829 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨(R u7 Z316 7),Z3866,(R Z7754 u28 28),(R u7 Z316 7)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨Z1763,Z5858,Z1763,Z1763⟩,⟨(R u116 Z2642 116),Z6952,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4334 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1182,Z5395,Z1182,Z1182⟩,⟨Z1898,Z6350,Z1898,Z1898⟩,⟨Z2832,(R Z7149 u111 111),Z2832,Z2832⟩⟩,⟨⟨Z641,Z4571,Z641,Z641⟩,⟨Z1379,Z5549,Z1379,Z1379⟩,⟨(R Z2054 u48 48),Z6723,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7378,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3545,Z7623,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z885 u20 20),Z5019,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z6850,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z333 71),Z4114,Z7808,(R u71 Z333 71)⟩,⟨Z1067,Z5313,Z1067,Z1067⟩,⟨Z1791,Z5998,Z1791,Z1791⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6996 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z493,Z4414,Z493,Z493⟩,⟨(R u84 Z1221 84),(R Z5434 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1925,Z6434,Z1925,Z1925⟩,⟨(R u127 Z2869 127),Z7196,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z680,(R Z4612 u107 107),Z680,Z680⟩,⟨(R u84 Z1429 84),(R Z5589 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2079,Z6749,Z2079,Z2079⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7438,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,(R Z7448 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z702 u94 94) u110 110),Z4631,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5595,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2097 57),Z6756,(R u57 Z2097 57),(R u57 Z2097 57)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3606,(R Z7646 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z894 84),Z5030,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6859,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4194,(R Z7827 u111 111),(R u7 Z338 7)⟩,⟨Z1075,Z5325,Z1075,Z1075⟩,⟨(R Z1816 u107 107),(R Z6018 u111 111),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2704 116),Z7010,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u76 Z522 76),Z4427,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1226 84),Z5446,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1946 u46 46) u166 166),Z6462,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7220,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3382,Z7506,(R u65 Z24 65)⟩,⟨(R u71 Z739 71),Z4711,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1487,Z5638,Z1487,Z1487⟩,⟨Z2164,Z6784,Z2164,Z2164⟩⟩,⟨⟨Z268,Z3663,Z7698,Z268⟩,⟨(R Z940 u20 20),Z5204,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1720,Z5777,Z1720,Z1720⟩,⟨(R u121 Z2535 121),Z6887,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4239,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1121,Z5357,Z1121,Z1121⟩,⟨(R u116 Z1847 116),Z6138,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2748,Z7062,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z587 76),Z4490,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1279 121),(R Z5476 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1975 u110 110),(R (R Z6558 u28 28) u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),(R Z7269 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3428,(R Z7554 u111 111),(R u1 Z40 1)⟩,⟨(R u76 Z795 76),Z4946,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1582,Z5666,Z1582,Z1582⟩,⟨Z2245,Z6809,Z2245,Z2245⟩⟩,⟨⟨Z298,Z3753,(R Z7735 u28 28),Z298⟩,⟨(R u84 Z1007 84),Z5248,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1749,(R Z5812 u107 107),Z1749,Z1749⟩,⟨(R u116 Z2599 116),Z6911,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4299,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z5379,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u116 Z1863 116),Z6270,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2812 126),Z7112,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z615,Z4543,Z615,Z615⟩,⟨Z1359,Z5522,Z1359,Z1359⟩,⟨(R u71 Z2016 71),Z6674,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7333 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3498,Z7599,Z87⟩,⟨(R u65 Z847 65),Z4992,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5693,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2295,Z6834,Z2295,Z2295⟩⟩,⟨⟨(R u71 Z321 71),Z3931,(R (R Z7760 u28 28) u111 111),(R u71 Z321 71)⟩,⟨Z1046,(R Z5277 u107 107),Z1046,Z1046⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u116 Z2649 116),(R Z6972 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u76 Z477 76),Z4362,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1205 u20 20),Z5408,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1905,Z6378,Z1905,Z1905⟩,⟨(R Z2850 u63 63),Z7158,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z651,Z4578,Z651,Z651⟩,⟨Z1390,(R Z5557 u107 107),Z1390,Z1390⟩,⟨(R u112 Z2061 112),(R Z6728 u111 111),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7404,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7461,(R u1 Z12 1)⟩,⟨(R u7 Z707 7),Z4675,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1438 84),(R Z5608 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2117 121),Z6760,(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨Z194,Z3632,Z7667,Z194⟩,⟨(R u84 Z902 84),Z5043,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),(R Z5753 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z6865,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u7 Z342 7),Z4211,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,Z5338,Z1082,Z1082⟩,⟨Z1820,Z6042,Z1820,Z1820⟩,⟨(R u116 Z2709 116),(R Z7019 u111 111),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4436 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1235,Z5451,Z1235,Z1235⟩,⟨Z1951,Z6506,Z1951,Z1951⟩,⟨(R u116 Z2910 116),Z7241,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3388,(R Z7524 u28 28),(R u65 Z28 65)⟩,⟨Z758,Z4722,Z758,Z758⟩,⟨(R (R Z1497 u94 94) u125 125),Z5648,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2185 u110 110),Z6788,(R Z2185 u110 110),(R Z2185 u110 110)⟩⟩,⟨⟨Z272,Z3689,Z7707,Z272⟩,⟨(R u84 Z947 84),Z5212,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1729,Z5786,Z1729,Z1729⟩,⟨(R u121 Z2544 121),(R Z6891 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),Z5361,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1851,Z6190,Z1851,Z1851⟩,⟨Z2758,Z7082,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z591 76),Z4495,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5482,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u7 Z1984 7),Z6602,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R Z7275 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3445,Z7581,(R u1 Z44 1)⟩,⟨(R u112 Z799 112),Z4952,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u127 Z1589 127),Z5670,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2266 u12 12),Z6813,(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨(R u7 Z305 7),Z3818,(R Z7744 u28 28),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5253,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1756,Z5825,Z1756,Z1756⟩,⟨Z2629,(R Z6922 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z446,Z4306,Z446,Z446⟩,⟨(R u71 Z1165 71),(R Z5385 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1879,Z6306,Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R Z7129 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z625,(R Z4553 u107 107),Z625,Z625⟩,⟨Z1368,Z5527,Z1368,Z1368⟩,⟨Z2030,Z6714,Z2030,Z2030⟩,⟨(R u57 Z3022 57),(R Z7355 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,Z7608,(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,Z5002,Z859,Z859⟩,⟨Z1640,Z5698,Z1640,Z1640⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6842 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 Z326 71),Z3955,Z7777,(R u71 Z326 71)⟩,⟨Z1053,Z5287,Z1053,Z1053⟩,⟨Z1777,Z5970,Z1777,Z1777⟩,⟨Z2656,Z6985,Z2656,Z2656⟩⟩,⟨⟨(R u76 Z481 76),Z4379,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1210,Z5415,Z1210,Z1210⟩,⟨Z1914,Z6398,Z1914,Z1914⟩,⟨(R u127 Z2856 127),Z7163,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z657,Z4584,Z657,Z657⟩,⟨Z1421,Z5574,Z1421,Z1421⟩,⟨Z2069,(R Z6738 u28 28),Z2069,Z2069⟩,⟨(R u126 Z3204 126),Z7416,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,Z7469,(R u1 Z16 1)⟩,⟨(R u7 Z716 7),Z4686,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,Z5613,Z1461,Z1461⟩,⟨(R Z2131 u107 107),Z6772,(R Z2131 u107 107),(R Z2131 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3641,(R Z7675 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z906 84),Z5048,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),(R Z5758 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z6871 u111 111),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z362 71),Z4216,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5344,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1827,Z6070,Z1827,Z1827⟩,⟨(R u116 Z2713 116),Z7040,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u76 Z578 76),Z4462,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1248 57),Z5462,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1960,(R Z6522 u111 111),Z1960,Z1960⟩,⟨Z2920,(R Z7250 u28 28),Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z7533,(R u65 Z32 65)⟩,⟨(R Z782 u48 48),Z4926,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1554,Z5655,Z1554,Z1554⟩,⟨Z2194,Z6795,Z2194,Z2194⟩⟩,⟨⟨Z289,Z3694,Z7713,Z289⟩,⟨Z969,Z5218,Z969,Z969⟩,⟨Z1736,(R Z5802 u107 107),Z1736,Z1736⟩,⟨(R u121 Z2551 121),Z6895,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4271,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1135 7),Z5368,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1855,Z6218,Z1855,Z1855⟩,⟨(R Z2769 u125 125),Z7089,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z595 76),Z4506,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1336 u94 94),Z5497,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6618 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7300,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R Z7589 u28 28),(R u65 Z64 65)⟩,⟨(R u112 (R u76 Z803 76) 112),(R Z4957 u107 107),(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨(R u127 Z1595 127),(R Z5676 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u112 Z2280 112),Z6822,(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨(R u7 Z312 7),Z3824,(R Z7750 u28 28),(R u7 Z312 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5266,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1760,Z5835,Z1760,Z1760⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6936 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R Z461 u12 12),Z4322,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1172 71),Z5391,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1894,Z6322,Z1894,Z1894⟩,⟨Z2828,Z7139,Z2828,Z2828⟩⟩,⟨⟨Z631,Z4566,Z631,Z631⟩,⟨Z1375,Z5540,Z1375,Z1375⟩,⟨Z2049,Z6719,Z2049,Z2049⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7370,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,Z7614,(R u71 (R u65 Z126 65) 71)⟩,⟨Z881,Z5010,Z881,Z881⟩,⟨(R (R Z1656 u94 94) u128 128),Z5703,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6847 u28 28),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4098,Z7798,(R u71 Z330 71)⟩,⟨Z1060,Z5305,Z1060,Z1060⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨Z2665,(R Z6993 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z485,Z4403,Z485,Z485⟩,⟨Z1217,Z5429,Z1217,Z1217⟩,⟨Z1922,Z6422,Z1922,Z1922⟩,⟨(R u127 Z2865 127),Z7182,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4604 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),Z5584,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 Z2073 112),Z6743,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7434 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7494,(R u65 Z20 65)⟩,⟨(R u7 Z723 7),Z4699,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5621 u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2151,Z6779,Z2151,Z2151⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3647,(R Z7691 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z915,Z5196,Z915,Z915⟩,⟨Z1714,Z5766,Z1714,Z1714⟩,⟨(R u57 Z2518 57),(R Z6878 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4230,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,Z5352,Z1108,Z1108⟩,⟨Z1836,(R Z6090 u111 111),Z1836,Z1836⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7047,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z582 76),Z4474,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1271 121),Z5468,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1969,(R Z6542 u28 28),Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z7259,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,Z7547,(R u1 Z36 1)⟩,⟨(R u112 Z788 112),Z4933,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1564,Z5660,Z1564,Z1564⟩,⟨Z2204,Z6800,Z2204,Z2204⟩⟩,⟨⟨Z294,Z3729,(R Z7720 u111 111),Z294⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5235,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1740,(R Z5807 u107 107),Z1740,Z1740⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6900,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4280 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),Z5374,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1859,Z6250,Z1859,Z1859⟩,⟨(R u126 Z2803 126),Z7100,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z599,Z4530,Z599,Z599⟩,⟨(R Z1340 u94 94),Z5509,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u7 Z1997 7),Z6638,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7322 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3475,(R Z7593 u28 28),(R u65 Z68 65)⟩,⟨(R u1 Z817 1),Z4964,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z5682,Z1606,Z1606⟩,⟨(R u112 Z2285 112),Z6830,(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R Z7755 u28 28),(R u7 Z317 7)⟩,⟨Z1025,Z5272,Z1025,Z1025⟩,⟨Z1764,Z5860,Z1764,Z1764⟩,⟨(R u116 Z2644 116),Z6953,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4336 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1184,Z5403,Z1184,Z1184⟩,⟨Z1899,Z6358,Z1899,Z1899⟩,⟨Z2838,Z7152,Z2838,Z2838⟩⟩,⟨⟨Z644,Z4572,Z644,Z644⟩,⟨Z1384,(R Z5553 u107 107),Z1384,Z1384⟩,⟨(R Z2055 u48 48),Z6724,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3059 121),Z7383,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3546,Z7636,(R Z163 u12 12)⟩,⟨(R Z887 u20 20),(R Z5023 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5720 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2414,Z6851,Z2414,Z2414⟩⟩,⟨⟨Z334,Z4115,(R Z7812 u111 111),Z334⟩,⟨Z1070,Z5315,Z1070,Z1070⟩,⟨Z1792,Z6002,Z1792,Z1792⟩,⟨(R u116 Z2700 116),(R Z6997 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R Z514 u12 12),Z4415,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1222,Z5441,Z1222,Z1222⟩,⟨Z1928,(R Z6438 u111 111),Z1928,Z1928⟩,⟨Z2874,Z7208,Z2874,Z2874⟩⟩,⟨⟨Z683,(R Z4613 u107 107),Z683,Z683⟩,⟨(R u76 Z1430 76),Z5590,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2083,Z6750,Z2083,Z2083⟩,⟨Z3317,Z7439,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41125 ok41125)
