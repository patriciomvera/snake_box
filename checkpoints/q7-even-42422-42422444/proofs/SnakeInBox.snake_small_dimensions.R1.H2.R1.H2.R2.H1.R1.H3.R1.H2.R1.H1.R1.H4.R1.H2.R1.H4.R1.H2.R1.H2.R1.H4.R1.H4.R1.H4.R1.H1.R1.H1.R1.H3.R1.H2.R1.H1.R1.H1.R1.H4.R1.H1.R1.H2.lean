import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s21864 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822320290746845429784) (lf 155653) (lf 155653)) (node (lf 15637815461) (lf 15436071014) (lf 15637815461) (lf 15637815461)) (lf 1712335) (lf 3227913)) (node (node (lf 1206973497100812292) (lf 14362001436) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466419) (lf 9126969352) (lf 1466419) (lf 1466419)) (lf 66526426882073) (lf 3522875)) (node (node (lf 47832447000599) (lf 7822257256844736544822) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956087) (lf 104464342564896) (lf 69823350956087) (lf 69823350956087)) (lf 15504007363) (lf 864774695634010119)) (node (node (lf 14966579355) (lf 7896161336625625464904) (lf 14966579355) (lf 14966579355)) (lf 15503843529) (lf 2007219) (lf 1117009265149542484))) (node (node (node (lf 1597603) (lf 9150548914451132366872) (lf 1597603) (lf 1597603)) (node (lf 129205167055019) (lf 1103478675124649996) (lf 129205167055019) (lf 129205167055019)) (lf 114912724066449) (lf 3195157)) (node (node (lf 1433739) (lf 100067101884470) (lf 1433739) (lf 1433739)) (node (lf 169328347856916) (lf 6125012663782550487052) (lf 169328347856916) (lf 169328347856916)) (lf 14161633435) (lf 3195211)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (node (lf 860289795624386718) (lf 111061815083046) (lf 860289795624386718) (lf 860289795624386718)) (lf 16577847527) (lf 98967589650443)) (node (node (lf 106113677861009) (lf 136352864600136) (lf 106113677861009) (lf 106113677861009)) (lf 48933166948361) (lf 8523800679) (lf 1138814))) (node (node (node (lf 11074117765) (lf 112162266054684) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 16443015204) (lf 846771849111306380) (lf 846771849111306380)) (lf 14430134467) (lf 3211553)) (node (node (lf 5436219409) (lf 15033794656) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161190) (lf 10737680404) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101321423) (lf 3211615)) (node (node (lf 87971199107208) (lf 123157785346106) (lf 87971199107208) (lf 87971199107208)) (node (lf 1153027620096835744) (lf 114361960628286) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 130857656139946) (lf 112162266054667)) (node (node (lf 11476983971) (lf 126457528434790) (lf 11476983971) (lf 11476983971)) (lf 1044949476249731208) (lf 206716307046488) (lf 819749700382408728))) (node (node (node (lf 10268844169) (lf 112163608395804) (lf 10268844169) (lf 10268844169)) (node (lf 16040468655) (lf 16443375696) (lf 16040468655) (lf 16040468655)) (lf 52232775720983) (lf 3178801)) (node (node (lf 10403111059) (lf 8265042163909842763828) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 107762206408726) (lf 102816351084699) (lf 102816351084699)) (lf 123710025212065) (lf 3408249)) (node (node (lf 2214846491) (lf 9150539929242110165056) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 15972810840) (lf 117111478853827) (lf 117111478853827)) (lf 7449944145) (lf 954868679756480523)) (node (node (lf 10847144907794593103878) (lf 1117009264277127252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912724033677) (lf 1720444884563509310) (lf 810731504266543128)))) (node (node (node (node (lf 548883) (lf 9150485864056349065240) (lf 548883) (lf 548883)) (node (lf 127555161342116) (lf 1117021365884354662) (lf 127555161342116) (lf 127555161342116)) (lf 14966972619) (lf 3178765)) (node (node (lf 918813498284261508) (lf 123153758814236) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 8559964864919107715080) (lf 3959873587) (lf 3959873587)) (lf 66526426865737) (lf 3375425)) (node (node (lf 100615582834835) (lf 105565330604086) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691405495) (lf 7674701306558673305632) (lf 106115691405495) (lf 106115691405495)) (lf 1892455) (lf 11542953995)) (node (node (lf 1318945) (lf 9150539933640156676168) (lf 1318945) (lf 1318945)) (lf 15503909059) (lf 1859795) (lf 14362435670))) (node (node (node (lf 1409359877) (lf 9150593950447406153752) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 1103509461450686476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8265082710607389065360) (lf 3211543)) (node (node (lf 1695919) (lf 105564660023360) (lf 1695919) (lf 1695919)) (node (lf 134153036538034) (lf 91268860657676) (lf 134153036538034) (lf 134153036538034)) (lf 120960373571738) (lf 3260753)) (node (node (lf 18143619768329) (lf 7822284280641524072506) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028256) (lf 127554489745446) (lf 175926223028256) (lf 175926223028256)) (lf 1908841) (lf 13691617419)) (node (node (lf 864779649745617040) (lf 14228750420) (lf 864779649745617040) (lf 864779649745617040)) (lf 57729796874249) (lf 16712130791) (lf 94568200765464))) (node (node (node (lf 73735) (lf 98964502642716) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 1103478676869480486) (lf 3288719399) (lf 3288719399)) (lf 1744981) (lf 3227941)) (node (node (lf 14026940557) (lf 16644407416) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 11811553300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14967038111) (lf 3408225)) (node (node (lf 10404224882845061103626) (lf 12483280954) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624713411) (lf 114362363281476) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 12080734260)) (node (node (lf 8338730055520019054755) (lf 1053959974776651860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13758980291) (lf 136905708437736) (lf 954857689203769368))) (node (node (node (lf 900803498022609028) (lf 116561923440668) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819226791) (lf 16443621486) (lf 12819226791) (lf 12819226791)) (lf 14430134423) (lf 3375413)) (node (node (lf 14161240211) (lf 112162266660916) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 882787996242837526) (lf 846779546229620890) (lf 846779546229620890)) (lf 123709890896033) (lf 3539321)) (node (node (lf 2080595991) (lf 123158187999296) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 936853182003937342) (lf 117111478853765) (lf 117111478853765)) (lf 860209) (lf 954873077803057159)) (node (node (lf 12282290339) (lf 15705227350) (lf 12282290339) (lf 12282290339)) (lf 936861435992506508) (lf 141303889002688) (lf 819738703521300504)))) (node (node (node (node (lf 1204357) (lf 7896161310237346398232) (lf 1204357) (lf 1204357)) (node (lf 127555161325704) (lf 1103473177297993736) (lf 127555161325704) (lf 127555161325704)) (lf 16040845519) (lf 3293453)) (node (node (lf 385031) (lf 1032220) (lf 385031) (lf 385031)) (node (lf 12148170899) (lf 104462731952136) (lf 12148170899) (lf 12148170899)) (lf 53332287234073) (lf 3522881)) (node (node (lf 118209782161559) (lf 13691699254) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115691372703) (lf 91270471270436) (lf 106115691372703) (lf 106115691372703)) (lf 108203214782563847118798886) (lf 105557411463179)) (node (node (lf 53330676293657) (lf 1053959973971345480) (lf 53330676293657) (lf 53330676293657)) (lf 126458200129730) (lf 2040053) (lf 1117015862219309152))) (node (node (node (lf 2483134469) (lf 136349643374616) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 2007060) (lf 97318390292621) (lf 97318390292621)) (lf 1008921229187940496) (lf 3490073)) (node (node (lf 2214731789) (lf 1671340) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 127552744914956) (lf 34638307581975) (lf 34638307581975)) (lf 1810637) (lf 3490133)) (node (node (lf 48930482233365) (lf 954875283671515194) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691323553) (lf 127554758180906) (lf 106115691323553) (lf 106115691323553)) (lf 8121032777) (lf 123156846174304)) (node (node (lf 8265006124671624741008) (lf 14362968150) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 15638012101) (lf 16577781943) (lf 954846689523630104))) (node (node (node (lf 9739988966106397196292) (lf 12214255644) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 1103509463463952426) (lf 4228243499) (lf 4228243499)) (lf 1531272257522401300) (lf 3227943)) (node (node (lf 11879587985) (lf 6863008549512073887796) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629402) (lf 720916) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332690018337) (lf 3424615)) (node (node (lf 18143888236565) (lf 7896107289032050409536) (lf 18143888236565) (lf 18143888236565)) (node (lf 1728707) (lf 130855037943876) (lf 1728707) (lf 1728707)) (lf 131407411994799) (lf 954863182198259723)) (node (node (lf 12148056227) (lf 9150593983432754987092) (lf 12148056227) (lf 12148056227)) (lf 8634004080183119200394) (lf 2105533) (lf 1116987275789402136))) (node (node (node (lf 352267) (lf 13691240476) (lf 352267) (lf 352267)) (node (lf 1369129474381430800) (lf 1103509465208782916) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 48934106603593) (lf 3506485)) (node (node (lf 46731190542357) (lf 9150539922645040398388) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559221) (lf 91269800181786) (lf 12953559221) (lf 12953559221)) (lf 1153045214564941984) (lf 3359103)) (node (node (lf 6375596055) (lf 136352327729216) (lf 6375596055) (lf 6375596055)) (node (lf 918844288368394372) (lf 1044949469739286608) (lf 918844288368394372) (lf 918844288368394372)) (lf 974931) (lf 123158993305611)) (node (node (lf 1035927981531652258) (lf 126458870415456) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1695823) (lf 3260675) (lf 102264782405656)))) (node (node (node (node (lf 1335435) (lf 9150539907251877609496) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 1103492968507588616) (lf 129204361732267) (lf 129204361732267)) (lf 114912858317001) (lf 3244303)) (node (node (lf 1302673) (lf 128654941454388) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 127552476479496) (lf 12550824099) (lf 12550824099)) (lf 103972048137830297449857048) (lf 3227973)) (node (node (lf 963857191877664914) (lf 123157516910646) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 864796144299327662) (lf 93469628776486) (lf 864796144299327662) (lf 864796144299327662)) (lf 16577798375) (lf 117653515763723)) (node (node (lf 87046201075363972919787536) (lf 9150593976835685220424) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 48933703852101) (lf 8523817079) (lf 1917067))) (node (node (node (lf 4630814725) (lf 116559775957020) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 1103489670912180246) (lf 103915460010125) (lf 103915460010125)) (lf 1745107) (lf 3375389)) (node (node (lf 3288473609) (lf 14228488276) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 765694402843820052) (lf 100617327796375) (lf 100617327796375)) (lf 1826911) (lf 3178841)) (node (node (lf 88520954929289) (lf 7896161328929044070458) (lf 88520954929289) (lf 88520954929289)) (node (lf 869299194305052832) (lf 936845485422542896) (lf 869299194305052832) (lf 869299194305052832)) (lf 16712016073) (lf 819754091852234763)) (node (node (lf 2885984291) (lf 15436709990) (lf 2885984291) (lf 2885984291)) (lf 15638012041) (lf 66528440295513) (lf 1035911484024258584))) (node (node (node (lf 9740205143287027277830) (lf 112163071459356) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449600047) (lf 1103509463866605616) (lf 7449600047) (lf 7449600047)) (lf 134154714497220) (lf 3195179)) (node (node (lf 1204243) (lf 918839889179967540) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 1071961172301299732) (lf 103916399648923) (lf 103916399648923)) (lf 1585320401457315872) (lf 3391859)) (node (node (lf 1279039888305635348) (lf 13691781184) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1459205866317692932) (lf 127557308317776) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 131407076245678) (lf 12482723851)) (node (node (lf 99517413499013) (lf 136353669906516) (lf 99517413499013) (lf 99517413499013)) (lf 121509793849541) (lf 140753864720572) (lf 7896017195049270280216))) (node (node (node (lf 1400971) (lf 1035944469373550620) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 134706147213400) (lf 11879686289) (lf 11879686289)) (lf 66526963769431) (lf 3359035)) (node (node (lf 46732801122309) (lf 126455917625396) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564735) (lf 127553684439066) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 3506559)) (node (node (lf 12819112095) (lf 954875284611039304) (lf 12819112095) (lf 12819112095)) (lf 13893181635) (lf 1666396739890462770) (lf 963886877818667092)) (node (node (lf 11879637129) (lf 1035951068054077536) (lf 11879637129) (lf 11879637129)) (lf 6375989323) (lf 3514795) (lf 8265006119719660945432))))) (node (node (node (node (node (lf 286725) (lf 7896107267041817853976) (lf 286725) (lf 286725)) (node (lf 15637717129) (lf 16644915320) (lf 15637717129) (lf 15637717129)) (lf 14966989007) (lf 3260681)) (node (node (lf 112711552868493) (lf 1117010363385823260) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 1044909887320129544) (lf 3691421747) (lf 3691421747)) (lf 53332287332425) (lf 3244351)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 114359947362336) (lf 69823216705591) (lf 69823216705591)) (lf 15504007331) (lf 954846693215076376)) (node (node (lf 12819095703) (lf 8265096218100487585864) (lf 12819095703) (lf 12819095703)) (lf 15503909065) (lf 2023651) (lf 116556688949259))) (node (node (node (lf 873787397950750852) (lf 963853891597418520) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 129205167022243) (lf 16442818572) (lf 129205167022243) (lf 129205167022243)) (lf 123709085556881) (lf 3227925)) (node (node (lf 1695883) (lf 864793394579767354) (lf 1695883) (lf 1695883)) (node (lf 169328347742228) (lf 84671790792716) (lf 169328347742228) (lf 169328347742228)) (lf 122060556353738) (lf 3244363)) (node (node (lf 18143619768341) (lf 12214845494) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 114360350015526) (lf 1581121) (lf 1581121)) (lf 16040911015) (lf 98967590363188)) (node (node (lf 123705863905425) (lf 13422805064) (lf 123705863905425) (lf 123705863905425)) (lf 57729259970569) (lf 8523800663) (lf 136355146457208))) (node (node (node (lf 13221601413) (lf 12080021532) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580074636) (lf 1103489671851704356) (lf 846773498580074636) (lf 846773498580074636)) (lf 14430134419) (lf 3244321)) (node (node (lf 9731940489) (lf 1117015864433901664) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161174) (lf 11006148628) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101321375) (lf 3277151)) (node (node (lf 10738671752) (lf 126456320278586) (lf 10738671752) (lf 10738671752)) (node (lf 1597507) (lf 12751405118) (lf 1597507) (lf 1597507)) (lf 130857655943338) (lf 963869282075574283)) (node (node (lf 12013854883) (lf 136353133084792) (lf 12013854883) (lf 12013854883)) (lf 1663051) (lf 1153058410315284712) (lf 837764098891923480))) (node (node (node (lf 110511187435657) (lf 954873077803057180) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452199) (lf 2007128) (lf 11745452199) (lf 11745452199)) (lf 12618104422856315822162) (lf 3211569)) (node (node (lf 12013723795) (lf 109963242962996) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221098) (lf 114359276273686) (lf 855787295844221098) (lf 855787295844221098)) (lf 141302345490641) (lf 3424633)) (node (node (lf 2214846487) (lf 954868682575216704) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 127558247841886) (lf 117111747289283) (lf 117111747289283)) (lf 7449944113) (lf 1008911876090232839)) (node (node (lf 10847144912193109417990) (lf 123159664394326) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 121510062301325) (lf 17249018081) (lf 6863008534118911098904)))) (node (node (node (node (lf 548899) (lf 900803496814116888) (lf 548899) (lf 548899)) (node (lf 1044931881714614408) (lf 136355146350712) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 16040714443) (lf 3195149)) (node (node (lf 7527046280383705464964) (lf 15435874332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 87970057289736) (lf 12282405043) (lf 12282405043)) (lf 48933972287513) (lf 3408193)) (node (node (lf 118207768879251) (lf 9150449851752004452406) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115691405487) (lf 855771896036704288) (lf 106115691405487) (lf 106115691405487)) (lf 61029942616103) (lf 11543863324)) (node (node (lf 35736342732825) (lf 954873080621727816) (lf 35736342732825) (lf 35736342732825)) (lf 15503909071) (lf 1859763) (lf 1117010364661170262))) (node (node (node (lf 2483101701) (lf 1008889887871205400) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 134701180551188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 941365585509941392) (lf 3227927)) (node (node (lf 927837191354318986) (lf 954873083708735560) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 134152566751396) (lf 104463000387596) (lf 134152566751396) (lf 134152566751396)) (lf 122059885199514) (lf 3342673)) (node (node (lf 48930482233367) (lf 105565599039546) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047604256) (lf 130853024677926) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 8121032807) (lf 116559775957003)) (node (node (lf 1008894837821472912) (lf 1035944476218802260) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 57730333745161) (lf 16712130775) (lf 810731499300290584))) (node (node (node (lf 188423) (lf 837769590141796380) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 16443031590) (lf 4228259887) (lf 4228259887)) (lf 48933972254741) (lf 3309861)) (node (node (lf 10805715081) (lf 1409150) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 12751192084) (lf 1531963) (lf 1531963)) (lf 1008928926440472734) (lf 3440993)) (node (node (lf 10671579283) (lf 1116994970625966138) (lf 10671579283) (lf 10671579283)) (node (lf 14161584323) (lf 13154058308) (lf 14161584323) (lf 14161584323)) (lf 8523735143) (lf 98964502642699)) (node (node (lf 1351717) (lf 9150548947436481200212) (lf 1351717) (lf 1351717)) (lf 129206375243971) (lf 140754200461544) (lf 963864888458526744))) (node (node (node (lf 1138699) (lf 1671196) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 1103509464806129726) (lf 16040452263) (lf 16040452263)) (lf 14967038103) (lf 3391797)) (node (node (lf 29139004465171) (lf 7896161325630509187124) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559227) (lf 936831191771381782) (lf 12953559227) (lf 12953559227)) (lf 141302345375905) (lf 3187075)) (node (node (lf 4228112411) (lf 1008911878103760960) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8191291221909447508030) (lf 117111747289221) (lf 117111747289221)) (lf 663601) (lf 1008916274136809479)) (node (node (lf 12282355879) (lf 136353804124246) (lf 12282355879) (lf 12282355879)) (lf 990906280989769868) (lf 3162371) (lf 7084387477402337886232)))) (node (node (node (node (lf 1335429) (lf 8265096191712208519192) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1103478674856214536) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 3326221)) (node (node (lf 647199) (lf 128658296324124) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 107761266884616) (lf 12550856883) (lf 12550856883)) (lf 66526963769369) (lf 3547567)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911309487) (lf 107763145932836) (lf 105015911309487) (lf 105015911309487)) (lf 15638257891) (lf 105562444922908)) (node (node (lf 87045020344130017658339344) (lf 9150548940839411433544) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 126458200178888) (lf 2007253) (lf 15435874315))) (node (node (node (lf 4630618117) (lf 10201579544) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 134704133701652) (lf 103915460059277) (lf 103915460059277)) (lf 1728595) (lf 3162395)) (node (node (lf 3288473613) (lf 136353133461624) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 8781505939988143390732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101305045) (lf 3539285)) (node (node (lf 48929945329673) (lf 1008918479200059450) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197744817) (lf 114361021104176) (lf 141300197744817) (lf 141300197744817)) (lf 136904835915977) (lf 1409035)) (node (node (lf 1008911880453030032) (lf 15034056800) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 13490495625) (lf 16577650871) (lf 963853888912588824))) (node (node (node (lf 79791760533807327459983364) (lf 112162668757020) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 16443113520) (lf 7449468971) (lf 7449468971)) (lf 121510330785989) (lf 3260711)) (node (node (lf 14027071633) (lf 100067638165556) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814563866) (lf 14898937876) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 53332689952801) (lf 3285391)) (node (node (lf 18143888236557) (lf 109964048269376) (lf 18143888236557) (lf 18143888236557)) (node (lf 1859779) (lf 114362765934666) (lf 1859779) (lf 1859779)) (lf 131407344877774) (lf 12214255627)) (node (node (lf 12148121765) (lf 1008922873220038740) (lf 12148121765) (lf 12148121765)) (lf 114912724082885) (lf 2007261) (lf 94568201568280))) (node (node (node (lf 614411) (lf 963886874261880860) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 134703731114058) (lf 11879702701) (lf 11879702701)) (lf 66526426882133) (lf 3522869)) (node (node (lf 46732801155093) (lf 954862085505450036) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559213) (lf 104463939911706) (lf 12953559213) (lf 12953559213)) (lf 9445746397716005126304) (lf 3383707)) (node (node (lf 6375858207) (lf 12885934144) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 1071971067906162768) (lf 954873085387358340) (lf 954873085387358340)) (lf 974899) (lf 1671179)) (node (node (lf 11879637157) (lf 15705309280) (lf 11879637157) (lf 11879637157)) (lf 5436465227) (lf 3293443) (lf 837753102030815256)))) (node (node (node (node (lf 1597579) (lf 954846692342661144) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 134699301928968) (lf 102815948431523) (lf 102815948431523)) (lf 123709085573325) (lf 3260687)) (node (node (lf 1433745) (lf 837769597792239670) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 130851011411976) (lf 12550824083) (lf 12550824083)) (lf 14967087307) (lf 3342661)) (node (node (lf 963870386017198226) (lf 8486511180285328752694) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 864796144299327646) (lf 96768163708966) (lf 864796144299327646) (lf 864796144299327646)) (lf 15638257831) (lf 123151744991243)) (node (node (lf 106113677910169) (lf 1008916276150272072) (lf 106113677910169) (lf 106113677910169)) (lf 57729796874309) (lf 8121147495) (lf 16643981323))) (node (node (node (lf 9463472261) (lf 1409052) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580123812) (lf 1103509462121775126) (lf 846773498580123812) (lf 846773498580123812)) (lf 14295916739) (lf 3391773)) (node (node (lf 5435957257) (lf 1117009267364134996) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 10066509844) (lf 105015642742935) (lf 105015642742935)) (lf 69825498701911) (lf 3211609)) (node (node (lf 87971199107208) (lf 116560715481146) (lf 87971199107208) (lf 87971199107208)) (node (lf 1153027620231151792) (lf 1044931877553242160) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 136355080093896) (lf 819754097556504628)) (node (node (lf 2886000675) (lf 1917132) (lf 2886000675) (lf 2886000675)) (lf 114912455598217) (lf 1693419988264484952) (lf 1116976278524887064))) (node (node (node (lf 9731907717) (lf 963875879145439260) (lf 9731907717) (lf 9731907717)) (node (lf 11879702699) (lf 1103512762401538096) (lf 11879702699) (lf 11879702699)) (lf 1098999269653364932) (lf 3244331)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 87970996813846) (lf 105015911276715) (lf 105015911276715)) (lf 1585320401457250336) (lf 3539315)) (node (node (lf 1279039888305635340) (lf 1117004870659801152) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11953868501719538221060) (lf 130855843250256) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 909417) (lf 128655343837242)) (node (node (lf 810742502000967812) (lf 14228111444) (lf 810742502000967812) (lf 810742502000967812)) (lf 112713566560397) (lf 69826438225983) (lf 98966247473176))) (node (node (node (lf 1663115) (lf 1117009263874179100) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1103509466953613406) (lf 106114751766673) (lf 106114751766673)) (lf 53332287348761) (lf 3391803)) (node (node (lf 83417800140907063963435012) (lf 15704948788) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738356244535) (lf 8781505947684724785178) (lf 35738356244535) (lf 35738356244535)) (lf 6913024067) (lf 3539327)) (node (node (lf 14966595743) (lf 13691846728) (lf 14966595743) (lf 14966595743)) (lf 14430052547) (lf 2023669) (lf 1008922874092453972)) (node (node (lf 15637815463) (lf 1117015861346893920) (lf 15637815463) (lf 15637815463)) (lf 7449731147) (lf 3383707) (lf 105563317338136))))) (node (node (node (node (node (lf 155655) (lf 8265042148516679974936) (lf 155655) (lf 155655)) (node (lf 15637815433) (lf 1917054) (lf 15637815433) (lf 15637815433)) (lf 16040730831) (lf 3293449)) (node (node (lf 112711552835717) (lf 15033171996) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 82472499068936) (lf 3959857203) (lf 3959857203)) (lf 66526963769429) (lf 3277119)) (node (node (lf 84023517438318590189256710) (lf 9150422830154240180278) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216672815) (lf 10738139168) (lf 69823216672815) (lf 69823216672815)) (lf 15772442819) (lf 10200743947)) (node (node (lf 14966579351) (lf 116561655005256) (lf 14966579351) (lf 14966579351)) (lf 14430101699) (lf 2023635) (lf 1008923973604081750))) (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 1103489670241091596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 123709085524113) (lf 3326229)) (node (node (lf 1433759) (lf 102266125140026) (lf 1433759) (lf 1433759)) (node (lf 103915996995749) (lf 7010456379322219577356) (lf 103915996995749) (lf 103915996995749)) (lf 122060556353690) (lf 3342667)) (node (node (lf 13745439023113) (lf 1035927978309894198) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 11140792358) (lf 35738356162593) (lf 35738356162593)) (lf 16577781927) (lf 100067101990966)) (node (node (lf 123708011454617) (lf 1117021363871088712) (lf 123708011454617) (lf 123708011454617)) (lf 57730333810761) (lf 8523800631) (lf 15704506379))) (node (node (node (lf 13221798021) (lf 1035926877187244060) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 134701180977188) (lf 1433647) (lf 1433647)) (lf 1728707) (lf 3277089)) (node (node (lf 10805715085) (lf 15436447846) (lf 10805715085) (lf 10805715085)) (node (lf 1107986125593821334) (lf 11140382740) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025162911) (lf 3318163)) (node (node (lf 1269787) (lf 15704997946) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 127556100358206) (lf 5033730115) (lf 5033730115)) (lf 129207784521898) (lf 12080021511)) (node (node (lf 12013887651) (lf 8265105231896812109908) (lf 12013887651) (lf 12013887651)) (lf 1486230763019452426) (lf 1153058410315284712) (lf 864785696656195608))) (node (node (node (lf 13490069641) (lf 13422362652) (lf 13490069641) (lf 13490069641)) (node (lf 12819226795) (lf 16443490398) (lf 12819226795) (lf 12819226795)) (lf 103367511432038939215151126) (lf 3244337)) (node (node (lf 14161207443) (lf 13691682868) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221082) (lf 10067050518) (lf 855787295844221082) (lf 855787295844221082)) (lf 123710025113761) (lf 3449251)) (node (node (lf 4228128799) (lf 117660629778496) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 130857453863016) (lf 117111747322053) (lf 117111747322053)) (lf 7449747505) (lf 1008911876090232843)) (node (node (lf 88859811120685952352403462) (lf 9150593984532266614870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 121509793800333) (lf 17249018049) (lf 7084369463003828371480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918476918358040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554490237064) (lf 1103458883646619656) (lf 127554490237064) (lf 127554490237064)) (lf 1827023) (lf 3244301)) (node (node (lf 918828891648401546) (lf 1916956) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550840499) (lf 8560009900915381501960) (lf 12550840499) (lf 12550840499)) (lf 66526426865689) (lf 3440961)) (node (node (lf 100615985504407) (lf 109963377180726) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115691405471) (lf 8191210140623480274976) (lf 106115691405471) (lf 106115691405471)) (lf 61029808365607) (lf 98959536390155)) (node (node (lf 53328528777241) (lf 8265105225299742343240) (lf 53328528777241) (lf 53328528777241)) (lf 117661570236610) (lf 1728691) (lf 15033171979))) (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 134701314785300) (lf 97318390292645) (lf 97318390292645)) (lf 1008921229322190992) (lf 3277079)) (node (node (lf 1187857) (lf 13423181896) (lf 1187857) (lf 1187857)) (node (lf 134153036538020) (lf 114358605185036) (lf 134153036538020) (lf 134153036538020)) (lf 1843421) (lf 3375445)) (node (node (lf 48929945346057) (lf 9150449853951027707962) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926222913568) (lf 111062083518506) (lf 175926222913568) (lf 175926222913568)) (lf 7047274569) (lf 116559776407636)) (node (node (lf 1008911880453079192) (lf 1117009269511618644) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 12101532535098593320968) (lf 16712130743) (lf 837753097467166744))) (node (node (node (lf 319495) (lf 864791188308672540) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 1103489671985922086) (lf 7449485359) (lf 7449485359)) (lf 1531272257522516036) (lf 3162407)) (node (node (lf 11879456905) (lf 128658296897638) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 13153894420) (lf 34638576050203) (lf 34638576050203)) (lf 1843297) (lf 3490145)) (node (node (lf 12550627475) (lf 918844288031850560) (lf 12550627475) (lf 12550627475)) (node (lf 15235326147) (lf 122058944790596) (lf 15235326147) (lf 15235326147)) (lf 8523735087) (lf 837769590141796363)) (node (node (lf 160531180961796) (lf 963886876946251860) (lf 160531180961796) (lf 160531180961796)) (lf 15772262603) (lf 2105589) (lf 1008900884732313624))) (node (node (node (lf 106507) (lf 126457528238108) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1103496271069052996) (lf 16040583343) (lf 16040583343)) (lf 1108007568553951382) (lf 3424565)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685107381) (lf 87971265249306) (lf 12685107381) (lf 12685107381)) (lf 1153045214564942032) (lf 3219847)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (node (lf 954875284611965122) (lf 999903577189843006) (lf 954875284611965122) (lf 954875284611965122)) (lf 7047094321) (lf 13422911560)) (node (node (lf 15503581351) (lf 14362329174) (lf 15503581351) (lf 15503581351)) (lf 990904631520952460) (lf 3195139) (lf 7822257240352062128152)))) (node (node (node (node (lf 1597573) (lf 116558433779736) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 16442785800) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 6510223433) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 954862088592457780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 114358336749576) (lf 12282388643) (lf 12282388643)) (lf 66526426767385) (lf 3178821)) (node (node (lf 118209782210711) (lf 954863185017077814) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911309471) (lf 114360215797796) (lf 105015911309471) (lf 105015911309471)) (lf 16040927463) (lf 13690437643)) (node (node (lf 87046200935750735069642768) (lf 963880279876485192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 126458200178882) (lf 2007221) (lf 15436177510))) (node (node (node (lf 2483200005) (lf 1035911485635477528) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 16442392596) (lf 97318390243469) (lf 97318390243469)) (lf 5839167571) (lf 3195163)) (node (node (lf 5435957261) (lf 963886880033259604) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 693636807732150292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305037) (lf 3424599)) (node (node (lf 48930482233353) (lf 13691732026) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115557105825) (lf 11811881008) (lf 106115557105825) (lf 106115557105825)) (lf 16712016103) (lf 15704883339)) (node (node (lf 1335331) (lf 1117015866581385312) (lf 1335331) (lf 1335331)) (lf 15638077641) (lf 1117028512710705334) (lf 1008889885857382424))) (node (node (node (lf 9740205138888510980100) (lf 12482723868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1103489672657010736) (lf 4228243495) (lf 4228243495)) (lf 1098999269653364932) (lf 3309863)) (node (node (lf 14027202705) (lf 918836590645035060) (lf 14027202705) (lf 14027202705)) (node (lf 1414162721943142426) (lf 15570108436) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 53332287299617) (lf 3482023)) (node (node (lf 15944730714125) (lf 954875284074168384) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 13959364688) (lf 1613893) (lf 1613893)) (lf 131407344877742) (lf 128655075401782)) (node (node (lf 11611185285) (lf 126458065109076) (lf 11611185285) (lf 11611185285)) (lf 121510062301387) (lf 2007229) (lf 7379508360984463310872))) (node (node (node (lf 1155211) (lf 1008922871206674460) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 1103509466014089296) (lf 12953460911) (lf 12953460911)) (lf 48934106603545) (lf 3359031)) (node (node (lf 29139004465157) (lf 117659824472116) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685058221) (lf 114359544709146) (lf 12685058221) (lf 12685058221)) (lf 1153045214564843680) (lf 3408255)) (node (node (lf 10805829787) (lf 1053968769527627840) (lf 10805829787) (lf 10805829787)) (node (lf 954875284410613892) (lf 1071984262045827160) (lf 954875284410613892) (lf 954875284410613892)) (lf 811059) (lf 136353133191288)) (node (node (lf 11208532105) (lf 136354475212896) (lf 11208532105) (lf 11208532105)) (lf 6376005711) (lf 3318163) (lf 7822284261949826400280)))) (node (node (node (node (lf 1335443) (lf 8265105198911463276568) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 1103509461182251016) (lf 129204227498147) (lf 129204227498147)) (lf 123709085573321) (lf 3293455)) (node (node (lf 1695889) (lf 864791195556511798) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 8781505937789120135176) (lf 1482805) (lf 1482805)) (lf 14832722075) (lf 3457353)) (node (node (lf 963870386419859607) (lf 126456051843126) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 864796144299262110) (lf 104464745218086) (lf 864796144299262110) (lf 864796144299262110)) (lf 16040911075) (lf 229387)) (node (node (lf 123705863954585) (lf 126457259802696) (lf 123705863954585) (lf 123705863954585)) (lf 44535120437257) (lf 8121147479) (lf 16644137080))) (node (node (node (lf 11074084997) (lf 136350985551900) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 1103509462390210586) (lf 792728653582860428) (lf 792728653582860428)) (lf 14295916691) (lf 3490077)) (node (node (lf 3288604689) (lf 14362706006) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 10334978068) (lf 135802505322647) (lf 135802505322647)) (lf 12913153249393488019486) (lf 3227993)) (node (node (lf 10738671766) (lf 954865384040333370) (lf 10738671766) (lf 10738671766)) (node (lf 1153027620231151776) (lf 1071953475720118320) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 129207851638955) (lf 837768490630152203)) (node (node (lf 11208532131) (lf 16644669560) (lf 11208532131) (lf 11208532131)) (lf 128106595131529) (lf 206716307161192) (lf 83571339657240))) (node (node (node (lf 10268778629) (lf 12885426204) (lf 10268778629) (lf 10268778629)) (node (lf 11879702695) (lf 16443228222) (lf 11879702695) (lf 11879702695)) (lf 134155184283844) (lf 3309867)) (node (node (lf 1812111379) (lf 918844287226544180) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 91269531746326) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401054597152) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 7896161332227578953792) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1459212463387459588) (lf 14898937944) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 909393) (lf 102263037575179)) (node (node (lf 1368103) (lf 1035944470984310868) (lf 1368103) (lf 1368103)) (lf 121509793849485) (lf 1720444884563640414) (lf 8486313005409049673752))) (node (node (node (lf 9887580933094851559428) (lf 116556688949276) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460881) (lf 1103512766159634536) (lf 12953460881) (lf 12953460881)) (lf 66526426882121) (lf 3440955)) (node (node (lf 83418980732527781374738436) (lf 136351522422836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823350956091) (lf 91270202834976) (lf 69823350956091) (lf 69823350956091)) (lf 6913024035) (lf 9328361479)) (node (node (lf 10671579287) (lf 1035940077903855688) (lf 10671579287) (lf 10671579287)) (lf 15503794371) (lf 2007267) (lf 14227767307)) (node (node (lf 15637733513) (lf 15705358438) (lf 15637733513) (lf 15637733513)) (lf 7449862223) (lf 3178761) (lf 864774699795087384))))) (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (node (lf 96768164659336) (lf 16644030584) (lf 96768164659336) (lf 96768164659336)) (lf 1695947) (lf 3326217)) (node (node (lf 774698310208405636) (lf 1117015860944044060) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 675614716802023432) (lf 3557187603) (lf 3557187603)) (lf 53332287332377) (lf 3350935)) (node (node (lf 84023517546408279848181766) (lf 7822284278442500816950) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96111964126363120197550110) (lf 127554087092256) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15772442787) (lf 10201686040)) (node (node (lf 14966841503) (lf 1053958874459701320) (lf 14966841503) (lf 14966841503)) (lf 15503843523) (lf 2023603) (lf 14362001419))) (node (node (node (lf 872488965) (lf 8486511163792654336024) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810634) (lf 134699570364428) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1008921229322191048) (lf 3162391)) (node (node (lf 1695903) (lf 12886310976) (lf 1695903) (lf 1695903)) (node (lf 1098981675319574692) (lf 87970325725196) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 122060556288154) (lf 3244369)) (node (node (lf 48929945346069) (lf 1116992771602710582) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028272) (lf 122056931524646) (lf 175926223028272) (lf 175926223028272)) (lf 9076870068535266394278) (lf 102266125246522)) (node (node (lf 123708011454609) (lf 1117002667207360584) (lf 123708011454609) (lf 123708011454609)) (lf 48933703852041) (lf 7986667575) (lf 15704612990))) (node (node (node (lf 882795696314450053) (lf 1116991671687872540) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3288719403) (lf 1103509463061299236) (lf 3288719403) (lf 3288719403)) (lf 1728659) (lf 3326241)) (node (node (lf 11879456909) (lf 1917100) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220062870) (lf 11408850964) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14967038159) (lf 3342687)) (node (node (lf 10404098780955983101962) (lf 136351925076026) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1614019) (lf 130854635290686) (lf 1614019) (lf 1614019)) (lf 1071985919098699946) (lf 12080021515)) (node (node (lf 15235113123) (lf 117661971955796) (lf 15235113123) (lf 15235113123)) (lf 129206509478091) (lf 140754200477940) (lf 900814493675225112))) (node (node (node (lf 13490135177) (lf 1117002666804314140) (lf 13490135177) (lf 13490135177)) (node (lf 16040452267) (lf 16443572328) (lf 16040452267) (lf 16040452267)) (lf 14967038163) (lf 3309873)) (node (node (lf 12013756563) (lf 1117004869854494772) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844155546) (lf 127553416003606) (lf 855787295844155546) (lf 855787295844155546)) (lf 141302345490593) (lf 3506553)) (node (node (lf 6375612447) (lf 9150548936441364922432) (lf 6375612447) (lf 6375612447)) (node (lf 112713432342661) (lf 8781532989073698357310) (lf 112713432342661) (lf 112713432342661)) (lf 860241) (lf 12885426187)) (node (node (lf 11745419427) (lf 126458199326806) (lf 11745419427) (lf 11745419427)) (lf 990906280989769924) (lf 17248821441) (lf 8264961083723387158552)))) (node (node (node (node (lf 1138821) (lf 13691453464) (lf 1138821) (lf 1138821)) (node (lf 127555161342088) (lf 1103472077786349576) (lf 127555161342088) (lf 127555161342088)) (lf 1958095) (lf 3260685)) (node (node (lf 385041) (lf 16643981340) (lf 385041) (lf 385041)) (node (lf 12148170915) (lf 91268592222216) (lf 12148170915) (lf 12148170915)) (lf 66526963769417) (lf 3506497)) (node (node (lf 118208171548823) (lf 900819989488533558) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115691372719) (lf 8781505950983259668512) (lf 106115691372719) (lf 106115691372719)) (lf 13208400242012188368994) (lf 102258473926667)) (node (node (lf 53330676293661) (lf 117661166649416) (lf 53330676293661) (lf 53330676293661)) (lf 126457663258818) (lf 1108019663920054450) (lf 15033524320))) (node (node (node (lf 1409392645) (lf 15704719384) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511147) (lf 134701985955860) (lf 103915728511147) (lf 103915728511147)) (lf 1008921229322158224) (lf 3326231)) (node (node (lf 1140957193) (lf 1117002670294368328) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 9395961868) (lf 1499191) (lf 1499191)) (lf 1810645) (lf 3391829)) (node (node (lf 18143619751945) (lf 109963645616186) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691421873) (lf 11409227818) (lf 106115691421873) (lf 106115691421873)) (lf 66527500755017) (lf 117659288035414)) (node (node (lf 1008911880453079184) (lf 116561923784788) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14027399365) (lf 16577781975) (lf 900803493189877784))) (node (node (node (lf 1122313) (lf 954863182198259740) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 134701315194918) (lf 3154468903) (lf 3154468903)) (lf 1531272257522515988) (lf 3211559)) (node (node (lf 14026940553) (lf 136355146727544) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629418) (lf 13959299092) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 53332690018385) (lf 3514795)) (node (node (lf 837756402512576650) (lf 7822320312737077985344) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663171) (lf 127556503011396) (lf 1663171) (lf 1663171)) (lf 131407411994831) (lf 864791193341919286)) (node (node (lf 11611185315) (lf 123159530176596) (lf 11611185315) (lf 11611185315)) (lf 15772278987) (lf 2105565) (lf 11543969816))) (node (node (node (lf 221195) (lf 136353133035548) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 134703328460868) (lf 1450033) (lf 1450033)) (lf 53332287348821) (lf 3473717)) (node (node (lf 29139004497941) (lf 8486457135990288580660) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 7010483408616565243930) (lf 12685107373) (lf 12685107373)) (lf 1013431976714698912) (lf 3416479)) (node (node (lf 4228112407) (lf 15705047104) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 1071961172301512766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974947) (lf 116561923440651)) (node (node (lf 15503646887) (lf 1117021364810612822) (lf 15503646887) (lf 15503646887)) (lf 990906280989720716) (lf 3219847) (lf 7896044216647034552344)))) (node (node (node (node (lf 1204363) (lf 8486457120597125791768) (lf 1204363) (lf 1204363)) (node (lf 1342097980609806346) (lf 1103489669972656136) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 12396644407632502259728) (lf 3211535)) (node (node (lf 1187979) (lf 12081004596) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 9127526408) (lf 12282388627) (lf 12282388627)) (lf 103971162662587912732344344) (lf 3195205)) (node (node (lf 819742003801809042) (lf 117659958689846) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7084410014100092207262) (lf 11006574628) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407277777063) (lf 116557561364508)) (node (node (lf 87046201075363972919820304) (lf 123158724870216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1646665) (lf 2023543) (lf 1916939))) (node (node (node (lf 4630683653) (lf 98967589650460) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 134705744510996) (lf 103915728511117) (lf 103915728511117)) (lf 14430150867) (lf 3244315)) (node (node (lf 2214731785) (lf 1008922876307046484) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 720658405899026452) (lf 105015642841239) (lf 105015642841239)) (lf 14832804045) (lf 3490135)) (node (node (lf 10330573015638421454868) (lf 1117004870257147962) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 141300197630113) (lf 127555160834096) (lf 141300197630113) (lf 141300197630113)) (lf 15638257865) (lf 136350985707640)) (node (node (lf 2617548835) (lf 123158993551456) (lf 2617548835) (lf 2617548835)) (lf 14027399305) (lf 2039929) (lf 10200776728))) (node (node (node (lf 9740205143286557491204) (lf 900825483422728220) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468967) (lf 134701986283568) (lf 7449468967) (lf 7449468967)) (lf 134155184283858) (lf 3162411)) (node (node (lf 7674638256168252833928) (lf 102266661453876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11584834533905444192282) (lf 15972810772) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1585320401457315920) (lf 3359091)) (node (node (lf 18143888187405) (lf 1008918479602712640) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868501719538221060) (lf 122059750096976) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407344681134) (lf 864793387331960843)) (node (node (lf 12148056197) (lf 15705210964) (lf 12148056197) (lf 12148056197)) (lf 114912724082829) (lf 1810621) (lf 7822230218754297856024))) (node (node (node (lf 1269899) (lf 14227767324) (lf 1269899) (lf 1269899)) (node (lf 12953460909) (lf 134705744511064) (lf 12953460909) (lf 12953460909)) (lf 53332287348809) (lf 3424567)) (node (node (lf 46732801187861) (lf 123157382692916) (lf 46732801187861) (lf 46732801187861)) (node (lf 864795044787683500) (lf 10335485978) (lf 864795044787683500) (lf 864795044787683500)) (lf 1153045214430625952) (lf 3441023)) (node (node (lf 10805829783) (lf 1116998269160849472) (lf 10805829783) (lf 10805829783)) (lf 954875284611965060) (lf 679987) (lf 13691240459)) (node (node (lf 15637733541) (lf 15033417824) (lf 15637733541) (lf 15637733541)) (lf 7449747535) (lf 3449251) (lf 7896071238244798824472)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 1103512759717183496) (lf 129205167038635) (lf 129205167038635)) (lf 123709085556937) (lf 3178773)) (node (node (lf 1302667) (lf 12215222326) (lf 1302667) (lf 1302667)) (node (lf 169328347856932) (lf 9395404812) (lf 169328347856932) (lf 169328347856932)) (lf 14966939803) (lf 3162443)) (node (node (lf 963870386419851410) (lf 15704965174) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 864796144030826654) (lf 107763280150566) (lf 864796144030826654) (lf 864796144030826654)) (lf 15504007335) (lf 8455946251)) (node (node (lf 123708011454623) (lf 15705112648) (lf 123708011454623) (lf 123708011454623)) (lf 57730333745221) (lf 8121147447) (lf 1032203))) (node (node (node (lf 13221568645) (lf 900818886352863260) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580123788) (lf 1103509462792863776) (lf 846773498580123788) (lf 846773498580123788)) (lf 1761491) (lf 3178785)) (node (node (lf 5436088337) (lf 1117010366875762774) (lf 5436088337) (lf 5436088337)) (node (lf 855784546461073558) (lf 855768595756695572) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101321431) (lf 3277145)) (node (node (lf 10268885128) (lf 117660227125306) (lf 10268885128) (lf 10268885128)) (node (lf 1153027620231053472) (lf 107764890763326) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 130857656139978) (lf 864790088797028363)) (node (node (lf 11476967587) (lf 1671294) (lf 11476967587) (lf 11476967587)) (lf 128107132035209) (lf 206716307161176) (lf 810742501127651352))) (node (node (node (lf 13490004101) (lf 105561572507676) (lf 13490004101) (lf 13490004101)) (node (lf 12819243183) (lf 16443277380) (lf 12819243183) (lf 12819243183)) (lf 1761367) (lf 3326251)) (node (node (lf 1812127763) (lf 7822320306140008218676) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 104463671476246) (lf 105015911211163) (lf 105015911211163)) (lf 123710025212113) (lf 3375481)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (node (lf 1459212463588810756) (lf 15570108504) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 909361) (lf 900825483422728199)) (node (node (lf 10846928735012479320070) (lf 1117021364676395092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 121510062301381) (lf 1720444884563640382) (lf 9150395792063801491480))) (node (node (node (lf 9887580933094851559428) (lf 1008923970718318620) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 864788446912544912) (lf 8559919828922833928200) (lf 864788446912544912) (lf 864788446912544912)) (lf 48934106505241) (lf 3506491)) (node (node (lf 1237015) (lf 12080627764) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 7674593220167616217120) (lf 35738356211759) (lf 35738356211759)) (lf 15772475619) (lf 94568201674776)) (node (node (lf 12819095707) (lf 1117004871196672072) (lf 12819095707) (lf 12819095707)) (lf 14430101705) (lf 2007251) (lf 14228217940)) (node (node (lf 11879620745) (lf 136354877866086) (lf 11879620745) (lf 11879620745)) (lf 14027448523) (lf 3211529) (lf 918844285347495960))))))
set_option maxRecDepth 524288 in
private def p21864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c410b414780de051a0a4c06f0291079602681e483c701340f1410580960412083c04b020d040e025810280ff01b403f43c580e60f12362c6e50da11ad637286b48cef1b9433b463b8dde18ea35ec6dd0d79192636e86488c471b74311469f8dd6316a183c6eb060d1a4e375869e8d231a4c34846818d261a02339c6930ce51b0e36786cc8d631b3c358463d8d9e18f234ec6d50d3917c637985f08d0f1a1c36346ab8d0e1aaa34dc6870d35192e362864a8d7f1b4c36146978da61afa322c6d30c8917ae37685ea8be71bb434b45798db615e22f8c6d70af100362f9800c8bdb17c400645eb8bda0032183c5eb001905ae166816b04a20c1a637c04d18dd2f661768bd897a301e45e845cb8b22172a5d7c591175d2ec62c88bb09727033c5c94ba981a62ea2045c07501150aae2ca82aa87a301ec1e8422b80f208aa112c0790449089e03c8226971f01e45c7422980f208a222bc59308ad022603a8088810f01d4043408d80ea023222ec59308b911662c9845888b7164c22d42a98b2a0aa2156c59505590a9e2ca82a68b8b16442e245c98b2217220a7c077029d2ef62ca8bbc97730d3c5dc4c8b826a065202cc4d5074e0162644c5050045321e1f0842a990b310432d4c59849602f41928270980f132c341c43f09510cfe12a804d02d6316419f8c068ca3173c2eb833a867f194436e868286730cfc2e883388d4b1a1c35246338dd618ca620c6dd0c92073232ac00d18821952641c0db0246040a640c01f06e931fe03b818118f52e5e0bb80aa8cc300fc5cb461b816619820f0c04d03c1025630d809498fb04f40344c6381aa318a63dc0d518d131e613a80aa98ef0c940c94c7584da30ca639c40f015531c60d484f098df093c60346a18dda1a82636c07904b602aa635c0d1035531a620180aa983b025460e810485770aec1904c67873a105a02cc05918cb30bc0cc4857864a215a631c4010155318601380808c2b025430a86eb0bfa015262fc0490252041262ec6010d4d316e30a8094981330240f046d98dde1b642bc4c4f8092313a62cc2cd060d315e300866498ab0d1c1c64c53816e31460248058989f00ac0284c0f8092303a342c6d30d09305604a8c1503311a6636e86988c2f185c04a4c4d98860cb203ec049015e01f40298c4b8c021832624c25f063908560388214988f0bf4193467b8dea1976377867a8c2319743628610982701d40638235182531160d284f698871b8c3464c418d8a17ca2fcc5f90d6110c621884d8987f16642de46e38dca1b8a30ec61d01291ade35b86cf0df11abe37786ae8d130a141504679864e1a2433c4c3d84ee231a61dcbed053d30e62d184bb0bc130de142829e986b0a2418182d08de31bcc3788bf08c43188437685fe986710140554c238186308a32bc6eb0cad30c636e8650985f190c300c6dd0c0130b637986789857029c1904c2997da16f2613cbef0b79182e376860a8bdf01c402685ee8cb31bb432c4c2180ea032404345ef837617bc6104c2582c2054c04a807f0c2a1bac3044c2380ea00ec04346198c320252610c1bb03c117be32785ef0cb2085a331c07d04e2182c3768662983f01ec1ff80aa8ccf199c04a462b8dba18aa60ec62b0dba1862333c61b0a32040a2fac5f50ccd189e3758626981f0144602c095180a17f2326cc0f0c99306e375864c8c6b1bb431a4c1986620c7260bc63f03293056602863e98270104043462d8c5a1b4c3294c118c4e303e37585fc981b1904605c6ed0c41302632a80950bea1872603c1bb03bd198613880950cc23016375861498070264600c09b06412ffe2cc85df17fb2e142dd4b898b322e2218dc52b11890c6618d80a506312f3624784150a622f3222ac59306ca12dc22a45c38b2214cc2e14bfb889e1ac42df85f98bf21b9a5fccbdf0bf717ec3784bf780c205025fac11105892fce35882850bf219c41504bf18b3217825eacbd50cf12fbe1508bed8dc219ae377866a97d316545f445f78dc617dc34683268bf717ec36f85be97d709bc1934be985160aa25f3c187063a02a42654be58b5a2f5a5f1c57705412f862cc85be8d1317ec3444bdf8b4a178233ac6f30ce919b633683290bee1a325eec6f10de619a25edc28305412f662c9828d05512f5e2f285c78b22171a318c5f90c612f5637986de97a71b943364bd184ca08925e7c4b1079a0f9a5e6c5bb0d97135c218c6e30dca1b2a213c427013a10c25e5c5cf0bae12cc0d681ab02f20cea5e4c9bd0a5626e22e5c5e30b952f1e32686eb0cc12f1617782e897870bcc2ec4bc1813a029c0d54bbf871e16bc1c645198da618b2289c38f0a2614642c74bbd85da0a341534bbb8146008a5dcc40707192ede0658177027206a25dac41101552ece2c1858908d92ec62f285ca975f16a42e44bad819605dc09c81aa836712d41f741ad836602640d64bab8b22172a5d4c4e5174f100c2174ba5814a06ba5d1c3351743034413f4b9f84c215625cec4eb09d21762271c4e309be17625cdc401075e2e661a3838e972710045c94b97819e0eec0344b9588020edc1c64b93876e10ba5c8c59f092616fa5c7c1c104492e362c6858503de0b125c5c41d084a02aa5c4c5bd170f177c5c2c6df17071bcc3784b818b3a12042df4b7f8b3e16fa5bec43b087a008a5bdc573053d2de614482fb059d2dde0e0826303e1) (ReplayFast.packedGroup 6 0x74c15642b58e4e1cbc2f382b50b8e1cd403d80790b06151215ac2b50e6d1cbe15a87370e9e2afc397474f88be17943a785c6956b028c04b807b00ea359a3a7c0a3013e01ec03b8585099612aa398c1a502791cb60d283408e53107c27b472580ce0502391cb830bbd1c2e03d80750036003c55a42cd8a92177a15ac3170e4a0b34396870b0512167c03a80770e9e1cc42f3872915720bc439182b501ee0694587cac1157a054c54f4ab98e6212d455c474f80f601e424285bf0dc21ca43a786d909f22bbe2a287348e9f01ec03b843319b51bfe370866b0d110ad639186ff051201e403b872d01e60a8433486730cea1ba415a8b910e9e1cba55cc07b00ea006c00785d90e52164c55ac3ed07d6107c1b94aab85421e9e33986e90b7d1d562598cfe8b4f1b843358c36856b0a2415a42cd80f601dc2578754856b169c08082b515720b3455a4775886a11d422746b3889e0a8433986b28eb701d403c823e8eab10e4254471380ea01e41204317862e005c04f811f0e2601ec03b843f19b61dd239dc18f161d1c4e6af85cf1ac90c5e03c875b062e028c050807b0aae150c3aa83030f4d0c5e57783170e26175c03a80790e761c2a389c09f01420c84389474f80f6332c398473b84ee08fa389c07500ee2aaa18bcaef0eb60c5c3a785d700ea01e4392823f048209bc0e583270d1619ac61b81d30e750c5e57785d70eb603fc03a80790512167c18b8713056a19dc346832704de08fc3854317813e028418b8017023e025c03d8075199606bc03b8aa59aba2a92577c09f002e359408f4aa5954a2bba67ec59519f9359e21783ea9acb01ec03b86829ac7009c0298c4b0d8d35862fc844e9abf16ac2e3475b8146028403d80790aae150c3ad4d1b85e6346a579c5d706812afe2d58bd6954b2afc0ab8aa495572bcc5558155159535765558153160130465688af702aa2aba081cc11020507160e281c70b1d356e26580990859356606a842c99870d1c6614d578962344a6aac12d020d022e06382310115354e2d085de9aa303440bc80aa9a9f03446a6c17b0155352e5a5839d16a93526567839d1599351e20783929a8b10042154d4384b608b40dfc1bf0449350601e80688de31bc436f4d3f99d22dfa574c3a7073a2ba269ec5e30bb1323601b8c8c9a7701e413280aa9a7302e40284d378896125a310c3a1089618840294d3585ba0c62310c62101f930760258c1c9a6714042d8858e84f709ec1798083047d34c612381b9042d34be0be80e1023d34b6206839286ef101c1bb4d2b8b5a171a694c0c701152f4e5e9868c9a4f0c2414982e297f30c0c5fc4d2584be0c82691c18909b1348621a846f089d347e61c84d91a3b1b0c37c4d1b84ee0d0268cc1d3054d345e2f285d89a2b12cc22d4d13887e1292688c43908a9343e132831e86ef0d3c1c7436d86da00541bb4d0d895e10e422b4d0b879a332a684c28d05d1113621a86af0899341e17e82d29a0b16cc1614d038bce13b2680c067028533fe21b845699fb0bc42ec4cfb85160aaa67cc2f1055119f633e8bd30d1133de2d98111058533d610f8bc497f711cc5fd4cf389620f342514cf18b6604442364cef80ce0f02676c439094533ae17785d899d3310c194415d81ee0572673c21f0a81339610f82e285ab0a1416a4ce384ee0cea0adc06f00da063c0ad4ce18dc616fa16bc28906060b5a66fc075018a02aa66ec5d707cd336e25884a899b3010c0444c6181a6318266bc17b01a631a2367c02f009602c466a86cf0c4e182266ac15700fd334e27f853e99a300ec04444f582fa03840a744ef89ea173c2774ccf9762172c0d74ccd82de0ac40814ccb887e12b425f84a2999305d40a74ca1868e11ac65040e9829e03a42514cbb99762eda644c5071911147628e85210b1d331e1a983510b1d331625a83e6866f0cdc19a85d88d0b10041c7416b8d0a05aa661c3b1071d33060c180aa997f061408b4cbd84c209fa60bc627182d32ee13b8c228db702bc01386da997302bc0138050996f12dc2ec430d861a02aa65ac25f030e31ea659c18704d9155e2ab8558996313fc2a24caf886e115263ac18318e932b608c801f071932ae0ca807f0c1619021a5c34b06e52ed62088c6684db09b45da4ca9881a11ac1c94ca78c461832652cc511947317420b4ca1881a0e32376c6010c4618ac37680528c2302f40ab802f0c211b6e36d8050993f0a141674c9d80fe3106620860c993712dc22b45f1886a17c264cc4010719325e14f866b0d160c9a64ac4d50329155e2ab851d0a89324e04d8099063932460108370991f1a7c60b4c8d889603f2642c3470729320e30080548be317c43344c6784da1562630c4e5035d317e200839498b70d1c1d88372984b01040628239010d302600e80e30552076a379c0c907c2022a377c34706e5184603f8611042d1bae0dc80350dd51bb607e847102091bae6428216869b1a44194434b869a0d2c2c746e58d86135a331c249016600c433146dd81a610a2163c2c702311b6e2ff86d78c1601fa163c5b305810afe15f8587058d016602480588cc701b4331461b80da186a36ac04d18111b4e0588c248da302ec633407d80da01f2367c16319051b360b18c5e8d8f01b463045ef849e17ba02ac04900a90146024805080af012402b40538092014a0efc04d03bd02060368080842f)) (q (ReplayFast.packedGroup 6 0x3a5c74a8e929d2f27144e8847d13053a56239848913193a4e4cc847113c93a464e5847713113a3e2cc859f0b362492746c2f906712db617282e700f20a625b5c07700f20b9a5b4c49308f2123c4014b0d961a120424a898c961b201423e881c96132c245b584d516192c2626884cf16112c2e5858b6909a62db214cc2990536008a745c3ed019210ba744c59915553a1e25d84790dca364a6f0c3091bc13a162938e83881e0e326c0cc9f060236025fec4bb08f22ff239bc5350e6d3a0629a8bae9cff12bc22e4e7d8a62267a73dc3011871140e2d885030b1d0cb60c7832c9cf3162c1714e77886216fa4e0c5990b36270273ac4af0872011422d45f78bee16f2739c6cb1ab939c6079844e9cb307bc72c4e6f81e638aa736c18f0cd91f8607887e09cd712ec2ee4e698b5a0b025f5c2f917d5399e2d882c48f5f03cc3d74c3b98762dfa732c549193d398e0d284f09cc30a0c14f4e5f88e612144f14e5d9cae27da72dc2eb05260c241724e598b62378272bc4851cab03dc7154e5380820222728c3ff09d938ae2b88e2a8cdb0c043364e4f81ee15c41514e4d93ea11bc4f54e4b852634ca724c34f080e0f421a6c34d0df521fe239887e98770a0c61d4e47810a08fa722c47d0b75390e34482a10506240a720c18f0316209270cc2f31c310a8e15185be9c7f157c1934bed97da1702706ce0d10b938f6053831e99c316646704d1785e6345a71dc41509b938e617d8d3e9c6f05fc18e4e3585f20aca210c421015534f62c88d3c989b31342df4c9f8b4a0c042ef4bd585fa30fc5ea8c9e9c671a245f68c3e9c6314ac6cb8e139c261bda717cbdb1c5b2f742ef4bff8a9614ac5ff4e2b8b7e2f8e370866b0d5e2f8a714c0d3085d19b63368bda9b2f16846cb4e27862a0b0a116c20f045a08324bac54b12e935266a48a809c4b03dc07987bc9c0f121c7034e2388f2123c4c042a385461b82710c4430b1d0cb61968c430b79385e21a8e169a97352c54b4bfb886a2fea6eacdd50281345e2c88d169c3f1bc42df4e1d85fa251a68fc4bb08de0bf40c78d1e9c371ac43738d5c9c3309dc12146c988de03dc0c786c91a41385e07b8bfb8b3a2fea70ac47317dd36666cc8b7e97df0a0c07b8bef16fd2b4e5658ad70bb62b4a709c6e3187d354e2a58d529c2305d405547b581e603dc3da4867890612144334e0f890612144d04e0d831a1fea705c18f02b13826241848508de264a703c48308de200a702c4791021380e0ba81ae9c0309e41214dff860630d433dc67b0bbd2f8e5f1844e990702ec6414bf98b4a2fe26fec0b11955016605d80589b4f02c46d3450f8b42143a6fdc3451ae9322e05b8c8a9ab7100c6ad4611848e1842136c07504d936ae06e8daa9bf300c40404cb1896232c26b2c5931ac937de05a807e9beb03546a24d5184be35426f9c3f31b8d36b60178dac8e1712d438542bb83060aea6f8c30117bd31860bd8c608d8f02bc3634ddd851a37726f7c5e31abd2e3e1318b8e9bdb01040ed4deb8eb237a6037807105a9379e2088de584ce02aa6f1c52b0b79378614982c08edf34343b74ddf8a722ec26eec2ed05c5376e1b98d9506e1193632680509bb316341624dd7851a0bb41724dd5828604720f2c0c9011906ee0dd81e4928714ac4a14dd38a5627f2546c7b10f5e12243dd4a898966115a296c52d0a6227fa541c8e3130a03dc4324a7f951a29fc54486cf150537464d0852b133909b6061826c8c5b18b40834dcf836e09540ef4cd1818633426e6c4390949372e281802297fb16645fe85dc9b930d1c64c4dc7868a0f126e2c5151ae1370e01c839b06b134e628283cb0a7d15560148d38837b06f40f845538aa602a42aa4dc1843e08ea288c54b0bbe1bdc33b86c5056615d42884dbf8086021a6dec47508f612044e84dbb807e0ef40344db983562f0c0d44db7896e116a364c6af0d9213722fdc5fb0bb9369e0178da69b6b193c0ef468f865a1374361868e8c97192c0e64db387a636c6686836e9b5f12c41f54dad82ae02c403f4dab805e055407e4da98c4618da6d3c1571955329e01780b1194d18be25e86870c5d36960db81de8a1f152c2874da38a960c046a94da18b3a16fa36ac1bb0da9367e3788c3e9b3b167c6cdcc2917b51e9e3d386889b331b843358bda8da701bc3694d978a961772151c66b0545365625b8cfe994f055c6534d938b3217726c8c3cd0a7d363e17e8bf08dff1bfc2e044d982461362653c07f194e03f26c6c5f30bfd1cd62d68734992f0a0c64b4d8b8be60d5a6c4c5390b91361e54b812b15092b6e56d8129025e2aea56dcac1024a2b6a6c2c5e10dcb1b9437c4d8386022f7c6c0c3271aff1a4437d41c98b1216340e44d7d85de0b926bdc1b704ae0782641c41719061a9a6bcc03b018601a26bbc015003600845be84589aeb0fcc351c3c506ae1a643514d7397760e3a6b8c40f071d0aee13482ba9adf03740aa81469adb031404341e5849e07926b5c0e508d2047a6b4c0d309e1349e1758d269acf359c6b487b701e621da6b4c0ef01ee20526b3c7db108603c44764d65886e317e2d9858e9787179c5e146b398be0f022b9c5b308d915c62b885730d6535762cc85ba99630f341f64c81802232025c8c30106512ae603d807919611d3e2a58b468e6f16a439ac5e50b891cbe15a807500f209dc0e9823c8e4f) (q (ReplayFast.packedGroup 6 0x3dd62428c3a9ee7055c5514aa182ae05445504f7184aa078a33dc5850cf53dbe05780549aff10041c9467996f20bec33c4d6983de0822620c4b708b92e466bf8b90954f35a42764aa3954e05445514aed82aa2bb2018c031188237e27b6c01b06e13dae06f8104838b07141124f6982fe0b7c0744f67848e09c27b2c1c517a13d8e1ff842a9ec30ebc6e44f5f804e014a7aec099014e10aa7adc0e5023d3d560088f5485a30a241684f598302053a7abc18502393d5600f83709ea70f846684f51880610aa7a7c3d308553d3634d86129e9716b46c44c958a7235e20d8c0cb02ee06c2585c0bf19292c265848b0a9db7038476d4f49819606c24b5c9f113aa12144ff4889880e0d3c1ca47f789761ece3fb8191031e1eca3fbc7f7031a216a42fc88912d61ff40c6885e91133d24444818b10553d260c8818f0f793d1e1e68cda9e8b060c08e4e51898239442514f43808a076a7a0c5ab0b91360e2b48d8299c311e46704f3f9d460aa270dc4b9094522de21a84731c36113a3e6c8b70f9a12143e44f3d9176230c24387d0916f124c24688b68f971f2c45f4d338b2a34ca79dc4bd028e18d43604f39885e0f1c1f64f3786220ce279ac2771b813cce0228ed49e63178c2e24f2f835606a425a83368bdb0d1401c85ec983305e460c461580921852796c02901ba054405b81471c5a014a795c17108c23b42634c0cf030e31a2131c07904c602aa794c3af1941089e06e8161028d071e1138225038e14fa793c4d102ce322a310c0290c413c9622583569b9b12bc6e64f23964a0ac45a14f218172015278fc59d0f4d0d6634c83589e3b13fc6734e0b8c7a382a78dcd7f1d993c6617d8f129e2f15ac26e4f1581ee2f6a789c28505a13c462498efa9e1f02dc0c98c2f00a539de2428e769e1b162c2c182c49e1712bc2514d619ac216ea672c2ef19c93c26673821f1cf1373e17a8be88cab06dc32a8dce9e0f048c783426d830e09b26e0c2ef1b8137e60598df89beb0ed46fa4adb895a2b6a76cc2ed1db11bb609386ec8ccf012c3334f0782c63b42782c39d005a014a001c0510006078268cc2f51a313c0e07b86889e030bd42ec4eff823e0a441544ce999d216f277ec2851df703bc5554ef984c2353a5e9cbd31d993bde0338111027d35765688a97024a2b92378c6f11ab9198e59a8b17155e198c5924ef580ea01ec1f64ef380ee01ec25441138226252c2364ea99d223aa2778c10905893a162d881ef1d093bbe2c5858305853bb616282c303d60c72716c6350bfd1f8e17e87e292ef061c18e4927924e25da6c3c2931d5d34ce1458d3292a30bf47168c36929f253c239848912a12b6e25f8d1295172b6c6c38a8a9dd712fc2784e218b5e3882774c07700f20ba2773cb3f169a176c5a84ed580f63b52772c18705c9226e18082fd11353b8e20184ca9d3b161474e4ec79d8e2ee262fc43f18bd3b86763838c980f301c253425b84b609842a04edf84b6089276ec2f917113b6e0be81189bef00cc6fb4ed9851a0aa276bc17d01c2045a76ac34900453b4e05482249da3036c0824ecf858a0b040c181189c47388c254494b881a0e3a493c94b05f6249a766c2fd06510b1e16382be9d972d0c5ae85db16c1242e2d88e910b1d2416482890a9d93036c0b18c1c96d30d1c7514b0d96d22c32762c2c51d8703942c74ea98b663882751c28f0522008a748c2951d211bce02186f2915f22bc461848311753a5e0c281409d230a5c0114429880610a2709ce131002124c4c14e13891a12144024b878b322e1a2fdc5990bf524b613581f0921724b4181890a93c32d0426a8b0093a33a5c7488ea913a1274e4f08e1313a527ee08882be8cf7163416042d385fa19ec16949e1934e278424189fa9c271224242899a9c0f0bf416747f385f61fca494ce071d45241e4948303120d241618082fd1209364e14b82c0939305ec265499582f20c724c8c5a7187d261e17e8d52861b384c6c9430b86160c3245ac987116a122c2388822930f273440d847f131522d64ca847510151c96088872491573b14761848b08ea264a3e3c8ab091212343e348ab915612543e448118912125440847cb916a11cc24687ca916b22d424087c892bb25742448473132125764c3847d1391253e4a7847d12b93b1e2d785269d8b272c40c847f13113b0e4048471104122fe45d88bf08ea1f42760c5e31a553afe04d8099063d3af61a383909d77083c6a0820899fb179c67e4eb99d620a9a2eec301064d11962d184650bb93ade6bf85de8b8716a42f185c29d6b397c6e5c479138d14062d7858f0a02372a35bc50300450d8e1b1845a88cb1adc2324e1f8b32387a670cc3919c21bda759c06704193ac60e881d700453abe2d98bf49d5b1234239881c8d7f025435f84bc97a72f4c150442188321082752ccc707293a8e751898108f620024c6cea5131a11d44024eab813a132a5c3cb870b7d3aa624889889d4f039408d4ea588e2122c40e4ea388ee12444084ea18976365a687c2e91a1e0b9274fc2f91aa50f4620483d09d3b10fc7424e9b882612e426b4e6f891a39ba183c3070d2a0d62365c6cb0b7d3a5e74b8e909d331214244848d10093a5e243848b1331274e4e9848f131514462d285109d270a0c2cf82b29d2320a440484831031388e20484ca9c133a4c7048e231d213a5614c82e29d27) (ReplayFast.packedGroup 6 0x87c177824097bb39845ee8c9e9c4f04341498e269b6f0dac6db4fbb85e20ab27dcc5cf07dd36f601e813e9397324c66044939b7a272c24684931389353603d84091a99272e6de89cb13c906ce20f81b2939736f424389ca9d5b0bac19e4e0582ea3dca6aec541118d2aee7028829103211bc4104a859aba3ab455d813315093ab60968127150138167028ead102538162428e049f6f16142c682c29f6b0bac0a74e698bca1cd473481fb06751b5612786d49df70a0c77d4bf381ee2fcc2284f018b2a3c027d9c18709953ec610f85448447008c28382231f5f0f342a24fad8b9e0f9c61083ec8fd7162c2c182c08fd30fd40b9869e8fc71f8c3f4830106061faa32ac0db056219527d5c2f117d13ea62a98559081615127d3c3c719a53e961a380229f4711a42c74fa1805601542fe86571a613e7e055801b071d31ce1308c729867145429d4927868e249a292c0d51865077e15881de8a3f147c292858e9f3b1a841e24f8f876a32627c4c3f3082d30ce1308c329e7b02dc09a80529d87094c10b4e99802a01a2712c6ab082d387605d86149c27060c08f4d6383f20ce25e3c0e31d852e5603882510c312c3e1a78b94956f061408c4aa3800e077a36ac0710da9078e5e381e293a319f4789492787623712454c9d11c263a6424a848f102522962468493139d228e5518b0e914338744b8489d92be0bf449d489b924625cc17d89488ffb1ff4484830312551ff618082fd12051fce3f9889d11460c0c45447f39136228417d88a48fd31f8c3f987fc837b06f410847e38fc61fa2482c905124d22565bf8922906f04b40998135156d1f363e68f3c8f931f8440d47bf9d22341208ac1150ae51ea63d487bf107203cc41b47bf81de03c444a47a98f921ea407b87be90f304a4083484982ee0462333c0710ccd21160578d628fcb010c7c747b98f7221e407988448fc71f8c3f247e19c4a1f8442443e381920f8c21442db8b1e0b6c2a24963980e02aa49ec0e7029d245648a893d05f6258a3c2ceb105551dee0f7820e8ef31de423984850f091de63bc84790ef51e6621a8473089d1e563cc8f890a561e52383c707091a1dfa5c8cb911be13e267c4879c980f028c04f807b00ee301a7c4c0a3003614a47c48f410729199e12886669f3716a46c44f898b5214a42e44f8785d63ba2397cd090e5d1e6655c87989f03155c2a14125824a2b2a5e9c28517a53dee2d685c8978b01e403b829317893d6603d80790a89054e0a9819499c70bcc6714f0580f201dc17782e69a1301e403b82ed1a113ade00f844519b6312e7ac84a298530bbc118825f05d205fc0554b6d85de2db410d8e9496db008c0a68b6c850f0bf475b8ecc81d70a1c07582a08d8f312c3634a4181963502511c4b919e510762cf8c291cc10e2e1eb80c91ec5078610f8d26804b00942c985951acd0096012841d00ba3e3c7c08a670b22107401280611e0a14ec10181fd040a29040f08a5f0b26112c4e341e18a12297c1cc8a611496294c1c58b93085606dc12481e10c9e182c6fc8a2307ae332a782ca5f083a164c22589849b4f06dc53ac24903c129b63058dac8c9b059c6d34025942a107401281211f0229b42c88a6714be14ec2848f8f0a2a146c021804514d2292c5118a411af602bc3264a6d942a10742c9844b07422612532c04318b500967c08593004a00a401b8a1d18b6285a20ec067083a050a51dc3e119b128a61d78a288e2f07c4103441d8e2e28ec20e4a3d82de3b4238bc067072e04847c0871714ce285453283b50052015c5308603099e1a5c24b47178896299c1d88a5e883b164c4e3841d0b22278c24289ea883b164c38b841d138e28ee033846b027d28e605d8f04883b019c38b84e5083a13341cb81210896285c536802900ae17f43138f8708d63dec51c441d8e2e139420e84cd00ce0e5c0908f810762287453a802900ae17f430186270d2e125c51e846b14763dee7688093190528f6054857d0af632140f685270aa23e6a38bc5d30b9a13b41d785d30b9a13b47c08717089628a61da8a708e2f174c2e684ed099a019c1cb81211f02125c34b8603076a29c450e803700ad10760ce8f810ba617342c98f891ef613b420e8b8b076a337c03b8a71145228f422581550e2d3dee0ce8f7b0afa13942068cdf015606cc03c807b0a8a26ea7c4c19d1ef63e227cdc8810b2a03dc47d4f898ba617341d7834709da103466f8f8901553e662e985cd033a061c2784f978b3e33a2457c5910b2622ba707c9d91c1e27d27cac4891f293e2e4cb8e0f13093e067c08f8a9f2b123c4e74f93807e1bba7c7c5930ddd3e2e7c58f930a623e3a7c9c5930b2a12245414f91891a201a7c7c5931309211e43d80f3108d3e067c083831f223e3c2c889fe9f1f16547c788f901ee222a7c8c52b1f1525ae295896a9f1f164c7c6c52b13a93e2e2c885930b2a276447e80f7111d3e262e98593001e01ec1f583749f033e047c3c5951f0b23d47c1c0f711013e062c989c69eff123440f4f7d8b2626141c189d49ef7174c2e68f79884a068c27b4f7789fe15026b2c59305820b140c18ec51aca0462648c0131921313e05c8c4e9ee7032c0d54ea99d52008a77cc4111df117162d685c49dcb0604772419789a6065a04ac0490172091c04a4cf18bae08fa576c43719e10b3e1818289059d2a8e7b98aed1545)))) (q (q (ReplayFast.packedGroup 6 0x157459e44c991a2212c07b8900898f073c0ea802286f7028418e423d954e31c211cc239108e03c407788f0847320643dd80f70fbd08ce17d82d0845f19b42e28f4b0b8a240c25f84b905de343417a82f3045e08cc11c88e7070627041bd823d12aa12144ab423d8a5216f436f8b83047a363c46c437b92621214499423d91aa363c474423991ce14a43788239047a25544988869031e136a11cc957047224ca11ec5290de2395c4204239935a3fbc46c4233845e171448184c7097e19b468682f30466318421680c9019e11ac17a82af07062f240a08a09101e20dc53f4233920611ac11789bb0b8a0dec48184c905de19b42d9843f0bae3bcc179823303aa3a4477642338bae240c25f84c9098e3fc411785c504660f046688065136d08ce2eb8903097e13242638ff10b8a0dec1178d0d06ea010c01f89b5047908be2e289030992131c25f82ef0cda34342eb82f50baa3fb470583cd045e214c42c83e71b5e0ecc11982390106150c105826b12c52166336843f0bae3bcc48184bf098e13242e283cd045e214c5cd842117262162429c3cd10a5216665881eb0472082a429c5d719860ed41f3422f845e2e7c2a145c58cda10fc2e2811105e60bbc686890310a617446af82f5097e12e442c8f47135225ec7b389bd136626fc4ac84831fdd216617a8d0d120612fc2e88d5f1fd9214e26484c7097e16cc21f85d5093e24f40a78c5f198e00444a584ff1a260d2c649842f19ba26ea2e2c2f5120612fc68685d10b8a357c721484190a62164420887110de0a144d74e43915228222e2c903097e0bd468682ef0cda13242ea85d11c861714705ce0b1fd9390e2eb82ef0792240c263838e9c1710fc27f8f47127a317a4dbc23d0432258a4d7c5991fde2aac49880f710a526b646a8fef11d124de0c7828691cf21bc4d688e701ee24da26dc4db11b326dc4388e57135d1bc646c88d511d2239c17e86f09a27175428f82c8986b22744ed4a099ace26f44d48e2b11c9240e336843f05de175c68984f50ae519f621f8e03035e132425244db94122f82195c18f0656136a336cd0d05ea0bbc17985d70ba2390c33e891110d6256447289a901ee39b433689b303123baa33ec67d12060f3447d891f128a22344eb80f717a639b40c48eeb13e5240e21f84a30952332c25c8145186a234c48988511206382c48c4c359be21bd4335865d186a235c72ec93b1e2a215233ec43f12be21744b7892b1212236c07b8f47028a19f461a4e43937e25cc21f89db1122252447f8923140a03dc7a38e43028a19a46168f18938725144b78c471409048e5658b0102462b7a4dac22f0421256e2cc8f10926f239c437893712b626d472e89c284a309541288b189fe309cc13c89629d9b05447664fef85fa387a72ec18f17a5226e4ed8e5d11211ff63fe889a9fdb223447d89f31406395c4eb4e0b9fd203dc705867e9fd30bf47894f6791ae24ec4a088551cae251a75bc0e31c2538be1818e2e9897312c254415382c2054a6e3c1611b8d077e12a81de90f3058c43c4e6b8b4639aa1e4c3c91d6d02ce0598f66812b01c404a4e51895a3942604c58918113ef62be8fe8938b03544e244df896a3ef21f1c4df07c53dbe06a8cbc86c712dc1b14f5f815e3d7a795c0271edd06c609c81b09833097c60c4f0b824e3caa113c151044d33b62578cec9d8b032451d4e9d89661172376c0db0dd9379614b8ec49813111474e4059826a0162455c0111811200e40188aa8e5312d43944503852a140a317c62f1da137265dc8dc907d536ae29f8545081e37920dec1bd041d35be6b78da91b5510de21b8f0a82a702c40a94f6b82d23daa666c19b06712a8e3158c31154633327f5c04306920f6c1b84f4f87fe3d3a199c32f066617626ecc5851bb13fa62c1858b12150a9e2f282a69fcf333c6ea468f831e1a3a6c2c4bb1b092e4625d8b909b1316ac6c44e738aba39ca183c4fd060d3f961818bfe9c8f0b847238298886310c46d04fe3990a0f025c8c18f17213f861b484589fbf14e42e54f5b9eb6115a7eec54b17113f6e0c58ecc9fb307bc15f4fd78b52171a195c56b065534fe17d82d102a234fa7eac18b170228266218ecc939b152c50449c5880a10ba4c6c64f0c1637e2411c9cd091a208a4c1c5450a7e204613385589007200c23e88109007200c240848d1301200e4008473100524a6494898d1306204c23f89c493c327845a14fd395fa2b740948a8e9fa309a40f842a785e20a9c2c385c69e9b0a4c67b456f887e33ca27cc03306ae3d3403f42cd89f215bc16685409f9f3ebc2c48f468b4f169c5f04fcd8fd6149a7e5c4791b4130e617e8c389f233e444c24fc984fa0d027e3c4350b3a35827e2c16303293cbe0988b0a9e5b04c46464dc7825e3cb2477c0d11e5d205e1fd8dc68fbb00841b945c58a6a17123dcc7b9102e03c407b87dc902f205c07788ee9f87010c1a54d8d9b1a0d6a7e0c3f909a212f2606c131161630346464dd181ba18826dec097013e06ba6b1c1e91d5d34ce6b182be97ef06845fb4bf583d60c3c4fd47858b1a10ec21e87848d6f0a2c69986b69217331c1c8458f8b2a3a8c2c745af8b5e07bc5fa89fb0222361c2c685810b1611b4649840d030e0e24055890b04be01746de82068a5b14b46e84fbf80ce14dc1084fbd8af62f0a114c021044a08a41338d388483) (q (ReplayFast.packedGroup 6 0x27c44b488f703de16c41be888505260b140848825035a062c0778ac082131e5429480670212083426388c08bd3073c29585e91b9e0a1c46245e9839e14ac2f483091a4e3964462821f1ba517a629585e919ba16dc673852c8bd307bc2d881cf052616dc72c82c5062a17a436488e709fe35946b388a714623e8a453c8a716e1239e4638fed11ce26ea364ce5905f216c414981ef058a14c408886c9134633844c748a7888e28d2364c37d1cb20c4c2d8829303de0b143ca85290212019c3bd820d098e255c0a14287977a373c176859505261e542d881ef058a22ac6638eb8839f073c4468287039e374a143c1cf0a62267c0e789f30d92073c4a283830ab60a1a364c1cf0a62267c0e785291f5627cc4a286c911f620bc142895b14091b260338c3d0ef517ee6f28ece8b73159c2ad8e8688ab0c44055431b83ae33ea0e7c5b70a520c6c296852b03de16c427f85270a9210c4298892f134621942cc85b9131e24dc4a988ad0a520e243ca8dcf04ee238c6b48e5703aa073c7be8ea8886314c44cb431b8862115418d85290b6213fc0f785270a920e0c46588bd0b7312ec23c85fa88ab2304218c6c90b261e5429488a70862373c29584550b72222a22ac52b0b6e1e54294892b140223e44a182770b320a14788882d00ce08440ea81cf16fa11545e4492b8b261e5429485b98b6213fc0f7837d12a110c636488a70a5610c44458d6d10a910c62db8ce70a5216c427f81ef0a4e15241c182871256252449f818f097610c2143c5670ad2344c347818f08f216e414389ec914f1b242c987950a5222144a089f70a5627c46e781ef06fa16c427f88f70a4e15241c189e3114e25a44a8c2771ad2379426348a78b3225447ea81cb1d662092364c6c9114e272c7d588b91076395c44b49cb9182229e36485b7114e14ac6e78cdd04ee1e5429485b109fe07bc1be8d690ef6131c03383831bca111c53148a78a5225044e789f70a5616644f88dcf04ee07bc47b820f0606019c41246c98f2a14a467e88c1063616c427f81ef0a4e153c2a883831396159c45c883b112e229c36488bc93970a2c16289cb058133f62db8cfd1b9e3d9c2958cdd1a3235b6448885d07060bf4670888099bb33744ea4d1999fa14a42d884ff03de149c2a483830ace15a46898eb50d1d344e4b98e8712c933f644289cf0a5627c46e788f701ee0e0c5fd89e299cf34445e44cdd91f2395c445450185de3c22220c4410a012f7e0d38fc8921f136c5aa476d921e2f7c15988ad0a5a1db4175827712f6267c10f8dc11e3a13fc2a2827b03aa153c1e5830b1d29243e1598bdf19ba22b4471890f0dc219ac4868283053e072c79a899e99bb268c48782b3115a1b7c5c1899f043e33746ee8e9f1339337610f8f1d0a923b746ee4bdf856624344d18bdf12a6330e2b4855b1b012f7e4a98301171215242a58b7f933a267c78e88ac8bef2e242af85f68f4f12fc2364303891a1e9a168c303170630b45ef84b905a205146e6472d89662f0a159cd0d134224bc66182b28dab179c39642b39346166448688e3150638bc2ad8e3285130c0c144859911b22dfc71c86e10dbe1ba45fc81670cba19d434883fd059e0acc62380bd0da933162f384bf1cc5330e31688ac921f16f461f859f121d32de2a78551015531e65dc8cd2989b2df422b4279988609e2473c2ef11cd2e4e2b48c4c84f324bc4d0895310ca263c4038b81031609e43748691065222b417d8b9284f32684432898f100e238c2ce8efc84e709cc13c80aa974b026c5d24c7182ee0472630c09d014e06a2621c9a1100e12044c747af8faa1eba5ecc27d18f11f5607b80f10fa92f1e1468d18976b322467340e981d2129a5c9cdcf12192e160218d6c84470dac1114b75843e39e47d84b7390a60b7c7a34853879a3ebc2a184ff17690dc6679858909620f347d78f69094d088e1b88f47029a088a423c853108d2dc65e38118967b179c0d2833c967712d467e47a781e61e9a59cc48d1ca92aee06f8146954f163422d443188f210c2548cf2315c917e66d085f90f3129fe6c8858919e50c1e27d83068d9717ec2ae86ca941713d46f08d2e939b3eec67c858d08b2115c25b8bd9052227342c98f330c5a162c2c3858d1376282629f854504ce07124e6c28f19f127060788798936f15842b68b3c936b2cec5b8856516e926be6628cd0935b01dc70849678ba213c24b0c22f0485253e4a7896708e225824ccc2ef05c5124e5be845a888f124c55d435b889600dc1ad4445888e1114011499382f206ba333c16f0ccd255e068833104fd255627b817b09d924f67d8840b19cd035e0d180d69267089c716886e92632ddc2a04125824a2a42393c2ef043e08fa316c2f50e4d077e0b782b10c5a077a481c0791bcd23ce0158c8285bb05fc16e893c91e30264053842e91d32f3c74d8cf291cf164c65b48d996fe2e1464f48d592962eca236c43f08d92346296853b16bd21f65b98563167121c6306808090df00a405b812f00a121a60938b5490b30354217485388be2c344cc847b1011212e4e68a0a869b0d346a94847961a20844c9849113c921061f58dbf07cd20de1e68cd29033003c7b6430d9b3e156c6c1830c822b131408a47e18652310c61f47c98fc21f2443e80ef11e51f7e088813c8de31544669466d810a0d9c0d945c59f6e09a46ec44db8ad6) (ReplayFast.packedGroup 6 0x271460f8cd2976308045d84c939daa15124f7c2f113de050a634cd470a8d314605d8c5098933af44a249ef833627ba622cbd10a89310e7d48540982b099c11245438a82150c03d8c8893df2fa462149a581623052153c2a7176125764ae89ef13be11c44d24c439dfe04fa61ec291023d272e4e5833c98032f1c4788c01085d000e05c824904e219943008c3100052f7e63484f08fdb0bc45f487ec90b3100442c4b4f841e3f4419d4199816e0662153c203054d279620184f0928b25144f283a907362a4a4f2ca99073a2d3a414c5e717bd2086414849108ee2082414c82908fe27924dbc4b7136e115a4dac1b7131a29d243ec87d136930ae2c582a8978f02a461549c392ae23ea4cccbc11c5125165ac8a9507462d2233ac67512bd20fe29b88888ceb11cc4b2447d9fd23b34344432d891239520e4c91f118e167c0e48bc70ab6270a0e4c8fb050626ec2cf855b12de309c0e4888d01ee275a0e4c59f0ab616f436f86750dc2197447d8283184e10740e585b7096e344467f888d065a2a24620836b03920acc4f4894508fa34fa0e4c58d05de3ba40e4432d8b3e156c2de86e70d861b7c5c189f3107e063c78b832c89bb121426e482593b611cc4f64303904a0c0a17dc2fb046605447cb483f907e278c247898e907f11f44cb8e7b1345086e46d885d1e2a257a0eec55f0bb907265be858d0392086c0ee8e3513311f565bb82068f5f1f543d7883e83932df410d81c898532c140c8c1911c8238344b44c0987220d4422d4197817e065a5bac2ef16e90f2625883c897930adc75b436388760d8a32ac04d0ca90b6616c8e46977b01d4614416d82da3cea376c0290dd92e4e2cf8efa8fbb004c3ee4b6d82ce3f025b5c1331ba1065e0b381968bdb01cc2f646218266188249ccf0516d921ce5b58e948fdf359c568419190ba1edc0c888848faf1f5c242847910e51fb608d829119f112062408473091a1fba240c7ed090224e2041c0831c0128d61c48ea2938716f436f86e917061a444e1855f0ffa177c502481b8912125440d4a0b83ae0ab24fcc58d06c627e21a5c28d0b2a0d2c0eb8bbc93f336dc75149b785e2163421e843b1d7121f64db887c8ab7255c2ad49dd80ce272a11ac2351a51272e6ea8183028127060eb8fba92af18b4463455b91f6156c73e8957096611741b289ba92af255c6e9495b8bce31124abce7d070625464a889d708e627a24a8c9d71caa2232475c5e7034a1ca22adce7d114a26ec65789f30ace156c4754943834a050a3ccc0f70f3124ae17982770da923ae5028e8713d1239e0c684dc9183395c42848a78212244a452c5b71fd90d860118361092517a672f85e89067276c246883290ff2774246883490eb277424289f88e472294391482d86d20d84751423f847e08ea3b6c5b70ed911162cc85de829711140a58cda904b11f424489c6904712542448814903f3184277444381060faa089c44302251f6619e84f1196a13da15cc2b9027d0c560868315057d1f5e43f8874822716cc089423f9ca608fa3d3ca9715a204bc58241af813a029c0d7431b86363dfc4e3477b8bf22102391c825090a205235bc4ad0bb11ab644b88b91cae2302297c52f1401071e0e385428c63162425145f981323aaa226c44d0de917a66e589ce86270c4c18a80aa89870d1c74144a989960604254443187ce3f0c1f54303931e11cc4c242c985921f5c24088ea859311cc24687d88583208c23984811035062e2088261015504de1bf80aa821304dc2db82c9021214b40c584310a5620b44ea80f1091a2b420c5c109026e16dc77b852c82130b2429881370212097c16089a3100e16640c589530d923eac49788e31dfa1d547c8418b826e0b04084853104be201c164818b0eaa14c44d185991f222e4a164c52b111614c443282c1870604da12fc5b302221e9a09bc52b026e279c12f888a850f0da45be8a8884bf14ac12f88f91b9e231212fc5b70a5a14ac70b8ce713a9073e0d3827d067104de2988109026e097c4c789ed0d92073c2cc893f1f56207c47a83031a1a271a13cc3091d59097e09b810904be3eac364859d1a1a359c13c828705820be416487db11da2704356855b0e450b26164831b890211cc40a42c98d9238ac78f893a858312b40f785b11fb20b043f5867b141616045b884c309490a1e43b88430f6e0c0c42a427991fe276c41983031291097e09b8109039e16c40f788a70d9214a42568c091772312a0e7c1a51a0104de2988137131e042412f881f050e343447a89c7091a17a209bc5b1026e07bc18d853112a616dc4d1827918860a4c0e782f9059222b476d8d7c863707bc2948c090a6221943ca831b11c6385c6868984863716c40f788a70b2a0c6c35b45e988920b1614e8d671c5504de0f785b10212097c14382c51a1a23b44af88151ace21dc4ed818b09022e0474481cf0dce0a0417c8631059203fc09b42c5889211cc6b385f8850f097c25681ef0b6214a41458287058a17a46498183035231243bd8be9076e174427b425f86fa07bc2d887950a52019c3bd820d114e131c0a18ba104be09847e648a7852e3bc22f4c1ef057e16c41608d930a521e541be83831d22046402f80a501321dec10684c704fd10c66578bc8839f2f843748691170e158c1934109839e17a4218852b13e21b2414381088d930c2472c41098a56))) (q (ReplayFast.packedGroup 6 0xa943f982650b6a216468081af1d490996147822903ae074402d82a705ea0bb40df83e91a0204fc6de8ba50216322413243e9837e0a9c17682f50bae0e243f983190f990e161c282aa84530a9c17a82ed037e08a21c4c71708b607440eb882886fb141c1c4428f854e0bd4463805b054e06fc176831905ea175c2ca845d051e07440eb82a507d21474033837c8a3b165415382f5037e0bb402d828f03a20a940eb83e90bae117455c85370782100428e8d01027e2e940698b968a3b0c641bec447136d0a3e27f8ab90a6e06fc155828f0b1a161c02f837d0b1d096e27f8d430f02096c2a08ba3027635ac28e45178bf203a2147c3c104221e0412d8c6284530aac2c5828f0a2d016e15382f500b6231a0e3ce971ba9016e02d82a705ea0bb40e3802104510e1615382f505da06fc2c5828f04ca026c12d892d1262082202dc1bf070a072402d8915054e0bd4467477983921e8a39acf5109e11c5e55382aa88831e1422d4385854e0bb417a859515720e140e881d7054a0a442208bb8870b0a9c17684ff05ea1654155858d0b0e28241e689a680b70a9c17a88c7054e016c0e882f505da0e1411443ef9dc61dea1c2c2a503ae074417682f50b2a0fa427f8bb90f8108a60e383850a0a1cd202dc95705560a3c2c582a70bae269c55a82f505da06fc114805b07de145e38b82650a82096c3bc43ef854e0bd44d385d7156a0aac114805b13f20bb42c5828f037e17447eb851680b7308c01f805b07dd145e3f983191152050c5d282251746145c2a043ef8bae3ce41f749b78fe62d0a454c8a916850e261c48c88870b0ddc0e38353070a260a4d3c2a705ea22c2496ccbd125a082238bc7d3197a1c5c1358206922b178c7eb4907815238f21bcc37d06f124064c180a904c91f4e04d809d0ab11f2e7c58f951c1d1f163b689a6854f3b6415347c3881e156228bc51704210de61a7837913050a9e31682a6855b245448382fd0602240212ec53700ce3efc12e820c854f0a9c46341bd80ce14e47cd8f41037a37547f381af01a63f8a153c8b1054e0ab21c4c07901420e22153c1d703a20a9c61587c18a8a305429f428990621f2c3e187d30f8a1f047f2828885e30bc45034999836622c242cc447168506f60528781037906463f18319035a06423e6c7cd168520a62c48f5916f906460c88b008fb30724467425d84ba09fa3c8c4b51a791cbe2a9828d839224144258b4684530a3475182290e5d071e1c78d7106ee02a40e3478b8b520e4a3c0c0a5013209fa38bc27f0e2d1de65c782068e6b0e4c76987d88e5f162c15a8ea28a8f24ac4584543879212c46038022837f18b44638ed9037d0bc62958a00837f0bc45f481be89e71de43c0879108de1e2a0dfc72f05e20ab431689c11e7e06fc15388b0898b101c2a343cb870202aa1c4c5050a862eec2ac43878a721cd215ac3cb0a89099e08488c8837f141429f854504ce06fa154ce2309490a4627f86f1037d04a654c8b0702522b9a132c2251885074e7d5862d03a63eec0ff803d070e099417881d11db20aa42c6858b05223a8c1c482b517a22f1c6338d5c856b19441bb8c4a824b049456f4113803e044a0e9cfab1f76074c7dd82b505e20e1c26282a905220a3c2f382651bde0bc475883890a762d3a262c38704ca0ad417882a9105209d47dd82911d62266419882011db2179c2628b3b10b113166f782b30eaa25141b684b509e6131469249998bce0bc419e819f11770e1405548599eba349215ac265157e0ad21f4cab908810ad67d589b7139a0fa415a837705e2282c0e981d103ae14ec3778fad169d0ad64e683e9133201e403a8d09056a33c455a43e9936e27341788859146a0ab41548c13052222ec1f4834f1d6128d6007807500f61bbc1f449b7939a1cbc4db49cd9f5627324f7cae316820ac459149cd939a2afc13249cd884e27344f78ed905660db429d8944941714ec10849ef8e5e266613282f1055a0aa40eb8a349177282c5b4444189fe388422080228f8f1f1c45d848b0fa121f609e8d78908f2bac5748a86837f06fc2a248219cb60c24406cedb057d145e28b82069013105440647ed97721fb23eccbb918d109964e68264870f342415a434b91a20c864238b0d1041099617882ad069609946a081ff14820ce404c809b1f563b6419042658696074c611826512ad0a9e03d83cb1e7d099617881ff0daa0a9c7048203070e09942138d4710f9099617881ff0daa01840e981d1007a20244cc83730692007c28283eb1926194413287d893332ee41f44809885e028c2028d391e7d0e1e17881ff00c2074c0e8803d1f561cbc79f8bb909fe0e1c4048ccd1b5520261858c448a43200c468412d964a04b456e434b92ae0d2c5dc8d471f7a14fa1a5c34b0a42084428d82068fb33b6411245218a4227bc39b880312ae0d2c5dc87ed0fb2083a3f6c51519a51f660fb852310f914861788521167620a46a2452193de3eac1a5899906723b64600434b85e20ab44f78bb1100623444f78bb11f561cbc10081f304ea09f44ab84ff06960cc4290819f196e3b1c6694521900606ac60f8bc102ea375c159838d068e352a1a5c95713de2ec47d5872f04ea09f43f682f10696179c25687d886972a2c2908c1f069514863b688088697200c6098bb906960db46a5434b89fe334c2a283e90a420d2c6a14c1f91e2) (q (ReplayFast.packedGroup 6 0x1f4644887d111fd1f562a58a048fa303dc4ed47cd8a9220da262c4ff196e131405547c185260c241758e688f0b230c3e8818d10790f1e04e83c7083621023c0c5ad0b2217ee2c4858d0bf50dd676d83750e591dee20a8540889b11347354779852633921f6cbb91b920fb2282c50511a91cb6257872c8e5f33cc6c88faf1e8e17e40c089028e5b10e415441d799e60f340eb46f183de399a009c3cd179e32c43e0801318411ade14a8d6288330f345e78419130616247a38cf303023b8a2d7c08509250dee0cf8f36822b07bc08889fb1b0e2e3408a837b0b5d18be0f785b106723f646c9884883c7078c138451f801e006c1b98ef4898f0c747db4443803a0a540f48ece83af075c29f42ed95320bb4558429b85de087c1208551056a0a6a0d9c1b31b221a042a4862e84470d8c21c82231cfd0a6e14d84c684830bbc10f8dc104820ad403a8085053221cc483851e88430904316808505310f2664f81911be1087627f84b106e21adc1e683c90de2334c7d7821d0046052c65b842108851ca60a28f4684f712d43858bc30b0215f413d471780ce09dc179823b1f7e1f5235bc08506ce32c21b8c3cd1f622dd42c4837084f7087c672893d04f60c2a2a8c21f1e3a154409244c180b6239443584c11366395c38b44c180b623944df842512b221ac35b8911021230fc32a8935098226ea35bc6b701ee1c5e68689a88d6f330c6ce46638bfe015a32ac6e10dd219ac32e869108f918be37d8c9e85ef08bc17b44c1852622c41208ce51b82147c256893d09820f3c318462d99ca2fac6e0448b8426381a0dec1090379109668685b5084a122a2dac05b11c90c7e0d285e700ce0c7a2c7ce2b114d151e033858e884b151c21288b08a8f151c02d88e50a0f141c407458f819e10aa297c52f1345052e008814a84ab0ac412a42b58a0a0ad201ac0350ca9052e04f814a86e32dcc1b84571872e253a2a0c5a31b09095612a8aa285b301dc16c451f818e2ef228ec48906c9141e73789a889db20bc73789d6891726cc4358e57135111063f88855167224ea212c5930e590fa677284ca81af109403180d68797279427b41d18b6607421dec7a915a90e266c98ab7057d0e160d287de86eb06146e641f183e22d521b2c0f70ae22f8c2dd431f9396071c2eb84f0862f2fb478a42f59822198a074c3cd1b2212c47d889830822029c07442ed8d8e32e2174c143027e05dc08f42ab879a36444c187d3080a2102153c81b1316123440542a58bce1ada147c4ad09490a360b8862e846b010411a428b9c9a2762144c9f5111e063c4b84287910e21ec237888284cb10347f1425d812e01a20fac1f5057d096e4508a06846727ac4ec8d2113e908a62eb896680b718b402d41f190121ffa0e8c80d05c906fe71b89770949016e4638ed900b622c41458595079a0aac0e887c10b12160c7a38cf309ea06fc77741d78822260a0dfcf6510a506f6295891c836708cc5bc8213028a3f3a0c8c4b90a9229fa0bfced71a1e060c172412585c60c7c171817f05d1048e05481f081f7122c4ef405b837e0a9c176831905ea0a7402d8397024604940908067032206f47ef8143027e13d40d981c90aa6212c4828a9d15b22bec01480dd00ae17fc60580fb02aa2e1455941b3854e0bb402d812500ce04fc27a85d70366064409182f5045207440eb828d190203947a341bd854e016c0928067032206fc09182ed05ea06f43ec825b03a2075c1468143027e06bc0858c8484b706fc15382f50322016c09281bd04521f620d9ccff028604fc0bb8f5a8323016c0928067037e048c15382ed05ea17447eb8537032206cc12d825d03ae050c09f819d09ea0c5c1e581ed041e350c1a383751f9e1f6212dc5d70ba23de20c8c1bf054e17447eb82f50fb20a9c0c882a503a2016c092853700ce06fc09182f505da16541488f33028604fc5d28ba301ca147c107419180b606fc09282a700ce0bd412e8fbf013602645d08383055630f409d412580b606fc15382ed063206447ef82650e5e0a2413281bf054e17442eb805b0246064412d8fdf05ea0bb414381d103ae1fcc1468c81083e13b46858f5702490a36799837d12010a2613281bf054e016c0c88fdf05da0c64397812300b60da40c8828703a220a45444287845209960df82a70ba2175c02d81230322096c7ef82f505da06cc1c1826484b70194330825a8367016c7ef8123037e0a1c3bc81b2850f2ae40d9c82d050e0744155419180b60a9c2e88191036606fc15382ed06320bd43f987cc8453048c02d8385077a08a20d9c12300b60a9c17a83651161048e091805b054e17440c8c5391755048e0c881230aa606fc15382ed06320a32091c2a705ea016c0918289116217440d98c250e510a260c8812300b60a9c2eb85d1037e0e1411483bf00ce019412dc955035213da0c8c2a705ea231c15382f500b6048c0c88c231331064615385d71572016c09184410a6e0bd417681bf0b2a0e0c0c882a504ca340409f825b02ee083c6b5851e84cb175c2e887f3024a3d5c08e817709e1049618c81250511064627f8537041a2e3c2918540824706fc15382ed06320a3c397805b054e06fc17682f50bae0e241328c2300ce1fcc0d6831907d213d4091819087d306b45528b430e462b2c59f844b10f5099615385d7051e0e240df805b05da0c6417a85950452) (ReplayFast.packedGroup 6 0x90c4584047808e01941908ad11a1a08e2032c5ad0f02171c2e7845712521fba023c06503de0d2c7bd8047000607f40f781ad084e040c49487a703e1040e4448d2d19d9011e0f7834b1ef6000c0d68047125230a2023c1f703fa07a425b81030b5e011a081c1e906d62df464d406580ca24a43d48ad0816710142ac4065916207bc1b1839080bf17fc2f9835e808f011c249400380be000c059812902d6040c18783111716067c198806501562e2c20684ee833f20841c3819f06460abc11c8ac515922b3c12480c104e219946188da50ada2b0c1018ad4837726346d2405f820605ac41081290166179c00183870646338c02f82050f520afc76d867b14622b540f18edf003a140c08c8ab705e2029c5cf8ad280bf017c2f38ce3057e0dec08c801d03b60ee41044103800602cc094816b03760c440e78bd907e20cbc1988277061e2e2c41084cd070e0e5c08181090f522a045678ad5040223cc561410387e20e5c11c8a31158a2a045678ac1020607145458830838b28c476d82bd023222ac55e81c5158601bc0b08ac70056093c70e41cf8252000c059816b0376359c187831117162b3c2b58ac88377179c19182bf19c63b6c0dd81cf0f52078e1578ac515962af419f8ac6839f179c67182bf10423b7c00e8295058e2adc19a82288377179c67182bf06f608aa0b5c1290166000c0f5816b03f207f41bd8b8b1ace2b24567856d15a905ae1c3816b06120aec5428831033f04246b38ad109020b0471982c882d7067c084816b03f60c6c5af419f8bce338c1c38239117e2b420b5c1090bce338c0e781eb06f61944055816b098207dc1de416b8bce338c1e388c6825302cc00184b315123a742c2843d06d2110c1b040b380060e1c0b5844715a202cc094819f04ee08141338b5e82530e1c22385370251067e001838702d6111c568819f03760e1c22382f9070e08e43e48789170d06ee53181030ca20ce415f81a79db605dc154419f80060e1c0b5844715a202cc0fe812982522d7a0b5c003016601941c3819f096e05ac0ff8278833f164c02f8c4d03d2040c22b416b97960392059c003070e02cc22387ee816705ac41080b30006164c0818277070e067c18881a70e5a12bc0a7801d0fb1069e22b84b704f1067e1ba82be82d702cc0fd8003070e34342238b5f15a204a608482388167000c1c38397016634342238a97166a0c8c56880291e42315c0b541038b0a17ea059c0b30612000c1c382bb1a1a111c59a8ae5020605c45ae8fb30806104448740e58b9e2bca059c003070e02cc072844716862cd4572816f02072b9454b82af150a2b442aa80db020503960598fb70ca2115a059c65106723b6c0bb811901ca0aa2001c19f062204a40f781a7000609f410280690022005408c8f0d1d09000e0d3819f0166179c001830f0682175c5ef84f6834f04a405985e70006346c0cf8311061e16c4221830917a22f940d3827d098a231a0d3c5e71a3616c422181ef0682081c0e581db1bda3d0c00881191f6a2a2c6ec88a31a2a1eec54687ad0f7a169c3d54003825207bc0cf8309062202cc5f28323034e0cc475d80031af229040348dbb002204646648dd91a2a200c17a4003833e0c4418780b3034e02ac198812903de14245f28323037637645448a8510062a5c59a8003164906ee18885e7023203947284129833e0c440598be5055e078c0dd8d79025209f4102852d00d22c1c558801102322b543678ae6825306ec094822484f313044de42258a7614b475d8b370fa6033c5b2856516b106ee094830906220abc0dd8bd90a7614b41f88b29041a2a64583804d1a8602dc598807118de093c618861902c605845738edb15f106ee29d820e8253179c68d830906460aec5c781291af207e40fe852d15622c1c59881bb166e2b9c123804b02c6186a094c3090bce346c15d853b0a5a04a43e741e3833e02cc5f281a70662078c29d8eba83c702cc0d38be503c601a401f8e9d0a41078e0f4819f01660cc45f288d10a76200c10884b303c60754626419f8166179c5f282af19c6067c13c8339067a09d42eb84f709e231ec63f81851fb20afc6998a8b0a7614b45c78b0715322be40dd8b4515ce2cc405b80df0ccd067e059819f044a16c40f78fd91b260462112c0b3033e073c5f2822500d2004408c8fb715121482112c0b3033e2f9411288d10a7614b44018a6709660cda112c5e719c6194411282bf0457081c08c801d0022076a112c1e903c7234429d880304223d0c22e41bb87e20e4a0b5cb25166a092454b80b904e102ce5f2832106460abc1158d79155e05ac187831106123dcc58280b1069614242d881ef08862c940598277166a09240f140b386460abc1128b2f037630c433280b3166a08145af81090f0905ae190816b11a108ae5f2832104562342116c109171108ae2d881ef0d92110c0b5830f0c5e2cbc5e8822d0fda08aa317c16b062207bc5928a9706460abc6378c31183619942fe862f160a21bc568462f98d606ac0628b3501662aba0b5c1ef164a16c422186c90a120c8c1578b431fb218bc7b88edb04ee3b7c3298af702d62cba3c4c7c90a961ee23bfc7950f121dfc3ce88b70f4120262ce8e44858f179c19e819f058d1ffe5fe84791ce517162588d16898f171426347f38b5a3cc226bc4bb09ae34746cb47f1880e36aa3eccf4308b5))))) (q (q (q (ReplayFast.packedGroup 6 0xce4096832500c6216c0c98b7107122b74080884c8137026c592412d96362bf458e833910ad026e04d8a8f01862aa402c8afd01a2026c547813501022c8c096805915fa024c000832109aa026c54780c31bfa2aa2190c16502c62c7417fcbc915b904d60618aa9005e2b12096c05915fa0004049858b0b0e0264525812102562dc456e409b80b22bf4000808116460274027836101362b740b18b2509aa0d1c1c683b101ae180c3228c8b01a20c8455440cf9b8e2bc204dc04f00b2000404980e302862ada02cc09d0136026466f8aa901962a3c18888450132032c54780010126162c2c38a4b02422dc4096400181022c8c22f8059163e04d40678a8f147217f4313846b164a2b740008b1d147a2b12124cdf31641033e09a845f01022c8c05680c301962aa457e846b164a2b7426a8163019e2b1209ac13501962bf42358b2502562b7209aca8f08d604b202cc45f01022c8c02c83f707e62cac590892708d62ca456e8249151e04b409a424981022c8c0668152826b2ca40408b23013a026c04b813515fa353c0a9c56d163504d606b85fd0c4e3dac16440d7951e0c446294059964a016409a8a8f0492035a09ac093012e00fc1a382991d22300a06bc059151e0d2c06b8afd0622000428c860318a5000606b8afd02c6117c049831101022c8c05688790d9a3dac157800115e234d4191833481af117c0498311013a026404d8cdf15523d7c2fe862701ae2b747b582dd15e1035e04982b701c632fc0d08ebe80b3027404d8097163a016455480d715fa032c6a78b1b049604d40b7834a826b2a3c013806d062202b430a40d7963a062409a8a8f019a0ce45928135151e033458d83250496059402c8aa90622020459184d501ae04ac1a540d780da26943b1875f01ae1c0209ac16500b22aa4036845f01260c440408b23015a01240138b2509aa04d419a8f3d0bfa180c313869f0c8a094417f81531aaa2bc456e82e109e901660408b230186031c0628a8f16362bf4192816500b22c9219ac4d5026a319479e4093866a024c5478311108a024c1b0ca8f164a09260998ac48127030c0658aa915fa024c068c1571589024e0618aa901022c8c1248b1f164a032c57e84d5019a2c6c0688311015a37dc30786130c8a1aac20b8565012615b45958b0b165204ac1dc81f1069711ac56e4249819a2c6c068808116460274525834707660e3412483418ada2ca2190c0c7041d03460408b23164e034418ac4cf164904be065832081a30cd418a860d0c0204bc58d80d1019a0d2c5474315964e0c541a0434b95fa009c1888f3d16490d0654780cb059a2bf219fc86f15890cd65548331818e2c6c097c081164615942b68b2b025e2ca2197c46116490c865478315804e020459183f519060c460408b23164a0e9c1cc83a5151e2c7c59480cd0613249c17acb1b01a7159459540cf82ae305c783408181022cac0678a8f01a62c94173c3a107562c7c4938b2881a7034c0678a8f0192211455442c9893e2bc2097c5150fa5034e0678a8f01a604bc57e4081964a033c0648aa901a62bf41648b1f151e009c1d08f3d0bfe182c0678a8f01922aa401380ad01010b6616f8b18859b36b456242c99ec20ebc06a8b1b049a033c54780c91552009c03680d315fa2c9409a82c919422b7416683fb16420f4c25f8426859b058c0568c0e8593033c54780d315fa2c9422f80d51636093402480c9155201b40568b2709a20ff40b386be858f2bf4547812f825e2b12160c813031e1ec215eca370bb10aee02d88ec85571ebc400886301de237a154c2f319ca087c2808b75056a0b9c2058b9f05b108fe179821f0a022dd420587d3173e08fa14ac0b7191d088643b8913172623b20f9c89711f6236c6d086e90d220774469810903e6157c5c481e785f20bf40f341f3912e23ec1938c4705f2079e3bc88d683bb077446c41e1897616e43ff41c389761b9473541298076138c11b8c2082370e5c0948ebd072235fc00f811b108d04960f381c30249074602d88fe834f03740b641758612069c19c865102ea109418481a70672078432881750f8222ca0bac17505263e1c3648d27044207840e8853f0c62335c6d780c51081074605987d31081069e0f087c11192074417582931f0e069c772840d17b1069e0848b630402069a0e8c27d02ea0a4c7c38309052a07cc0e887eb062a36aa14ac4b9052a069e26081750d92069a14ac4b902ea1b240f087c11166069e258863101d105d63648d2703c21f0429e81750b9e069c46482ab0981069e14986c906120a5419c81a71a0a22220d3c1750bce173c2e68d270a7a0a4c1108e5b18be12841e781a7034226b214ac2931f0e07cc0e88315052905d618482eb067a396c19d82931f0e05d414ac3cf17b1074618482eb052607446f04287834a03944ad42718cd61abc13842799e3630e2138c2a10aee39c212ec00f04b9099e34886730d0211f2127c7d7050d0926233851284571a144a240e9896203a415542298aea122c1664225886a168425d846f1cd61bdc35a8462841311bc25d84351cd6119437a86f90d5e1b0c26c877483f72ee46bf8ebd07cd07c628a8d4683c70fcc36841db826632e20e7c6931be507160168053147202dc57f41bb90561f9c18087f8833f1ecc40e416b9a5a0e4c6bf881e82530e4c1c8809d1d31040e12481ba80cb) (q (ReplayFast.packedGroup 6 0xbc005807f0c1a188c07e8199151e071404dc3a501362ca20e2c00900162b140178b23164a2c840cc8a8f016a01fc30986ab07e6105c2678b27068e0ecc4a58e8110cd06661d3807c80132c8c58f8009032f0e64592400996462c7c0058ac5164a37dc3068623016a112c646800909f1064e562802f001601f2093c00119b100ce1cb8349177200cc24d819319fe049c5474033872e2ee41a48033032e06641ec81c480670e5c1a48bb90002073424e80331e9e2c8a019c413072e00cc67f803f06dd07361cb8bb906920f4c1ec8033038b33fc09341a980da2b14005800101b605c460e8ed1048a18a44d6860b1b5a2bf20ccca8f03260e5c0cb83d30065065e6e6836c83270e5c5dc8001164a0e9c59183d3093e2b6c2144163958a3c1c5368628829f2b140a880dd00162c940a78c8d151e058c58f4153958a03740b0815282c70d2401f83bb1b65053e56281611e5e2c8c0a780b71e4e2dac5938f29163d053e0b08ac501ba2b740a78a8f016e1bb40a9c637028d053e0c4813d15ba2b1406e800b0cc22c7c646861f0c4e3dac22f8b0e826b02f463b412f95b60a3c1ca8f8f0b0a149a093c03f06e5000e0018347024e00fc1d98372824f000c093812f06da12d41f6412f868e010c1b9412796462a3c05d8ac50052002c1cb83b100a62ca42fe86030c4e1914093812b8f2a00042b68561163631cc5954127964a1334562811d164e13bc785817715b90476562800b030a05ec0c08add15fa2bc40a88fc4812728e462e81e280072b1458f803716462c94225839900062b7406d809315fa13bc0b18c0d02a2049c5784093958a2c7c5918b250732112c266800b012604740018add163e2c8c5928399158a112c5dc898108c22c9c4bc84e107cd04760958b1f164a2b14225800b1029000e5628b1f164a112c005811d02ee04b45db81390e06000a096cb1f16462c941cc8ac5089613340058093951e28e4049860707821aac0f1883f1641049e24f8dfb164104762778afd163e2c8c5928399158a112c08e8143024e218c095c3b919dd049e562800102ae05445548af100760224256849f07cd0476562800b1db61ec40a88af0823300b479e40d380160e5c1d98a8f0176034a08bc3a11649035e1ed80d6806700cc59140e7848a02aa071cec51551035e7c48b2081a70f6c59083f3194903460058a8f147217f43498df3164210244e48e970995030e22f8461071a10345934093801628e430386ab0c061a5c24b81e308be024a056c1ff02a5009e102802681370814184409397722c8202cc34506ad00462008e288017002c1b0400380b6000c08e400b80162c8c090866100b22bf404984e908ba002c59183b7002102561ad8ac48023024c592805915fa04840008069158a004402d812705562b7424a8177023237bc11c4093958a2c9402c8afd024e2eb456e4063846a0832005c00b02420d84562805b1af233446888d66807b3544107400b80162b7459281271589002e005812100b22bf40bb8119002e0474000805b000606a2005c05915fa05dc0058b1f0242000401e811700222b145928133151e0ecc034403d807a2b1402c8afd02ee04840008a4b18d606a46f787551f5608e40848b29040223bc260403d9636002c58f812100020d846dd834080672a3c018c3a71649002e090800100160e5c1ce839b151e2ca40348205002a009e58d8dc501a5002e0058a8f004e2aa2005caa90066018c007803d16222b140498b1b1bf200c4306800b06b1024e019805915fa0204049869906be112c5924093816a016457e81210c1a1a9c6fb841702aa13347028af080c70484000806907722ca40318aa903fe2c4401980930c921a646e1800b0399024e01980b510e102061fb83f516563be4593406382a62ca202ccac502622c92013c6c71e55000602c800115e20cc45548155158900060408b2300022c9c1fa80930132039c16e814f163a0b840b98b19004e2aa406180c7018a2a3c58d8afd012a134c1928645058e0662013c09300b2039c04c814f05c22c6403882dd163a09440008b2702e6009c54780cb01a1009e0408b2300022c9c1fa8311004e387202cc08116460004593831500c62bf402c8aa9000204bc593406381022c8c0008b2707ea024c056809909a6059c04d8b1d00c62b7406b84bd0d0e191c0ca812b1649035e000832f164d026e0008b2701022c8c04d8197064a2c6c0668a8f1e4e2c9204dc001164e020459184d307ea0c440568e250c8d01660408b2300022c9c1fa8093015a026406180c7018a2a3c58d8afd0092134c02c8063163a0ce4192824b032e18fc3f484ef0ec9018e071816717920adc22f8117097a04843438647032901660408b2300022c9c0628afd09a6030c0568add1fa63f14321860101ad0006049831101022c8c000805915fa0c8404d8b1f00c62a3c1b081c5005a17f42ff86330c1604b457881351bee3c3c55480c716360c940a38b1d01be0bfa09ac05915fa04b45788151158904b604d8b1f0622020402c806306c22a3c0e285fd0d262c8c24f824881a3034457e406380b22bf40618aa901a2026c58f80811646030c55480930002016457e83211bee1824319806317920b7456e8abb15e1018e0408b2301862aa404d8b1f1bee183c32280cd1636024c000805915fa0c842c58587062202b404c8a4b163a) (ReplayFast.packedGroup 6 0x2c94593818900062c840398ac504b2001458f80ad155200bc058800701a2030454780b50cc1030602480c081a32b140568aa902ae02c40028b1f00a22c7412c8165164a2c9c0018b2100e60e5c0688a8f009218643768ca115b903461cb80ad1552001c0028b1f164e0624000803f00d202d6794813c815b001458f8b25164e062405a80d1151e010405640d180020e9c51d8b22816b014458e825902ca2c940018b2100e62b1405a8a8f009200a405b80c1980a3cf205ac005163e2c9c0c48062815b3b1459140638766328443e400580a22c7412c8165164a000c5908073158a002c225805f151e018c0028ca71552022404ac00316420d1456280370d45023634983c481130d545928399073e2c8c0448b2880c7000c5908073164a014458e816504b2017c5478355158a018c1cc839f16462ca40448aa9016229b430b4089872e2c745928b2703120f8c6bc820508ba04f458d833908d632a419285350ae1018e0018b2100e62c940288b1d02ca096402f8a8f158a112c1aa8b2700c602fc0588b2315520edc1f1845d130902060018b21068a0252031c003164201cc0b28259068a2b1422580370c321a641ab405f80920e8405b8c0502310146592800316422b1402f8b1f006e112c1a28051151e0e846c6811880a32b14592805f163e112c593800b00020144595826d19662aa403b8ca701ba2bc2028cac500be2c7c01b8b27030e000402884031a762c640c4825300c632d403b807515e2228c55486fd0da5018e0018b2116322c7c58d806304062c44698865f0d4a205a031cb1b0ac62ca202fcb270002014402f8a8f00c62ca43ca8cb3196a2cac2b18b1a80c70eec0c38001080634ec58c8203040a2c4458d81b9158a00043088c871551017e5938187000201442018d3b16322c940018b2100e62b1400580b700be0b9c5958f611e52094c22f8ec915b9017e05b8ac5005201445928f3d0bfe182c7628cd5155101465928b2700062c84562800b00022c8c00380bf09aa2aa403a8cb316560144547802901260e9c79e8b1f0bfa181c2b280430cae1aac58d80d7011608d458c8b1103723b0a028cb271646001c554800100ea32cc5958051040a15845944051800e2aa45938b23000201d465982f480832c941cb83991af22c7c01dcca10279001e5628157000d00ce3ca80010ada158458d818b1655009e0528b23151e02ec0248001007a2c740b7820f010231b45ca8b18800700cc55480410076009c59380ad15e22c94562800b000202241eb83db18822c8c58f8399099e112c02884970932117c23085b700062b741278bad02a22bf2028c4cf07ea0e6456280dd00161aec35c86bd1816189c3538c8d1e16105c0a88add01822bf465d8b1a8083009c593803315520f0c02880b500c5009e56280ad15e203740198aa9164a0004525804107ae0f6c1ee8b23163e017c0138a8f017618840a88afd02f636e409f846b025a0342013c04100662aa45628b2507b62c7c225803707ae2c8c1cc80ad15e20374005834f004e3234312869b06bd009e5918ac502a22bf40bd808d0772009a046cac502a22bf45928b1f089631040008b29199e27645e7855a80bf00cc554804107b62c7c1eb8b230002021c5628b25089600dc1cc800b00762a3c02f8a38808300cc5548001011a2b1407e8b1f006e02b4578803315522c940058001024e005401d804107a22a3c58883a11b8e2bf46a6824504322c640dc82170cb6180451c805300c7018c591412780662aa4000808881fb00cc0938aa8815b02b40e240cf842a2c62056c03315520f0c0568b23016a2c9426783f5158a33441ed8b1f006e112c1cc80cf082e1a9c34c835e819f02b45918b25078602d456284cf07ea002c05f8afd02d22b74230828c816b2a3c05d8050815b00cc55483c30002292c1eb849f164e127466881e5151e014405c80b716362bf419b8237173a380a019c03315fa03f459382c900662bf45628157000e03740b081530c46053c3208635028d00ce1e180ad019e2c9c5478b25059202bc562815516d6064c0198b1e815b02d41db80ac816b101c5928ac51646001c0aa8af102d22b7405a81c5893e2c9a05ac0b507ea11840d4419997522c9a0b4c49f176e2eb42568d02825f112c40a40fd958a00bc592800b0162059c0ab84d1195502b65628b25149600047b183d3163e112c1ea834f080e2efc5dc83c3001602b4593846d1aae10bc26680cf01fa193457e40fd81c205f45ce84eb02723ed411e40cf951e02bc02840ad958a002c235849f15ba2bc40b48d6e80c70f5c1c583b5076e2a3c05c8063163501465928b21158a2a3c014800b00a22c8c1d384cf07ea01fe651805280fb2b140bb817d019e2bf2028cb25151e00041ff8051085a002c03e4051964a2a3c005805100fb0f5c1e98aa9163e0e844224051899a0ffc25c8b2500f62b1454780290016000402885fd0c06189c34b8f0b15ba01f458f83a10896125c24c845f1c920d3c7c78889165213fc0848d2f15e204bc1478933196e3a9c0ce8afc80fb00041d78f4e80130eac592400780fa001c59182030159001e5888ac50012001c59180b5005e327203eca8f00161b6a004c009158a00bc005807f006603f403e8a8e81fb002403f803f07662ee407e8d950ddd02b60568b2881fb0d246d8407f964a002459180b5158a))) (q (ReplayFast.packedGroup 6 0x2c740b9803d0a4a2c6c05c8c0e807b2c745938b2b1dc2176c3f587c4807710045948795006e001401e8afc804f2ca40028afd004e2b740bb812a804f002c01b8a8f16520ea456280290176014c2fe86270c02104c3ca800515fa00047688f6b02e22bc4593840d004e26b201bc037076600fc68686ee806f2c9401d8b2300062c845628b1f006e0d141cc844b1ae900ee1db8401000a2bf401d8f61007e1bbc6ca87550db900ee1db8401000a2bf4001803b15ba05dc09c8bad199632b201dcb25163e0edc0018b21068a2b14225803706ba2b140028afd0d2a189c7858198805f2b140058029017601fa003c00517522bf2002c02f00822c7c01d80051646134c25c8189000e01245478b2509de026c3b54007800a00bc59184d3017e000c59083f902ce01cc562800b00b2186430b8c8f0c5619640a88af1005e010458f8b23068e001c56e80510aba2caa003c001005e001c5548041163e010c043807501c213d4011893905960b7c0da80ce80b300bc0038aa900822c7c021803b00be2cac12680591635017e1a38ddb1d0501465628041163e00ec0284059848a00bc0038aa900822c7c0218001149609641298b1d1632022c11883e5066609fa028cf0708be130a020c03b005e001c55480051646134c0018b2107f2059c562800b068a024c547819700b600dc1aa80bf082e1a9c35486990c8a0d5c0ca80f7135e238201dc005005e2c8c26980bf00062c841fc8ac5072e00ec58f8037068a105c35386991e4a2c9201dc02f000e2aa40028b2309a600040698cd8805f000c5908073005e2c7c00283f902ce00ec592805f151e0edc5928ac500062c84002802f163e0144578807307f2059c01d805f151e0d14020805916da3e7436040599496117c697840119320e4c1a88e4b09e9014606e81511e5a36a4113403b805e2c7c00284b900060004122805108be00ec54783b70802326400d8351015601040be84aa80770914002803b00b20e5c562800108020ed45928b291e161e5456e807d01550166017804f00c50146047802f00a22a3c02c8063951e2c7c0028189158a002c592814309a2112c1d088051d3a200202ccac5005e2c7c01b800500160e5c02986030d2e2c942688d3680a30edc0288add158a016406e8af102fa025427a405980a22b7402c8b1b03fe2c44048808f005e2c7c002816700062c84562800b0002018c58c825104a606e458e8b2b0bda31d44e2864500ee01d42668aa10329018e0288add00b22c6c122807900c62cac12c8b1d0306318a031c003164200141fc8ac50a4a27140be84cd15e205440b640598002092c123824d163a2c64595807918e901460018b21005e2c7c1a28ac5000a0fe478386290d42000c1e28b2080771464301833e805f018c56e8ac500b23c1c3158643005e002c028808f1f8a133401d839702c62aa41f0842680a300140318add00b22b1406d800316420fe40b380730016014460e4063805e018c547808115e201dc0be80891649025603b8001048a02ac2028b2b04b2094c16c8b1c811301240018b21000a0fe40b3807300160004268840101ce0a52040ca8f12662b12031c02f00062c8400283f9158a2c94268805900c6069c5784063807e00ec1cb80050972000c03b80e1068e3d8401184370fb9016622f8f6080772c94017800502ce002c268803b032a014605880e2807719043058051158a00140b3802f09a200ec7a98a8e80a32b146d68aa8807700a479e8c2f191500be562815701c500160c4800316422b145938b25000a0fcc1fd8b23165600bc01d8a8f00523cf42fe862700a22c7c1d78ca1068e2b740618f0680a306245938003164200141f98b2307f62cac0178b25158a00ec54780291e7a17fc2f9844b00b100ee0c48b2700062c8400283f316460fec595802f164a2b141db803b163e112c020818508d632a464c81f1175e007c6bb8b291312042408f4041958a2c94225818900162b7409e80db1af2329c554402f964a00041cb82e7151e00ec58f839f165207c46e2846b002a31f2002cb25164e06240028b2b005e0b9c54780511646001c0208aa880a300145958b25005e0b9c5478397164e06240288b1f007700ec3304051800a2cac592802f05ce2a3c1cb8051164e0e7c594808903e22aa422f846b02c62b72017c0051656014458e8165164a2c9c0018b2100e62b14000802f151e00a405b8f3d018217fc301824b04a2182c3228b1b12060b3408e8181155213545788231164605445b586f3163d00be0028b2b00a22c745928b270312000c5908ac50002020404a802f04a2240c0c0818515e204f406e815100c6198458f83451e5a0d6c34d862480c72b145938005165600040288b1d01020254017825112060604578815101ba059459281891646001c6068aa900c62c7a04acb25164e062456280ad000e2aa40318b1f08960252056c04b15ba11ac5928ac51e520edc64c8b1f1aee112c3b44081964e10445928189158a002c52580bf016202f45918aa9163601d42928185027a3b140948d79163e3564688812e805f2c9c0028b2b0822014458e8165164a000c5908073158a000430b861d0c1617d41668aa900ea00bc0a88af1030202ac1308c59163500be0b28003164201cc34f863f0c321a640058c8f026a2c2c2668b1b164627141dd8081163d00160288b1d02ca) (q (ReplayFast.packedGroup 6 0x27fc27f809509620f3441b872f0a9215fc2c2858d087210c4704841303850256031809303c227fc55c821d1191024e03181e108be14242a5808d00ae08940498095013734344ec40958596133425883cd1a2203a42c4858319e63d1c2548bd70bf2380c2088be7113a1cec4af4093811a152c112805700c634444eb40919e2605443444063812a024404980630e6e26e2048c09100c7018c4ac409181221cdc04ac1e11379024e75086f70dc6024c4de8ea10df21b0c37d86910976377c4ac82fd0655024625d85a3012a026c4be854b1d4238c449b86f512fe253433581d311ba3c0c0488978813702344dc409590da023443040938b4611e42dc85ba811b11dc0464091895e345c45840478b6e3d2c023408f821216f2046c41509ad022e27f850481130e8408c40878a622022040c01d029501fe2a78fa680fb3d047f3407789fe0df203ac3970f8d018e0c7827880b3042461f405780b2254c02f890d00c6017c486807500ae24ba03acd0d1346017c486810900b2254c0e988e3150638ca031cbe51341017e02c8953055e1db44d088ad0b8a25ea02cc05f00b21db44d08063115a0bbc3c8897a80b3016402f4063934624bc17e806300ea001c4d0407580c63b0402f4063925e24344d1897b133e2194031899d09fe06ca02fc05b00bd018e4d189870df6016c13388e280bf238c4d18997115a25ec4cf8371125e21940c78bd31a1a2a0a02cc8ad12f60164497805705de1e444d0405993460bf40038ec11341015e1498057134604242cc85bd0dbe2e0c17c8b891aa615245bf4057915a33944cf40518b36378a021c2f9055208fa020c531083900ee2568d3c806712c46d788411846031c105400b805e010c0058053006600ec02d88d31c5600f607b8850807700cc017800b00a600c4084803b1b9e23ec1b2888c807700bc018800b00a60424019892b007627dc02088f706ca00f201dc02f0062002c084817500a61704370865d007627b449f80510b321b2a028c4b919e612c41e685890a8a129c6e78213028a0b5447a403b805e00c4005810900a600cc7e38dcf007612ec3e8403b8062373c08487ff0fa100ce018800b008600bc4e388a713b624ac01989ce8017016c021800b11a6244c01bc9171c2e2142005c03100a2002c4af89db000e0be43bc889c80170144084805b0062002c3e88c3f0dc21abc7c2847303e61e6442e800705f20bf43bc803a80170144084805b006216dc3bf80370cea0c0c2f4882508e619b461f88f511021954005893e806f38ac01b405180b6254447d404380b6010c2cf80570b7e1b84374866b0d22086c0ee805080af010c33a8057031220941808cc30fc1015e18185e9083e010c33a84ef09722094180830c80a70c0c47585e88087010c018802f00b624ac2f4805191fe1f446cc4043806200bc02d892b0bd2010c47b8049939e2fbc442404383c2271c47a8e57110101060e988eb05e627cc3c78fbb19f207642c583791e7d00f64408033110900ee49d80f710a900de7e388f4806712ec3ff40319076016c44b88b9005e03dc7158e17091222f445688cb0b320e0c462852b1b363bdc44f402f804e16d402d80270fb623ec47688ff091a2f8437086e70d5e1b0c6b38775089e114447a843306aa342c47488f6805310cc6794027853a00c422080271ace00ba013c031088200a414e85070b6e20cc4118723063612d422f8033004e2f0c0128e330212159c159841f146500ce419803108820a7419182fd000e359c18c8aca806313b4014829d0a0e00c441988230e461c1c13d8027001619b44c28e6f100d002e10f82b505de0a6443982f9000e09042a881cb001500c62768029058a276c2cc8be10dd21a4440a829d1ace088415181750526072c3168026805f36642c786fe80531f3c73788b8800f0424003402791b6257c73787fa80173a3c005841d0b7a247436f8b831aa6248a005c52b0ad206f464b896c801302e47d04007845a30fc37486911c7d00161d88ebc8007121c4f14001801600dc5478001072e2b140148007163e0ebc59180bb00a6181c355800316420fcc1d88b29164a001457e8417099e2c9c0bd8032800f00041cb8ac5006e2a3c014800b0cc62b14592844b006e2a3c0018b21068a000401483971b1500060028afd000e2c8c0008009033100060008b1f006e045c5474009958a00dc54780290016015c0018b2107f2000458f8345011a17f2003c0031642000458f8037151e002c51c81cf0bf9000601b8a8f068e000422f8f61071a2c8c1f8840d164e2c941d380268003001c5918003164200244938b2b07f600dc5478b25074e00045938027899e00ba000c0370062009c0028afd000205ec235813f035500c60038b23006e2a3c018898e804f001c5918003164200244938b2b07f6133401b8a8f006200ba003c001080210ac7b0800307be001c56e8ca108d2128a003c001007a2aa42008003164200244938b2b07f6009c0038b26804f00dc54780af158a00a4005817103523b44578862902aa1b5a004c037151e00045948027164600ec56e803d1552002456280db16521e5401b8a8f00163d7c2fe8627020a28f40b88b1d164e32d4107403d87c2351201dcb9b1ec210045948795068e2b1401b8a8f0052001457e8003164201cc005800102ee32840048b97164e3d0412283f90076) (ReplayFast.packedGroup 6 0x1ae02d806d00d61c82036c07300d601b436f8b830c76014402d8077012a23da03bc797043e014401d87550e861d2c2ce80b705f20c043bc873880e7016c035865d00a201bc038808680d701ac32e8dea80d71ccc028806d0dd21a44335879700d6087c03b82b508421e5c25b8051043e01cc03881cb053e0a0467282f9064e09bc393843908b60f6c59640778f2e19ac036803b0dbe2e0c03584c1039639d414f828119ea33940a682f9176a1524222879e80db1df403b80b100de18ec036805b0e82057438a40b18f2e0dc402d80b50e8d01de395807700de18ec03680b0815f130401d40878e7a341c3a54051807602bc04380510f25021e06180af010e00ec3cf8c3f0a620e0c3b6408780761d9c06180af0f0e2e040438fcb0e0a1db418f878c818700ec05780c180b21e7a05ac65d0c7601bc0368de9016902fe3a98e610e8d02f66f58746815f02bc37087330cba1d4c3cb879f017e02f43ac40b78bbe354c05b40bf80de01c416b40bd8dc219ac01d805b0e8e39840e58371098102de2a48f770f2502d60ae870e8163057438440af8ece1b8432e805b0e8e37a43ac81750f2d01de02d872080771ccc03b803b0eba1ddc1b887a480ef00ec38f8d0d007601bc0368783015e19fc31e815d00ed02be6f4803b00ef016c3a5403b815e1d9c037807100761c740ad8639185a341c3cb877306e21d6201dc79b0b2202bc037806d00761c443b285e3095a33ac78087570e7e37a433f863d02ba34343b0403b8f2e1e6c03b82ef06e200ec3b840778eb21e5c037806d00e2341c33f863d00ee02c438d815d1a1a273a058c06f00e2341c34086fb130e1e4c3cd8def0b8602c438c85a305a6152463c40b180de01c468386810df619fc31e879b00da05743b78d0d07923b043a8407780de01c468386810df6261c3c987970f3601dc2f184ad1bde3c043a185a305a61f343a040af803a1e6a056c30f08a902560ad870c811b01e403d80a101463e02040c4af19fd01fe14f88f680bf359c51885d8809f124420a88e68097103c408401d80b600745f288d31bbe17946af804b003a23d2025c09500be020400e804f0fb6023447b804b00fe23ea04ac01d11fd013e6ef8121003a179439b8d5f17ca23d402b810108fe046a00ecddf003a1cdc2f28d5f1d79012e2f28d5f17ca012c0d281c6803b2f9400e892317ca17946af85c7010200746ef8057122e023448c891109be227a00ec081009e17946ef85c70b0a00742c187371abe015c04689b103ae27a2027cddf00ae17946ef801d0e6e357c20a804f08ee35fc5aa404f8bca357c4f6401d9bbe1cdc2f28d5f009e007402b8d7f1a8e352c54d83a116a100760278be50bca1cdc2e38081050600742cb85851abe152c04980010a1a02544c7899b1a2a262c2f88bda812b00742f287371abe35fc6a4409387220e4c0108122809f17942e385850102007422c809315ae152c0278a04812717945d58d5f03e1013e141801d054219bc34e8057010217945d5854b0a92081402785291abe024c45a89f700ff17945d5820500fe0a1c02584030a8d024e26d83ac81031cdc50085e51abe1cdc5d580810a7227c446289e700ae338c17c84770ef5020639b89b90e6e17942e384df119a01fe2f285c70b061cdc074404b834a17945d58d5f17ca13c42eb80e5040a272a00ec01d0bca171c2c38cf90e6e23e40258d0d003a1cdc4d580f70096007439b886c809700742f285c70b06161439b804b01ee075c449404b8e6e007468689d4803b17946af804b1bbe00742e385850e6e024c4e3404b8bca2eac29c801d0b8e161402580811936273c03f8056810317946af87370b8e161400e8bab0a72012c04080939d7a1162040c9cf12f201fe04689da809717942e3858719f21614544807f0096359a03fc5e50b8e1614544801d0b0e33e426f87a90bca171c26f85851512357c5f281a50e62250c6978c23114620e2025c5e5175614e40d2894300c208140728735050d007600e85e50b8e161c67c84490fa1007600e804b0bca171c2c38cf91abe2f9442180f10fb606944a18731125634bc03f401d809603dc07987b70bca2eac29c8d5f17ca06944a187311256018410283390daa0a1c0728e1305d60f2c278801d17a210ac42988c6809717942e3858719f2012c04085e51abe23d2040c04b0bca357c7c1407f9846228a025c4350bca171c2c38cf90a96012c47b846f041212ec75087db08ca1be407f86c31a4604f2025c07f0bca171c2cb80f701da03e414188850a9610d423784bb1d42023422684650dea012c36c871d060d01fe5f2807f0bca171c2c38cf9007901fe03f8be5122501fe2f285c70b0a2f9464d8910807b00f4469407780b623da031cf8d13b100ce16087f48027004c03181e10066280c4eb8d1f12de171446340338026078450180330026018c6888057082a11dc2a082fd0e6e25ba019c09313fa004e0498063012a01fc009803308be133425883cd083203a41b3858900ee33cc04083ef0b8a25b2019c01300fe024c0318d1f1a222752009c09500fe14cc0318ab909fe0b2c1e6821d1f5e2e3c1488013075e00ca03fc0950b22018c165845f099a12c41e6807f01d216242c5858319e617e45d38d0d086101fe1e684b10b2213fc03f85a90e5e163421c8431085e23c428b409580c6024c0f0845f099a)))) (q (q (ReplayFast.packedGroup 6 0x862958fdc802b1ff447f89731246252429585690cf20c9c2f7868d0cee3a4a004c009002a0edc01240158042298400a8a630b22164c02c8d7f18f22572010c05714c60e6452f80090b263e4a00ac0090b260084530801500ae00fc1cd8f9314bd00fe00a85911866299a00ac009002a0ee45334015802a294c010856d14c100860048021077e01a2010c0210012011452f803f013101165338057073e298a016c39900ad00ae01e891280130024012ca61002a15ac5294009801214a402280248013002402283b5004b005410840098012011400a8591005614ec28480251426283c0168a170a2a146c50f8a111b4e26d43278a0d0d420e2c03c402d941e286c00a8a1300ae174c2ea85910b260db41f0851f048628340258df90836108c03a860d1f3230c40558da704d22842012c04500ae100403d85910056005429d85090a361454200802d00aa31543f2845f004a025c517405580ae1644015853b0a12145428d802d074215f40598a4d0112369c1c58c1b0a7e17f4039402d802a0152015ca1d005a29da004c009008a100401583b500ae017c507807b948a0e845218c5508be033a02fc009008a00ac1da80570a36145420085090b26017c03d842b06da032404f80b3802a284c1d08a5480f7015c0048509002a01ec5098a5b14920e846bd8a5518360f842fe8a2103b628ba03dc0090a12174c03d83ed08be009404b409f81120e8450889b51419025e51689b5153d022652689b5144901ee02b838b0fca01ec52683a1142101ee2be853f0a1206dc53a864f18361a842fe8073142e287c03cc817143101ce2c88593189e125407d405f802a0024022802b076a145428d850900ab295c53c8a4f1af626d43278a270d420e2c3f28a73102e29ba025c0570b263e54457402b802a16442c98a1d14b2291c5358a77017200ac016839714520e0c02a86050bea012c279820b18b207b42918a3f19ae01ca025ca470056005452c80b9072e015430186970ba617542e684cd083e0af4225813309821262016c4010ba617542e6805701aa315422f802505790026016804500be2874523801514b229dc5cd80d500e6012c0048a5080e7005450e8a59148e29ac53d8a7d017200ac125817307fa01ca016c0450ba615f42c88593080600b403c807b012e027c050854512c61c2c26087a2805b00b466b84e5002a17542e6833b174900b600a805f14b2287402280b9173629c40168a3f011218142fa80b28113015404480c68167005452c8c5914d5017e2c883b50a7500b60168a170072283a022c05f14be011404cc593075e1bba02fc05f002a294c53480990ac6299a04cca15076a038402b4069802a294c2b48a6680bf0054010820f04d6148c05940218b220ed4619401580be016406d801500ae034c04c840f18aa037450b401580b2026402f8e83002a103c5dc82610ba6033403480d10042151c1f682310aad0346530805f00b202642078c5501a6034402b40998132017c2c8852d01a7034c1028a6681a7036c50a409981b602642be857b0a4e15f402c805f177214fc06d81f9143a156c06940db80be015c06d80e18742298a06dc05f0ba6016406d83ed0fca297a06dc05f0b260db452f805f00ae036c6fa839d14c1036e2c9805f06da036c02b40dd873e286a06dc0c701ab0eac1d08a70818f29bc1d18a76805b00b40158a42804307e410280d5018e017c02c857d0af6175464c8bb9080235fc01080150a4e01a41308f6f138a2cf42ab830b1dbd031e02c80a300be006c1c6405f8baa017c3ca80db018e1c4a06dc05f00f215f403d8aee81af17a41454099840a285202fc09900bd034e2c88a028133026420685d30afe101c25140998b22026413988c900b2164c058409981a6174c2bd85810afe029404c8e27021a06fc1614099813202942e9857f01ae353c4d684a481af034c033805913ba29742c085d5028205f417287fc81a7019c06980590702174c2bf8889081a128a069c27d04ea17542e68bd903360cf4660813a81a30e6c52f405f8ba617542e685930b2a017a067c0251455031e1008a66818733943fe40c18faa27f202cc45f00b102fe20e8910817b23dc4e78919110a27c407b852b1b3902de72e84c8816b3a3c2df85b712d502c600588b0801b13f427d864b001902be26081cb0cd6239461b8934812b072c38b408f8982072c4728c3b1221021e2ad8899113e223418b88b880e3042461f8071011e16744f640719a1a023c2cd8109187e280403881090b8230fc0438383022a0a9a043c1090b8230fc2db838313a501c603881090b82023c2cd8c3f0b6e274c1c1887480e3042461f808f0b3617041c2887f07060a9a01dc0711b6900d601d803480ef00ec3f4407380761852038c03b0bd5003601d800c80b30164531406f895a3312036c9071f6501ae079827080b3009451840518b4a37fa01dc03b00b21b84060803b00a21d4c02c86e10b3e16f4295879300d61bd43cb87331e3a39943cf406b8f3e0164370803b00d630fc037807100a200ec2cc82d300b21a2c2b18c4680d70164370803b00a21d3461f86f5193e1a2c2b185dc80b3016c035803b00e6072c036807700b234343c1407780e6072c3998077007613043cb80510646090203bc65d017901ce039866b017d01ce035866b007601640478b7b0e9501b639980b1015d) (q (ReplayFast.packedGroup 6 0x1e6400589b080470054004805b0fa222444918bfb065a27b400b8056804300840e480710dc2016c01188a4804300c402d892b1149006e0178029004200bc01489db006209dc00d800f06720be44eb8019135100be0178017003500be0178031125609dc00485b71226018c7df81cb18760e0c06b402f80420054489402192be276c010889d052600ba010c10913b600c4004822d0042275c012854913aa3c7449d402f93b600c417c889d19ca275a00dc00b13510026004805b112d002602d82bb03a2270c02082f30012006c01788e500160444007813c8037016c469802900821d2447b848500360874472404180b6005446d88d300e2079c022403d8456015a011c88d13ae270c357866b1e2a1e64737891f13d2097c417401b91f23f945ff804311ad006603886df170608b40c88bf0802f1c94007c03d0222003c03886df1706005c1498cf705f200645f884b917662bb40848b891b0e07ac0d2811500b6068c0ce86e90d220624194895f0036015c1bf8263188625d200dc48910ba0d9446d4019807a003c00b829319ee0be40d280710dd21a440c4832912e5005e08881a5033a131c2b984e109ce016c17b804a801f00f403886e70d861b84335811102120624040800f0d6e1bc40f7838305020a5c14989fb00ae30647ca801700ba2d7c10185430981005e0f7805b040e072c71d807e801f00f4028800f035e005c1498041018a032c117810902423abc00c81f705d9006604184c0802f003c5d28017132a0144117803d0032130404184b10cf900662d98111058607d415c4017801e2e944ca89fb0079003e01e86b700a2003c0ea8277098202144b0400f834200f40078111002e007c3df80ad06fe044a00bc03d001e008c0cd81a117ea22ea007c03d0032003c00b801b1dee35ca028c05b00a1015644d88fe80a30204356883a807b00f40d28015113e00a401e81a5039200540c4805b12460e0c2cc88d31212020401581bd184e1f8401fc28100a100f60408029072e0624090805b00aa00f43a288ed11a623fc242859f0b7e39dc37386c309ba0e0c47c8067152e02ec62880210bfa0c1403b403d80b6015401e88c1122500f6014803f007a226c02d805500d20e0c031c5b70052018c20e8095117101a62cc80290312121473b8e57070612e4445843f0a9621ac5b08cf30aa50156014891911ee273c44280f71e2a367433986e9070602d201fc323002a244c42889191cae00fa028c2f90185013e23880568027004c035897100d2015449588c8802701a4009806f009d004e02889eb13ea01bc4a38a070026223a028c05113ea01bc4a38069087e223c04089d90f963c0c5f9867106aa26f436188e914050146028811100d625c43ce8bf50e4a2fdc0cd813680a3248421f838313fe01bc4a38a07137a152c501872900a101ae0378323140e251c12d807313d601ac4fa828904f101ae2d1888f00b623f413386fb0bc212e403a828f028a01aa03ac88f11fa099c37d8285086610e42bc89d91e0619a46168229140501ae0358a8913b101ce5038323128e096c034832300e627445e9814515b60a22039c88f01ee026a02ac831111e03bc50384ad00de251c344866b0d163f6c4b88055119101be4648a0306e226f2027c947050a20c44fa8a03137a223c0c680ef054212c41e686710c7a1ac43618159009e051402b86831a2208ca035c0f713a101a602d88fc80130024152405f8012242a02cc00905b501560048bc2809700242ec4049881a12a2020cbc506263d3201ec015121100a6686802900ae016c00a885111a60cb4489402980ae012c014803d1a1a1f3c41180410dc201ac45c404197c2225201ecd0d00ae00f47ca806f060500f60e9804b00ae010401e859f1b3216fc3e886e117f2387c33580b705f201545e6804880ab0bac59e403d807a074c01484b9010e15bc058404183a6012c489802b1c5500f645880298096074c02b8055005213040e5808f091e010448c402983a6012c02a805900ae09dc45283711f2a0bcc024805f1246244c01e85990a622f346b084b90051017e61d8d9911362f840e586e1047619ac32e8213059e02da024c0491231016617982770eb6015402b805f123227dc2988c3f00b21b7a02fc4b700e6166402b82f304ee1d6c21c805f00d22f32039c057091e012c491859f1876072c70c84391cfe3fac70d8bcc80d3288c48f405f80ae123c5f086df096e0b4467f81e1127e088c4f4405985a2250411189f280ab002417982a4809700240e9805700960bcc15288d30b3e23fc47d88f7179a12e425d88f5087e33cc472404b83a6225a012c2fd004a2f52022c6df0dd22e0c3488e3f08890056022801512b1011602d801510ba01144b288db1c2a34344af4045802a21742cf8d9512be016c46d828301ee2aac61384890a56015c1c1896c802b0054022804b0982072c28482af0b6e0bc405f81d08097011400a85090b3e16dc17885bd0dc2016c02282af11fe012c44880150a1207242cf866b0cba39845ed81cb0fa2090468887fd129214bc0488ce8809701144654015808a232c02a82af008a07240258a010f2a016c14d801480ab01144df404b80960abc0e4841d039613046ce859f0b7a1b8432e804511220bec4a482411195012e0e880458b3e0c0466185f6807f016c4694025971238cc4c8854d0dd5) (ReplayFast.packedGroup 6 0x27da003c00508260024029802d072634b404284ef001900160298057007202240058005000e00b41c9805f0152029c00682930075001e0038053007201dc005801100c20e4c1bb840f1f7a028c0538dab01822d82002c07700a6002c0024011800a004a003c00b011200e4029805b000e028c12e8010801701dc040800b14ca014c01c841300e2173c005808106da0ddc1f5400b80121f7c01c80710ba201dc2098013040a080c03a8fb900c90026005801b0011004e009802d00322a4a009cb4b004a2a5a004c00b001201fa006c40f081a2d3477384cf13ed0026005807d00160214009800900b6007409f800d03fa007c5688a910055007e0058009008a00b42008014803b002402280530272018a006c121001602140098009008a04fc10181fd000200745a58ae116262cfc15881b703be013c006401d80e6002402980048037022403f401380120114028400b80120114029800b003638a2005c00b024200240228053002a00440658139040607f40008013162e2b940db839308be01cc0ef801d1685004e0048053008a0054009801b80e60e4a009c009008a00b4029801103fa0004101800b02720174065801d004e316c1c78acd167e2b8458983430069002e0058073003500460088a97004a2e645a54011805a00645cc8a9280170024022805307250026035801b00ee014c035808d005e002c0098f61003e0022005c011001500be033808d00a601a401485830b9e0e4c0fd802e80db142c01f406380c601bc044808b0722007e00f82e8803b00744c94047803a01b2003c047000d003e00e800e811b3d04003408b803a05aa044cec1000d021e6c48006810b00744834083803a05fa03fc01d035d01f600e8c6080f700743fe4079803a0ab203bcf7b000d01d664a800680e737bc00340719a56001a037cd5f000d01ae2e5800680d32eac00340638bc6001a02bc5ad000d01562d58006809b00744af403b803a0c72019c01d063100c600e896880531724003400d801a213a00dc01d0359004e0098006802b001c00e80151fbe006c0d6802916ae34340194029800e0074581803b005200547ef8d890a72006c0188b591f66132c5a0815f0302061457a8ae301be01343f182cb029218dc12a800103f215a4599404d800e3d2c00a403b800e00547a5801d000e00547ef8d89003600c44838b410376217c3fb840d16ad00e67a58006805300a400a4033800e007402d803100361f6c00a8fdf1b1206b45818acf033e00cc42f84bb0f6900a600385391b123a042e48bab04ca1614011c8890b9e128a00dc007002a004e29c8d8900ce3e6c7f1809d014e004a00ac0071d02001c5aa8377002a2a540118b4917323af42068d5f0b9e00a200ac01d0076000400d8b1500720abc00a83930722029c483801f023e27ba00ac377002a018402e80550f862d6c060853f011a3224085808a8037001c5aa801b04063d0200dcebd1692080c00d8b588077001c0fe8f411ef6024a01cc027002a018402e80550f862d6c12b8da50ca6146402b80a7014606dc026837716a61bbc5a483450072030401d8dab01b2322202bc01500620e4c7cf845f021e057c0838ae280ab0ddc05080a501520e3c1a98dab0aa603045ad40539d02001a00ac0071d0200740298b0316aa016c01887db00aa009c0198acf002a1ed202ac007003a37bc0b54053803a001c0d68c610bc637bc3c585c68063014c54a8031159d014e0298b0316aa04c45674053800e0074029812100aa3d240d88179057e07f47bd4055800e014c15781211fbe1fcc5208d7903fa081458a8aad0002040c5994053800e048402a8def18e2014c5714055803a04840d6405390d22b3a028c0071d02009e01380811d7a3022025cb9b08b5005e7ef8006801b012c00b800d13b6273c00e895f1722244a006c9db002e244c00e800700b63a042e5852911da257c4ea83011b46152c28886f50dee2f74026866b0d8a2f6c075850f01ea003200bc0071d82276c00e800712be273c0258f4b0042005a025c9c7000e0074025895f1226276c6f789cf031e22e474089d5069a275c17c87791869012e00e800712be271c4ed83011bde3a044e789d5031e0d32022c539000d010e7458426803b00740034041904e20d425d89e6807f279c48d84bb124900f623d8475139d009e00385cf1756001c29c802708b210ec040803c804f12dc22988191eaa32440138fa4805f00bc4dd403d800e14e429a8390804f3f8422c800708ae173c2e38007010216a475e4017802e009c2af868e806f0f344c1403182662d52017c0a7013a028c3f84029887e128a013c017038500961ce805680470e8402b4021882a015a00dc39f00ad00661d38056802f11dc02b40158906015a007c1c1001d004e7bd807c801f07a4092400b9892015a004c6b30079001e0098d0d0012009c00d803100120084003892b001600a438b81cb001e21447ba8884801f006c0108007001600a401887170396016c49580091cae393c05e89b30706014a005c0710dc205d402d80311256015413b80af001600640078e8c800f006c01180150042002402d80070052242401b802b002e0e0c0de40178b3200c40048c3f184e00fc02240078042006c084802300620024005801700ae147442e8007004a0be43bc8854801700bc005886a805f01c437086af0012))) (q (ReplayFast.packedGroup 4 0xa42c380690ba200e400b808700a62d0c03d808305c62ddc4088a91000201b45b0400d800e0114014858500d2173c00b8087000a00540298403111212a2001c009001a001c02280290b06005c0438005002a014c001800f0806356c01b882e801f014c0038087008a00a42c2802300d1000e224803d0005002600380091a01003600380450052161403485cf010e001400a8053001a012c4e3400d800e0114014858700d2174401c8017010e001400a8d0d139e00340078b630806011c1f480791689003e4ed804d1b06244a006c4bb13b5001e002801500a62e6c003806f0b9e001400a807300a610041bb8042800f001400a80531afd0016002800700e6003400789f700620c0448c400f800e021c010400d800e01cc209800900a6003c00689e113e100360038053010e0014042803300de173c02a841306ee0e3c006835306a201644dd400f800e021c02a800500a6003c019808518ce0ddc5cc838f06a60d4402c80c116c200b45a8400f800e021c029800f06ee2e641c783531306154c0608b6f005a2d9a007c00700e6104c004840f081a2c243a789f6801b0ddc5cc83e6801700cc0078fd0800f001c02280290b0a01a42e7801700a6222402484a2800f014c75e8005082600240298007160a0e4c696840f010a2d742778ecb09a6) (q (ReplayFast.packedGroup 1 0x345ae8007008a2d7c00480690ba200e400b808700a6003c6338f4500162d8457280010a16279c01f81010081003e001800d16ba001c0228b5f0012) (ReplayFast.packedGroup 0 0x1400a84010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21864 : (runProg 6 (evenMask 217) (s21864,get4 s21864 0) p21864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h108 h109 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21864 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1009 84),(R (R (R Z5856 u50 50) u114 114) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u99 (R u71 Z2010 71) 99),Z3353⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z5023 u50 50) u78 78) u114 114),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1235,(R (R (R Z6738 u28 28) u74 74) u92 92),Z1235,Z1235⟩,Z2252,Z3596⟩,⟨⟨Z503,Z5421,Z503,Z503⟩,⟨Z1560,(R (R Z7444 u28 28) u92 92),Z1560,Z1560⟩,(R u121 Z2547 121),Z3997⟩,⟨⟨(R u71 Z746 71),Z5663,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u99 Z1797 99),(R u121 Z2953 121),Z4584⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1064,Z6058,Z1064,Z1064⟩,Z2069,Z3413⟩,⟨⟨(R u71 Z325 71),(R (R Z5221 u22 22) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6919,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u109 Z2339 109),Z3663⟩,⟨⟨Z546,(R (R Z5497 u50 50) u114 114),Z546,Z546⟩,⟨(R Z1605 u127 127),(R (R Z7591 u28 28) u92 92),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u99 Z2656 99),(R Z4191 u22 22)⟩,⟨⟨Z801,(R (R Z5696 u50 50) u114 114),Z801,Z801⟩,Z1833,(R u57 Z3029 57),(R (R (R Z4692 u50 50) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4941 u38 38) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u118 118),(R (R Z6362 u28 28) u92 92),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u121 Z2123 121),Z3470⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1389 u92 92),(R (R (R Z7072 u28 28) u74 74) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u109 Z2429 109),Z3752⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5566 u50 50) u114 114),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R Z1658 u92 92),(R (R Z7736 u28 28) u92 92),(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R (R Z2767 u118 118) u125 125),(R Z4271 u38 38)⟩,⟨⟨(R u65 Z849 65),(R (R Z5746 u38 38) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1870 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4769 u22 22)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4991 u38 38) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1165 71),(R (R Z6550 u28 28) u92 92),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2196,Z3545⟩,⟨⟨(R u65 Z424 65),Z5356,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R (R Z7249 u28 28) u92 92),Z1490,Z1490⟩,Z2484,Z3859⟩,⟨⟨(R u7 Z707 7),Z5615,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,(R (R (R Z7765 u28 28) u92 92) u108 108),Z1740,Z1740⟩,(R u56 Z2884 56),Z4431⟩,⟨⟨(R Z940 u20 20),(R Z5788 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1963,(R (R Z3234 u61 61) u64 64),(R Z4798 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4847,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5864 u53 53),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u71 Z2018 71),Z3372⟩,⟨⟨(R Z295 u78 78),(R (R Z5041 u78 78) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),Z6762,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2256,Z3614⟩,⟨⟨Z522,(R (R Z5437 u50 50) u114 114),Z522,Z522⟩,⟨Z1580,Z7456,Z1580,Z1580⟩,Z2613,(R (R Z4055 u22 22) u78 78)⟩,⟨⟨Z758,Z5670,Z758,Z758⟩,(R u99 Z1805 99),(R u121 Z2961 121),(R (R Z4600 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4887,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,Z6094,Z1074,Z1074⟩,Z2078,Z3424⟩,⟨⟨(R u71 Z332 71),(R (R Z5246 u22 22) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1337 u74 74) u92 92),(R (R Z6961 u28 28) u92 92),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,(R (R u109 Z2346 109) u125 125),Z3692⟩,⟨⟨Z551,Z5511,Z551,Z551⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7595 u28 28) u92 92),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2666,(R (R Z4212 u22 22) u38 38)⟩,⟨⟨(R Z805 u78 78),(R (R (R Z5711 u38 38) u50 50) u114 114),(R Z805 u78 78),(R Z805 u78 78)⟩,Z1837,(R u121 Z3046 121),(R (R Z4734 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4951 u78 78) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z6406,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2136,Z3491⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R (R (R Z7118 u28 28) u74 74) u92 92),Z1393,Z1393⟩,(R u109 Z2440 109),Z3759⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5576 u50 50) u114 114) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1692 65),(R (R Z7743 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,(R (R Z4292 u50 50) u114 114)⟩,⟨⟨Z859,(R Z5757 u53 53),Z859,Z859⟩,(R u109 Z1902 109),(R (R Z3121 u92 92) u108 108),(R Z4774 u22 22)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5002 u38 38) u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1172 71),(R (R Z6566 u28 28) u92 92),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u99 Z2230 99),Z3563⟩,⟨⟨(R u65 Z431 65),(R (R Z5372 u38 38) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),(R Z7268 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2495,Z3864⟩,⟨⟨(R u7 Z716 7),(R (R Z5632 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R Z7787 u108 108),Z1753,Z1753⟩,(R u56 (R u54 Z2891 54) 56),Z4473⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5803 u50 50) u53 53) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z1973 u118 118),(R (R Z3315 u120 120) u127 127),(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5978,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u71 Z2023 71),Z3378⟩,⟨⟨(R u7 Z312 7),(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1271 121),(R (R Z6839 u28 28) u92 92),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2260,Z3619⟩,⟨⟨Z529,(R (R (R Z5458 u38 38) u50 50) u114 114),Z529,Z529⟩,⟨Z1585,(R (R Z7491 u28 28) u92 92),Z1585,Z1585⟩,Z2635,(R Z4071 u78 78)⟩,⟨⟨Z777,(R Z5676 u53 53),Z777,Z777⟩,(R u99 (R Z1815 u67 67) 99),(R u126 (R u121 Z2992 121) 126),Z4668⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4892 u50 50) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R (R (R Z6130 u28 28) u74 74) u92 92),Z1105,Z1105⟩,(R Z2082 u120 120),Z3437⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R Z6999 u28 28) u92 92),Z1358,Z1358⟩,(R u126 (R u109 Z2382 109) 126),Z3713⟩,⟨⟨Z559,(R Z5532 u38 38),Z559,Z559⟩,⟨Z1640,(R (R Z7650 u28 28) u92 92),Z1640,Z1640⟩,(R u56 Z2683 56),(R Z4228 u22 22)⟩,⟨⟨Z809,(R (R (R Z5719 u38 38) u50 50) u114 114),Z809,Z809⟩,(R u99 Z1847 99),(R u121 Z3059 121),(R Z4741 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4960 u50 50) u78 78) u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1143 7),Z6486,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2162 u46 46) u58 58),Z3501⟩,⟨⟨(R u71 Z368 71),Z5313,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2461,Z3787⟩,⟨⟨Z653,Z5589,Z653,Z653⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z7747 u28 28) u92 92),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2864,Z4331⟩,⟨⟨(R u84 Z892 84),Z5772,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1920,(R u126 Z3203 126),(R Z4782 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5011 u38 38) u78 78) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1203 u20 20) u22 22),Z6622,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,Z2244,Z3569⟩,⟨⟨Z453,Z5380,Z453,Z453⟩,⟨(R u126 Z1539 126),(R (R Z7322 u28 28) u92 92),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2503 u108 108),Z3880⟩,⟨⟨(R u7 Z723 7),(R (R Z5641 u50 50) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u114 114),(R Z7844 u108 108),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 Z2940 57),(R Z4527 u38 38)⟩,⟨⟨(R Z969 u67 67),(R (R Z5838 u50 50) u114 114),(R Z969 u67 67),(R Z969 u67 67)⟩,Z1977,Z3323,(R (R Z4820 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,Z6006,Z1053,Z1053⟩,Z2057,Z3385⟩,⟨⟨(R u71 Z320 71),(R (R Z5204 u22 22) u53 53),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),(R (R Z6846 u28 28) u92 92),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2268,Z3635⟩,⟨⟨(R Z541 u67 67),(R (R Z5488 u50 50) u114 114),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1601 u127 127),(R (R Z7568 u28 28) u92 92),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u99 Z2647 99),(R Z4087 u78 78)⟩,⟨⟨Z783,Z5691,Z783,Z783⟩,Z1829,(R u57 Z3019 57),(R (R (R Z4680 u50 50) u53 53) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4927 u22 22) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,Z6202,Z1119,Z1119⟩,(R u121 (R u109 Z2115 109) 121),Z3451⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z7041 u74 74),Z1381,Z1381⟩,Z2401,Z3725⟩,⟨⟨Z577,Z5542,Z577,Z577⟩,⟨(R Z1653 u92 92),(R Z7723 u108 108),(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u84 Z2712 84),Z4255⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5738 u38 38) u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u99 Z1854 99),Z3079,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4980 u38 38) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1149 7),Z6526,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2186 u74 74) u108 108),Z3519⟩,⟨⟨Z387,(R Z5341 u38 38),Z387,Z387⟩,⟨Z1479,(R Z7144 u74 74),Z1479,Z1479⟩,(R (R Z2477 u46 46) u64 64),Z3835⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5602 u38 38) u50 50) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z7761 u28 28) u92 92),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4399 u50 50) u114 114)⟩,⟨⟨Z907,(R (R Z5777 u50 50) u114 114),Z907,Z907⟩,Z1955,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4790⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5016 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1220 84),(R Z6698 u108 108),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2248,Z3589⟩,⟨⟨Z460,(R (R Z5403 u50 50) u114 114),Z460,Z460⟩,⟨Z1553,(R (R Z7360 u28 28) u92 92),Z1553,Z1553⟩,Z2507,Z3885⟩,⟨⟨(R u71 Z739 71),(R Z5653 u38 38),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u99 Z1792 99),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4556⟩,⟨⟨(R u84 Z1002 84),(R Z5846 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1992 7),Z3337,Z4831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1012 84),(R (R (R Z5858 u50 50) u53 53) u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u71 Z2012 71),Z3355⟩,⟨⟨Z289,(R Z5027 u78 78),Z289,Z289⟩,⟨(R u57 Z1239 57),(R Z6746 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2253,Z3609⟩,⟨⟨Z514,(R (R Z5425 u50 50) u114 114),Z514,Z514⟩,⟨Z1566,(R (R Z7448 u28 28) u92 92),Z1566,Z1566⟩,(R u121 Z2548 121),Z4012⟩,⟨⟨(R u71 Z748 71),Z5665,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u99 Z1799 99),(R u121 Z2955 121),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4875 u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1067,(R (R Z6062 u28 28) u92 92),Z1067,Z1067⟩,Z2071,Z3415⟩,⟨⟨(R u71 Z326 71),(R Z5222 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z6922 u28 28) u92 92),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R u109 Z2342 109) u125 125),Z3665⟩,⟨⟨Z547,(R (R (R Z5498 u50 50) u114 114) u127 127),Z547,Z547⟩,⟨Z1606,(R (R Z7592 u28 28) u92 92),Z1606,Z1606⟩,(R u99 Z2658 99),(R Z4192 u22 22)⟩,⟨⟨Z802,(R (R (R Z5697 u50 50) u114 114) u127 127),Z802,Z802⟩,Z1834,(R u57 Z3030 57),(R Z4716 u53 53)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4946 u50 50) u78 78) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u118 118),Z6370,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u121 Z2125 121),Z3471⟩,⟨⟨(R u71 Z361 71),(R Z5296 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1390 u92 92),(R (R (R Z7085 u28 28) u74 74) u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u109 Z2431 109),Z3754⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R (R Z5572 u50 50) u114 114),(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨Z1659,(R (R (R Z7737 u28 28) u92 92) u108 108),Z1659,Z1659⟩,(R (R Z2769 u118 118) u125 125),Z4279⟩,⟨⟨(R u65 Z851 65),(R (R Z5752 u38 38) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1871,(R Z3118 u108 108),(R Z4770 u22 22)⟩⟩,⟨⟨⟨Z185,(R Z4992 u78 78),Z185,Z185⟩,⟨(R u71 Z1167 71),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2210 u35 35),Z3546⟩,⟨⟨(R u65 Z427 65),(R (R Z5357 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u125 125),(R (R Z7252 u28 28) u92 92),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2488,Z3860⟩,⟨⟨(R u7 Z710 7),(R Z5616 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,(R (R Z7766 u28 28) u92 92),Z1743,Z1743⟩,(R u56 Z2885 56),Z4441⟩,⟨⟨(R Z942 u20 20),(R (R Z5796 u50 50) u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1965,(R u126 Z3302 126),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4848 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1019 84),(R (R Z5871 u53 53) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u71 Z2019 71),Z3373⟩,⟨⟨Z296,(R (R (R Z5042 u50 50) u78 78) u114 114),Z296,Z296⟩,⟨(R u121 Z1265 121),(R (R Z6783 u28 28) u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2257,Z3615⟩,⟨⟨Z523,Z5441,Z523,Z523⟩,⟨Z1581,(R Z7457 u108 108),Z1581,Z1581⟩,Z2620,(R (R Z4056 u22 22) u78 78)⟩,⟨⟨Z770,(R Z5671 u127 127),Z770,Z770⟩,(R u99 Z1808 99),(R u121 Z2962 121),Z4616⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4888 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z6114 u74 74),Z1075,Z1075⟩,(R Z2079 u120 120),Z3425⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5248 u22 22),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1338 u74 74) u92 92),(R (R Z6992 u28 28) u92 92),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,(R (R u109 Z2347 109) u125 125),Z3696⟩,⟨⟨Z553,(R (R Z5515 u50 50) u114 114),Z553,Z553⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z7596 u28 28) u92 92),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u56 Z2671 56),(R Z4215 u22 22)⟩,⟨⟨(R Z806 u78 78),(R Z5712 u38 38),(R Z806 u78 78),(R Z806 u78 78)⟩,Z1838,(R u121 Z3047 121),(R Z4735 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4952 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z6410 u28 28) u92 92),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2151,Z3495⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,(R (R (R Z7128 u28 28) u74 74) u92 92),Z1447,Z1447⟩,(R Z2452 u127 127),Z3760⟩,⟨⟨(R u109 Z638 109),(R Z5586 u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1694 65),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2830 56),(R Z4311 u127 127)⟩,⟨⟨Z864,Z5759,Z864,Z864⟩,Z1903,(R (R Z3123 u92 92) u108 108),(R Z4775 u22 22)⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),Z194,Z194⟩,⟨(R u71 Z1174 71),Z6594,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u99 Z2233 99),Z3564⟩,⟨⟨Z446,Z5373,Z446,Z446⟩,⟨(R u126 Z1530 126),(R Z7283 u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2500,Z3866⟩,⟨⟨(R u7 Z719 7),(R Z5637 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z7788,Z1756,Z1756⟩,(R u56 (R u54 Z2894 54) 56),Z4485⟩,⟨⟨(R u84 Z948 84),(R (R Z5805 u50 50) u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z1974 u118 118),Z3317,Z4813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5986,Z1023,Z1023⟩,Z2030,Z3380⟩,⟨⟨(R u7 Z315 7),(R (R Z5047 u53 53) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R (R Z6840 u28 28) u92 92),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2261,Z3620⟩,⟨⟨Z535,(R (R Z5467 u50 50) u114 114),Z535,Z535⟩,⟨Z1590,(R (R Z7523 u28 28) u92 92),Z1590,Z1590⟩,(R u99 Z2642 99),(R Z4072 u78 78)⟩,⟨⟨Z779,Z5678,Z779,Z779⟩,(R u99 (R Z1816 u67 67) 99),(R u126 (R u121 Z2997 121) 126),(R (R Z4675 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4893 u50 50) u114 114) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,(R Z6150 u74 74),Z1110,Z1110⟩,Z2083,Z3441⟩,⟨⟨(R u7 Z337 7),(R (R Z5266 u22 22) u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),Z7008,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2386 126),Z3715⟩,⟨⟨Z561,(R Z5535 u38 38),Z561,Z561⟩,⟨Z1641,(R (R Z7692 u28 28) u92 92),Z1641,Z1641⟩,Z2700,(R (R (R Z4231 u22 22) u50 50) u114 114)⟩,⟨⟨(R Z810 u78 78),(R (R (R Z5732 u38 38) u50 50) u114 114),(R Z810 u78 78),(R Z810 u78 78)⟩,(R u99 Z1848 99),(R u121 Z3060 121),(R Z4742 u78 78)⟩⟩,⟨⟨⟨Z163,(R (R Z4968 u38 38) u78 78),Z163,Z163⟩,⟨(R u7 Z1145 7),(R (R Z6494 u28 28) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2167,Z3503⟩,⟨⟨(R u71 Z369 71),(R (R Z5321 u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z7134 u28 28) u74 74) u92 92),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2463,Z3823⟩,⟨⟨Z654,(R (R Z5592 u50 50) u114 114),Z654,Z654⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z7754 u28 28) u92 92),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R Z2872 u120 120) u127 127),(R (R Z4347 u50 50) u114 114)⟩,⟨⟨(R u84 Z901 84),(R Z5773 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1951,(R u126 Z3205 126),(R (R Z4783 u22 22) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5012 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1209 84),(R Z6658 u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2245,Z3570⟩,⟨⟨Z456,(R Z5381 u127 127),Z456,Z456⟩,⟨(R u126 Z1541 126),(R (R Z7353 u28 28) u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2504,Z3881⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5642 u50 50) u114 114) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u114 114),(R Z7845 u108 108),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u57 Z2941 57),(R (R (R Z4531 u38 38) u50 50) u114 114)⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5839 u50 50) u53 53) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1981 7),Z3325,(R Z4825 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4867 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R Z6014 u108 108),Z1054,Z1054⟩,Z2058,Z3386⟩,⟨⟨(R u71 Z321 71),(R Z5208 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R (R Z6847 u28 28) u92 92),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u109 Z2323 109),Z3641⟩,⟨⟨(R Z543 u67 67),Z5489,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1602 u127 127),(R (R Z7578 u28 28) u92 92),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u99 Z2649 99),(R Z4095 u78 78)⟩,⟨⟨Z790,(R Z5692 u127 127),Z790,Z790⟩,Z1830,(R u57 Z3020 57),(R (R Z4687 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1124 u118 118),Z6226,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u121 Z2117 121),Z3452⟩,⟨⟨(R u7 Z341 7),(R Z5275 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R (R (R Z7043 u28 28) u74 74) u92 92),Z1384,Z1384⟩,Z2407,Z3726⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R (R Z5545 u50 50) u114 114),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R Z1654 u92 92),(R Z7728 u108 108),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R (R Z2713 u114 114) u120 120),Z4256⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1857,(R (R Z3092 u58 58) u64 64),(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4982 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1158 71),Z6530,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2187 u74 74),Z3521⟩,⟨⟨(R u1 Z389 1),(R (R Z5346 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,(R (R Z7192 u28 28) u92 92),Z1484,Z1484⟩,(R (R Z2478 u46 46) u64 64),Z3841⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5606 u38 38),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1736 u50 50),(R (R Z7762 u28 28) u92 92),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u56 (R u54 Z2879 54) 56),(R Z4408 u53 53)⟩,⟨⟨(R Z915 u114 114),(R (R (R Z5778 u50 50) u114 114) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,Z1957,Z3231,(R (R Z4793 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5019 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,Z6702,Z1222,Z1222⟩,Z2249,Z3591⟩,⟨⟨Z461,(R (R (R Z5404 u50 50) u53 53) u114 114),Z461,Z461⟩,⟨Z1554,Z7369,Z1554,Z1554⟩,(R u57 Z2521 57),Z3886⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u99 Z1793 99),(R u121 Z2949 121),Z4564⟩,⟨⟨(R u84 Z1003 84),(R Z5852 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u7 Z1993 7),Z3341,(R (R Z4832 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4842,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1015 84),(R (R (R (R Z5859 u50 50) u53 53) u114 114) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u71 Z2013 71),Z3357⟩,⟨⟨Z292,(R (R (R Z5036 u50 50) u78 78) u114 114),Z292,Z292⟩,⟨(R u57 Z1242 57),(R (R Z6754 u28 28) u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2254,Z3610⟩,⟨⟨Z515,Z5429,Z515,Z515⟩,⟨Z1571,(R (R (R Z7449 u28 28) u92 92) u108 108),Z1571,Z1571⟩,(R u121 Z2550 121),(R (R Z4027 u50 50) u114 114)⟩,⟨⟨(R u71 Z749 71),(R (R Z5666 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u99 Z1802 99),(R u121 Z2956 121),Z4596⟩⟩,⟨⟨⟨Z35,(R (R Z4883 u50 50) u114 114),Z35,Z35⟩,⟨Z1070,Z6070,Z1070,Z1070⟩,Z2074,Z3420⟩,⟨⟨(R u71 Z330 71),(R (R Z5234 u22 22) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1319,Z6923,Z1319,Z1319⟩,(R (R u109 Z2344 109) u125 125),Z3670⟩,⟨⟨Z548,(R Z5502 u127 127),Z548,Z548⟩,⟨Z1614,(R (R (R Z7593 u28 28) u92 92) u108 108),Z1614,Z1614⟩,(R u99 Z2659 99),(R Z4196 u22 22)⟩,⟨⟨Z803,(R Z5703 u53 53),Z803,Z803⟩,Z1835,(R u57 Z3031 57),(R (R Z4719 u53 53) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4947 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z6386 u108 108),Z1129,Z1129⟩,(R u121 (R u109 Z2126 109) 121),Z3472⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1391 u92 92),(R (R (R Z7097 u28 28) u74 74) u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2434,Z3756⟩,⟨⟨Z599,(R (R (R Z5573 u50 50) u53 53) u114 114),Z599,Z599⟩,⟨(R u1 Z1666 1),(R (R Z7739 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4289 u50 50) u114 114)⟩,⟨⟨(R u65 Z854 65),Z5754,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1897 u45 45) u53 53),(R Z3119 u92 92),(R Z4771 u22 22)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4996 u50 50) u78 78) u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1169 71),(R (R Z6558 u28 28) u92 92),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2212,Z3547⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5367 u38 38) u50 50) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),(R (R (R Z7253 u28 28) u92 92) u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2489,Z3861⟩,⟨⟨(R u7 Z713 7),(R (R Z5619 u50 50) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,(R (R Z7768 u28 28) u92 92),Z1749,Z1749⟩,(R u56 Z2888 56),Z4443⟩,⟨⟨Z943,Z5800,Z943,Z943⟩,Z1968,(R u126 Z3303 126),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4852 u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5954,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u99 (R u71 Z2021 71) 99),Z3375⟩,⟨⟨(R Z297 u78 78),(R (R (R (R Z5043 u50 50) u53 53) u78 78) u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1268 121),Z6791,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2258,Z3616⟩,⟨⟨Z525,(R (R Z5448 u50 50) u114 114),Z525,Z525⟩,⟨Z1582,Z7458,Z1582,Z1582⟩,Z2626,(R Z4059 u78 78)⟩,⟨⟨Z771,Z5673,Z771,Z771⟩,(R u99 (R Z1813 u67 67) 99),(R u121 Z2963 121),(R (R Z4651 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4889 u50 50) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z6118 u74 74),Z1103,Z1103⟩,(R Z2080 u120 120),Z3427⟩,⟨⟨Z334,(R (R (R Z5252 u22 22) u50 50) u114 114),Z334,Z334⟩,⟨(R (R Z1340 u74 74) u92 92),(R (R Z6996 u28 28) u92 92),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,(R u126 (R u109 Z2377 109) 126),Z3707⟩,⟨⟨Z555,Z5519,Z555,Z555⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7646 u28 28) u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 Z2672 56),(R Z4216 u22 22)⟩,⟨⟨(R Z807 u78 78),(R Z5715 u38 38),(R Z807 u78 78),(R Z807 u78 78)⟩,(R Z1843 u35 35),(R u121 Z3048 121),(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4953 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z6418,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2157 u46 46) u58 58),Z3498⟩,⟨⟨(R u71 Z366 71),(R (R Z5303 u22 22) u53 53),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R (R (R Z7129 u28 28) u74 74) u92 92),Z1461,Z1461⟩,Z2454,Z3762⟩,⟨⟨(R u109 Z644 109),(R Z5587 u38 38),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1695 65),(R (R Z7745 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 Z2834 56),Z4315⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5760 u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,(R u109 Z1905 109),(R u126 Z3200 126),(R Z4777 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5007 u38 38) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z6610,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2238 u108 108),Z3566⟩,⟨⟨Z450,(R (R Z5376 u50 50) u114 114),Z450,Z450⟩,⟨(R u126 Z1533 126),(R (R Z7297 u28 28) u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2501 u108 108),Z3868⟩,⟨⟨(R u7 Z720 7),(R (R Z5638 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u114 114),(R Z7791 u108 108),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u56 Z2897 56),(R (R Z4492 u50 50) u114 114)⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5806 u50 50) u114 114) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z1975 u118 118),Z3319,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4862 u50 50) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),(R (R Z5990 u28 28) u92 92),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u56 Z2047 56),Z3382⟩,⟨⟨(R u7 Z317 7),(R Z5198 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z6843 u28 28) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2262,Z3632⟩,⟨⟨Z538,(R Z5472 u127 127),Z538,Z538⟩,⟨Z1591,(R (R Z7526 u28 28) u92 92),Z1591,Z1591⟩,(R u99 Z2645 99),(R (R Z4079 u38 38) u78 78)⟩,⟨⟨Z780,(R Z5679 u127 127),Z780,Z780⟩,(R u99 (R Z1817 u67 67) 99),(R u126 (R u121 Z2998 121) 126),(R (R Z4676 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4897 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R (R Z6154 u74 74) u108 108),Z1114,Z1114⟩,(R u57 Z2086 57),Z3443⟩,⟨⟨(R u7 Z338 7),(R Z5268 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R Z7037 u74 74),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2388 126),Z3719⟩,⟨⟨Z564,(R (R (R Z5536 u38 38) u50 50) u114 114),Z564,Z564⟩,⟨Z1646,(R (R (R Z7693 u28 28) u92 92) u108 108),Z1646,Z1646⟩,(R u84 Z2701 84),(R (R Z4240 u22 22) u53 53)⟩,⟨⟨Z811,(R Z5736 u38 38),Z811,Z811⟩,(R u99 Z1850 99),(R Z3069 u127 127),(R Z4744 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4973 u50 50) u78 78) u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),Z6502,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2183 u108 108),Z3505⟩,⟨⟨(R u71 Z370 71),(R Z5329 u38 38),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z7135 u28 28) u74 74) u92 92),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2472,Z3830⟩,⟨⟨Z657,(R Z5598 u38 38),Z657,Z657⟩,⟨Z1712,(R (R (R Z7759 u28 28) u92 92) u108 108),Z1712,Z1712⟩,(R (R Z2873 u120 120) u127 127),(R Z4356 u53 53)⟩,⟨⟨(R u84 Z902 84),(R (R Z5774 u50 50) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1952,(R u126 Z3206 126),Z4787⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5014 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1213 84),Z6682,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2246,Z3572⟩,⟨⟨Z457,(R (R Z5384 u50 50) u114 114),Z457,Z457⟩,⟨(R u126 Z1544 126),(R (R Z7357 u28 28) u92 92),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2505 u108 108),Z3882⟩,⟨⟨(R u71 Z733 71),(R Z5643 u53 53),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1763 u114 114),(R Z7851 u108 108),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2946 57),(R Z4548 u38 38)⟩,⟨⟨(R u84 Z999 84),(R (R Z5841 u50 50) u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1986 7),Z3326,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4869,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,Z6022,Z1056,Z1056⟩,Z2061,Z3388⟩,⟨⟨(R u71 Z322 71),(R Z5209 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z6855,Z1288,Z1288⟩,(R u109 Z2330 109),Z3656⟩,⟨⟨(R Z544 u67 67),(R (R Z5494 u50 50) u114 114),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R Z1603 u127 127),(R (R Z7588 u28 28) u92 92),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u99 Z2651 99),(R (R (R Z4099 u50 50) u78 78) u114 114)⟩,⟨⟨Z791,(R (R Z5693 u50 50) u114 114),Z791,Z791⟩,Z1831,(R u57 Z3021 57),(R (R Z4688 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4935 u22 22) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1125 u118 118),Z6286,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u121 Z2119 121),Z3456⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5279 u22 22) u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,(R (R (R Z7058 u28 28) u74 74) u92 92),Z1386,Z1386⟩,(R Z2423 u45 45),Z3727⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),(R Z5550 u127 127),(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨(R Z1655 u92 92),(R Z7729 u108 108),(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2764,Z4259⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5741 u38 38) u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1860,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4750 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1161 71),(R (R Z6534 u28 28) u92 92),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2188 u74 74) u108 108),Z3524⟩,⟨⟨(R u1 Z392 1),(R Z5352 u38 38),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R (R Z7217 u28 28) u92 92),Z1485,Z1485⟩,(R (R Z2480 u46 46) u64 64),Z3854⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5608,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1737 u38 38) u50 50),(R (R (R Z7763 u28 28) u92 92) u108 108),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,(R u56 (R u54 Z2881 54) 56),(R Z4419 u127 127)⟩,⟨⟨Z917,(R Z5782 u127 127),Z917,Z917⟩,Z1959,(R (R Z3232 u61 61) u64 64),Z4794⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5020 u78 78) u127 127),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1225 84),Z6710,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2250,Z3593⟩,⟨⟨Z462,(R (R Z5406 u50 50) u114 114),Z462,Z462⟩,⟨Z1557,(R (R Z7413 u28 28) u92 92),Z1557,Z1557⟩,(R u57 Z2522 57),(R Z3898 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z5658 u38 38),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u99 Z1794 99),(R u121 Z2951 121),(R (R Z4567 u50 50) u114 114)⟩,⟨⟨(R u84 Z1006 84),(R (R (R Z5853 u50 50) u53 53) u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u7 Z1997 7),Z3351,(R Z4837 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4843 u50 50) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5862 u50 50) u114 114) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u99 (R u71 Z2016 71) 99),Z3359⟩,⟨⟨(R Z294 u78 78),(R Z5040 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1245 57),(R Z6760 u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2255,Z3613⟩,⟨⟨Z518,Z5433,Z518,Z518⟩,⟨Z1574,(R (R Z7451 u28 28) u92 92),Z1574,Z1574⟩,(R u121 Z2551 121),(R (R Z4028 u50 50) u114 114)⟩,⟨⟨(R u71 Z751 71),(R Z5668 u53 53),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u99 Z1803 99),(R u121 Z2957 121),(R (R Z4599 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1073,(R Z6086 u108 108),Z1073,Z1073⟩,(R Z2077 u120 120),Z3422⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1336 u92 92),(R (R Z6936 u28 28) u92 92),(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R (R u109 Z2345 109) u125 125),Z3691⟩,⟨⟨Z550,(R Z5508 u127 127),Z550,Z550⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7594 u28 28) u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2661,(R Z4200 u22 22)⟩,⟨⟨Z804,(R Z5707 u127 127),Z804,Z804⟩,Z1836,(R u57 Z3034 57),(R (R Z4720 u53 53) u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4950 u78 78),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1132 7),Z6394,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 (R u109 Z2128 109) 121),Z3475⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1392 u92 92),(R (R (R Z7108 u28 28) u74 74) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u109 Z2438 109),Z3757⟩,⟨⟨(R Z621 u45 45),(R (R Z5575 u50 50) u114 114),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z7740 u28 28) u92 92),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R Z2771 u125 125),(R (R Z4291 u50 50) u114 114)⟩,⟨⟨(R u65 Z856 65),(R (R Z5755 u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1900,(R (R Z3120 u92 92) u108 108),(R Z4772 u22 22)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5000 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1171 71),(R (R Z6562 u28 28) u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u99 Z2226 99),Z3550⟩,⟨⟨(R u65 Z430 65),(R Z5371 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),(R (R Z7255 u28 28) u92 92),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2490,Z3863⟩,⟨⟨(R u7 Z714 7),Z5623,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1751,Z7775,Z1751,Z1751⟩,(R u56 (R u54 Z2890 54) 56),(R (R Z4447 u50 50) u114 114)⟩,⟨⟨(R u84 Z944 84),(R (R Z5802 u50 50) u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,(R Z1971 u118 118),(R u126 Z3306 126),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4853 u38 38) u50 50) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5974,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u99 (R u71 Z2022 71) 99),Z3376⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),(R (R Z6808 u28 28) u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2259,Z3618⟩,⟨⟨Z526,(R Z5453 u127 127),Z526,Z526⟩,⟨Z1584,Z7460,Z1584,Z1584⟩,(R Z2634 u35 35),(R Z4067 u78 78)⟩,⟨⟨Z774,(R (R Z5674 u50 50) u114 114),Z774,Z774⟩,(R u99 (R Z1814 u67 67) 99),(R (R u121 Z2964 121) u125 125),(R (R Z4652 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4890 u50 50) u53 53) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1104,(R Z6126 u74 74),Z1104,Z1104⟩,(R Z2081 u120 120),Z3430⟩,⟨⟨(R u7 Z335 7),(R Z5256 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R (R Z6997 u28 28) u92 92) u108 108),Z1341,Z1341⟩,(R u126 (R u109 Z2380 109) 126),Z3708⟩,⟨⟨Z557,(R (R Z5526 u50 50) u114 114),Z557,Z557⟩,⟨Z1634,(R (R (R Z7648 u28 28) u92 92) u108 108),Z1634,Z1634⟩,Z2674,(R Z4220 u22 22)⟩,⟨⟨(R Z808 u78 78),(R (R Z5716 u38 38) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,(R u99 Z1845 99),(R u121 Z3058 121),(R Z4739 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4956 u78 78),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z6434 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2159 u46 46) u58 58),Z3500⟩,⟨⟨(R u71 Z367 71),(R (R Z5308 u22 22) u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z7132 u28 28) u74 74) u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2459,Z3763⟩,⟨⟨(R Z646 u78 78),Z5588,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z7746 u28 28) u92 92),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2863,Z4320⟩,⟨⟨(R u84 Z891 84),(R (R Z5768 u50 50) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u109 Z1911 109),(R u126 Z3202 126),(R (R (R Z4778 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5010 u38 38) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z6614 u108 108),Z1182,Z1182⟩,Z2243,Z3568⟩,⟨⟨Z452,Z5377,Z452,Z452⟩,⟨(R u126 Z1535 126),Z7298,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2502 u108 108),Z3875⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5639 u50 50) u53 53) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z7793 u108 108),Z1760,Z1760⟩,(R u57 Z2939 57),(R Z4515 u38 38)⟩,⟨⟨(R u84 Z952 84),(R Z5812 u53 53),(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z1976 u118 118),Z3320,Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5998,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R Z2052 u38 38),Z3384⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5202 u22 22) u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2264,Z3633⟩,⟨⟨(R Z540 u67 67),(R (R Z5475 u50 50) u114 114),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1600,(R (R (R Z7527 u28 28) u92 92) u108 108),Z1600,Z1600⟩,Z2646,(R Z4084 u78 78)⟩,⟨⟨Z782,(R (R Z5687 u50 50) u114 114),Z782,Z782⟩,Z1818,Z3018,(R (R (R Z4679 u50 50) u53 53) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4921 u22 22) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,(R Z6162 u74 74),Z1116,Z1116⟩,(R u121 Z2112 121),Z3445⟩,⟨⟨(R u7 Z339 7),(R Z5270 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,(R Z7038 u74 74),Z1379,Z1379⟩,(R u126 Z2391 126),Z3722⟩,⟨⟨(R Z569 u28 28),(R Z5540 u38 38),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1652,(R (R Z7695 u28 28) u92 92),Z1652,Z1652⟩,(R u84 Z2702 84),(R Z4248 u22 22)⟩,⟨⟨(R u1 Z814 1),(R (R Z5737 u38 38) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u99 Z1851 99),Z3071,(R (R (R Z4745 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4979 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1148 7),(R Z6518 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2185 u74 74) u108 108),Z3517⟩,⟨⟨Z386,(R (R Z5334 u50 50) u114 114),Z386,Z386⟩,⟨(R Z1473 u61 61),(R (R (R Z7136 u28 28) u74 74) u92 92),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R Z2475 u46 46) u64 64),Z3833⟩,⟨⟨Z663,(R Z5601 u38 38),Z663,Z663⟩,⟨(R Z1734 u38 38),(R (R Z7760 u28 28) u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2875 u120 120) u127 127),Z4371⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5775 u50 50) u53 53) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1954,(R u126 Z3209 126),Z4789⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5015 u50 50) u78 78) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1219 84),(R Z6694 u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2247,Z3575⟩,⟨⟨Z459,(R (R Z5397 u50 50) u114 114),Z459,Z459⟩,⟨(R Z1547 u78 78),(R (R (R Z7358 u28 28) u92 92) u108 108),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R Z2506 u108 108),Z3883⟩,⟨⟨(R u71 Z736 71),(R Z5652 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1764 u114 114),(R u57 Z2947 57),(R (R Z4551 u38 38) u127 127)⟩,⟨⟨(R u84 Z1000 84),(R (R (R Z5842 u50 50) u114 114) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u7 Z1987 7),Z3333,Z4829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4870 u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,Z6026,Z1058,Z1058⟩,Z2067,Z3412⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z6891 u28 28) u74 74) u92 92),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u109 Z2336 109),Z3661⟩,⟨⟨(R Z545 u67 67),(R (R (R Z5495 u50 50) u53 53) u114 114),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1604 u127 127),(R (R Z7589 u28 28) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u99 Z2655 99),(R (R Z4119 u78 78) u127 127)⟩,⟨⟨Z794,(R (R (R Z5694 u50 50) u53 53) u114 114),Z794,Z794⟩,Z1832,(R u57 Z3022 57),(R (R (R Z4691 u50 50) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4940 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u118 118),Z6342,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u121 (R u109 Z2121 109) 121),Z3469⟩,⟨⟨(R u7 Z343 7),(R Z5283 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1388 u92 92),(R Z7059 u74 74),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u109 Z2428 109),Z3729⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R (R Z5553 u50 50) u114 114),(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨(R Z1657 u92 92),(R (R Z7733 u28 28) u92 92),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R (R Z2766 u118 118) u125 125),Z4263⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1863,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4768 u22 22)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4990 u78 78) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1163 71),(R (R Z6538 u28 28) u92 92),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2189,Z3525⟩,⟨⟨(R u1 Z398 1),Z5353,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R (R Z7248 u28 28) u92 92),Z1487,Z1487⟩,Z2482,Z3858⟩,⟨⟨Z705,(R (R Z5611 u50 50) u114 114),Z705,Z705⟩,⟨(R (R Z1738 u38 38) u50 50),(R (R (R Z7764 u28 28) u92 92) u108 108),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R u56 (R u54 Z2882 54) 56),Z4421⟩,⟨⟨(R Z938 u20 20),(R Z5784 u53 53),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1961,(R (R Z3233 u61 61) u64 64),Z4797⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5022 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1232 u120 120),Z6729,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2251,Z3595⟩,⟨⟨Z493,(R (R (R Z5407 u50 50) u114 114) u127 127),Z493,Z493⟩,⟨Z1558,Z7418,Z1558,Z1558⟩,(R u121 Z2544 121),(R Z3984 u22 22)⟩,⟨⟨(R u71 Z745 71),(R Z5661 u38 38),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u99 Z1796 99),(R u121 Z2952 121),(R (R Z4568 u50 50) u114 114)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5855 u50 50) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2007 71),Z3352,(R Z4838 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21864 ok21864)
