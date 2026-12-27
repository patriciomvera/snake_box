import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 7674539163777948139528) (lf 57349)) (node (lf 14966579351) (lf 1080947480969297944) (lf 14966579351) (lf 14966579351)) (node (lf 12953567408) (lf 8412580088802280210486) (lf 12953567408) (lf 12953567408)) (node (lf 123709890961617) (lf 8855473108646722584676) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3539321) (lf 7674521155976508391444) (lf 1155085)) (node (lf 12282290339) (lf 810733698726395932) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385855918090) (lf 1008918473160097850) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 1130517865075179532) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 1116991672963498036) (lf 101166210138144) (lf 12013756563)) (node (lf 1450033) (lf 1080949679992782876) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 954868682575216704) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007269) (lf 138000118136864) (lf 2007269) (lf 2007269))) (node (node (lf 10330573015638421454856) (lf 119856096428122) (lf 8191327250706466537534) (lf 10330573015638421454856)) (node (lf 9076653868811560468630) (lf 8412634130898297126964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026649) (lf 1035944469373567060) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162383) (lf 134701986414640) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3408215) (lf 1071957875511640072) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 8043699234030272217112) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042021443) (lf 8412670160794827784246) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 136347898544234) (lf 15504007363) (lf 15504007363))) (node (node (lf 647185) (lf 83566776221703) (lf 936849887495585812) (lf 647185)) (node (lf 12416491657) (lf 7822239228152575868956) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104460) (lf 126450683002938) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332299202606) (lf 138001058529300) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516071190675) (lf 119852807700491) (lf 1071964470836232224) (lf 99516071190675)) (node (lf 16174817457) (lf 8855473069064303984668) (lf 16174817457) (lf 16174817457)) (node (lf 14698586323) (lf 1008911876761583680) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 1130494776941264932) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029725442067) (lf 136348770959466) (lf 8781623070961850581072) (lf 50029725442067)) (node (lf 136902151184537) (lf 1035926877187522612) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675210) (lf 1035944470984310868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 1130514569895690302) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 936823496263729160) (lf 4630683653)) (node (lf 12013887651) (lf 1008889885857857560) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 8486511180285328752694) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616103) (lf 1130496974085505032) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695919) (lf 864776894657298439) (lf 972859988789952534) (lf 1695919)) (node (lf 11879669901) (lf 1035913683047759900) (lf 11879669901) (lf 11879669901)) (node (lf 8707800064226900869260) (lf 1035953265466703930) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792259289136) (lf 1130500273559961622) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7822230220957885309074) (lf 918839882200645643) (lf 1071957877524906022) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 8486322028001467220020) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1080969472141819968) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007261) (lf 1130507971215212582) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236565) (lf 6715425574329711493144) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 8486529193584326639668) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1080989262411497558) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 1130534361507938372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3342703) (lf 8191020978444014092300) (lf 13745036271621)) (node (lf 1351813) (lf 9150593950447406153752) (lf 1351813) (lf 1351813)) (node (lf 7047094281) (lf 1080963974583681078) (lf 7047094281) (lf 7047094281)) (node (lf 66528037642343) (lf 134699302060040) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456905) (lf 954862082686615559) (lf 8781532967083465801750) (lf 11879456905)) (node (lf 4228243499) (lf 918820091662532636) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 918839882871832640) (lf 14966972619) (lf 14966972619)) (node (lf 2056437) (lf 1130494776270176282) (lf 2056437) (lf 2056437))) (node (node (lf 100065759912082) (lf 1026932871938015239) (lf 936859785516154954) (lf 100065759912082)) (node (lf 34638307581975) (lf 98964502691892) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 8412724216084984234060) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 1103489672254357546) (lf 3318163) (lf 3318163))) (node (node (lf 120956816359564) (lf 819738700836945944) (lf 120956816359564) (lf 120956816359564)) (node (lf 864796144030826654) (lf 918834384642457654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269373646) (lf 1008926171754922074) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522869) (lf 138003608305758) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548869) (lf 3440973) (lf 882780298318970888) (lf 548869)) (node (lf 35736342732825) (lf 7822284261949826400280) (lf 35736342732825) (lf 35736342732825)) (node (lf 1614019) (lf 9150449851752004452406) (lf 1614019) (lf 1614019)) (node (lf 123709958062288) (lf 125352782151780) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9887797112474035109892) (lf 3359103) (lf 101165002129428) (lf 9887797112474035109892)) (node (lf 15503646887) (lf 810733700605444124) (lf 15503646887) (lf 15503646887)) (node (lf 8043708269824413548682) (lf 1117004865827602490) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929895) (lf 137998105378828) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29138736029715) (lf 864791188308672523) (lf 114361557975072) (lf 29138736029715)) (node (lf 1369155862660497424) (lf 981870489130188828) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 132506252353681) (lf 1035933474257289280) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523817079) (lf 138001460477984) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094462601) (lf 1117015860944044043) (lf 7674755369545411149892) (lf 101715094462601)) (node (lf 12953526455) (lf 9150503893848021368884) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454554264) (lf 116556688965716) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293455) (lf 138001461477438) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3391835) (lf 8191210127429340741640) (lf 1597587)) (node (lf 3422855203) (lf 8855355973274968883224) (lf 3422855203) (lf 3422855203)) (node (lf 6778560517) (lf 9150539923744552026166) (lf 6778560517) (lf 6778560517)) (node (lf 57731139018789) (lf 1103463281693196296) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 918817891967762439) (lf 7969849205141493235732) (lf 647199)) (node (lf 96768164659336) (lf 8486322014807327686684) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510062301387) (lf 1008926169741606970) (lf 121510062301387) (lf 121510062301387)) (node (lf 131957436235950) (lf 1130514567077117972) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136283283) (lf 125351036928011) (lf 7231979450987862016036) (lf 117110136283283)) (node (lf 16174686353) (lf 1116978477548781596) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 8486529200181396406336) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 1130507971080994852) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85231410240267290920763402) (lf 6641530511643681980440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341787) (lf 98964502921268) (lf 4228341787) (lf 4228341787)) (node (lf 9224371956382669815962) (lf 1080980467258097748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326235) (lf 1130525565012131902) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 5682263784414951669772) (lf 11074084997)) (node (lf 55528894275619) (lf 1116976278525362200) (lf 55528894275619) (lf 55528894275619)) (node (lf 15436726466) (lf 8486529194683838267446) (lf 15436726466) (lf 15436726466)) (node (lf 108203214782563847118798886) (lf 138001058430984) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 981870490002604060) (lf 855785094336987158) (lf 2214731789)) (node (lf 15906152589) (lf 85770363158556) (lf 15906152589) (lf 15906152589)) (node (lf 1695823) (lf 125352782102586) (lf 1695823) (lf 1695823)) (node (lf 132507124990160) (lf 1103489670912180246) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1237015) (lf 981890277923356679) (lf 7231979454286396899370) (lf 1237015)) (node (lf 3557072917) (lf 819754096684089396) (lf 3557072917) (lf 3557072917)) (node (lf 52232775720983) (lf 8486457149184428113996) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640414) (lf 1103496269055787046) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1946378253) (lf 7822230218754297856024) (lf 1946378253) (lf 1946378253)) (node (lf 69823350956087) (lf 1026919679543509044) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001951) (lf 1080990361923141718) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326247) (lf 138002266128458) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268778629) (lf 3457393) (lf 7453160222693544607756) (lf 10268778629)) (node (lf 15369281669) (lf 8855464059666025971736) (lf 15369281669) (lf 15369281669)) (node (lf 1477237858288402440) (lf 105558888153146) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 7584161893) (lf 1103463281961631756) (lf 7584161893) (lf 7584161893))) (node (node (lf 1204243) (lf 981883680853491723) (lf 936831192845123606) (lf 1204243)) (node (lf 7449600047) (lf 954848888681562140) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 8486421113790339317824) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 1130507970409906202) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768341) (lf 116554004594699) (lf 1071971072872398928) (lf 18143619768341)) (node (lf 101717107957911) (lf 8043645206227906461748) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 1026932872340865100) (lf 6510288981) (lf 6510288981)) (node (lf 3547567) (lf 134701583761450) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 819738702179123224) (lf 4228128799) (lf 4228128799)) (node (lf 864796144030826654) (lf 1008906378532044854) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269275294) (lf 8855473103149164445786) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522871) (lf 5460866824533992112136) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 74773770272776) (lf 286739)) (node (lf 53330676293661) (lf 8412580072309605793816) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663171) (lf 8043699250522946633782) (lf 1663171) (lf 1663171)) (node (lf 7181475939) (lf 1080990361923174502) (lf 7181475939) (lf 7181475939))) (node (node (lf 10537246853) (lf 3473791) (lf 972858889278324756) (lf 10537246853)) (node (lf 11879637157) (lf 8486313007608072929308) (lf 11879637157) (lf 11879637157)) (node (lf 981897982089117834) (lf 1026937269984591930) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826572574823) (lf 137998641659924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29138736029701) (lf 100064014286859) (lf 882809985133166624) (lf 29138736029701)) (node (lf 12953460911) (lf 8855446047466539712540) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898670224) (lf 105561572687936) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800679) (lf 138002668584992) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307280490633) (lf 1080989262411497483) (lf 936856481612562500) (lf 119307280490633)) (node (lf 16711622839) (lf 8412670159695316156468) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 8855446078252865290324) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 138002669437008) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3211615) (lf 7969876220142187741192) (lf 872488965)) (node (lf 3422904355) (lf 8265096191712208519192) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182403) (lf 100062672371766) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 1130488177992351752) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1302673) (lf 1026904284635267079) (lf 7969930269934786052116) (lf 1302673)) (node (lf 1400875) (lf 819740902544556060) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1117012562409111610) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407076245678) (lf 134700107366420) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108257235077) (lf 9329000506) (lf 828759099599880230) (lf 117108257235077)) (node (lf 3959857203) (lf 819754092120686644) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 1026926276613275712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437688) (lf 1130517866685792292) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120407194837147) (lf 7526974227183351070744) (lf 120407194837147) (lf 120407194837147)) (node (lf 32439015923739) (lf 9150566944242804670516) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 1117012562409111638) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 1103492972534120516) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 6272559594774731063308) (lf 13221601413)) (node (lf 1315106069256880132) (lf 8486484142194890063896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5973352517) (lf 1026920779055136822) (lf 5973352517) (lf 5973352517)) (node (lf 15504007335) (lf 1130511267736879112) (lf 15504007335) (lf 15504007335))) (node (node (lf 3288473609) (lf 85769020735495) (lf 999900282413105174) (lf 3288473609)) (node (lf 129753781928076) (lf 8043645193033766928412) (lf 129753781928076) (lf 129753781928076)) (node (lf 6375989323) (lf 126452293746746) (lf 6375989323) (lf 6375989323)) (node (lf 132506990543024) (lf 1130522263792844822) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 84022336846697872777953286) (lf 1035933474257109003) (lf 972878686393663536) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 98961818337332) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822102) (lf 1026932871938097228) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3187075) (lf 1130525563401519142) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 8486313005409049673752) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216705567) (lf 1035926878798266420) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451415) (lf 1117024657037197398) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 134704133898320) (lf 3260715) (lf 3260715)))) (node (node (node (lf 106507) (lf 3506547) (lf 855760899175350284) (lf 106507)) (node (lf 125906229436549) (lf 8855473066865280729112) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829174317131) (lf 1035933474257109050) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076604459) (lf 137998104789004) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 1026919677798285323) (lf 828753601236353050) (lf 1812127763)) (node (lf 16040468655) (lf 8855392004271011168284) (lf 16040468655) (lf 16040468655)) (node (lf 6510223437) (lf 918839885556187200) (lf 6510223437) (lf 6510223437)) (node (lf 2056419) (lf 1130517866014703642) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233367) (lf 116556688949259) (lf 7674728344649111994430) (lf 48930482233367)) (node (lf 135802102669479) (lf 864790091615698996) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 8855473095452583051340) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 1130507971886301232) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 918817891968040984) (lf 6375596059) (lf 6375596059)) (node (lf 4362592289) (lf 1080963973643714614) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018337) (lf 9150666044325327929434) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 8191020976244990836744) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 936849886690279432) (lf 1138821)) (node (lf 53330676293649) (lf 9150449835259330035736) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 8855355989767643299894) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 1080990362862747750) (lf 7181459491) (lf 7181459491))) (node (node (lf 7526974222789667537028) (lf 702645114081869848) (lf 7674593213570546450452) (lf 7526974222789667537028)) (node (lf 11879637129) (lf 810733703289798684) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 116556688949306) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 1130496974890811412) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 83417800140907063963435012) (lf 105562444922938) (lf 104460584468512) (lf 83417800140907063963435012)) (node (lf 1581233) (lf 1026906484061798428) (lf 1581233) (lf 1581233)) (node (lf 6107603027) (lf 8855419045659984740416) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 138003608223776) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878684850667668) (lf 1080990361923141643) (lf 936859780147445834) (lf 972878684850667668)) (node (lf 12416622745) (lf 9150539922645040398388) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275482) (lf 9150611997831264501844) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 16845832296) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 7674755336560062316552) (lf 1409392645)) (node (lf 15235063971) (lf 8855392002071987912728) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 8265123229802647207990) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 1130493675550572552) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433739) (lf 810733698323546123) (lf 972858890352525332) (lf 1433739)) (node (lf 10994736881380318601226) (lf 85767678803996) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 130306155323533) (lf 123152416636986) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 137998775877654) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136348821) (lf 8456192007) (lf 936849888703545382) (lf 117110136348821)) (node (lf 12282405043) (lf 819754093999734836) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1080969471202246720) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 1130496976098770982) (lf 2056411) (lf 2056411))) (node (node (lf 981871590655615114) (lf 702645111867277336) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 483357) (lf 1008905279691817012) (lf 483357) (lf 483357)) (node (lf 14832804045) (lf 1117015860944044118) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 1103503967650562116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73735) (lf 3506539) (lf 7231790286609372577804) (lf 73735)) (node (lf 12148056227) (lf 8412724187497681911832) (lf 12148056227) (lf 12148056227)) (node (lf 5973254153) (lf 1080963973644107830) (lf 5973254153) (lf 5973254153)) (node (lf 1108016365720846502) (lf 1130517864806744072) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436219409) (lf 98959939239947) (lf 855766399552307222) (lf 5436219409)) (node (lf 3288719399) (lf 864776897476165660) (lf 3288719399) (lf 3288719399)) (node (lf 1712335) (lf 1117024657037197370) (lf 1712335) (lf 1712335)) (node (lf 811059) (lf 137998776467478) (lf 811059) (lf 811059))) (node (node (lf 100615582834835) (lf 105561572507659) (lf 882809992917844030) (lf 100615582834835)) (node (lf 1098977826827436180) (lf 1035926877187293236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 8265123241897275113548) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 1130500274902138922) (lf 3252619) (lf 3252619))) (node (node (lf 86321998758028) (lf 810731504266543128) (lf 86321998758028) (lf 86321998758028)) (node (lf 96114251527134608856825886) (lf 9150666023434607001652) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105784551419033653416149022) (lf 8486511200076538052698) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 134704670769240) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155211) (lf 3424633) (lf 7969876222341210996748) (lf 1155211)) (node (lf 10847144907794593103878) (lf 9150666008041444212760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 105561572507706) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 138001058463756) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161191059) (lf 98963160465419) (lf 7969876230037792391194) (lf 14161191059)) (node (lf 12819226791) (lf 1008892084881113116) (lf 12819226791) (lf 12819226791)) (node (lf 7584096337) (lf 8486457142587358347328) (lf 7584096337) (lf 7584096337)) (node (lf 1859763) (lf 137999044902938) (lf 1859763) (lf 1859763))) (node (node (lf 48929945329673) (lf 136348770959446) (lf 909831585313407038) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 7822338320538517733428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 1117004866230616140) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 1103496269726875696) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 1008889885857628184) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 7822284278442500816950) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315872) (lf 1026943868799320160) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457353) (lf 7969669054559328321544) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 693629116385280008) (lf 90117)) (node (lf 14966841503) (lf 1116976278525132824) (lf 14966841503) (lf 14966841503)) (node (lf 12953518256) (lf 8486367065097252634678) (lf 12953518256) (lf 12953518256)) (node (lf 1013431976714764496) (lf 9150621013826612281444) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 7969669061156398088212) (lf 9887580933094851559428)) (node (lf 15503515811) (lf 7084360458003596869660) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 1035940071326974010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941733) (lf 1103503963892465676) (lf 1941733) (lf 1941733))) (node (node (lf 14161240211) (lf 98964502642695) (lf 855780690384781344) (lf 14161240211)) (node (lf 62126769446929) (lf 1116978477548617756) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353743) (lf 981890277923536960) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007253) (lf 138000520839200) (lf 2007253) (lf 2007253))) (node (node (lf 84122774184073) (lf 1117012563684425818) (lf 972881980096708670) (lf 84122774184073)) (node (lf 106115288719541) (lf 8486421107193269551156) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930329) (lf 116555346788436) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211535) (lf 138000521297968) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3424599) (lf 7231979435594699227144) (lf 1335435)) (node (lf 1335331) (lf 8265060162915189489688) (lf 1335331) (lf 1335331)) (node (lf 5704884293) (lf 8486457137089800208438) (lf 5704884293) (lf 5704884293)) (node (lf 15504007331) (lf 1117024657439916144) (lf 15504007331) (lf 15504007331))) (node (node (lf 253963) (lf 83566776221707) (lf 972878684514615316) (lf 253963)) (node (lf 12416589961) (lf 819740899860201500) (lf 12416589961) (lf 12416589961)) (node (lf 1495237412451287052) (lf 7114244154) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058063) (lf 1130507970007253012) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235091) (lf 119856096297018) (lf 972891874627551264) (lf 117108257235091)) (node (lf 16174686353) (lf 9150620974244193681436) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 8855446067257749012544) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 1130496975964553252) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 8456585227) (lf 999913473465630800) (lf 50031738724379)) (node (lf 16711622809) (lf 98963160743988) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 1080980466318524500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 1130517868430622782) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 972852293282758664) (lf 4630814725)) (node (lf 15235113123) (lf 1026904284635775000) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 1008906379203444790) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808365607) (lf 1103478674856214536) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 927837191354318986) (lf 864776894657298443) (lf 82470351667222) (lf 927837191354318986)) (node (lf 11476967565) (lf 85769020981276) (lf 11476967565) (lf 11476967565)) (node (lf 8707854109071898132620) (lf 125351439925306) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107217) (lf 134702523662358) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230218758660702340) (lf 954868679756480519) (lf 7231979452087373643814) (lf 7822230218758660702340)) (node (lf 819754100241744018) (lf 819754095341912116) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9002984002601856041108) (lf 1116998269160849472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941725) (lf 1103489671985922086) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236557) (lf 810731499703140376) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 1026919678201331764) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 1117018059967332438) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 1130517869235929162) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1677795333) (lf 3375473) (lf 666609717644263436) (lf 1677795333)) (node (lf 1876133) (lf 1008889887871205400) (lf 1876133) (lf 1876133)) (node (lf 7047159817) (lf 1116992771602710582) (lf 7047159817) (lf 7047159817)) (node (lf 7584161895) (lf 137997836943368) (lf 7584161895) (lf 7584161895))) (node (node (lf 14026940553) (lf 954862082686615563) (lf 7674755344256643710998) (lf 14026940553)) (node (lf 7449468971) (lf 8486421093999130017820) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8043699256020504772672) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 1130496975293464602) (lf 2007267) (lf 2007267))) (node (node (lf 100066162573463) (lf 1035940071326973959) (lf 972891881070067792) (lf 100066162573463)) (node (lf 11437512784544503578646) (lf 7527136372163099492404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901719) (lf 8486511192379956658252) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 1130514568553513002) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 8264961083723387158552) (lf 1302559) (lf 1302559)) (node (lf 105565935550638) (lf 954863182198292534) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708908190) (lf 9150612001129799385178) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 1130534363252768862) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3457357) (lf 936823494652723208) (lf 548871)) (node (lf 53328528777241) (lf 864774697110732824) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 864791192469504054) (lf 13624713411) (lf 13624713411)) (node (lf 123709823844560) (lf 9150666049822886068324) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10537279629) (lf 3383707) (lf 855765297221861396) (lf 10537279629)) (node (lf 127005875298467) (lf 8043591149838238384156) (lf 127005875298467) (lf 127005875298467)) (node (lf 927853687049044106) (lf 112158642372666) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574827) (lf 1130534357749841932) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46730922074131) (lf 864791193341919286) (lf 118759604551712) (lf 46730922074131)) (node (lf 11216124835161333678096) (lf 8412724189696705167388) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080987069898670284) (lf 105560230510656) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147495) (lf 134703328296992) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507017) (lf 1117015862219309152) (lf 909834883848290372) (lf 119307280507017)) (node (lf 106115288719513) (lf 918833288486420532) (lf 106115288719513) (lf 106115288719513)) (node (lf 136354006204568) (lf 9150566961834990714964) (lf 136354006204568) (lf 136354006204568)) (node (lf 3326223) (lf 134703329247300) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3440987) (lf 855758702970912776) (lf 1597603)) (node (lf 2886000675) (lf 9150503878454858579992) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 954863185017077814) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339076) (lf 1130484879457419272) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647215) (lf 954846689523597323) (lf 7674728321559367811092) (lf 647215)) (node (lf 101166211170440) (lf 819740901202378780) (lf 101166211170440) (lf 101166211170440)) (node (lf 130306155323595) (lf 1026940568519524410) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080995317645164718) (lf 1130517865612050452) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339658901) (lf 126450682773515) (lf 7674701308757696561188) (lf 99516339658901)) (node (lf 132504104607889) (lf 85770363551772) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 1026926275271098432) (lf 1744981) (lf 1744981)) (node (lf 206716307046488) (lf 1103489671851704356) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 85232590831888008332066826) (lf 6715317487938654404632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959775259) (lf 8412697181293080428596) (lf 3959775259) (lf 3959775259)) (node (lf 15101305051) (lf 1008926169741606998) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 134702925938750) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3506533) (lf 666609712812425228) (lf 13221568645)) (node (lf 55528894275589) (lf 83571340132376) (lf 55528894275589) (lf 55528894275589)) (node (lf 1884354) (lf 1026920777712959542) (lf 1884354) (lf 1884354)) (node (lf 13208400238713586335782) (lf 1103486371437723656) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 3288473613) (lf 1008892084880637959) (lf 882806692101259286) (lf 3288473613)) (node (lf 96768433094796) (lf 7527136358968959959068) (lf 96768433094796) (lf 96768433094796)) (node (lf 5436465227) (lf 126450951569466) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990128) (lf 1130514567211335702) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 47830433718291) (lf 1026926274868150279) (lf 855777394668585002) (lf 47830433718291)) (node (lf 1387137825643986964) (lf 864790088797077556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856315822162) (lf 954875278302806092) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1720444884563640382) (lf 1130517866820010022) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888187405) (lf 810731501582188568) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148527) (lf 1035926877456089140) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 1117019159478976598) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 1130534361910591562) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268844169) (lf 3482023) (lf 7674521151578461880332) (lf 10268844169)) (node (lf 12148056197) (lf 9150611964845915668504) (lf 12148056197) (lf 12148056197)) (node (lf 12101532535098593280008) (lf 981890277923356730) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 8121032805) (lf 1130484879725854732) (lf 8121032805) (lf 8121032805))) (node (node (lf 1543675923) (lf 1008905279020367879) (lf 972859989864153110) (lf 1543675923)) (node (lf 11879702699) (lf 8265096193911231774748) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 918839884214009920) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1103489671180615706) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 1035944469373550603) (lf 118759604682840) (lf 13745439023113)) (node (lf 105015777091751) (lf 8265006135112823734324) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 8855464088253328293964) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 138000118644778) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 9150404799263056248856) (lf 6375612447) (lf 6375612447)) (node (lf 105015575691422) (lf 1026920777309962294) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610177917086) (lf 1035947769519194202) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 828743704423596040) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 828753600028393480) (lf 548883)) (node (lf 35736342700049) (lf 8486367048604578218008) (lf 35736342700049) (lf 35736342700049)) (node (lf 1728707) (lf 8412634131997808754742) (lf 1728707) (lf 1728707)) (node (lf 6778806339) (lf 1117019159479009382) (lf 6778806339) (lf 6778806339))) (node (node (lf 112710479093893) (lf 3506559) (lf 81370840039444) (lf 112710479093893)) (node (lf 12416508069) (lf 810733701947621404) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 116555346772026) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 1103472078591655956) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46730922074117) (lf 100064887291958) (lf 936853181466918944) (lf 46730922074117)) (node (lf 16174686383) (lf 9150593952646429409308) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898653840) (lf 8265123235300205346880) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800663) (lf 134704670638112) (lf 8523800663) (lf 8523800663))) (node (node (lf 119309428007061) (lf 125352782102535) (lf 972885278631592004) (lf 119309428007061)) (node (lf 136901614297241) (lf 8486457135990288580660) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 134704671424600) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 8191237149027105013768) (lf 1409359877)) (node (lf 11208532131) (lf 8412670144302153367576) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1080963973643943990) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 134699301470216) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433745) (lf 1035911484024225803) (lf 8191291198819703324692) (lf 1433745)) (node (lf 58827831894059) (lf 864776894657544220) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323589) (lf 119855223881786) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974385) (lf 137998642249748) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 131948912001035) (lf 855785095410728998) (lf 117110136316053)) (node (lf 3959873587) (lf 7084369478396991160372) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 1035933474525855808) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 1130525563267301412) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120407060603027) (lf 702645110525100056) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834533905444192282) (lf 981883683269722164) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305045) (lf 1026943867054456918) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 1130514570298343492) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 6493920523659648335884) (lf 11074183301)) (node (lf 1351843) (lf 981868288764755992) (lf 1351843) (lf 1351843)) (node (lf 7047094341) (lf 1035927976967716918) (lf 7047094341) (lf 7047094341)) (node (lf 16577847527) (lf 1103492968507588616) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957257) (lf 1116978478823964700) (lf 101165136936982) (lf 5435957257)) (node (lf 129754184581260) (lf 8265006121918684200988) (lf 129754184581260) (lf 129754184581260)) (node (lf 7449731147) (lf 131948912394298) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1103503964563554326) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 105560230330375) (lf 855780693203468336) (lf 84023517438318590189256710)) (node (lf 1098979476296319140) (lf 981883680853540916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 1035940071327055948) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 134701315325990) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 810731502924365848) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672815) (lf 1080962874132480052) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 131949851967574) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 1103512764549021776) (lf 3309867) (lf 3309867)))) (node (node (node (lf 221195) (lf 3252619) (lf 828753600296828940) (lf 221195)) (node (lf 1368103) (lf 1035911485635477528) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 105560230330426) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098570) (lf 1130494775330652172) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10134659219) (lf 1026919680415924276) (lf 936849887898239002) (lf 10134659219)) (node (lf 11745452199) (lf 9150539909450900865052) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 954868679890862144) (lf 7583965261) (lf 7583965261)) (node (lf 2056403) (lf 1130522264061280282) (lf 2056403) (lf 2056403))) (node (node (lf 48929945346057) (lf 123154631229526) (lf 7969876249829001691198) (lf 48929945346057)) (node (lf 135802102669463) (lf 8855301945472603127860) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 1035940072937799756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 1103489672657010736) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 954846689523875864) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1116992771199549494) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 1080983765792981082) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 666607518621007880) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 972878683709308936) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 864774699795087384) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 9150503894947532996662) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1117019159881777254) (lf 15504023779) (lf 15504023779))) (node (node (lf 139275) (lf 810731499300257799) (lf 7674638249566820237332) (lf 139275)) (node (lf 12416508041) (lf 819740897981153308) (lf 12416508041) (lf 12416508041)) (node (lf 44535388872717) (lf 119852807929914) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833839) (lf 1103478675661520916) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83418980732527781374738436) (lf 112155286781963) (lf 1071961172301299744) (lf 83418980732527781374738436)) (node (lf 1450129) (lf 8855464061865049227292) (lf 1450129) (lf 1450129)) (node (lf 6107619411) (lf 981890280339488832) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 16442523680) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850651272) (lf 1117019159478976523) (lf 8191327257303536304202) (lf 972878684850651272)) (node (lf 16711622837) (lf 954862085505450036) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224209946) (lf 1026937271729553492) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 138004682702958) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 909801898499457032) (lf 2483134469)) (node (lf 11476983971) (lf 9150539907251877609496) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 8486484158687564480566) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074083391570215076) (lf 1103473177297993736) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695883) (lf 85765799510023) (lf 101165136347158) (lf 1695883)) (node (lf 90068884532267569981440010) (lf 981870486714007580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1080987063388209210) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 1130493676490096662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 8456192011) (lf 972878685722574886) (lf 117110136283269)) (node (lf 12148170915) (lf 8043600170231632674868) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1116998268758081600) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 1130500274633703462) (lf 2056429) (lf 2056429))) (node (node (lf 981870491076804746) (lf 8855139800492854706200) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 532533) (lf 8855446060660679245876) (lf 532533) (lf 532533)) (node (lf 14832803997) (lf 123153758814294) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 1130525565414785092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3211631) (lf 7453151215494289850380) (lf 188423)) (node (lf 15369281699) (lf 8486511163792654336024) (lf 15369281699) (lf 15369281699)) (node (lf 7046995977) (lf 1116992771199942710) (lf 7046995977) (lf 7046995977)) (node (lf 62129454243941) (lf 1103500665089097736) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731940489) (lf 98965375107124) (lf 7453367393773962166294) (lf 9731940489)) (node (lf 4228259887) (lf 8855301932278463594524) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 131949851967546) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 1130534358420930582) (lf 679987) (lf 679987))) (node (node (lf 100615985504407) (lf 105562445430848) (lf 936853188446388286) (lf 100615985504407)) (node (lf 1098979476296204436) (lf 98963160514612) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603545) (lf 8486484170782192386124) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260675) (lf 134702523826218) (lf 3260675) (lf 3260675))) (node (node (lf 120956816408724) (lf 819738698957897752) (lf 120956816408724) (lf 120956816408724)) (node (lf 96114251522628260181950494) (lf 1080962875072053300) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424664121374) (lf 1008926170412744794) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260721) (lf 1103512765085892696) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1269899) (lf 3449251) (lf 8191327223218675843084) (lf 1269899)) (node (lf 10847144912192639614982) (lf 1080947481909264408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979607107) (lf 954875276826345530) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177957) (lf 1130507969470382092) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 98965375500340) (lf 882790196339834906) (lf 10403111059)) (node (lf 16040452263) (lf 1026906483659030556) (lf 16040452263) (lf 16040452263)) (node (lf 7583965201) (lf 954868681233039424) (lf 7583965201) (lf 7583965201)) (node (lf 1728691) (lf 1130534358689366042) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233353) (lf 8456421387) (lf 7969930293024530235454) (lf 48930482233353)) (node (lf 9076653869361651925142) (lf 918833285802065972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 981901273039814740) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 1130517867491098672) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 1026904284635545624) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272048) (lf 864791189785149494) (lf 106115624272048) (lf 106115624272048)) (node (lf 1585320401054597152) (lf 9150666047623862812768) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490121) (lf 8191029983444245594120) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 101164196823048) (lf 155653)) (node (lf 999903581552459926) (lf 83571339903000) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1597507) (lf 864791191127326774) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 1080989262411546724) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 675621314945531924) (lf 81000833945388945089052676)) (node (lf 12282355879) (lf 7527082315773431414812) (lf 12282355879) (lf 12282355879)) (node (lf 120410416455883) (lf 112157300195386) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941709) (lf 1130525561656688652) (lf 1941709) (lf 1941709))) (node (node (lf 7748434236364146507923) (lf 98964502642699) (lf 104465953177632) (lf 7748434236364146507923)) (node (lf 1369129474381430800) (lf 85770363387932) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 132506252353741) (lf 1008911876090413120) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007221) (lf 16443179040) (lf 2007221) (lf 2007221))) (node (node (lf 101715094462613) (lf 119856096591962) (lf 999903577860980798) (lf 101715094462613)) (node (lf 12416639157) (lf 918833287144243252) (lf 12416639157) (lf 12416639157)) (node (lf 136354476007636) (lf 1080980466318360660) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244303) (lf 1130534360165761072) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3473751) (lf 7674701293364533772296) (lf 1597579)) (node (lf 2617548835) (lf 8412634115505134338072) (lf 2617548835) (lf 2617548835)) (node (lf 6778626117) (lf 954863183674900534) (lf 6778626117) (lf 6778626117)) (node (lf 1035953273856082082) (lf 1103458883646619656) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 385035) (lf 83572212318232) (lf 101165002719252) (lf 385035)) (node (lf 828759099600830600) (lf 8264961085922410414108) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495239061920055308) (lf 136347495612474) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192058031) (lf 1103489670777962516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 123154631229498) (lf 999913472794427424) (lf 99516339626131)) (node (lf 12953460881) (lf 1035913684658733084) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 9150593972437638709312) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264484952) (lf 1130500274499485732) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 50031738740763) (lf 1117024657037197319) (lf 50031738740763) (lf 50031738740763)) (node (lf 9150449853405433594008) (lf 1080962874132316212) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 9224371956933029609626) (lf 116556689129556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 1103500668712976446) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 999873891047030792) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 83569997955096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843523) (lf 9150593966940080570422) (lf 15503843523) (lf 15503843523)) (node (lf 65428391780391) (lf 1130500272620437512) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1187857) (lf 954848888546885643) (lf 7969732112650693017622) (lf 1187857)) (node (lf 11879620749) (lf 1080949679992553500) (lf 11879620749) (lf 11879620749)) (node (lf 8707854107422429315212) (lf 1080989262411497530) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507191877809) (lf 138001058545686) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957683957892) (lf 954868679756480523) (lf 7969876236634862157862) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8855256909476329340980) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 954875276960628812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 137455329968348) (lf 1130511269750145062) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 2214830107) (lf 7084360455804573614104) (lf 2214830107) (lf 2214830107)) (node (lf 69823350956091) (lf 8855464075059188760628) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001999) (lf 125352782102614) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 1130525565817438282) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677860873) (lf 3408241) (lf 8781316788803793485836) (lf 1677860873)) (node (lf 12148056197) (lf 8486529178191163850776) (lf 12148056197) (lf 12148056197)) (node (lf 1477237858288402500) (lf 918839882200645690) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 8121032807) (lf 1103512759717183496) (lf 8121032807) (lf 8121032807))) (node (node (lf 14027202705) (lf 98961818288135) (lf 7969930271034297679894) (lf 14027202705)) (node (lf 4228243495) (lf 918820093004709916) (lf 4228243495) (lf 4228243495)) (node (lf 1827023) (lf 8265060184905422045248) (lf 1827023) (lf 1827023)) (node (lf 2007251) (lf 1130500273828397082) (lf 2007251) (lf 2007251))) (node (node (lf 100066162565266) (lf 1035940071326973963) (lf 999913478834339920) (lf 100066162565266)) (node (lf 11437512780695877238806) (lf 7822284277342989189172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401625) (lf 9150593979034708475980) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 1130517867088445482) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 8412535036313332006936) (lf 2214846491) (lf 2214846491)) (node (lf 105565935550622) (lf 100061329965110) (lf 105565935550622) (lf 105565935550622)) (node (lf 123160269373598) (lf 1026940570264436826) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408183) (lf 134706147213416) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 972852292208558088) (lf 155659)) (node (lf 35736342732817) (lf 8043645190834743672856) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161584323) (lf 7822338321638029361206) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1080989263351119972) (lf 1859683) (lf 1859683))) (node (node (lf 112710479126669) (lf 3408255) (lf 882786895388737556) (lf 112710479126669)) (node (lf 127005875364007) (lf 8264952078723155656732) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300426) (lf 116554004594746) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856929871) (lf 1130485979774369812) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 29139004497941) (lf 1026920777309929483) (lf 122058139484192) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 8486511165991677591580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322190992) (lf 1080969471202082880) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 138001863180320) (lf 8121147479) (lf 8121147479))) (node (node (lf 119309428007063) (lf 1035953265466703883) (lf 7969930296323065118788) (lf 119309428007063)) (node (lf 136902151184567) (lf 954862082821095476) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007576) (lf 8412724220483030745172) (lf 136354476007576) (lf 136354476007576)) (node (lf 3178773) (lf 138002266783818) (lf 3178773) (lf 3178773)))) (node (node (node (lf 873787397950750852) (lf 3473755) (lf 7453367386077380771848) (lf 873787397950750852)) (node (lf 3422871587) (lf 918817895323631640) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 1026920777310191670) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339044) (lf 1103464381204840456) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81605370723245044590002182) (lf 83568655269899) (lf 7969876226739257507860) (lf 81605370723245044590002182)) (node (lf 101166882275464) (lf 8855256896282189807644) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912724082829) (lf 119853881704506) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436039342) (lf 1103500665894404116) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108525703317) (lf 7114014727) (lf 972867686445547556) (lf 117108525703317)) (node (lf 1466419) (lf 9150666010240467468316) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 8855464081656258527296) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 1130514568150859812) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590957989897477251082) (lf 702645108646051864) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576115755) (lf 981883681927544884) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853205) (lf 1026940568519524438) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 138001460822078) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 6051198665889813790732) (lf 10000375941)) (node (lf 1315079680977813508) (lf 8265123213309972791320) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1884366) (lf 8855464076158700388406) (lf 1884366) (lf 1884366)) (node (lf 13208400242012121219110) (lf 1130507969201946632) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5435957261) (lf 1008892084880637963) (lf 936849887629803542) (lf 5435957261)) (node (lf 129754184630436) (lf 7822284264148849655836) (lf 129754184630436) (lf 129754184630436)) (node (lf 6376005711) (lf 1080990361923141690) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919390896) (lf 1130517865746268182) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 30238650343447) (lf 1026926274868150283) (lf 972870984980430890) (lf 30238650343447)) (node (lf 101716973740181) (lf 918833285130829876) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 8855392030659290234956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563509310) (lf 1103500667102363686) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214830101) (lf 8264952076524132401176) (lf 2214830101) (lf 2214830101)) (node (lf 69823216705591) (lf 8855473082258443518004) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 126452293746774) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 1103500669920936016) (lf 3195179) (lf 3195179)))) (node (node (node (lf 83572548509828) (lf 3359091) (lf 675616916899020812) (lf 83572548509828)) (node (lf 15369412773) (lf 1026904286380720152) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1008911876090232890) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 1130485979237498892) (lf 8121098345) (lf 8121098345))) (node (node (lf 1812111379) (lf 1008905279020367883) (lf 999881587628425238) (lf 1812111379)) (node (lf 11879702695) (lf 8412670146501176623132) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 8855355995265201438784) (lf 6510223439) (lf 6510223439)) (node (lf 2023635) (lf 1130511268944838682) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346069) (lf 1117009265149542484) (lf 122058139566174) (lf 48929945346069)) (node (lf 105015777091735) (lf 8412580087702768582708) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 9150611993433217990732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 1130534359763107882) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 819738703521300504) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1035927976698921014) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1080983764853407834) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 7674512142180183867400) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 855785093397463048) (lf 548899)) (node (lf 53328528744465) (lf 864774698452910104) (lf 53328528744465) (lf 53328528744465)) (node (lf 1859779) (lf 8486421108292781178934) (lf 1859779) (lf 1859779)) (node (lf 7181492323) (lf 126452293779558) (lf 7181492323) (lf 7181492323))) (node (node (lf 13758472325) (lf 702645106632753159) (lf 7674584206371291693076) (lf 13758472325)) (node (lf 11208532105) (lf 8855247889082935050268) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 1080980466318344250) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574767) (lf 1103473178103300116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 105557411708935) (lf 972881979022753824) (lf 46732801155093)) (node (lf 16174686383) (lf 1008892086894460956) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 8412697187890150195264) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 138003205521440) (lf 8523800631) (lf 8523800631))) (node (node (lf 119309428007049) (lf 125352782102539) (lf 999906876395864132) (lf 119309428007049)) (node (lf 12953526453) (lf 954862084163272756) (lf 12953526453) (lf 12953526453)) (node (lf 50033349713947) (lf 1008922873220038740) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 138003608961118) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 882780300735184904) (lf 2483101701)) (node (lf 11476967587) (lf 8486457120597125791768) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1116992771199778870) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820260036) (lf 137997836353544) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1695889) (lf 83571339624455) (lf 936830093333495828) (lf 1695889)) (node (lf 10994520702000933650442) (lf 918820090991296540) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724033677) (lf 1026943867054456890) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 1130534358286712852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 136347495383051) (lf 882806693175001126) (lf 99516339626117)) (node (lf 3691405347) (lf 7527091336166825705524) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522401300) (lf 8855473088855513284672) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521802424) (lf 134701181108260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 711654513434574986) (lf 8412417942723020161048) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 532539) (lf 8412724202890844700724) (lf 532539) (lf 532539)) (node (lf 15101305037) (lf 1035951066443415638) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 1103496271069052996) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 828743704692031500) (lf 13221666949)) (node (lf 12148056227) (lf 8855419023669752184856) (lf 12148056227) (lf 12148056227)) (node (lf 5436383241) (lf 8855473083357955145782) (lf 5436383241) (lf 5436383241)) (node (lf 16040911015) (lf 1130514566271811592) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288604689) (lf 819754091852234763) (lf 7674701301061115166742) (lf 3288604689)) (node (lf 1433647) (lf 8412580074508629049372) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 136347495776314) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 1130525562327777302) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279848181766) (lf 105560230330379) (lf 7969876242132420296752) (lf 84023517546408279848181766)) (node (lf 1098979476296319124) (lf 1008905279020417076) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 112157300277324) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 137999850209318) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 8855247886883911794712) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823216672799) (lf 1116991671688314932) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364418639) (lf 136347898544214) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178801) (lf 1130534362313244752) (lf 3178801) (lf 3178801)))) (node (node (node (lf 352267) (lf 3375481) (lf 7231979437793722482700) (lf 352267)) (node (lf 56628540203047) (lf 1080947480969691160) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 1080969471201902650) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 1130496974353940492) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403094675) (lf 1035926877187244043) (lf 7674701303260138422298) (lf 10403094675)) (node (lf 12819226795) (lf 954848891365916700) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 8265096213702441074752) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 1130525562596212762) (lf 2056371) (lf 2056371))) (node (node (lf 18143619751945) (lf 125353654517846) (lf 8191237178713918963774) (lf 18143619751945)) (node (lf 105015642742935) (lf 9150449850652492824628) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 112158642618444) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 1130511270421233712) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 83568655548440) (lf 6375596055) (lf 6375596055)) (node (lf 4362477601) (lf 100064014319670) (lf 4362477601) (lf 4362477601)) (node (lf 53332287299617) (lf 1117012562812010586) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506497) (lf 828744803935240200) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 999900281473581064) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 7822338305145354944536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5704818755) (lf 918834387998048310) (lf 5704818755) (lf 5704818755)) (node (lf 15369789635) (lf 1117024657037197418) (lf 15369789635) (lf 15369789635))) (node (node (lf 253969) (lf 810731499300257803) (lf 855785094202769428) (lf 253969)) (node (lf 12416589989) (lf 7084369465202851627036) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920104516) (lf 123151745466426) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438324303) (lf 1130500273425743892) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 83418980840616371454885892) (lf 116553870163979) (lf 972885277557686304) (lf 83418980840616371454885892)) (node (lf 1974449) (lf 9150611967044938924060) (lf 1974449) (lf 1974449)) (node (lf 5839151171) (lf 8412724209487914467392) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 16845176864) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 126452293746699) (lf 8191327260602071187536) (lf 1269787)) (node (lf 12953526425) (lf 1008905279020646452) (lf 12953526425) (lf 12953526425)) (node (lf 1558295504352788506) (lf 1035944469642133588) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490073) (lf 1103489673596534846) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 7969930263337716285448) (lf 4630618117)) (node (lf 12013854883) (lf 954846692342661144) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 981884782781349942) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1099008066820014244) (lf 1130494775062216712) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1433759) (lf 85765799510027) (lf 882787994900365334) (lf 1433759)) (node (lf 95668988559498) (lf 1008892084880883740) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854109071898132676) (lf 1117015860944044090) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662138960) (lf 1130494776001740822) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6641530511650192507012) (lf 9329164346) (lf 999900283486847014) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 8264961099116549947444) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 105561572851776) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 134702523793446) (lf 2056413) (lf 2056413))) (node (node (lf 981871590588432522) (lf 9150287705672744402968) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 532509) (lf 9150593965840568942644) (lf 532509) (lf 532509)) (node (lf 14832738461) (lf 1035953265466703958) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 134703328591940) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3285391) (lf 7674512144379207122956) (lf 319495)) (node (lf 125906229436579) (lf 1008889886529028120) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159889) (lf 100064014712886) (lf 7047159889) (lf 7047159889)) (node (lf 66527500755045) (lf 1130522262853320712) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 864790088797028363) (lf 7674728322658879438870) (lf 11879456909)) (node (lf 7449485359) (lf 9150449837458353291292) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 136347898544186) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 137999044313114) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 819742003801809042) (lf 981896878281670732) (lf 972881985465417790) (lf 819742003801809042)) (node (lf 1499191) (lf 1080962874132086836) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 981896876067078220) (lf 6510288983) (lf 6510288983)) (node (lf 3285391) (lf 138001058709546) (lf 3285391) (lf 3285391))) (node (node (lf 120956816408716) (lf 7084369463003828371480) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115691372719) (lf 1116991672091082804) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 8855446081551400173658) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 1130534362850115672) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1400971) (lf 3473785) (lf 972854492306014220) (lf 1400971)) (node (lf 10847144912193109417990) (lf 1116976278928293912) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 112155958018106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1130514566540247052) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 1080962875944468532) (lf 7969930273233320935450) (lf 12013723795)) (node (lf 16040583343) (lf 1035913683047989276) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192721) (lf 8855392024062220468288) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 137999715434528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330573015638421454868) (lf 1008926172627337306) (lf 8191291221909447508030) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 8043699249423435006004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930389) (lf 1008922871206690900) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 1103500667773452336) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 1035911484024504344) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272048) (lf 8043645207327418089526) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212113) (lf 1080987064327864416) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162443) (lf 675614717875765256) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 855758700152094728) (lf 286725)) (node (lf 53328528793625) (lf 7527136356769936703512) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033730115) (lf 8855301946572114755638) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095056) (lf 1117018059967381604) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 7010456383720266088468) (lf 9887797105876965343236)) (node (lf 15503581351) (lf 7822230220953321111580) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 1080976068271767610) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 134699570495500) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 100064886734902) (lf 107764488110112) (lf 1220629)) (node (lf 1369155863667154990) (lf 8265123215508996046876) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 132505178579089) (lf 1026926274868330560) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 16845832224) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507029) (lf 1035951066443415563) (lf 1071961172301643838) (lf 119307280507029)) (node (lf 101717107974297) (lf 8855355988668131672116) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866671256) (lf 1117009263874195540) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260687) (lf 134702926594110) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3490135) (lf 7969849198544423469064) (lf 1335443)) (node (lf 2885984291) (lf 918817893981454360) (lf 2885984291) (lf 2885984291)) (node (lf 6778691653) (lf 8855392018564662329398) (lf 6778691653) (lf 6778691653)) (node (lf 1876069) (lf 1130480481410842632) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 864774695634010119) (lf 7674701299961603538964) (lf 385055)) (node (lf 101166882275492) (lf 8412535038512355262492) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912724082885) (lf 8456421434) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957436235982) (lf 1130511268542185492) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117108525670547) (lf 125351036928007) (lf 118754235842592) (lf 117108525670547)) (node (lf 16174817457) (lf 1080949679992946716) (lf 16174817457) (lf 16174817457)) (node (lf 14698569923) (lf 1008911878103760960) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 138001058660388) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 50031738707987) (lf 131949851967499) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341803) (lf 1116991671688151092) (lf 4228341803) (lf 4228341803)) (node (lf 9224362949183415074970) (lf 9150666041026793046100) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 1130522266477199422) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3424613) (lf 5534689831825006821388) (lf 10000343173)) (node (lf 1351717) (lf 1080947480969527320) (lf 1351717) (lf 1351717)) (node (lf 1687746) (lf 1008906380545622070) (lf 1687746) (lf 1687746)) (node (lf 13208400242012188368994) (lf 134702523547656) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1140957193) (lf 981870486713761803) (lf 828753600967917590) (lf 1140957193)) (node (lf 15906250893) (lf 1116978477548388380) (lf 15906250893) (lf 15906250893)) (node (lf 8707854109071898083468) (lf 1117018059967332410) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 1130507970141470742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957885309060) (lf 105558888153099) (lf 972868785957175334) (lf 7822230220957885309060)) (node (lf 3557187621) (lf 9150404814656219037748) (lf 3557187621) (lf 3557187621)) (node (lf 9003002018649834291348) (lf 8265096220299510841420) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 1130514568285077542) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 7527082313574408159256) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 9150611980239078457396) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701911) (lf 126450951569494) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 134703731245130) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 7231799293808627335180) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 1026904285038542872) (lf 15369412773) (lf 15369412773)) (node (lf 1477237858288304136) (lf 954868679756480570) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 66528037642341) (lf 1130534357481406472) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 936845489248239752) (lf 98961818288139) (lf 8191291199919214952470) (lf 936845489248239752)) (node (lf 7449468967) (lf 8855355975473992138780) (lf 7449468967) (lf 7449468967)) (node (lf 1958095) (lf 8412634137495366893632) (lf 1958095) (lf 1958095)) (node (lf 2007219) (lf 138001058578458) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 1117004867103031372) (lf 114361558171728) (lf 1253401)) (node (lf 101717107957927) (lf 864790090273521716) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 8486529206778466173004) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 1130525563669954602) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 8486322012608304431128) (lf 2214846487) (lf 2214846487)) (node (lf 105565935485086) (lf 981884780365168694) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 1035947768177016922) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 138004682096744) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 999873890375434248) (lf 286731)) (node (lf 53328528777233) (lf 8265006119719660945432) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 918834385313693750) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1117018060370149476) (lf 6913040483) (lf 6913040483))) (node (node (lf 13758505101) (lf 3441023) (lf 936830091722489876) (lf 13758505101)) (node (lf 1035927981531652258) (lf 8412526031313100505116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981896882577490058) (lf 1008922871206674490) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929839) (lf 1130488178797658132) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46731190542357) (lf 1035927976698888203) (lf 12348882976) (lf 46731190542357)) (node (lf 1450159) (lf 1008892085552283676) (lf 1450159) (lf 1450159)) (node (lf 1080978823360118928) (lf 1116998268757917760) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147447) (lf 138002265882656) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 125351439925259) (lf 8191291225207982391364) (lf 101715094446217)) (node (lf 12416639129) (lf 8265096207105371308084) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454554264) (lf 1008922871877861460) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195157) (lf 134704134553680) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3490139) (lf 7674728314962298044424) (lf 1089541)) (node (lf 6644097059) (lf 954846689658306584) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311491) (lf 1035927976699150390) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 1130485978969063432) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187979) (lf 981868287690473483) (lf 7674755343157132083220) (lf 1187979)) (node (lf 101166882259080) (lf 9150404801462079504412) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886871749) (lf 1080983764853276730) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317645164718) (lf 1130525562193559572) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516071190661) (lf 7114014731) (lf 828755801064947750) (lf 99516071190661)) (node (lf 3691421747) (lf 1080949680932519964) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 9150611986836148224064) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437720) (lf 1103496268921569316) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85232590957989897410068490) (lf 7084252369413516525592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 8855419039062914973748) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1080983764853276758) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 1130534361105285182) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 6124985642184786214924) (lf 11074117765)) (node (lf 1315106070263537698) (lf 8412697165899917639704) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15436726466) (lf 9150611981338590085174) (lf 15436726466) (lf 15436726466)) (node (lf 16040911075) (lf 1103489669972656136) (lf 16040911075) (lf 16040911075))) (node (node (lf 2214731785) (lf 1035913683047514123) (lf 972878684648833046) (lf 2214731785)) (node (lf 129754184630412) (lf 864776896133988380) (lf 129754184630412) (lf 129754184630412)) (node (lf 7449747535) (lf 1117019159478976570) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 1103500666028621846) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 47832447000599) (lf 1026926277485690944) (lf 936849889374634032) (lf 47832447000599)) (node (lf 99517816152213) (lf 954862082686664756) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788950) (lf 9150539935839179931724) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162371) (lf 1130522264866586662) (lf 3162371) (lf 3162371))) (node (node (lf 2214830093) (lf 8412526029114077249560) (lf 2214830093) (lf 2214830093)) (node (lf 69823216705583) (lf 9150620987438333214772) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938767) (lf 136347495776342) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 1130525566220091472) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3391859) (lf 7010456379322219577356) (lf 1138699)) (node (lf 15369281669) (lf 1035911484293300248) (lf 15369281669) (lf 15369281669)) (node (lf 50033081294923) (lf 1026926274868150330) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076801099) (lf 1130488178260787212) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3422724115) (lf 1026919677798285319) (lf 855768595756744730) (lf 3422724115)) (node (lf 12819243183) (lf 8486457122796149047324) (lf 12819243183) (lf 12819243183)) (node (lf 7583965263) (lf 9150503900445091135552) (lf 7583965263) (lf 7583965263)) (node (lf 2023603) (lf 1130514567479771162) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 116556688949255) (lf 1071978769453793374) (lf 18143619768329)) (node (lf 101717107859607) (lf 8486367063997741006900) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 1026932873683042380) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 138001058758704) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 864774695634288664) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 100062672142390) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018385) (lf 119855224012890) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 7969660047360073564168) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 882806691161735176) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 8855301930079440338968) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 918834386655871030) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 9150666050922397696102) (lf 7181459523) (lf 7181459523))) (node (node (lf 13758603405) (lf 702645106632753163) (lf 828753600833699860) (lf 13758603405)) (node (lf 12416589991) (lf 9150395794262824747036) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921869) (lf 1117009263874179130) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 1130494775867523092) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801187861) (lf 105557411708939) (lf 999903577189629984) (lf 46732801187861)) (node (lf 132504104607919) (lf 8486529180390187106332) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 981890278997311552) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 134705073340448) (lf 7986798679) (lf 7986798679))) (node (node (lf 828746454143238280) (lf 126450951569419) (lf 1071964470836527172) (lf 828746454143238280)) (node (lf 136902151184565) (lf 8855392017465150701620) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224275530) (lf 8855464092651374805076) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 16443179112) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 8781532959386884407304) (lf 4630585349)) (node (lf 12013838499) (lf 954846691000483864) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 100064014549046) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820260004) (lf 1103472077786349576) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1302667) (lf 810733698323546119) (lf 8781587009179482718228) (lf 1302667)) (node (lf 10994736874783047434250) (lf 954848888547131420) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510062301325) (lf 1035951066443415610) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913457) (lf 1130488178931875862) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 136348770959418) (lf 909828290939273254) (lf 117108525670533)) (node (lf 3691405331) (lf 7822239241346715402292) (lf 3691405331) (lf 3691405331)) (node (lf 119311307530437) (lf 1035933475868033088) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905573990584) (lf 1130534359360454692) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 8043492070650799079562) (lf 8486204919017992585240) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 483381) (lf 8486511179185817124916) (lf 483381) (lf 483381)) (node (lf 15101304989) (lf 1080987063388209238) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 1103500669115629636) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 7010429357724455305228) (lf 13221798021)) (node (lf 15369281699) (lf 981868290106933272) (lf 15369281699) (lf 15369281699)) (node (lf 7047159877) (lf 1035927978309894198) (lf 7047159877) (lf 7047159877)) (node (lf 16577781927) (lf 1103496267042521096) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436088337) (lf 819754097556504628) (lf 8191210135125922136086) (lf 5436088337)) (node (lf 3288719403) (lf 8486367050803601473564) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8456585274) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 134700241584150) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 105561572507655) (lf 972874283515314224) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 1026919677798334516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 1117004865827684428) (lf 5973401685) (lf 5973401685)) (node (lf 3227907) (lf 1130534359494672422) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 9150395792063801491480) (lf 121506572181645) (lf 121506572181645)) (node (lf 96111964126363120197550110) (lf 98964503085108) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418591) (lf 8412724223781565628506) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211569) (lf 1103503968992739416) (lf 3211569) (lf 3211569)))) (node (node (node (lf 614411) (lf 3408249) (lf 855760901994168332) (lf 614411)) (node (lf 10846928735012479320070) (lf 1116976278525526040) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829174300739) (lf 1116998268757737530) (lf 58829174300739) (lf 58829174300739)) (node (lf 1630363545428901930) (lf 1130500272888872972) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013707411) (lf 98963160465415) (lf 7674728324857902694426) (lf 12013707411)) (node (lf 16040452267) (lf 981870486714236956) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 8412670166292385923136) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859795) (lf 134700510019610) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233365) (lf 126450683002891) (lf 882809987549134910) (lf 48930482233365)) (node (lf 7010591510958326464662) (lf 864790092957876276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 9150666036628746534988) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 1130514568956166192) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 981868287690752024) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 7527136373262611120182) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315920) (lf 8855464099248444571744) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 7674521149379438624776) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 101164197412872) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 918817892639277080) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6778560579) (lf 954863182332723254) (lf 6778560579) (lf 6778560579)) (node (lf 15369789603) (lf 131949851967594) (lf 15369789603) (lf 15369789603))) (node (node (lf 385041) (lf 810731505138958360) (lf 882806691967041556) (lf 385041)) (node (lf 11879620745) (lf 7527091322972686172188) (lf 11879620745) (lf 11879620745)) (node (lf 12248998395249496195084) (lf 125351037157434) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 110620845065368920025317422) (lf 134702523645972) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657363) (lf 5771837451) (lf 107759119400992) (lf 86321931657363)) (node (lf 12953460881) (lf 1026906485403975708) (lf 12953460881) (lf 12953460881)) (node (lf 5839151123) (lf 8486511185782886891584) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 138004682096672) (lf 16712130743) (lf 16712130743))) (node (node (lf 32437539397651) (lf 131948912394251) (lf 972891875701358672) (lf 32437539397651)) (node (lf 16711688377) (lf 1026919677798563892) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 8855473099850629562452) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 1130511271360757822) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 8191291192222633558024) (lf 2483200005)) (node (lf 15235080355) (lf 981868287690981400) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 8412724203990356328502) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 1103475376321282056) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 85771235573788) (lf 936831191234117654) (lf 1695903)) (node (lf 11879669925) (lf 1026906483658801180) (lf 11879669925) (lf 11879669925)) (node (lf 8117504253868195217548) (lf 123153758814266) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662138928) (lf 1130496975025029142) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7822122132367603810436) (lf 918839882200645639) (lf 101166210678822) (lf 7822122132367603810436)) (node (lf 12282388643) (lf 8412535051706494795828) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 9150666030031676768320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007277) (lf 138001058676774) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 702645113209454616) (lf 1286173) (lf 1286173)) (node (lf 434205) (lf 1008905281033994292) (lf 434205) (lf 434205)) (node (lf 1826911) (lf 125351439925334) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 1103512763743715396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3309935) (lf 7969660049559096819724) (lf 1122313)) (node (lf 1482917) (lf 8855446045267516456984) (lf 1482917) (lf 1482917)) (node (lf 5973352457) (lf 9150666024534118629430) (lf 5973352457) (lf 5973352457)) (node (lf 7047274597) (lf 1130525561388253192) (lf 7047274597) (lf 7047274597))) (node (node (lf 14026940557) (lf 918833285130780683) (lf 882787997316579350) (lf 14026940557)) (node (lf 3154468903) (lf 864776898818342940) (lf 3154468903) (lf 3154468903)) (node (lf 1695947) (lf 7822338327135587500096) (lf 1695947) (lf 1695947)) (node (lf 2023669) (lf 1130493676758532122) (lf 2023669) (lf 2023669))) (node (node (lf 86871620378770) (lf 1008918476045942860) (lf 936856486981271620) (lf 86871620378770)) (node (lf 30239992635415) (lf 1116991671687921716) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 981896877409255500) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 1130507971483648042) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 7822239225953552613400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691372703) (lf 864791188308705334) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195679) (lf 9150593986731289870426) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 134705073422430) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1663115) (lf 3506553) (lf 828744804740546580) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 6715425576528734748700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 981896874993221690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974509) (lf 1103496267310956556) (lf 1974509) (lf 1974509))) (node (node (lf 14161207443) (lf 1116991671687872523) (lf 936833391868379162) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 85769021210652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298487312) (lf 9150539929242110165056) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040053) (lf 137999849668640) (lf 2040053) (lf 2040053))) (node (node (lf 10330573011789929414664) (lf 1035947767908483083) (lf 936853183077679166) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 8265060178308352278580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493337) (lf 1026937269984608340) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293453) (lf 1130525564072607792) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 83569997725720) (lf 12819095703) (lf 12819095703)) (node (lf 12953567416) (lf 8265006136212335362102) (lf 12953567416) (lf 12953567416)) (node (lf 123710025179345) (lf 1117015861346893920) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 7231817306008113594376) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p38300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aaa934d1f70609495e0cf8f371eae089402e92a100f24a5c92b8f8505de0b047b6807505be4ab493483eb06ba09dc3e188730f0a030c26480aca4d34a841608f6d05be01d402e82031fc6491c05687850eb21f0c92a835d24d14ab692b8f851e3e033c73392ad03fe4abc934d26907c54abe37a86e905460df2956c2ef254f0c641f35257833e3cdc7ab8225254201e439d8301059a0bd415e802724f63bec03992572462035478f525785ea4a8403c92970992491c06182031fc548c616c805d015a493c3c283ed0eb20f8c3e1835d04ed067e95082c3058a3db47c2807505ae067c0f1820303fe3f8c76d8f1f248e016c06a80ad0f0a1d643e192311eae493c92a923387da0d741f15231833e078c95082c31eda01d41628f8505ae080c7f1924703fe3b6c02d8f1f01aa02b43c087510faa0c141f6923307c5067e95082c5033e1d7617c83eb07ce0dac201419f9e3e4a841628f85255a399c06882c31eda3d5c115805d0eba06fc9448efb009e4a5c03c809905ae01d492b923107c60fb418292490faa3f543a884b5095a1d3c3e58fc11f960ad401b8407033e005a93bc1ed02a11d7678f875d255a399a3aed2a105863db495382f91eae08ac1628f8505ae01d491883e307da1d72918d2a1058a3e141618f6d04560b5c1ae927724614ab61508f9aa5570c148fb8276a553220c3df52a7a5420b14952c3eb24ca0f9a950d2a1016e4a92950ce8b253e3c7c06480710e764a847b682d1254a080c0ff81fb1fc63b6c77d81c3255205bc95352a980b6491c92b927d015a0b7c1488f56a54b4a7c17792a4a54f0a7c73352a5a4d20f9a951c8850f454a86745929f1e3e032492b82ef00e21ce415f82bd1e6e009c015803b24f63bec0e180830eee1d443d092a107ce02fc10181ff09223f8c76d8fcb01e2164c0d552a1a4d24a7e39d82cf05a64a7603e82f525314a5e39d80af016202cc1f3831f252e0b3c94dc2d3253308d415e5297816202cc1f3831f1f0a0fb492180b5015e1ce404780df01b612347ea8f1f0806399c7e5925706d6016403b8f5705b2492294ac0ad0f4622143c152938f5e087293ec0f100b649f2948c0d525194a3e1f380c307da1324946c21b251702b492587aea5131ce4943c07b03714a161f1928387d60bbc20152818ea21db4033527f81e202b493ec7810f061e143a887550eb21ebc3d18797043a06ac2e08152a4f707ec91c475d8eba059c0ba816f1d6a3b6c93cc0f302b91d7606a925700ba086c3d787b30f6a1d443ac875d0f021efc3b887db015a09e4033830d0c7e13bc01b8fd523be3f0293bc05d04ee1efc3a8876d01a2495c93b816f000a019a93bc05d02de054493ac27724e71e6442e87c4a4e30544033926f8f2a220c3b6478f8f6222143c7526d892611f2935c88b10d949a61fc8f9aa4cf035492752658712100a931c4ad091949863cd822b04ee497e3b087c690a7221c429525d8f8e496e05687610f11494639c9250a4b33c7c92bc1e30e7207940f38efb1db601ec9285255845609da929c5eb1fc548c69188edaa4a303ec0de524f860a493605687d52497220c3c052498e72036418287d50ea21e0405684cb2489491e39c84d1248b47ec7e552438162490605983ea90d3224435f87658eca21a291fc40307cd48f6384874b23821c9291dc6f10dd20a2432c52398e7248de03d81bca46b13942f551c58e124712919c36b1f3548c61b68f9a87cb1bc4374865887c70f9405e83e2a40f0bf435880bf07cd1fa639d83dd064e1b2c36884dd0d611da62ba84f90cda481a11fc7690fd108f611e823f0df91cc637f839f0e6148be40d87290ecf1d9c43f476b8ed62222916c20b0bf1023604684c6a4571c243a647df910e1f7a912c70524491dae3b588750e5148a638f86ff071a1cc2913c7170a95489619c8354a4471bfc398472f8dfe1cba910c7090e5108de11b802ca43f205c298521d8e2a1d323f1c88b0fc5486e2fb8815110e20e290cc12d03b5485e28d8598a42b053c1b152138dfe0e7c399481790f6205a3cec7670f391d8e3b187e706c548462a58813103f222c40f520f88020c5e19583170185483638d85612417053c2a652098e921af4444888b10c5481e39292058bee144e43c887b1075142e28580b50a25480e38086350e8614fa900c55723ff145c29751fd803600a421e51fb80fe137c2088490a3f30c248fbc7bf23eb220c3ea45e389ca08042f151f390ba1e6211cc0bb005908de11b82390df947c626f8446a3df13a406151ed8b6a130a39ac71d0e6947ae26584fea3d316d426351e78d0a1d1239bc6ff0e6d479626d85108bfb17f43a251e39caa164c72f51e18e0a099c31e51df89b2179620484488bc3179405f85e0a3bb136428851db89b211228ecc0e300d9475e26c8446a3ab1c3c2bc8728a3a716f43a251d18e4e18b48e7c877108b221c42251cd8b6a1d128e5c6fb0dda07e40fd837aa39311d42ce51c78caa46b28e2c72723871d2c8e0c875237f222c44451bd8e1a159c39451bb8dda1b941c985830e6546e608181b6a36f46dc6c885591b6d46de2af856b1b0946d63878728a36746cc1da83bd158946ce56d83b918e946c62918525005946be346868f015946b611d82f3051d46ae2e0851b0b2d46a62ae84f108c9469e2b185751a094696687855d1a49359627984f91ac9) (ReplayFast.packedGroup 6 0x19c477751e3a3c638c299dc4f508ea3f0a99cc6d10d594cde26e80c2a66b0b5c16c8f38a66713a42f353318602026c201932e8fd30a243f486a8a65f0f8c1449206a65b1344183532b83fe0db41f5532981ea49ea993d327265239ac0e08e6ea653072c0e18e8ea64f3a4476e81c71ce14c860ff9320a64b0c0404d53239e1e079c765532186da0572984d3091d6e079475c531f83c63c040f281e71dc64b5475f531d8e7247ec7b1523180fa0bd415e822324614c6e43987c2a6333afc74c8e41262f05ac0a853158f664bd64398770a5c3017497a406f80de01cc03a8ee11e7207ec97053138ce23d1a988c16f04354c0639c84d3060d1d5607480f12601026e91f87390eaa026c183d1fb1e8d026e183923f01364b6a981c0d90159026e3aa8307033e026c91f873b0de21ba4985930305421b2c32c926b1d9639547e486b70c8229c40b78f0ea60748fc154930b26054c3e1f3838907d54c0e94f92f381b64bca980d27b1dc14bfe05f83eaa5cb03540688e348eab026c91f819f0eaa4b9433892ff01aa4c0297fc19f25ca19c4981875509a601dc04d923f25fe079c980530d9a664b043488d3ca6170e741c783e2a6031cec37886e90d9619649808f1ca5ff08ac91852e5a6064bfc3aa805d033e134c03b809b05ba1cec97282cd05423dac72086b701a249340f38f00a5cb4a7c03c93030eaa067c2698077013648fc39d87390de21ba417a82bd004e088c93d93092462035476e86cb0cb23c7435b86411bd24b947088475012e35c2984c1e703da3b72981c755033e134c03b8307013648fc9818ebf00fa0bd415e802704463ae493d80d51d6e079491853038ce24c0a983c7cd260b4ac418453038e761bc437486cb0cb23b64980c6b70c82384297fd23f060e4b6a97ecc5d18b21a4462952f58066019a3aad23f1dfe067c91f809b060e3af402d84d300ee0b7406a81e7249a1adc7aa4307a47e4bd491f83070eaa49ac7a352ed910a1de2926d24d061149ae39c91fa8eb3498c3664755833e1d6418387390c8247ec7e4475186ba4952183c1ff25aa1d6491f819f060e3b843208ef8860f067c97681ff0eb248fc18386710ea24bbc7a847518c7e1cec39c85931bde1a446f686cd0c8b1364226464381aa3bfa183c19f25da07fc96a92b50eb20c1c04d43b1a5de3f3a183c6410c861914115805d0ce20b7439d8739056e1f2c3e687510eaa1f543e0925506ba0f8c1f683070d2237bc66b82cd04c616541d882471c1218b436e926b10850eae1d58caca5db07fc96a92b50eb2067c04d923f0e723ce477191fb25de4bf47b18f6703e2164c02e84d305ba02b43c187550ffe1e043a887d524620c2400a868909051d660ff92d5033e026c16e923f0e7247ec97792ed25ea3ce47b38ee31ec6135403b92fd00ba07fc9778f6703e202b4927878507da1d641f187c306ba09f297ec0d51e014bd60ff807d05ea0af41f5825306da0a9a976c1ff25de4b540cf809b05ba48fc976867125f63b8497a8f50a5f701d402e822b1f064be615b87c125ef22143e652f5833e48fc04d92ed0ce21ce437886e90b2619646f352ed80ea07fc977873923f64b547778f471f8a07c411584d525d94bce022806ca57b4af43e152f180ba3e0a977c4e525a54bb691880d51e1d4bae3c088830eed4ba60658308964b1a2c5924cd199a21a2c66552e58e7237a466681a316414b8e39e8045008e077a931c4d724c54a163c280aca4a3088c15e4f83845609e204dd23f033e3cec94f8f83013649440ff92e51eb24ba497192851ef64b7606b8f02a50b08ac03c82e7250a1f043aa92eaa50b07fc17392dd06ba4a12975c7cd09b2498c7bb8671056d498e03c873924c549467c1925125d33914973c0cf1e05494692892e51ede4b8e39d82a1059949467c1929f247e1bc437480bd1e06035c0678f7b1c8a4b6c150865924a14b6e37a86e906fa100c1f1525180f21cec8ed802b057a0b327c1d29f00f2067c96c923f1e760b9c02e9251017a078c0fd8ee500e602b43c287590f863e0c3208279044608ac15e8f58a4a34a7c03c923f1e76067c971925125b54b9617a92a4a5c701cc03a8ee51eb24b8691c82f525bf009c15e52dba5b20b9c02e80ad0f0a1d643e192dd06ba0fac17a8f5904564b6a96ec05d04ee49541118f5905ea0af2928c0791e0607940f38ee524a23b0296dc2790c823e0a96cc73909a64b5e8fd8f76a5ab01ec92852d38e7217aa91fd23f253d4b463cb8150a59f47ec77752cd80ce00140a852cb861602b2964c083060a4b1e3bc92b1910a1f5a956c07f09ae030a91fd2b105264ac417c8079255e067c91f81e3040607fc0fd840307c60d7414a8ec5255a3dba962d2bf01594ab695a92aca5774aec05652c390e61e5a960cd411a721a5c69a52bf8f2e4af64398784a55b392402d82dd01a23c1c77392ad02de03c495dc78723e6054291fc2f9247d0c2e3c4830b0ec31d843ee52b983da07c476a52b78ce23b2a95ac07300ea3b8a958c73b05f201e4958527f80b649fa959c05b006a033c0b7924b80ce02b4925876ca55b3b147ca805b09aa02b2950c85d0f4d495e058923e833f1cec9508079033e495c17c92ad25630b34957c23b05794ab692b92591f354aae1138075096a12b47e08fcb0086101c00b525987f20dac1f15257a4b2495a94bc35d07da)) (q (ReplayFast.packedGroup 6 0x7f476a93b303f63b1c1728eb9019e078c02c93bb24954a069408780a77b4b540fe8ed5276607ec76382e51d72033c0f18059277602b43c088830eda4d0c746803302ea019a9ddc07500e23afc9dcc2c11cd94ece39c84d123f63b2a052c1fb017a02dc02c873906c24d1478480cf02de019c3b6876f110622143c087792766029416c82df1ee23d7c16082bd1cf6009c9dbc083276b06fc0dd53b383f63c2406781fd1f52078c02c873923f63e8403b93b189a202b29d7c4d126994eb67b883611d814eae1779346a75347d463947d3906a1f4a9d3cf251eb24a6603e9298a74b03cc9d053a385e21ac29cfd39f1df54e86100815ea73f0ebc7b6539d846a0b3a9cdc0f326414e6697580aca72f22149cac78301594e4e0678efea72303b40758ee125aa3af29c7cf59075e3dc29c6c07d26c539e60e182c51cf14d960b593649e2b4c5410d4ed19e2a3b429aec6f10dd24d729c5c0cf018e3c0c77e82c51ce14e2697a877aa70f03c40a853858a3617042cc53838b8237e29c0c1fb26ff0bbc1f3537d80ea0ad29bdc3bb26f30ed45ad5377876e4dd61dd8c72a6e74b5437a86e9032e4ca41bd53718f1202b4268936fa4d63c3a9b6c4b51f9d1fae44387eaa6d7016406781e7043605449b4d2c30f654d9e42e87d0a67f48e407a92d5267e3a349b2c1751d714d8e11d82f305794d863e9801726bf20d43af5359803601140f081baa5174a2c10f535790ba1e1a78acf151d7205ec7174f1582e605c471a4ed19da23c540b78e5ca66306141ff53058d8a1ab23b3c76710354bee28985f8a55f0fe41f14e1f8e121c9a414c887105121e643d88789c131e240564a759dd24b547634815a5aa3b9a3f4c827107e224a2e9c887102906e639c8a750fd2387c2e992d51c123dc4763805b1e1203540f381b9017a02fc0fe8fa925f63d7c15e92af00563d0424882d91f4201dc268924d0d661ab497cd2f91f5d4bee16b93051f5e1ac431f92fb0caa3d02982c4d5266106e696a8e091d8e3c240f3805b1ee2387c39e8739037a06e4013802901ea07849ab8f5f260a4d647d793310992134c2488fa0a6630b5c03a80d526614d6627393558e76030c35680df0da14c167b88f5f05ae01d406a8e1f0e7203042488fa126aa0bec7a092fb045618fc15b86a70f9a1acc98253559ee23d7c16b807501aa4d547d75357a5aa3b1c0f380d500b61ce415e809701820b5417b848d1f5e3e8403b935589a64cc692692f98d6e3eb2953c2bd1ebd382696a92f9254e387c37a86e90e76382297cce1f0dea1ba439d91f51c130e041bd8285255e38222e9c7e91dd2174c97c91f587da4d849ab8cd68f971f2c8fa8304a5f329d43f48ee90ba64a9e200932e8ba7174c05e8a751dca1fa477482db0dea1ba41ae82851dc20de41c492f905ee3bec76e83f31a7a1d1c95352f980ba3b8c95a822b25f249522e9ca752662174c77053319c3e4abc998535187120ff2998c73b059a0a4c773532fa6c231ca2e9ca750fd209cc20085d29c3f1cec03e8d1780f20b3a2e9cedd1c3e1fa4770805d14ea3b9477482db0e7207a41f980d512aa345c69e924f0ba64a9e9778ef49c3f3b740f18ee100ba29d477287e91dd20b6c39c86f50dd20fcc06a8c7312aa345c69e9361249e0e042e982011de91fa653a934101361fa47728e1f1dc2017416c92a707c60f9c903835d017e18fc3568edd04fa1acc06a91f8a54f29d43f48ee51c3e0fb42018ee105b201749a08739261e078c1018edd1dea03548fd8eef00ee13449274e1fa53e01e49a0873b255e4cc4704c293059929d6704934114ea07ec9534a759c1229d41f18e1587f23b9a53ac3191c123b749a086e10dea1bc4374873b07ce07fc75b8e1506fa4c2c14e82a3072238c477c863702de299c53b831d0cce29d270ad34107ce080c77a81ff1d6e078c05b8edd05220a6499792af1dbe38c40cf8ee3256a135417192b29c134d4437086f50de21ba439d93551dd20c7418c936126b20f1470f935f06f20a441448ef90c6e385432d8e08a6bf1b84378873b053a0e4477c86371c42199c7045359a6a24d54774831926c20c3c18e86f50dd24d7c144837926b23be29afc6a9261a3bea9aad3510dea1ba496a9355052e0e049af831926c34d841e183cd1a794d8662e83c518094d7e9aa93511f5a0ed49acc6f10dc20a7439d863706320a5c3748d2b063a0c3c69c865b26ba34ca9aad2d506321bd4374837b26a24d546028d3d079a3e229aac6f50dd20dec9a88f89078a0f0c62e53518dea1ba466b831d06320c3c6698c7326a24d6496a935f06f64d529afccd319ae1b8437a86f10dd21cec14b829d070218dc5f78cc307923eb432d8ccb26bb19649adc4e70d594d6666b86e10de21cec77483c917de3b9c14e83911df218dc66a866719854d461f381fb1dce3b749a0930b05464cac9a889fea6af0f245f7535597de0f247c4535385761f3c3e68873110a1f0c3eb92551f060f2431f830d0d661a9a9a8ceb702de38c23f4d34103f61fa49878f6ea69f1c4c2e3874ca69b49ac7d0534b9f42134c7d75349a6824d1e0fd83eaa5ab07e496a534380f61ce49a1534580f61ce401880331cf63a8c9a1c0f503a606ea9a0c2fd05de026a3f4c1fb25aa1bd4374830101360bf498783eb07ce1fa41be533f82de05ac748488991162224915533d9dc6) (q (ReplayFast.packedGroup 6 0x7040e182111d2e39cc65f804d032602647a7860b096a11647a243c782de033c0a480a503c6016413d8ee100e64e1c3ca8799110621743b68787078e02b44ac8f2124a300d40334959819e016403380311ce60b1479d82c326691de60189250878f1ce437a86e9265a3d4410183811e824f148fa8479060d09ee0b780cf014a078c96283c71dca09ec76f82bf0ef23b8a13dc16f019e02940f180bf017a016411293cb259a0b9c41a8efb0f8e09ea1e3c1e3258a0f1c0b780cf00b24e1c3ca88830eda256473b803100cd4b160b780cf05b24f2a4acc05902de078c9c3879910ba1f143ca88830eda033c05f80bd12b24f2c03382e7000e00d4923827b84f618fc35852518386020a923cf6d057e3cda4acc16f03c6033c3bcc2df27950f1e02c816f03c60f1c9c3879511061db43cc885d0f8a05bc06781e3017e02f402c93cb00ce0b6416f82e7000e00d49d3827b058218fc3588f6c878f05bc06780a503c64f2c16c82df1dca0b0477140a583c602fc05e80b70e721bd437492d503f607f40529251078e1de41c093931e823d4477f93dd27be3ce415e8027005606ec24881bf1e8e01dc4ac83f3278a3cec9df82c110ba39cc3be808292b305bc9ee939304364dac3da939110ba3a5c3be9343010639ca3bcc0bf017a4e344ac9271248e1de2938c07500ee4c723bcd38d078e49440fd81e300b21de47af8f01019e05bc96280ad0f0a49c4439800525a14b169c680bf017a0ba40aa8f6ca4e349449c68f0102de033c9404779a4a207ec96a81e3016e016439c93710ef24d940b78f0927ca3a44170803101ea02b40dd8781037e220c3bb80828ef34dc41e3925103f6078c02c8779000a4d140a882e125891de69b883c724a2078c05b80590e721de40dd80e924e14dc602f80cf25ca031c9ec8f028ef3017c3bc937103f61de49f481e327d7016492553e985c20b5c7b8477983f6078c05f80bd00b21de49ec9281015a4f9e17082e302aa3eba940c05925014f9673893431d214f660ce81b9017e02f406780d31e2239c493193d91e1d1de60df80c703f6078c05f805901061de44428783015a0b841718faf256719542264959a71a0f1c92881fd03f6078c02c8fa91e323d9c067807505c24acc05687810f0a220c43987af0f2e25641f98f95052e3dfa959c1fd0e724f821e3d251014a07f40fd81e30e720f1c7a88fa91e324e347b38f9500ea0b841498f3325664f869f093e3a3f63f129f0c0bf017a134c0aa8fe2a76f19c47e243c7a4a202940fd81e3017e02f405b80590e724edc9c98f411dfe05bc99693dd27be3ce415e8027005606ec24881bf1e8e01dc1e388850ef2020c73982c11e760fcc16d924e878f1e0c3d880ad078e086a9efc0a527ba4cb49288eff02de07ec7a0939303c6016403a82e124954f7601880331ce64d0c74b532d8e724cb29dbc0bf017a4edc923c4d502aa491a9edc2e91ed94f6633893051e3d4f5e39d86550d954eee1f9830ca76f1ce49db93bb27aa0a4c8fd8f8ca7ab1ce48fd8f2ca77707ec9db934d271a4eec98e53d3a3f63e829ddc075276e49440f1873905c24acc9e153b7a71a49440ce81b903f6078c03b93b70ce23d7c78082e91eba0a4c791d2b31e454ede1ae93b7277619547cdcf3705263e6a9ddc0bf017a0a3c35882331e6d4ede03b938d24a207ec0f180bf017a05547d78f1f1eda0b849595251814a06740dc92d51d7a4e3475f926b1d9619c476d8909817e02f40aac6550d6102960fe81fb25aa078c02c80a502aa3ae47638ed5019e0b949d98909277602b43c288730f86244605e80b724aa09dc9288ebe92134b540fd81551d8e0b9475c80cf014a1bd43748273070201642008ec107e624249db415580be24440aa9371819e4b947814155814a07f496a81e300b2055417293cb26ca05bc7488f19268639c403893d10f8e20d49b853d1817a02dc92a8277279f494478053cb80b24b3441a87c704ee00440039270922302940fe81e3017a02dc02c815505ca4f2c4888f1902de4b3441a87c724aa09dc9e6d2511ecd4b3602c87750f364b329e5c15505ca02940f18059019e031c738934305823a44780816b01d6495493981509223055417280a503c602fc05e8059122221743c387c504ee09f4007863f015a1ac49e3c4d5248d24460aa82e5014a4b540fd86f50dd209cc1c0819d0372078c05f80bd00b24f1c9df93cb12220c743568c611e3e1a248d792bda57a09f29e5c0bf017a1d1c78f86ad0d8a4f2678e84611e214f1e3da879902aa029496a81fb0dea1ba41398381017e02f439c8c3d278a1d1c5fe8959277b0c9c3568f1e82ab029496a81fb0dea1ba4139838103fa078c05b80590e724d147848fa9019e05bc033876d0ee21dcc441887310ba1e543d993bf02a2055461e80e90b8e4ef29e2c739187a0f145f353c3a3f63c3a9dfc7b50f32078c05b80590e7205bc0a8815501d217049dec1bb037e08729dac7871d1b21743f8495983c602dc02c873902de054410d80e92769029605281fb25aa016475c8ec7019e0b947468401275a0fcc9db8917079a25629dbd2d51d7207ec76383f303fa3b549d981e3249d3a3696a81fd1daa4ecc0fd8ec705ca3ae406781e3016e016439c93bb015a1e044418777277a39b401893bf26ca3a3407a93b6a7833b349828edaa77f4b549de8e6d0062) (ReplayFast.packedGroup 6 0x1ab431f82790f8e20d43c480ad0eab03440698ec10d8a3b3234cc06100de3b540528eb70e7249ac7658593075719c41d5406f80c2080475e8771014a3adc03982031d8e0b9475c80cf0dea1ba41c081e3017e02f402c873900de0fcc8fa83cb1d821a6476d86b10d5a18fc36282791d9a1f1c8fd88351d961e2426580ac8d331dc40528eb700e60b9406781e300b21a643e388350f1202b423c926b1d951a6617282790c823b62037c06104023af43b880a51d6e01cc1018ec705ca3ae406786f50dd20e040f180bf017a016439c806f04f218fc34c86b11d823b6c8fd8ecb09a602b43c08783110622143bb87cd0eaa3afc1d7867105751a663b880a51d6e01cc75c80cf1d8e078c02c830108024cbc7a78edb0d323dd23b8c0bd016e088c11582bd1d7d01be02c80610402080c76380a51d6e3af475c80cf00de01cc17286f50dd20e040f180bf017a1f1c3df883511061e243ea8771275a1004186932f0d6646bc3568eda8ee308040308eb9019e029475b80731d7a080c76382e503c601643e388350f1202b43e188730fde1f3c3bf80bf017a1ce43aa8ebf04560ebc1ec82bb0d3a3b6c35686c51d9a47ec2658eca8eab02941008eb700e63ae406782c10ef239b2037c07305ca078c05f80bd016e1ce448887c70f7e1f0c41a888310e61e243ea87ef015a0f5c1d78ebf057a00ac24883051d963b0426984cb278101860f180590dea1ba40a4806f0eaa1e5403083c105ca0d841c0927d1da2031c986877127a239c43e182c110e63c043f79392a61b0f040a480a504093b461e08149014a08140f1836105ca4f2c0a4805f0e723b442f085ff27914c2e39c84d327851dc61b0927d078210041e3877118094b6e9da80ac9cf302fc05e86b10d5a18fc3598e7904f949f60528edc80c301840378f08a4a319c47af4f7585ce016406880ad0f021e1444188730faa1f0c18682790d661a2431f930c9e9f0b6405f80bd0d621ab431f86b304f239e68fb830c80c302f40378ef31e321e543aa80a5017e3b740308e7905b20b9c9de8f029e8b0c843564e79817e02f405b80591e0e0fe478180d11cf23c7c35886ad0c7e1acc18687d910e61f0c13c8f83279d3c9e15e8f009cf31a1c04d479580de02943ca8ef31cf23b72779c2031e1139e603787951e320fb40308f0890df221c43786dc80c31d5403780bf017a0f8c1ae806105b20b9c7818f1f17fb0c74356406180b203c49358f0f09a201cc0f180bf00be4f443e388350f121d7c3cd80ad270e4b94030938b044a4efa3cac75500de052405286f50dd20f041b08381278a47d476e82050ee30d84172814903c6016402f87711da24e1c3cc885d0f8a4f423b8c07303c6016439c91fb1e1e178423c85ff1e22034c056878510e61f0c9e8475580de3bfa1e5c739278a0f0c1e48cb2878f1ce45fe8d1b079a31aa13dc5d118d101be1e383cb04f61dc4037835d255e3cfa037c771078e0f2c13d82031ea24cb43aa806f014a3b840b780cf03c602fc05e8059270e4dac3ca87990386220c42e8e730f5e1e1c1608221015a3ce42f982e31e964c147ab47718796080c1e3827b1ea21d540b780cf0292078c05f80bd00b21cec96d809b0d5a3d54368877100ce116c231802f006200cc7a28f4f1ce63a5c25a84090a7610f23b8c76d0ee2220c43987950f66054c793822084f739e4985827b0f661ed4439885d0f861f6c05f80bd00b23bcc9d382df1f063cce31f844c9de7033c928427b9cf2080c0b780cf03c60164110821b037e09ec3ca88830eda1f54033802f006200dc9288f7f0be602c405b8e771eea4e447bd427b83c6033c0b7821b037e0884985827b06ba0f8c73c84030406029405880b700b23bcc03980f1038649f40a987d90fba3c9c43988351efe3a1479987710f120b64027809900ce02b401b84ed26da3eea779cedf1dea17c47938ef302a603a40758e8f27b3014c1a8819302794c2e13d835d07c639e4201816f019e02940f180591e421db43b8888310e61e543d987d9044249f49288ee4a4fb080c0f180f102a63c9c7bf925185b20c12793c7390b82171c9858a569cf309ec1ae820302de033c05280bf00b24abc7738f9500e603c473c8f27006a0894790876d11061d3c9df4e79814a3b9c039816f019e078c02c82bf1cf23d7493e82df015a13449358f8c9e43016492843cb9f4e078c1e58f2102de033c17293ca9e430f2c05283c702de033c0f180591dc23d049c393d90f2e39cc43987ef1e423ce41709393875e0f5a1e5c149014a08149c98ee11e8207141e54f2180b20b041618f3b1e420b6c01a830500ce4bd43ec43cba7b239cc0528ee1078e05bc06781e304364d943da83cb075e217479c87db05820c1479d53d9814a3b8403983c702de033c0f181c304361ed442e877d0062020a9b2c0f100e64d940d453bf802e25662028446878f0fb41e3835d07c625649c9c3611f4d4a9e05e80b7044608ac9534fa7829202947d35391896a02627d3c205017e1ce42f093931f4617fc7d3845927214e4e05f845527233e7c9b8c409088d4d9639c87a3110a1ec4968c21d0bda17824acc3ed078e0d741f1816f019e02940f180590e7a3b847a0807301e20f0c1e48f3f140a25640df81db035204b40c987a50f4632647a78873110a1e5c3d881530aaa08724acc0a51dc202c405b873d1592)))) (q (q (ReplayFast.packedGroup 6 0x4dba0d4c1c5246608040528061271a4ad40f180bf017a016439c80ad0f0622143d187cd23f6055415c8ef30352004407882bb256e3b6a779d233038a0ae43c088830f5e080c2df81e30e720ebc77942b98f0a21cc3cb878111061ebc1018061271a3d7c9b28f00838b071403782b908df4c2c78f42b980c24e3496880ab0342068c48480a5256a02fc02c81c30572134c9358e7d058a3cb401a8227056a1f3c4398757277d0ae60e180ab0342068c9228e8b099611e423782c51faa321415c8f3725561f3c4398756a5a34c742698f6c838b48cc1018061271a01bc0e2927fa6de4b420e2d2330406080403781a3014a01849c692b503c6016439c80ad0f0622143e68f2323f6071478f92f91e1d3c8e0528061271a4ad40f18059015a1e1443987970f02220c3d789091ebe4c747808ebf1eda4f141628f22a4670294030938d256a078c02c93b327c24fb4102806f033e0b8c05687810f0a220c43987af0f2e4f5493f8ed524663c6293fd3d500c24e349d980a527da0814037819f05c64f8495a81e30e72164c8fd8f0f1d9605bc93f53d5814a01849c692b527c2078c02c93b327da0814037819f05c602b43c188850f9a1ce40d193ef03460294030938d256a24249f081e300b24ecc9f6820500de067c17180ad0f0622143e687390b2647ec78781c31cfa0b149ea53ed80c24f849c693b3014a4ad40f1805903fe4f7c1d782e1015a4fb43c188850f461f340d493f180220ad29f0c0bf017a1ce40aa93c727c14fb6030938d276607fc9ef82e1075e029495a81e300b21ce405687830f0e221442e87cd0fe201bc9f68fe327df47ec97c8fc4a7db4f7c17083af0e72164c922874707b24fb48fd8754a7db1cf40e08211041232fc5028605031a061c75052458e7249129efc7391f5247ec2c98fa0a7674c742c98f66a5a33d7c1718fae9de73bcc9d9816f25a148ce0b7821b24664e1a9eac0a500c24e3495a82b50572089c79b867127a94f6e78081c11d314f3e030938d014a4f360dc933d1df54f263388482a6cb0294030938d1dc6078c02c9364a78b01849c68f01014a3b8c0f180590e7a39d40ee81c327863d9c9b2c2011d7e05bc9c393650786086a9e1c7390e8e164c584536f85c24f6a9a6c16f26c948fe92c8f069213018405f80bd12124d347b88155247d4d360308909017e02f49a692d902aa3e129a6c061271a24247ac82e1014a3b941d792b503c602fc05e80590e7202b43c188850f9a47ec7bb81551f0a4be633882b8a4930b841d78013002a06bc23d82ba921301bc4848061247e3c249248061271a48fc48480a51e3e3b747808401075e31cc338936ea4930184484923f07de3c22484c061017e02f448486ad247e4d3492483f325f149264848061017e02f4356923f08024d349c68699014a4ad40f180590e721cec9e293c3273e31ac63982cf249e492423c8fd524c63f2a9e1c0a500c24e3495a81e300b24f0a9e2c0a500c24e3495a81e300b23ebc9e1d24f27831a343498d3ca77b05bc9b5534d80c24e3405f80bd12121ab491f8699080202940f18059269a4ad49658d4118ea34e434e939f1f5d4d361f98faf277a134c9a653bd814a01849c692b503c6016492653b582de4e1a9d9cfa904023b1a9b6c78101594c369318fa092131cec03786ca8d334fa416d8f5e80df2424030c0a503c602fc05e805900de1a640ff8f750d5a1acc98680611dc23bfc7a08f51265a01cc06780ad0f02220c3ea936d27763cea9b6c061017e02f47ba86ad0d8a3d542308f4a80c34c3405f80bd1eea1ac431f806f014a02dc02c806126da3bd478c8073019e4ed49de8f7f07e63d3c111822b27654ef605f80bd0d5a1ce43628fcf277347ec2658fc4a76b078c056878510e61f0c05e80b70ef23e0c9e653b3857a3d9a9b6d30d017e02f47ba86b10c7e02940f180b700b21ce49b68edd019e4e2c9d382bd0056088c248877900ee3bba9d3d2b51dc64e461158778a7171ce426892cea6db4c3405f80bd1eea1ac431f86ad03c6016439c807326da3c9c9c5877909a24f0a9c5c0d101a63c0c3628f109e4f02f405b822304563c9a9b6c07300c24c3405f80bd1eea1ac431f86ad03c602dc02c8739019e47ec9b682230022001c11582bd263a13442c980ad0f021e0c3c2878711062214439885d0eda1e8c3e1883300ce06bc0d5827d079a082c2ed536d8d661de413c84cd09a21efc7e188830d8a1f549dd8f76861702b41f9830aa54f0ebc6544061a61a02fc05e8f750d6218fc34c81ff00de01840f1805914ea3c249538fa900e6033c9d78778a61b02fc05e8f750d5a1a640ff930d05ca0b6418e8f70a61b02fc05e8f750d5a1a640ff8f4105b60c7479d527da4fa0b9c1748f40a4fb3d5c1728faea4bb134c9f151af87e6346a3bfc77f0ef13dd605f8ed18de21ba4488c65908991fbe1d48cb28f2b1d1c1d783f107b11d5639c87551e111dc63388cac8eab3c3c1d786710b2632b234cc06f00c202940f180bd016e016475b8ebd1daa01cc3b893b30d323afc15e802b0eaa3b6c17387950ef2034406393b91d811e5605f877f8c7e11223aac061014a3adc0378ed5017e02f475e93b30ee201cc0f180590d621ab431f87550ef20b6418e8ec08ef3497413c469980c201bc76a93b31d7a1dc40528eb700e6078c05f80bd00b20b7c34c8edb0d62) (q (ReplayFast.packedGroup 6 0xb8c2c987951e1d0cae05d81a70b263f2c9e381f100e6018402c9363057a3d1c0138223046a0b9c79680ad006a1e043c2888310e61db43e1806704ee059c1ae815d07d611bc1b08fa0834f1ce48fd832b034e01cc02c8fc51e4613743e782d505e20bec17e82f71efe3d447d48f6701a208ac0f78fb308f24d4c66b4fb380b21de431f91df1f76116c7f047cf9e4613741958fc5034e01cc030805f0d5a1b147bf89591ece1f3c0f792b91f524cac1f5837505591f3e16b80d10d6218fc02c81551ea208ac7c187790f8611e443987cf05753c8e1958fc500e601647e780d309963ecc06082d505e20bec17e82f71efe3d447d48f67045607bc79152578d4e1acc9264fb386563f3c2738fb31ece495c95bc1e51e3147de18691f724a9495e358863f06563f1426580d300e601640aa8f5105be4e427d9c6ad00c21cec03e80c306461b423aac3f91f290cae3aa832b0b26069c039873923f60bdc17d82d5018201647b18f4724ae1a947e491df08b63eca92bc22b0d4e18fc7cdc2790f8621cc3e782b48eab0cac17d82f105aa03042c981f100e61ce43aa91fb00b23f0c7bb8f4701a613341158f23815a345e3bc87810c7e220c35387d50d660c223aac32b05ee345a195c59300c201641958f2309ba1ab435886b30d8a18fc4ac8f9b1f423d8c7bb83e701a20b5c1f6830d0fb221cc3e187549e47018439e87390e76139c92b807f1e45495e27386ad034e0cac2c980610e7a3e847e183e724ae0c5c3038f0f255717cc49252578e761b4268bc59326390cae030873b0656137435686c512b248fc68b80c2a47f1cec7d3c0df059d3e6e39c923e92b31cec03e82bd018608d4484432b80c21cf439c873b06560b844ac807f09c63c8e24684910186102c7d384c692b3164c0f8807300b23f0c06984cd015a1e1443987c309ce1ac431f875582aa3e0c7a3447182ce057a195c59303e201cc195875726390cae7b1807d26c60af41118754834f06940d181a7065611c479182fd12b23ea2791ced500c225647d483eb07ce0d741f693bd1e313b1e359830c88e3068c0d2807300b23b1c7cd84eb1e460b5417e8471275e031c018939901053c8e7cd84dd00c21ce43568f23247f01fc283848c9e473b1c2c9832b034e068c030846f1e463e827cdcec71f360bf49ef4f9b8e763e6c03f873909c6123439e84910816131c03080c31f4f03749aa4f9b9d8e164c19581a7034601842378fa105fa3c8e1f583e706ba0fb49de8f0e8657069419589591f520bf49958f9492b301cc030873b075e3d9c03e936305ee1d5c15e8f511f8a088c11a82e51e4625647e74f2380b2034c26587791e1b18fc27386b086573b1c9ef82fd00c20f9c99585931e1a01fc27180c30d5a0cac92b4f0d9f420bf478645078a0e030a786d32b1f193b1e2c981a500e6018439d83af276601f49b182f7057a088c11a87570eaa256626c86ad01861b14484c0df05a51d5e03e82f7057a00ac39c84e309211d5602c8fc31e8e139c06984cd05ca06a635880a58c7e1de2030c0bd017e02940d480d1018e034c0308ee51cde3bc49319305279d11c67d48fa31cf6164c986406f9ece39d47b2859324c63d8a030c1a901a2033c0308f03247e06a406780c71ce2034c78892631e1e01849c68f0100de3c7c33887391e1211c41d78407195a3c3423984b5190911c60d480cf018e39c40698f1124c63c3c030938d1e0201bc78f867101a23c0c04f80a5256a3c243aa83af1e32080475c80f108e20a4477e447180b200d41139361057506a603080bf017a1ce40d491fb02aa4f3a15ccedb1f5e03c41d781ae835306a40528061271a4ad40f180bf017a016439c890904060804779806f08e247ec15c87570f4622143c180ad26164d2c1d78cb3195a4d3434e8f1e8eaf06ac0d680f1075e3b1a15cc0bd017e01841018ef3014a4e3495a81e300b24b4415c80ac88e301bc4848201040606a40528061271a4ad40f180590e72256479191fb26164d2c07883af196632b40d7869d0f4a3c7c92288730386132c23887571d163f5463f92ab1f353c8e4ac806f017a02fc030890904063bcc10081a9014a4e3495a81e300b21ce40568783110a1e8c3e687ff26ca47ec79180f1035e0ebc7d34f239d8e3b2c92493c892b301bc05e80bf00c224241018ef304024e349688f22921301849c6895900de02f405f8ef3033e0b8c48492591eb92566037806112124f840d480a5271a4ad40f18059015a4adc92c819f276e1ce48fd80a500c24e3495a81e300b202b43c188850ffe06a44ac93c91f19256605f8958a76f01849c68f5ca56f1e1c42e88330f0622143ff87cd0f464ad40f180bf01621ce410292b7035a06ac00993b7075e3ebc8fd93c91f414ede3c3885d10661e0c44287ff1ebe4c747808f671eda11f43a384930bb617b42f9850d1ec94ade0f180b1016e1ce40df92b726ca4edc78491fb0382070c7d08ea31cf619c40268481092602629dbc739075e32cc65691fb0e8e4eda9b2cfaf26630ebc9f881aea56f1ce47af8f0127b63d9c7b687470bb608441058d1b2662295a3c5c78b015948ce1d792f888df3b542c98eca838b3f8c2c99244835301840f180bf017a1ce491982030402071477981a9256e47ec0aa934b075e4c2c9a6846ea6173b6c2698ecaa56f4e340aa92d09de74f9c9c68f5f02aa) (ReplayFast.packedGroup 6 0x6a4273819f05de01841f383f91e7e018497783d9a7e613ac03082ef07d60d7439e8607257a0f629f9c06105de0f9c1fc8f06a57b01cc02c82e703421ce42f98de11bb61a5c95bd2bd01591dfe0f892b683531dfc0d48fa301ca0684030873927e64c1479191fb1f42494406182eb07563d7a928c73900fa49444c0530585e24c129f9c77f0352497626c8fa283531dfc0308739035213242f587391e624f1c92e8fe29e63132439c82f10d5a47ec3628fcf09a23f0a0d4d30d0efe3cc40d44ed181ca4fb20d4c07303de06a476853f183864f0a0d4c06105e21ab436293f51e963d94172822b03513cc60f7877f034201cc02c873901760304273927d015a1e0444187770eda1ee426c8fcf1faa1d1c65983af1eca4efc15f82bd00623cc400e802704463c84126808302ce0d1408681bf027a3aaa9f7c22b0569491e44287fe8eff1dfc0308739248e17aa9f6c07d05d6030a9dcc07f0919491e272877f9d121dfc2308fac9d131ce426693b88eff07bc9f681a100e60164744927d015a1e1c42e88330efe3d447ab87470bb617cc77f477f8e7247ec03981ef00b202b43c188850ffe06843bf93f10f0e21744198783110a1ffc0f781a100e64fbc923477f80e607bc02c8405002a1dfa9f8c3af19664a9c9e493f09d13018439c82f10d5a1ac48fd863f27ea4fcc9fb81ef034201cc03080590e720b940568783110a1ffc2308fc91ed611f424b83af1d12248c06e80c2a7e74fcc9fbc4611ea94fd603e832301854fce00a81ef00e601641728778a7db068403980590e7213249f68fa903e247ec2738fa124fa3c8c0568783110a1e8c3ff93f3002606bc1dc81aaa7e74f2423e8f5f092e0b0473d53ed8992068403980590e7207bc273927d015a1e0c3c3888510ba1ffc41991fb27ce4fb49f783af279232cc9f8c7471f894fbe275873d0e721cec9f787470bb613c423e8d5f263a0b0426153ef9f8a3d9c23e82c1092e3a129f6c0590342139c264807303de49f405693ed0f0a21cc3e18405002a112c31f8278a7cf1e0c44287cd0f4607bc0399245248e49249f353ed8e723d447ab87ef8e8e1fba9f3c783110a1ffc3d181ef099202d405d81a100e64914923847d075e124c24a8497035a3f0474581bf00a20262953c4eb0e7a181c0d087391fc63c7c92385f3254d4f8679192a585fa018495253db815a4afc0a953398e760bf499c5309833a07949848f0906ea0faa9ebc73927ab01fc2484cd18d66335c3488cd119994f3e3388beea78b0bb40614e719e020b0473853bf9d020b047b253b79eda0b0474552f98f9a4be29d9c2fb26714e4603f87390922102c246873b05da3ebc06180dd23d14d961f98c72a6c30bec35686b127ae4d561768154814b016405241a980b206a297cc3af05c201cc97c535389b613a47ea534d80c24b4a995c24d07760c120d0c1a1261b018497752478f0a21cc3e1878111061db47b6807d26c63d5c1e0927d00c2016492382eb044a3c8415e827702ce009c1ae836102ba3b6a985c361279548ce16d82e51e751d5639d82f70d5a2564368432b8e7201840d3c4e90bd50686935832b0342033c78c41a186563f140d08fa9034e0cac04d83d980c20bbc3aa83e68343069c1958fe309a601cc02c81ef05d202b43c188850f9a06849c692331ecd06860d3832b1fc6134c03981ef00b20ba40568783110a1f347a881a11ece19c41d7822b057506861958f51034e3f8c269807303de016417480ad0f0e21743f881a11efe11cc35986b91f9e4c2c05980c10a1e124c1d483d909a602b43c188850ffe1a2c348847f002a1de2985c06109b22562239c2e9015a1e0444187d507de0c320d0c07d0f0622143a9878111061ddc195807300b20bac16082bd1d0a088c0188795010611cc0d080169f5f01fc7d74fbb881603742634faf89ae03940614f23833e3eba3cac031010d0cae39c91fb0b260cac98685930f2a3d8c19582d5034e3f2c9e381f100e601641d787471e460bb47bb80d1015a1e1c42e87f107b30fbc1ec4f23834e164c3ca8f6306560b549e381f100e601647dd85931e8e08ac1d780730f9f1e0c44287cd05691e5619582d5034e164c7e593c703e201cc02c82f505d63e847bb874701a202b43c3885d0fe21e541ec83f31e1d1e56195859305ea0ea47d0432b8f2a069c2c98fcb278e07c4039806100b20cac7b182e30f9e48fc7d083eb06ba3ecc05687830f0a221443987cd0f2e1f0c9858f22a47f3d8c1d78747127a030c072923e9f7702b47d9c0cf1e1d1f3e26c87948657069c2c98fcb278e07c403987cf06563eea3e7c0d1018e3ddc1608e7c8f2b069c2c993c703e201cc02c8fc301a61f3c16a80ad0f0e21743f88fb31ec61e54986d3411f411e562c987951f953ece7e18fcb0e760bd41758fa10d9a3ddc3a386b90752336a3e7c5931f86034c0d38fcb278e07c4039806100b23ecc7dd87cea6170dd423793b51e1d4b467e583af0e8e4ae67e1873d0c0e3c3c2f98cbe9e470b8c0308f4725723e841f5835d1e454ae67a3822b05c601cc1d782b49f77016403e9363057a3d1c015822305ce1dfa7d9c5931f86034c0d38fcb278e07c4039806100b20cac3e7cf6305c602b43c288730f861f3c9ef83eb06ba3c8c7a3836b1f193c8e02c92548f9f164c7e58fc30e760ebc3a386c919b61ad47e4479583e2))) (q (ReplayFast.packedGroup 6 0x3cca798c7390d2e1a447e08cac9d8f0c1c3f7815503421ce47b6930d0ee21d1c20091af1e0137be056878111061f5495b835d07960c126f6c07d0fde37b415e43079de60554039830727d237bc7638f41045602948ef8f9f08b63eb2763c07300b202b43c188850f9a1e8c0d093309bdf004c779807300b2055418393e9015a1e1443987c30f02220c3ea84e70fde06847a58fa304564954052835d0d4e0f2c763430789ce055403083070eaa3d7a183cdef1de6139c3f7815500e6016416d80ad0f02220c3ea8307263a3ce479886b327763c02798c07300b202b43c188850ffe139c0d086ad0d4e02cc052850f002a49b2779c1ef03ca3c226f7c7ef00263d2c7b28fa305ca01f417b82bd03de37b611192588fdf05543f7809b0fde26061e081550d0e4f823f7c01302aa3dec03980591ee207bc4c08f8505d202b43c3878910ba20d4419885f09b23dc47c282e903de0684030934d1efe1fbc3a38f590bb625644c2c5ed016647743598f330d4126060aa80131ef61374959801302aa3dec26e8f7103de01cc030805924663cec0568783110a1f343aa8f59271e4fba009c013099e132c744832b24890f6639c92d680270554009809b09d6055439d80130d9a0684030873913020f64779938d130a37bc6f68f309de70f6403087391de6004c93e898100e60164984801324fa01cc02c80ad0f02220c3ea898109d6055439d86cd03421ce46f786b91be632bc7e0c3c5061937be00983d908aa4dc47e043d9930213ac0aa873b00261b340d09249271a49fc4c281ef07b1261639c8f231ebe1ae48fd898487b301cc02c80ad0f0622143ff87cd0f464e3427581550e76004c36681a1033a1ce4272877107b237ba924c4e50762004c4c0927d00e6016492493099e461ae492652498342004c27581550e761b3427280c10176492415e822324b23d5c6f68f50a4b301cc02c80ad0f0a21cc3e181a1249e09dc1ae83caa49301cc02c80ad0f0622143ff87cd0f4613ac0aa873b00261b340d0819d0e721dc46f68defa48a3db49cf9249195e13cc23e4ded8e721ae43a38df2930313ac0aa873b00261b340d087391ee23e144c08def269a3dfc3a38ded03de01cc02c82e9015a1e2441a885f0f0e217441981a10e8e176c27c86a09bdf055403e93631e760ba40f781a100e6016439c80c109ca0af47bf82230e8e1de46f6cdef0d1237ca009c4eb002605542739338802713ac0aa801309ce37b2009c0610e72139c77984eb24b2139c0aa807300c201640098f410eaa0b647af822b24af029492b401389d6055439d86d100250c1e0308754802701cc02c84eb24b20b6c0568783110a1ffc3d184e703421ce43539309075e06bc6578013002213cc052847d060d4c2627386ad05ee4a9e2308f6aa4b3055403980610e763dc40f784e70eaa4acc7ac8f3b246608ac05286d10d4d37b639d93b2930b3e843388dec93031ce49c78f85195a32cc3458cae91931ce46f98ded0d2e37a23f7cf7127ce3e120d4d33505be3cea0aac1a100c21ce40d4938d05da1fbc26488c902aa4f1c9538f2309a6496407280c3130a1a744c052a7a78e068403092ef0ee1496639c8fcf1f864e442f348c98992133c26592b324891fbe0d482ed00c249643f781a905da4e340d08073033a018402c873d0e724a9c1f383eb07da0d741ba935502aa067c9b582e3015a1e144398797261203947d780c300f226040ee867111923c3c0e18e7ca6d701847b28f011d7e03940b780f101864dac03c81c31ce94d56039805926c24da417180ad0f0a21cc3cb84d92613016478893b51d994a9e3f781a905da4e340d0806127ee05549aa92a726124fe29aacfa31e4603947d7935501854c2639c9308a7f31ce47b68f5f1eca1d1c072898501854fde27284e726c24da492e877127cf1ce41d7874719654da627384d91fa94d8626c8f64a6130ebc65989230e8e030c0728fd48fdf06a417680610fde49660f793089de717ac1d847ef9de606a403082ed07d60dd41ae83e724b20f043f7938d26d24fda779c7ef035201847799361254e4bbc7d45355a4a23e82953d38d0342018439c8f318bd61dc639c8f671fc647ec1d787711f893bce03980590fde06a41768ef3015a4e340d0873926aa4a9c79853558fde4d540d452a78f0e217441985bf03524e340d08739254e1d1c65985db075e17cc780495d892e25723f7c1a905da4e3403087ef07820fac92c930906ba0dd4273819f26d301cc02c8f5d05c602b43c288730f2e3b149c3816f1e0d4af69b482209f231ce46598ca90b8e326a3f7c7ef09ca0ec23f7c1a9271a139c0d087390fde3cc67af8f2323f60eae1d58fa08fdf06a49c684e724fe01cc02c80ad09d6068439c873b27ce0f643f783af195a32cc34586c9195d1fbe2728f6687b31ce43f743b183de07c47d441a980c206a41ec877f07624bbc79843b185de067c9e384d307623ebc9778fc48eff13249698e8887b306a40d092bd07b21dfc0cf82ef00c20f9c1fc87391f2247ec0728f8d018601f44c086711eb91dfe177806107ce0fe49828f9087b34af40d482ef00c20f9c0d0873d0e7213ac969860707b23bfc7a885f31bc2376c4be83170d5a3774345819e87b31dfc177806107ce0f041ec93f79e8a3c8a95ed2bd03520bbc03083e707f213647c852bd80c24af4977877ea57b) (q (ReplayFast.packedGroup 6 0x6e439c877101a63c8c1d5867127a50eae06983ab05d63d7a069c77100c21cf439c873b01a61e649c682ed1d123f9c73784eb00fe12342488fbb27891e6639c91fb0ee249f406980610e721bd4374925925aa3a241c085eb0f31491602c8edb1eda3d5c0f9836124c246ba3ccc2eb0e7201ec03081bd01ea03a496a8013037201640d0924524c64c746f68f471d963aa4115874706c205ac0a8879910ba0c4c3e28c610d1209fa931c73900f601840de80f501d24b5400981b900b201dc26986711e723a6475f816b06c205443cc885d0f0e02b40678f00a48b004c0d0873900f601840de80f501d24b5402c8f6d1fc646bc03a93c70f3221743c39245015949660308e6f00fa0bac924c31b018549160678f1e9d131cf439c8e889cdf004c9e640d3802606e439c80d31cde4e349b493610ce247ec26c8fc2a3ef3afc9de8f009fcf004c0dc80611de23bec7d7933c9cdf004c0698e6f0342030405d877100c21ce493e8fe725aa06f401380e901ea0af48fd83c709b23daa7f3c4d91de139be06080bb002606e4030873909b64d4c2708ef11f8606f43388027057a3d92069c0c101761dc400980610e7213940d091f7271a4dbc73792d5037a009c7f091fb0c7e4e349b780130342034c26481b900b24a9c03a80ad0f1220d442f8fe70ce237b47e487470d6a1a827f3c4611fcd47de00984e503421dc493e80d3018202ec03087391cde4b540de802701d203d415e91fb078f132400981b900b20f1c03a80ad0f0a21cc3cb91af0ce23d1c765877f1d5146be02c8edb1d6a1dfc7ab43c78992030405d805900be0f1c79c8ebf00ee0d8405692bf263139be06984c9002606e402c87391df647ec99e8eef057e0b0403b8edf1cde02b401a849725d6021a7e0c1f31db63b2c73dc6711d7d1dfe1b093168ee3004c030873d0e720bc473d8e7105e2004c030873d0e72139c7e084e70ee239c4009806112ba46bc3bf91f6a35f0bc48d786aca3ef0bc427386ad0d6218fc3b88e711ed6004c03080590dea1ba497793f5062e0684183838125aa3b8417293a692bb1cf439c873b00f601e403f8e6f0986257477751af80c20ca49e24fe18dea1ba4147829706f53f761728f388ee30bc400980610e7a1ce43b88e7b9dd201ec94481bd01ea139c73d47719ce20bc400980610e7a1ce427387711f833bc4744c07b251206f407a8e7b9cf6030a3b8c7391ce23dac27391fb05e21ab43b882e100ea004c030805925de068474480ad0f02220c4078fc108c23f227e0c6b31ce23dac00981b908ea47ac2308fe10be63c727b5c0cf01a63c42798c0331d8f05ac03347719ce21dc273dc0dd03c139c626e93048757004c03087391dd23d7c03d83aa8ee30bc403084e70d5a4fd49538f64878f004c03087391dde3d8c1d5d2df037906860f981f71daa4b5477a40138026033c0688f030342004c06793f28343004c06880cf1e0639c40d0801301a2031c06983c70ee21ce47638e7b1e46498c1d54ec78e72018400980c5034239c41d7892301a60f1c06880c70ee21364740c30f018539c600980d1019e3c0c00980c7019e39c23b8c7391ef63e8c7ea93bf075e32b43388770878f0f1c26e93050026260606892e6878f004c06980c701a203140308f7b1d020bc403c815589ce030a009c1550026026c4c08012802b01648fb4013802a05540d0873900260f1c1958ec7075e32b4659869d08023c7c779c3f318d53b1e00a83c70e7247ec9a543c7802a132495980150992018439c83c7275e0f662f58fa8878f018497783d90e72068400983af078e05540308f511d8e2f9c183836107fa3b541ce81629d8f0ebc0d087390dea1ba41bc838918d60fcc78c43d980260ebc0d08739196600542ea8c9a878f055400a806107b213449778f7e860f0f2c1e34013802a13240aa81a100c20c1c9e3832b00261ffc26992ef1bd937be1f983c69bdb1ce49f147ff80c21ce437a86e91e463db47f1807d26c6179c2ff84011e3e3f741f9817b078e28343f7c38f06f1004e00a80130e723f542698771a3f63f0a195d2d91f090c1e00a815500c20ae498e84d106563d9a15cc4c90ea900560aa80150136055495280158fde05540d0807300b21ce477982b9271a1a640568783110a1e8c3e687ff060e1dc46f68f2323f63e8433893c9002a0ada6f6c6991de637b23b8c30700261fbc0aa82b9271a068403087390e763db47af93f70bd61dc43a386cb1ed6261635b8df2860f004c779807300b21fbc0aa82b9271a1a640568783110a1f343d189851bde0c1c7d14def834237b60399330930b4e347b2830789ba4aca15cc0131de61fbc0d0807300b21ce4183927d015a1e043c1878511062214439876d0faa1e8c3ff87c3130a0ae47d18f411e4647ec7d08f83279218fc20391df1f3d0ae60d0927d0e720ebc656926b05724c4c7ab42b99de601cc0d083af035e001407487391966018402c92551f06019c1ae8f3102ce057415c498580263bcc0398059060e49f43f781550342018439c89851f4649747a08f5f23f625647d080b3089a02b43c188850ffe18fc3bc801508fa124c92686b30a1d26160098ef300e60164183927d015a1e2441a885f0f0e21744198155034201846f68f571e724c347a584d91ea225643a389850bb537b6779807300b20c1c93e87ef03423b1c6f68def0182) (ReplayFast.packedGroup 6 0xebc97780e10e7207144918e80878f0c54061430981a606a495a92ef09b20c247d092d11f890c2639e86070992029c1848fa91ea23f8c78c8fcf00ba035c9cb92f886131ce42c993f706123c2479185f30ce2376a184c739075e4f9c65485f31e3d0ad600987391c9a395473383af0ce232b497791e2835339c417880130e7a1cec0d481b91dde38c47788edd01c2139c06192ef00f225743038ef5098611d42f9895e835339c417880d3014e4ad427386b125de18fc0d48f511f8a3c647e7805d0456132c06b8778835339c439e92ef0c0e0bc400981a923c64f7c2c980e1075e3f0c78792ab018506a6738873d25de181c17880130e723e441d78e4d1f463c2407085f312fa030a0cfc0131c6a035c72c40d3802639041518f5c814f029c17082df1e81029e7ee8f5e814b38c41518ee6813b0d74009830723c60a8c7c685931f29018615a8011045606bc7a385931ea100569ae86a8802749ac00a80a5002601843ae4013814e029400a806105f20fac1ba835d07ce0fb49c68e8900260274274819e814f02941848015a4d6005406980a5014e026a0d0c85d0f25004e0d0801303724c7c3389322814f0294030873905fa0f9c1f583ed06ba069c04ec73900f601840de80e9251206fc96a81a1013a4ef40fa8f18813b3ae40f58ed4802b034c0d0809d014e0294009806100b23b84772801500fa0bd415e83e707d6088c94b40158026068404e80a7014a01847378ee305fa0f9c1f583ed06ba0054359935a834349ac05280130372018439c81a1271a0be41f383eb07da0d741ba83c71ed63ecc0d4807b251206f44c081bf01d239c48fb8671033d0f1e05281a100c20be41f5837506d60f9c9c683c708061ce41e5807b00c206f40749289037e029499483eb06ba0f9c1f680130372017c39e8e89267e4dcc8fb81e105c60acc0cf89f71ce213a404b83210c0e27c4500933b13f10f2e052806107ce004c7378ee305ae3b942738f44878f02940d0806105f20fac1b583e7078e100c39c807b00c206f40749289037e029499482f907d60dd41ae83e707da4e3402c8e89267e47dc05a84c900ea4a3c0568e9100664a021e3c0a503420c2603082f907d60dac0098ee68343029437a86e9034206a496a898127024eac1fc837c8353033c0098edc8343029403087390dea1ba40d082d507ce0fac1f6835d061201ec96a9289037a0df40df802701d20fe415e81a923ed0c26052806105aa0f9c0098ee105b2385477241a181a6029404d83090992068403d80612512029499480d305fa030c3cc9338861302940d093410e7201ec03081bd01d2009c94481bf25aa029402c83e707d60af41f6835d267e47dc03a80ad0f021e1444188730f5e1e5c10d81511d71068606980a50782004c7728eef1dc2068426993e08343004c7778077014a018402c80ad24621e147378ee310e60bf43e1875107d5034e052801300c21bd437482ef07ce0fac1fc881506f9029639c80a527a6004c0528a751dd21ce403d8061037a03d4751816b01a626049a281b900ee06847a0938d1ebe0eac3388f23078e0c249f543c789924aca0d0c013014a29d40d0830983ce3c220d0c0d3014a3dc40098a751dd21ce403d8061037a03d4751816b13024b843b688830f020b6403b8059015a132426883d8814b1ce48fd8013037202940d0938d1cde4b547e080a503424e34737873900f601840de80f501a6260496a936f00b20c247658ea91ec600cc0b58075250202b426493c70bd63f12184c0a503424e34737873900f601840de80f501a6260496a936f00b201dc18480ad0992134426992528613004c0dc938d091a01643c088830eda0c243388f311d310c263c088830eda01647988eb48343004c0308739061248d40d0430981a6029493e84710e7201ec03081bd01ea260496a8771014a49f4069847100f64b544c0873900c206f401380e901ea0f1c37a86e90702004c0dc869905620c2419584d109a611e426587ff1fa90c2603b873900f601840de80f501d2260496a8059015a1e043c2888310e61db43cb91af0eaa0c249ee8ebd1d8e3a5a184c07700b202b43c288730f861e0444187d50eee004c0dc8309249e1a241e5877904fa11d4003822506c2021c75d82c31cd91d5602c8ec11d3a1dfc79d46998e7201ec03081bd01ea03a496a9263248911c600980611df639bc7728eef1dc201dc269847109234bbc0d0447181a2004c0dc8059015a1e04441876d08e23adc1b092b70d124932238c0d1002611c40798e8f25c205d476e447180fa004c02c84711e42019c76f802f006e08d401684091dd911c60308470891b39ec76d44499eee3d643388f84878f030415e83c6814b139c95984e7091a139c03087390bd6034c273875500f64b54030928913021ce40de80f51f760bdc9198059014a3ce49ee8ebd1d2e3d4403a816b265a492a052c0d309ce1d5403d92d500c24a244c08739037a03d47dd82f7005248cc24884490d3208ac03a80590c7e02947c184d10f8e3b54757883506c205ac9664fbb80c21cec35680c30da21e6639e879889233a642488ebe8eab48cc00980610e723bbc77085eb002601843aa8ee3045601dc77280d100b2068477a938b24ad1e6606f81e08ee33d1c34ccecb1d5212461b0816b2795123600980610e7217ac0d043aba7d21a647ac40d38026))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c75c836101490f6618381ef00e60fcc06a932f08f2123402d80ad0f0e21743f883d90ce21e8c79c43d983de3d5c7b6836127250cae224938f2751084e04e840100c2004c1ec8e451e763c0c1958f851efe0174109427b813a1004030923303de01cc00987390d3239547a38f771f963c3c02e83f301aa09ec17f8fc508de1f3c2f3875d0f6a21743c387db015a4f049dd47cf89921dfa237cf771e1e0354039873d0e7239f40ee85db0386030456f8ad90bce1a742f6928a85ff004c72a8f0f1f9607bc039873d0e724f1c3a380ad1a3631e43c081a311062b7c3d792e303ba086c06d847284f73ddc78783f3002639547e584010e760bfc7b1846f075e01e406d8c7318f209ec061868b09b61b3463a4699813a018434c92ef07b11e8e1b0879987522f7a3bfc05d249d1d762f680db008a0884239c16700d90f6604e840100c21ce41ec877f0eba0fcc2398f5726023d442c9894904251d7639c873b1e3e3c642c987470d96261478e447381b60114200875d03de01cc06a805d2466134c056878111061f543d7840104260fcc239806d02ce08849dd85ed0d664772239c4d300ba07bc0398fcf0d7211ca3aec0d500ba48cc0f780731fc64f1c2c980ad0eba37bc3c2835d10e61f0c1508277044a3cda3bfc0130e72399c71a91e31cbe0fcc3a38d1a87b3100439e81dd07b21e8c1f987990efe01744ab87471ea11e8e39e81dd07b2100437a86e91e3e3c642c993c30eba0c1c9938381008e063c079838502791e661f9877f09a6084c74281c307522aca3bfc7391fc63a2c2c981c315a10f660098e671c6a0f6472f46998802004c39c8e451e763c0c1958f8500ba084c91a8f7e8c87017413c45db80fa1cec94d4213a46607bc03987390dea1ba42c987470eba0c1c68d83810312295c10b82130bb602b49ab8832834f004c7338e411c6a19c41d7936480c3018417b807d057a088c04e923303de01cc0d38f471eee3c3c02e83f301aa493c7a782b8834f0274030807d05ee0af40d380bf0d5a00ac39d91d70da1069e39d807d05ee0af411a82d3246607bc03980130572069c27480c301b6190c72241a7880248cc0f78073034e190c06d81548c87004c71e8e3525ca017410fc3f3249d069e009873d0e7239147818f7f01b6164c06184dd0c0e3dec2f98d1319520f146f04061813a069c0308f471ec608ac02e8f771e1e0fcc06a8f4e80c3069c05f80bd0d5a1acc358863f0162027491981ef00e61bd4374840100c208041c083070d32087c1d7877f008a01b40b387990f463bfc3218ebd07e64eec02d8c730fba11e492d47a3875e01cc02e822b1f351e6691981ef1e763b049d6805d1f0649cc9c3477f802638f47228e351c5e0fcc1b08bde843f08049198f591e723c0475f805d07e603541b08e7880c30274200873b0efe11bc36880611ea2164c3cc41a7813a087c7b183af1eee1ce42008f0f07e6069c13d47558cc6482213dc73918d631e413d8fc4843f1d5426e809d246607bc03980130e7210043d18e3d1e723cec77f80e3075e0fcc06a891518e631ac23c8593015a3d443c085e7110617b43d7821f044207040e181671d2e39cc026806c8f471d5426e87390bd60182037c7870159018602e809d080248cc0f780730efe11bc03783af0f9e1e642c98f1907e603546398479015a1e0c44287a30f9a01823ccc04508021bd437487988f9f011437a86e91efe164c3ccc75d060e0e040c491d880df011404080e3080213ac37a86e91eb23c040378def0eba0e043c9c18900d91dfe00987391c82391471a91e3075e3bca3aac7551e720ebc04e8f3b0e72100477f83f318d6164c0d38f508ee3132c981475d8dea1ba41bc83fd060d1d5604e92330e7210040d3805d03de01cc3aa83af04561f3c3ae8f7b1e223f3c06a93b08ebb132c05680d925b91d5639e86070e723d647808f671eca0fcc2c985f31a251a6604e846f8e760b3a184c671275102761848f7501390f96009873d1cce478c72f8e3527ce390416081dd07b34fc471343cb80ba0d8495b4309813a02fc05e8bfc838b1cf430380130e72478c72f8e591c6a17cc65440d38e722fbc5f3847517c102961d793ce813b027400980a4813b11bc069807d05d6004c39d809d1c9a3c8c07080c325de1d441f293df24ba1b247d686b511910276039846f01a601f417582c1057e0ac437a86e90e7607bc9778751079602741c083e50d9207147e48f471f963f0c6f686b50c821d1c70c41c58e761b2439e84c307b2071434c830906c223247a586b51ea91a6634c92fd0d2e1a2463041c59eae0d8439c8fd5276e071424b8c108797004c1e58e548ea3039426c80c2813b034c03e82eb057a4bbc01382c10e7a1bd437482a306f205740c181df07fe4c9c04e84908797004c73384d31c7a01741e546998e7230ec6298475182912465588a9b078a2a72238c0e509b6030a237c0d309ce0bac9fa86ac87b31cec39e84c30e7211bc7668e6d092e31fc6af83cd18210f2e0098e3d1cb238e471382e50076125c06683b1a732021a069c0d30762124477443b1a5de0ec2184c59308de0d847a841a98352393215aca9b07922aca0d4c2a31f11034e06981a9279a0c2497782b501c20f2c7d093df1e46494474043cba5de4f341d783cb07b237b43a392b9061e48fa1ecc3af01c219c44988e808797) (ReplayFast.packedGroup 6 0xff41838479014e4e341d581a707563dbc78381f300b6088a0d3c07725aa3ae4760827f07e60712053c061033a1bd437492d5007e0dec0dc801507fa0c1c23c8077014a48cc05381e31ede088c78341a3898613140cfc40923ad029e96a819d0372029c03d873d0e724a240de80f5052900fe0308015007e004c72a829b1e8e0a8479682251f4248cc96a8ecb00b60d8413b87bf11061f547bb8f0f015b03541f98304807f084c14d82a125aa029403b819d015a29d47a08f091ee23eb479481e705b20354112803f247202f405f81fd1f524ebc3bc863f0c821ac4791403f844a0b6403b819d037200a407480f51d4600fc0cf877904f211dc17f419f80ee18fc3208f2309ce476c0d18fa2815b100496a80a50dea1ba41c08077033a06e4919830708f211ec23a827f03e60bac0d38f031dfe3bf41b08f2727a21f1c41a87890ebe02b406593e501d6067a0d3c1f324664b5405281a726860afa0d3c1a7043e39dc792803b07610bae96a80a5246609fc03d8739037a03a407a82eb1dfe3bf47488361044a00fc13b82ff802e4d7c3e342eb8e7201ec0de80f503e648cc96a80a5057f088c0528f3b1d3a3c949d6822524ea06a213fd2d51d723b040f4822381aa087a109c077033a06e496a807b00261bd43748e4d1c8a38bc16d805b03e610049728e3504260fcc9b18381249e11e46f741c5a71a254c0e2848c842701dc96a80131c8a4b947178e3500b607cc1f982131c5603ac0b4822303fa397c26880ad0f021e1444188730f5e1e5c110815102a60d742e083068447004c96a8e2f00b601dc39c9289037e086c3da885d0f0e02b426484d10bd6397a109c73b26860b3a0d4c0eb02d2054200ac013002a0a5c14c8e48833f00fc00b40d38052006c220409d8026392200ac013035201840ce92d50dea1ba41c081b900f61cf439c809d01c2067c15183ff002a0b0417582bd063a009c91c81bb017e07f40f080d300da0644302851081a71cf439d84c30445029e1098306802b018496a86f50dd20e0404e82a3002a0ffc07080d3014d09ee05f844c81a71bc4374809d0cb20a7c1518f8d04f64b540ce81b90e7a034c13f8295812e078213fc07b0e7206ec01491da84f71cec9a182d0833f011c03d873d0e724d62069c307091a11d406983611e7219c47ab401585e20c7400a40a787fe018496a86f50dd20e040538f8d060e4b54052819d03721cf439d807708f211d47ae8ec503e6067c06984c32686011479f92550f8e20d423987890f3602b40a880eb1d22035c7554223860e3e34109c4751d8a034c0cfc3611e7d034e0698bf6814b016c02e8ebc813b06740dc92d500f6004c39c8e3d1caa38d4717805d05ca01dc0f48361013a399c26986711c820afc16082eb057a38e47138027019200ec1d8923908ea07f461e87471cbd027603b805d00260bc47388e59033e132c056878510e61f0c04e827f044608ac15e8e40813b0bc478640618026018404e8e3105363b9a04ec09d00c2004c726829b1f11027604e8061002602941098e54820b056408240a580c2027420080a504274e3439d82950599069e06a80c91ced02969c680131c8a07140d3409d80c2004c13d80610026084c17f809d00c24e3495a829903de4e3493f82ed00261b84378873b1cce39042698671075e24c449692f9110a1e0c42d80ad033e11c410080a50d661a7c731863f1fc2477c1198e510c6a38e43148cc2814b004c9c68e41075e19c46698cd1052e0a241ff80a485ff0714030409d80c2004c04e827b8532393204ec06100260274109c2991ca90276030809d05320f9204ec061271a39c414c809c838b139c959409d802639041d781c480c30184770805d1dde01dc04e8ee924663b942008edd03d20fcc06a821304f63bec269924e84f7035477483f31dc201740dc827b08f237bc1ae8e7925dd09ee03b827b01aa07a402e830a842702740308ee908023b849198ee51dba0354777807703d2017477a938b015a1e04441880f0faa0fcc10993bb0d660bfc77d86b71df10bfe02e84dd0d5a1a9c17b863f274d084e77a8edd01aa3bbc0dc873d0e723bc430385f31a2611d48f586bb1df1068e11280d909960b6402e8d170ee10186030809d1f42100478481a31e463dc437886e90e761b2c32c8fad0d6e0fd496041a39f123dc478480d51e820b6402e80131c9a068c27482a11e52089410986b325a602f4358863f23f209e2109c4e90e72084a13dc4e90e721acc109c6ad017a17aa0d1cf0903ca004c72680731f5213440d184dd01c6084c03e82f7057a256400e87930409084e26e8f7101aa017416c80ad0f0a21cc3e18f5f249a0b6402e86b30d4e18fc7c141a39e123dc47d4859308021cf439c8fa30c0e17cc1fa8d1281a7034c1e28c1c814b0ebc184406180c2027491981ef00e61bd4374840104f602947a38f771f963c3c02e83f301aa0bfc7e2820107023b2c997836118161a7434592ca814b09ec05e809d0802018437a86e90e76084c1008381060e02942ed832b1dfe3c7c75c83610f3247d423a81a317ea1b2c3458bf086571bd43748381060e48cc0f7807306560fcc06a932f08f20f643bf8ebd00b64b2c34583a918f10f663bf8f5686571bd437483811e764eb41f8879883470c1c0d183c50922025c60e40a58dea1ba41c0840124660cac1ec8eff1e02)) (q (ReplayFast.packedGroup 6 0x261c49585ab0e720edc47a8e8d8e0a1d12720c1d1130e16ac4ce870900ee01d44cb868b0cee21543d3885310f2224443287490b7e3a343338e409d1b1af439284eb0aa6180a731c9970cef1a2c33b4e15879225420e8c10703a225ac2b5807700ea385474b88769c2b26740e8896b0ad64882420c79310091eb62e985c70f5720e42fb41d183a23a34467820b1cc507463d58107133a1c2403980710f5a0744467812d116615e42fd85130e511eb63d688411c2a17ea3d5c7ab1c2b157c4bb47ab9d3225ac4ce87091c2a1c9443b887f0f961eac7518eae8f573a644b587ab020e01cc03885f303a23abe4678e8d8272392270ac99d1d1a3852754c61f00593856275899d0e121ca443b887510a646fc3a486870d6a266470a86c89d4748b4731c3bf1cc5166e2e1859a9ce701cc03b85150a4239ca74ec07300ee37b428c921f10553a66083856b133a1c24745807700ea3a5e2e988530a623a4636b8679132d3a3e19384029d1b171c4bb4e8b90ee1ca2744c2170bf53a1609b85449d03187c30e802c9cf715ac298810703c139e629085a09cef38f44c64e738b3a25fa738c5050c0d39be33f87449cdb04e41ac4e67825a1502731c8b3026623d272fc07700e213cc2504e5d80e601dc2d585b31ca939661ce84029cab25fc728cded12d5393646783b91255392647a83b71255391603b80711c5d3906341898c9c7b265c71cc07700ea37ba71ac87910a938c618c83fc9c5f13d42504e2ba70a20ac713c8790e51386626d85090185385603b80750cf626344cb8def8c2219e21d9c333079a0eca6f6c5190b39378617a93469bb701e40ee4d5f8b5e169a68dc05101310f6e1d783da8107072c0414d178b6e0782022c0450131344e34284c499a30fcc0f48222987b07cc1b08150856f089c15b4c1182c225f64be91d697fb07fc0af4ad18c021d1253ac6c50a21193e32786530df926162dc87030e8926062dd874492fb0da41b98415882a104c37e495f8b6a12f24aec5c10439256619c835292af0fe41f0483f85be08ac03a805d250a4c6c41f4931896e1d12363c6c70e8924b6063803100cd245633e874491930bbc101847090e7080c439488b81c201b2443c13f028e03dc1a942ff83fe0bfa442c15f110700a4223487b843a021497687b0908f13a4423487385fa47ba438c4e5089921b63c8877a90d703cc0af4861a62a087242fc40910bb1394223485b88821a048f6485789b21432428c02b087d213e37f8744909b0b6432086b723f2190a424c7dd2525211e17e86ae8eb7049412a802c834306843ad483f84ee0d741f0483d86da20d60ff816290670b243a2482f8b721d12413c4e70bc9208e38286ff0749206e024806c856f0b5c98382b6902b0bf41f448118f861b72407d2f500cd103e2048440857f01d411382be881b103c20686fc901b1f2c2fb47d18b76077239ac0cb0076202a1bfc16f0e690dde1bb86ef06fd0f5e3e88e8d07ad018602e8060857f0b5c15f480b80e24b223bcc05d0ef1201e02e8f4e9007017495b47ff808e01b23fec2db27751fee8d391a48353079c0d447f983ce4b123cac0710f291fde00991e280cf0164033427780ba09da043c071010d02260388088856f01d415b41ab80e606aa041c071010511fe03b847e835b01cc0d6427d80ba09f20abc05b02ad054e02d815282a3016c0a8447d80ee11f2240c077090102160388084857701d415d448380ee120a3f9c87b10451f9e43d87e68fe321ec42347e1910e201a3d5c8870f551ef643987bc8f2321cc3c847dd91064db23a7c8830e9d1f3e44187fc8f9b1fdc3f047ad8fee1eb23cfc7f70f3d1f2e41f883c8f8f20fc41747c3907e209a3dfc83f10351eee41f880c8f6b20fc3fd47a790d6215a3d1c86b109d1e86435880a8f3321ac3fc479790d621223afc88b0ebd1e4e44588508f13222c42647878fe621823c2c7f310211e0e41a885e8f0321743da4753910a1d4a3bfc8850f751b7643886dc8ebf21b436e40178ebe005a3adc75b002d1d4e3a980168e9f1d3c00b4223819e0164111477180b20794068817500660704111475d85ea0af239ac0f100b649da399c5bb24311a769a0930e8d331bfc39a463d81c64772244c07f091118de380863686af1c141ab43598e0a0d62245c07f0915123e03f848e857b01f415e45418e0615022d1c7390b45169639c85a48b4f1ce42d345a18e72168204cc079013118d638086348c771c0431e46398e0218e22edc7010c75151e38185468a871c0c2a1453f8e0614fa2a2c7030a890d56382835486b71c141ad43538e0a0d4a2e7c6ff0e6516a603d91b8836f01ec0db41b580f606d20ddc07b0375124639c85a8830b06149cd448d8e3a1cba23dc41123e111e60098e5e88ef004c72e447380263952237c0131ca111260098e4487cb004c72043d9802638f21d8c0131c710eae0098e3486f7004c717432b802638c2185c0131c990c260098e6285ff0bf499b42eb8f66086a15fc7cb056d09fe0c2821e84f3059c10f42239e2a019a10fc0f302c1084e34282cc815b0b6c05641c5a5621f320dec685097906be03981ae837317442e792db07b506be0d782bb26ce1e9a0d3cc5d180a0f145f740a78fe6200a01fc8830f41005601f80151f1901869349254802b00fc7c48061002a00fc03b819d0dea1ba496a837b0372) (q (ReplayFast.packedGroup 6 0x18443164f0988ea165a783c5190a613c0603f807b0b5a3c02781c71b24293bce28b855b0a6124de49b83951de53c0629085a69dff01e403e807b05a23bf63a181dc92b719fc16749138f2e18aa485c95b12260f14485495b87860f344ad4efb8c22199c3164eed84be0b420e1c1c31dd9071e3878efa8387070c84581c720e11d8e3b1888e9ddb3bb4877423f847e0d8a77dc3630e5208fe11f88809df3144426148d7876e235a77ac07900f616dc0ee4ef3876e2402778c021016e0592777c3bf11b53bb684381cb20dd070e0e081c320ad248e2e18922848749bc0a842418482090c37e4ee980ea0b5c7044ee781e23972772c07709a21f72771c2e503ee4a12770c12f06b53b7e388874a9dbb139c2264889911221d276dc6670c623b568e787269d9b46b41544ecb9c6a19d2763c6bf1d8b1d9443e4ec196860eec6024ebf8062125c0424ebd8b2611f275cc053028539ce32a828e901f203c3bd4e6380fa0bd40614e5f81d603c48244e5d80b64f6a726c0570059071616b8305038a4df2724c1f901f6059224fc4df093d20b60fd82f507c11f1e3e38893105a1e9c34586730da61d2214ac5bd0529385617783ea91930ffc4648402933b25fc2e38813133746fc3a4499987762d824bbc3a112ed265e1d085810e6d20262d9880891932324305498d956e0ef463349878c1e18b24bfc5170aaa14c23c4c789108525de2c1873692d7171c9a789658bf225463e58892902f205c447492b8b6e1812487c319080523d61cf8736916704ac1aa480584be0d4a221c5b30e89051e2d9853e8283051c00d8140872f1a2c3a541d19c9a110c402897f03a2266c4ce807300ee24ac4a88397130e170c2cd882b0f8e1fcc44988f512d616044bb88b30a364d3c90683c1121e0e341ff48f5933a170c03b80730b3620ac3f9851912ee154c4b2899c872f07444cd880512fe24ac4a88553133a01cc03b85830afa22cc4bb896b0e2617446f68e9d0f8e045444988f50e9a0e5c1e083fe925707444cd899d00e601dc4c689870afa25dc4b587130ba237b43e388930e9a0f14495498d933a154c0e8899b00e601dc2e1859b105620a43f988390bf2085c459858112d625dc28c89658e26152a402c1d113361bfc39c85b10e8a20144cc899d00ee01d4342899712ca19dc467c8590f76397a420c5210a7d20162d8873903a2266c37f8e6e893f10442274443933a01cc03b8071093e261c2218e5d12d616e42d689651c9225fa221c4431c2a07444cd880512d614fc42086ed24262542402c49f130e110c0e8899b0dfe20142b4897f0e721d1434286830cfe2594285898d13321094279918c9013182c302840311920ffa24fce63088607444cd86ff093e2634341874510121bcc29f896a893f398c0e8899b0dfe01dc03888cf0e8a1a1433f89651332265c212849e9cc716cc72e896a919f0744467899a8887110c739896b1c2a14f43428e629cef18ac42ac7f110a939ce2218685101339740e8899b0dfe20144bf87390e89201603980771ce637b23c9c67b0da1127e279849e88872594404841b00ee01c425188050f26110c2188e768887106c4b28e15101214f402a843f0886398e0e8899b0dfe1d14467c6e90e5d21061de83bb119e04e447a480992ca106c03b8071101225aa221c07700e2398c42084a2887710ec00f8442893f127c4208e38896312c42214eb78de21d1270ace1512d639740e8899b0dfe01cc03b8eb71bda25fc39c8eb90e893aee37c85da9d7338544b5807700e21a144b28423101320242514eb79c2a25ac739c82d0f4e07444cd8eb70836109c4c68e631ce53ade75c882a9d5f0e8c2e74e5d9d5e261c72e85b51056259440b84231d6d3abe039807700e23abc6f6897f0b5e25942788423093e20264048eb9902e3ade90089769d5f01dc038882d0f423abc4bf85af12ca13c4211849e9d5f20ac40b85690e8607444cd85190a5e106c213898d1ce718d4375872e9c2b2674039807700e238f44bf8e150b7216cc4b289871c9313c42cd882d0f42128270ace3d12fe267403b80710a8e150428a8e7312ee20ac3e388290e2617443f98893107239242a6874d1c2a261c2f085f7233641ec27884b112c9385637681d11336173c0e8899b1c2a22cc0a78391121d38560e8899b133a46ec1d08e15121d39264ce87130dda07444cd855d0aca261c45991bb0b9e243c1d0895107921d3271ec5ad0a4215020e8c1d110ee39220e8c1d1131a214c71e4e918ba6211431586d70a5d394628b85d30a5d07460e88e4910ee20a474889871cba3abc4b28e5110a6398c72ac7010e89394603980770e7239544bf84331ca13ad629085449d5f392443b88531d5e398e4ce807700ea19ec73189989d5f392443b88291d22261c72e87e10e02074403b80710946106c72a87449d4709b41ac4e5580e601dc37987390a8a3952748ce4910ee20a43f081d11d4625ac7488eaf08462592757c0771c9221dc414807303a21f84751896b1bda25fc2d782951c993a4603b8e4910ee20a40e887e11d4625ac2b588530ba601d4748852e9d472674039807700e239cc2cd897f0b5a151420d843312ca13c424f4e99864e1b2a74bc26706b539264ce87090e52158c4bb4e418866176a0e8ce4d1c9207444bf8107027204ac4b588b30ae63a720e8c1d11c8219fc4cc41d183a2) (ReplayFast.packedGroup 6 0x3672990c3bf07762b7a98fc3a107fd4c7634586971b3d4c6608b8115137d4c5e345869717994c5608b8115135d4c4e02b8440a61f0efc54e44e389c61b32917d22f0a694c361dd8c76a6174de45b85309863e0b4a983c3bb18cd4c0e5a783b516c9144e2fd85130e5536863448da0a603109c9005289a5564a2297ec31905a548f6345923ca5f32a541de8b72a5e319dc34592ef8f4e22443a552eb95320ef45bb52e7886e09be13785da90f321e470f4edf8d223b7a971c3bf15794b8643b8f309db7109c76d52df8e12474296ec8770e494b6e13182d2a5274a9c94952d98416284296bcb6d077a2a3a969d2d3077e0eec56652d3950e0ef45b252d18cd23d12967ca93259b0ef45b852c9842e26a2962cb5d07722a52960c2111a7d4afe1db89ac86370c6c16952b7a56e0efc95cc3b715794ade5aa83b915194ad61db83bf156d4a2e94585ef0bea3c5a959ca8707722d3a958cbcd0d2e2f6a955c3bf076e2b0a953c3bb077e0edc55952a587760efc56c529b8e121c3c5a4529796ae0ee45475293a50e4a3e1de83b515014a2e78985f31fad4a265ad83b915254a1e54183b916951d6e132875a98230634608480b8196202a7aac65d1ea921ee064887aa1bb1c4486e4ee380ba3b8a4cec71313390f6e17083daa4a3038c3ff522d8e1a4942043c03b010d476602e91d890b716d442d40838072020a3fec0d50ff94756265922c9fc700e48ea4f718b7a3f8a79cc0fb1ee1261e32d89869ce70bec7394e978792487240ac20310291e561ca8e968353016c0d440c7818e1e524cfc0730e7201dc96748df8e7206ec0149287017e4f540fd80148b3f07f42cf48cf82563ce23ddc8cf10b2267c46f807700e21a0c33f87bb1321267e33f899ea5030f04200527f89ea17da93ec3bb076e245a467c859119e0edc4975277a4d249d63b391bc931f1a0c4c748cf8d06233c03b80751c7219dc4ca48cf919e237a936c7430c0d49ae18c8400a4d3045477948df8d0a237a931c6c10602100a46fc3b71235216603b80710d061a1447c88df11e21eee71c88590f76109425152618e3a1cc292ece350e51496e0b78ff6a4b313a492bc2030bcd49561db83b5138926364c683b507722b32929c3b507722b3a928c5590a2e153a922c5b30a8148fe38b870d0e26386a701c6690cc619b4701459f8206167a91ac18b25e5011606d8044a46714842d152318c4600b2916c407092a11f2915c0fb26411aa62db8e6e8d4f1a9c06086a8a43f156c2b085671b254866025806c9eab1c2c3078f550e4d41ae8358726a42b16f40f051f98b7215128fbc5190a5d47d637487448ed71dac3a4487b807221ea8f8c7c10c8547be92f8642a3db1c0c37f85849dd34df43e98ee8a3d70d7441647f58f961fd28f1c1f31fed21860f380cf10c147560e591d4a3b301d41158752a3ab032404251bb8f221e9248ac5b5122921ee0e5887a90db00e4064886ca37318d48d7c6f70a89469676286bca3370d843fc486182de2184033510d8eda019a883c67b0c3618d2877c16f21bd43763488646a1971a441e48edea1173fec23250898e1a1ca2843cec51c3d42061158778a0f70b7c97848899112387a838c77f0fad41be98d8642845f174c29a422d845e08b43af506b8ebe21d2833c7670e49403e30d86369ff71ed443f4ff785ca4c2a7f8d0cb02de441a436c1cb10d93f9e38487489fc71a1404b84c69fc30f149154ee783da3b9a7eec5ad0e893f563e585f890db0214436811a9f9f19f42454fcb87223e127e4c67b0c693f16307862a9f87145c9134fc1822a14d27ddc3a30e6d3ece1e083809f5b406c0b88ff49f4705a47fa4fa19f4205bc0ba907e9f4342240b590ba9f373fdc0b48fec9f2b05bc8864f919ff6403c0b48ff09f1b1d347c4c80d11253e1638f92229f0705bc0ba9080905f19f44174f7f8b621d127bdc68304da3aec1a94f778746488a796cf2d0f553dd628b92270bee207c41b497f822a25fa7b8c1f91edf062c0af4f6d8b7614fa7b5c01f004a00ac8d885429ecf139c2274f65816a02cc358459f8b3e48da7b1c05b03ea38227afc4190df93d7602a843e9eb31c148f34f5787120ffa576cf571eb226d408a8aec9eb3043408b8a329eaf273c547810f17213d5643b88450c553d4638587249e9f148c21f4f4b8e3e0e442e74f478db20d2a7a2c4271e8318443154f3b8b6e181a79cc38724493cde212866b0c553cc638487249e5b15a43348f29884e3a4273bc68b0c2239dc3394f27867a04a41ac4f258b86165a791c6890c2a19ca78fc685012e0b3a433c57f1c791fc63f888669e3b01e403e868304da0b4278cc25f05953c5612f835a90b701fc03c80250032216c25f4901821e3bca469c901022e234a77fc4f30d793bee03f807b0b621692777ceef20d612548334eef892e126486e41d983b202e405b83eb07fd24de38e9222920f46fc3a548fd8dba236e3df852e91af11d48d548bf8b7a130a0ecc39f126e076418c888100f201f416782cb0d0622fc1ca83b711f922fe1238395117e1f3443b8845076e23ec77d88f2917f1c3c46b47cd8cda1c9a0ecc39f126e241c0ec87cd117d220603c807d0642256a3e6c3951ddd076677a8eff124a091c0ec810706a2236c197834b0f9a22048ea839d1149076603c807b03b13c4635087831c113c3e1e691c49e1b)))) (q (q (ReplayFast.packedGroup 6 0x146c90554cd8d12191a997c845265d532e38994bd0e91532638987151869531e1cf8402a98b1efc8ff54c38b761502a60c55f1afd482634584f90cd24822918c5232845188631092309f67207c8df851b0ba215343a681491f6550ae20d942a9b77158c6dd54bf885a151274bc713029e3a5ca5ec7e90a9952ee3338879286552e61c583fea96f0b6c06c924e9c4f4d3c713888e9c57157c71554b58b1a1502a59c25504ca00b2a58c081094552be1ce8e8ea95b1c343878c2ca9570eec59f47cf8f9e1dda774c2d71dd152a606c86b905ba4932745c70f1d15473e39291cf1e19527642285d31e1a527429846dd8e360cbc36e4907920e218aa53c88d0ba63bca049c093242952960ce81da9e5b15a479647b58f6a212a4b2c9650e99528e2de9410a9430e4c911549f842e15b42fc549d820e091c1ac462f883618baa4dc5c30b8e36baa4cc7130e2a2ce2a4bc12d0b021502a4ac5c30b8e28fa977d2ef2927184433a5491873e0ffa796c4f91e59523e23a849ca91b103421f548b984228cc0a78d7ea83b146c2e0941d2709522620a844ea90f0cbca42c7170a2e23f2a25c70d28955116a2285a6a387470c3944e2b8e1a38aaa41c0bf0a19520607f8160a82f505c8d5547f84ce18e2a3ec4d7277151ee3459426a8f311b420d84bca8ef155c2b88a40a8eb15742bb8a2ea8e704d41388358a8e315a43d6c7ad240151be2c38736a8db486c8fb546b873e3a3aa34c5c72659483628d85c12419519e345935a89c302d42f4433789c2122a19ac4232401068619b833503420462a32c61b0c71518e33d900e9e4b19ec31d47ab8b861eac79254618a3211d42b4842309e214bc24e87a11031517e21191f6a40b4814394545d8a324722a2dc4f50d161af2a2cc01d005610f2a2bc2690c75515621785da9d973b2c39354538c2a1a5c33a54518d164712a27c57519e95136a268bbd0ad22e62a26c5750ade2e3a77cc07900fe02bc05d8ef8a897185434493e49b27364c2b485752895487e6c985690aea28ec90f8d869b27364c2b7944c9b2735f42b18d92a89b155c6dc544b8aba361aa24c7090e1e1c2c62b54478c2a1a2433a544589c217a2a21c5770aba272a8d2c4f32349165e23a8596a8830ffc14e8400a87f19b45e9543d8af6158c52045f5a87a45f42fa9116a87b17c42f79112a87744548bd85f3230150e603d807903bd091630f8244a86f1c3c3868bfaa80f16eca03853ea74f4e9c26253d589ae4f523c7c11b0f1e0872a1ac40b091550ce3458fe6a8633e243a4542fa34a3cc2a16c7210512186c32c542b8a2a14faa14c5d11fcd509e7638e1ea84b1a4433086bc85170a2ca11c6592843139c22347c789f219b48d28e1e8b2f146c2e887c70b2d507e2e887488b3b06742ce541d90561fcc906541b829e0e7c86854198a96505e3f9882aa82b19b43358e04a8271c243878c5ca82319f4427540f8d0e1b2aa06c3bb1a514e5e2e19396a8170f249a746238e42188c37e54098ba2170c6dc54078a8a04b42c6540589e217daa01c5d11b65500697d8728a7ff158c6d94f5da39e1c9271ec5ad0a4214fc71e840b1eb94ff630f82570c6d4fee30a93e4a7f30e7c19382a6a7ef19ec36453f5a40a3cc276aced51e814fce21393f19e8a236e46d884a811b16f404653eb89ae4faa745c32f10de3a2a9f7c42b1d214fae28293b8a7d3043c4ec53cf822a4f3c42553e78b8e1d229f2c6650ac61ca443e87a30c8d4f8e19787190ebd3aa631d8637086e3aa29d1d3a30da14f863e187130a2e171c2a553df8e420df240ec3bb151d1e7e0a7881d0f3e05f21e3c329078d4f763358f44a78b1c2c9e253db89d63d7e34386cc882f105c7af47bd8f7a0932027c04f01314f4e28b8acea7a30eec54653cf8f7e14d2970ce9125c1189620c8624a79b0abc02282d2a7930eec56b53c7950a0ef45b144e389ae138a9e2c65d0e4d4f0e18e86d0a78310ac8ff5345a68a2f5a9dfc41109be122a9ddc26305994ede1df83b711794ed645c83b911b123161df88c4a767045c74e53b18ac61c929bbd37726154ebe26b8510a75b08441048a58a7570c6415382a9073a01b29d4c6f30e894cf6093802ca6734cf499c53a7a7aa135c26352d9a5b22b529cfc5750af629629cdc0bf07d14e6610889b8a72f171c6d64e858b7210d47424e278e12389a9c9c38906ed4e4616182c105494e3e0138029057a03049ea538b876e32e292ec0bd017e49729c3c1fb07cd1eae41487aaa61b0edc98653818052007c0a15373876a2d4a9b7c09726db15ac73d872aa6d70ed45aa5369876a2d62983cb55076a2daa981d303076e4c1a9b3c3bb26cb0edc6354cb3876e32ca9b1c3bb1a614d86197834aa6bf0c74169535d89d63dc29adc71507921d2a9acc70f0e4d39ee2de88770ba639ea9abc3b9151541ae30a870b20d54d563df884aa4bb0af401593d495ef171c57b4f238e164974791535395220ef45b7534d8cc24cb443cc879111d3d463308f50a69719b4392534783f203ec0db534587922d0a9a1c6db0a614cfe20d85daa67b0efc1dd8adca677199c35f5339952e0ef45ba5323a6464be299bc3bf15e14c8643b8726a5d721dc39552cfa6424baa952d2a5259d4cc6429932f90ca1af296dc31925b54cb638886910e9136766ce8da2a64f0a8c1695323877e0eec56d4d9d8d22) (q (ReplayFast.packedGroup 6 0x3d9295ccabd2b362c2c569935116264ae48e295970d625684588559784ce565a95cd59b16162b4c1e68aa52b3e4ae2ad0c68b161d567e1338382ab070f04ac1559b95a6566c58893512b2a21f418c959f161d4cee43a91bf10fa1d9435e8fe72b0e4ceaacfc68b0f4d56760fb83d32b0d4ae695c8a8cab370c9c9a88b130e12565443a91bf0d961a1c3a583c1064e0ff41c48aa51e1e2af29a8cb130e12565443a91bf2b362c2c3338b11064e1b2c343874b07822af41e693511549566e589959b1622098c358559b8cc22c34accc61b1ecb098c31b46b1864e518c36886cb0c7613743588f6505f60a9c154839d2431565e1db8a8cab2b0c64aca8b0b298e2c4c3358e1eab2b0c6413182cd07ae2c4c70f86370c36199458643d7a4c20e7c91491ad054d0eb61c583fa87070e0c4ac4231875a08c41eb937cab0f0364266924e8f4f18443cb87a72b0e18b2aa7c68b2a9e10041809426ab270c842005331a66219ca90ec057210539462ac8e51244114ce42285d30c620d2429947638e2a1d8c90e559181da07940d552338b5a48caac7c7130ec64d3aac6c0eb0a3e153213ac2750c913e568688f952039399e2dd8e66ab17145c2a5516f8d2245baa00c56b280156267628726a02305ac0b49010865b0cb43af5587a926091c15882cc9d3319fc74c558581320b4a728ce5110ed560e18083fcab031a0c8d785daaaf3090415e5511870e0d521edc1ef07b51f160b487c4a92f025ca8852e78b76525a95dc68525cd39063408e40a51f0eec94740878196021a041c0c9010506ce2d881b2a1831a0c9fe48418b5a2102260c71f072655e2159c05b257501861598060897f13043a184be8f8b079c86047738f8a1dcc03380070c853b9e0398ee6863f0c7412f82ae86230c7c18880c2a3fb01548fe813eaaff1c0c2c58f92aafb2fbc1db8b42aaf71d9c19a55798b06173aabbc055087955d62bf9244aae72aac1de8c04aae32d0c1df8aaaaadf15fc302556d842217e29d1d3a30d91363e2b785751b1d55ae851901b02d6433aab4c5c324394c260459308aacf02cc05a86ac817b02f405f86acaaa319ecaa8809704c64d7aab2c07900fe1312a2bc47b0b4d05660ac837c9bb701ec6ed44378cf610dca2b55518cf61c04131831d201e554431b55638c3655863908289284553c630e84310c6933fea788cfeaabf18ec31b861d0879554637895032aa15576951876eaaab064c0c882ac93b70f144ed4eb78cf61c0475b8636aa3f51341dd951eaa5f10e4a97552b8a42149491b550983c2077407a8eb88a0f01540a145018a02141a6efd4092a56377a245c48b1a8548fe91f950886270b441698313057953c62ab8d0e824b07840ee81252aa93e8e2b794f09f433e848028fa31fd5556e0968866aab310c4aabc5230a89555603d802ca10701fc841550b87862d220d9c1b32a15554e2f485a4a90702c4a415551aa6a3d94365554f8782471288ec1f902bd43e60fc80fb02b936c60fd92369aaf36c46ab8dcea12307740f0807b24f603d49948055002a420e205802c9ff315d42b78c8e891f123c30e840b0bb53fbe7fc90911fde05bc84150c181d6054a806c32105a53fe68068ff902ea4302806c16902d640323b8d11d20624554856877121f1553619082cd0eba100293dc02b004e1ce491b927b017e552e9eb801497fb0df45fe8378891733741e18c62847316c429481b304720cde19b85a6847316c4a8785a3091606cc11c41b18362168aaa4c4e3277154d636895350d9508fe384823f244154b639095330df95456a8a952caa8f32f42e38ca4aa8b1024a9b543d8aea50f2aa1c37d2a8303fc37e553f816602c41f3553d8c6e1be41a9553b8c6e1be430e861f06b254e6092802caa6f0cec19e802caa5f10c4a975533867e54caa9ac4dd0a1954ce1a0802caa63136c2865207aa061b2c9038014a3871c248e1476b8e121daaa97c1392a5154b663b83cd181154ae2e38db098f331e41db8b76aa533c9c1ac833b005953e609c835aa9d753aca7c55278b7646c401681270a8122fe04b88beaa4b04ac1ad5523878a0f245f255218ad62f8aa8fd44f19fe15a4692544f8ade513aa8ec4f308c945468ae915107e6442aa8dc3c314095256a4a8a4d0ba22902a3ac56928e9295e52b95198b82292aa8bcc67079a2fe2a8ac3c9078a2fca07cc5b7109d03de07b80f90df9532638494c8aa2716ec0f055118b7a344aa87c5b10b410cc6198832f17d11226a51884f0b621222a82c4f12a09543604581dcaa1714a42d155098e163732a83cb33079a2d2aa82c4230ad2463243cc8791fcd540e2db8744aa0354042b88557141554066798565141153e6a7c8cfea9d753ac2ac94eb0ae6282aa7fc5631a2153f61e08396a9f7159c51c54eb99e6159c50454e9a9d615c4a7454f99a1e156c50c54518792199ca2854f58ade53d2a7bc56f145f15ec51754f59b06159c51b54f38ade158c6c154f18ac633caa77c56f0ac635ea255c4ab0e8953b62ab8571139553ae6c38565147553a62ab8a48a9cf301450a814f1a1553963088f36a9c71c243868dd2a9c31c243878c60a9bf0ac42368678a9bb02cc05883e8a9b7102422554d98cd22f62a6bc6110ce55356156881b054d534e32f8e169f671c4c7d94d5788ea355a905c5d1241553460a790cea99f1a2c7638f30a417) (ReplayFast.packedGroup 6 0x31e41da8998ac3319fc18e8d86ac2f314469883c31991546ea8d8c01079a31baa8dc3c9078a2faa4f6c9db2a36286a4edc9db13d94016885900502e642ea245d515091558565ff83cd18d9531e30794c6a623033c9885255a63228f20d8c5b10361405e92a89ef0776270a7f8cff1202d4fa64fd83b7139d12c602887010e0612c24aec0550289054e0f691f325421e040a9895d03552bbe02895e4952326dc57781151521276e4ed89dca6334c649f48a98ac270f141e48be8a9430f347c64e978a2e3a5a688cc2b19320f0c6804ca7994e30dc1e18d108e3f1c7ca504817902e47dab06c1392c19584614482acac1f106caf9560d8b7650e24adc31d12b5582e27a85fa8a63145c2ac8530ac131a04b045225870a4892776c07900fa3bb2a31c26728c51f4603c807b0fa158262dc84332ac94b6e34192da9e0303640e241259e0201e401280210032008c09f81430b620492aa9c0bb016e01fc03d9552ac0f0c7436556058176009422351d38d0a474ab01c39b126d580614b82ca92b701e403e895aabff44140b790c8abfb2b4436855fba09a18a482c55f9832a01b205cc0b9016e0f9aafbc53b08813aa63408ea88987127c8ed84c2abeb00ac01483428c5f145436b862f2b8557ce3408634abdf4bcc16955ed84be54928d7c5b9086646bc72055a78cd61c347ae4d5f8052149c6af95a70b413d767ae8f40abc719acae44e77898e130c20d846d1ced4e2609682949cab1a0c72a426f8d0610e413740dd81ba02626c3c25f0599233633488cc99ff10ac7a040c7a712031a581c46d29ad234e22a88d2945f27044ef8117135525e64228630850b25e41428a2f022a15bc37f8a48945f15bcaf14979850a1bfc3818a2f1b0d0ff61fe8b1491a73ef43cdc0572bc90a1646980692bca234c14289790aa61d0467f82a305360a840c48fbd1f023c6c7a98f351dae114416c82250f8a3f443cd863d24be1814321863f10e1234e4698b0312f257a622c8fbca5db08946e5c2d90c852c0e0cf8b029a374bb47f14b038aa61d0437f87030c16364a469c9791cc10c5625a8d1a850b52bcaf48553020e1d0437f8705050a0c544698ba716065704302860b03fa386218ad5ef2bda0c541c78cff92f23e5a18ac7031f4625e4a918faa850b57b44bc8703062a0a14af886872bde33fc7d19523238933fe37f87030e0a372c67f55f18e7e1b2aaf7c6ff0e0637542b78d88850b1b7c37382850fdd57b64bc83e32bd70e3c7cb4b038dfe1c0c6c38117160557a637f87031b253fe61db8ff8abcf012c20755e58e021c0c20755e38dfe1c142b889d6abc32bcc08a8a9691a7041c3a086ff0e061c14a1c88d312d925e608386ff0e061c14af08ba71b0e045c4bc8b029b970eec5d349798dfe1c046e189790aa61d0437186df0e06364c32f86690c0a182cae08dcb1ba207f470c82870d4a1962af0c56f0e021c0c3358d7eabbf15cc52154958d4a1b2a52bd49514ae298aaeec72107013b2e30a86890cc23b2aaedc3010f4d26063818980864b0c94201554386f20df40ff954302bd576674892dc90a3007442855d789e64642aeac3b713f1574e13186830c6d57462dc84330a7d4b86211866b25c1573e33194cc8e6b0fcc16d87349fbb1c0c39c8fdca97b170c7f3474d8e2652f43a655cd8a2e1c4c9a785c70aaa52f23c7c0eb03ce1e3aae5d54b08160052ae4d3dd0ade3d72908d1ff0a2e4842784c51b1e11571e3458674a6571f0498d877f0fb24caaae2c6810c75570e2dd854492b30e144ac495f8a0a257aae0c74103b556fe172827cab7b0bdc15e55bb87120a2415347e78b72151a1b1c7e70fe60d8cadcc6db0a9d56de2be872eab13562436046ad85fa1ab23edc7810fb53eb67d6817b02de433aadac703088550d6012843e894f129ca1a55b381e206aaad8c19f0c0d56be42f8606a10b05bc84255ad81ca143aad5c2e50fb956a605880bf0a1d50d626b9434ab47006cad155a783fa06d2ad2c20102c5071611381c4a3b30b7c8ec42bfa0a6413415f9050ab4700a421f52bd83ce4af40a855a1961a26dc10b8ad6a87727344e585c713b117d62fa943aa23b03ec88e559f808e050aacdc16302c202c4acbc01b00d956562e39583ab06085c10889b2ab07282c1058ace937f26fc6938a1b04162b7a4dfc9bf162a082453149bf842e08444df54fd89aa133c2fb51f180b601741b251d9a3b247c2a63c65d0c9552de97982a4a84b19fc16653f98d26172c3a4533b8ba649a295cc3010d81389e099835a96271a8c32c4b118abe389a090d537005a04841aa48318e7216c442745d98bb206ac9518830919b13cc21287f18d7a1fc431543fd95a60ff458988cb8632531a326c4250c550ff6326868325722c34569864d0cfe2c443308691119a232c58583fd071247149e28aa507aa0f4c99d43fd961619fc1fe8b10a573193433f92b915a54d463458ed529ae125435e52b9962249845898b0f0cda553a1fec7090cce387c43a91bf06320ff4a7e8b0e8bab1754037508b899a07dca5b48918f4622427b2c4f32849261e84587248c9b2b4caca887d10ea1e8c3b291bf257249841cf8b0d0e223d94585860f130e1934588865b0d223b7cac186be8c9b4984586832727f21b2c13986870c99261eaca88771eca2c2c9308b0d108a091c4c3946b16213d961cf92230dd6))) (q (ReplayFast.packedGroup 6 0x41940509061099a134482e905b255a03ec82540a1acb2419416f904700c2217c82c82210142417216fc00f00de057c4be8164857f028483042b385660ade13b905c85670acc179905105f641940aa965f00c23fa483186b72c3a413415b867120b6129cb2642b384ee417403784d92c0a030a13bc0610ca10556829815520c50716b1f904a82ab09dc0e2960500de19040aa9064838b0714832960500c201bc15f904f05664fb4061905124be0bbc03a907b20ae4c6c0308fe908b6416442f96591dc641820aec16702b90afe0308fe905da581403787512c8d0ace03096491fd10716b02806f02ab0bc40aa4061ac6658940309065209a397c831965f044a2132030d60505664174071806f09b2030cb2f83012096003c17d82f705fa413c828905707e6589482682a7057e0714030835d06c2411c0c4815c8567397c831800f00de0acc8238f6f08ba417a159d04b03ce418cb2f962120aa58a4150906507964132121cde107f50016159837506ba414cb2f800f00de58b482b83f305be41541b7837106ce411cb1b800504850b7e82b905100f641241d788a5075a2462159c16f2c6907d68ef9058820748dc824410183d63b92055cff7209d0286b02806f01420bc423840a1a0963fa482980fb099201bc050904f0156386432a86ae8157132403785e8814303ec0b780a1015202ac007806f0ff2466c1ae9057102a0fb408085ed1c32590c42387810c7e1dca080c4c90bd103ee17d82fd209e466c82b400f81f6411c02d82df1cd639a41598ee70c7e20fc007904f0caa41948318101209201cc0f681031c121d843c181f520ae594482986b72c9e0f2435041f59dce003c827828705660d7403783ea82073b9c007904f050e00840378fae820304040818328801f03ec8238029001e07d442e9060801f03ec82382b306c2415c16f8ee70c7e20fc768835d00de4154007895720a5003e00784e71105003e16f965f107e3b9c31f908120a203ec82382b306c2415c1ae830d2c4e003c03983ed22190c3683280290d721aaa007d65f2c4e0c34007906f0fb13b4617782f520a64144b2f90809cbf5914827483f805213242234795a0ae398c82842b39106139483080fb208e13240fa84d920ba58c407482df09be416c03b82b302ce02d400d806d0ca33fa4230906284ef594482741afa09605bc9e540ff86c209da07dc0fb0182220a07dc029088e19448278f631cbe414411584c91da2415c02e80fb209201cc07f82df01d201bc27284df09ce4184248905b20ca07c42c986710f1606bc41f80a71ece1e541db8baca4bf59847f44f63ac623d8a7b3c4c90052006c2418481080e124c21f90589da300a407e80ff1da239ac734864f1ecd3b46010806f1da23ebe062963101863d8e26c905c9da33b44773c02908953b4631f906501f641240f78651209e0b7c01382bd20a2420401484cf0d57475c82e4651ac5e03fc07e80271cd639a414783298ca2195c37e42df85be0ca483282dd2ca50ca627382df05aa0084013806f01860af482882d720a6195419486aa85bf413c16f905105aa397e01382bc85cf0b9c832806f09ba3b42276c1e72095113e26784d320ba3ebc82d400582de079c07480051cbe58f411143cba096139c276863f089e10241e544ed85b20354112864324be13b483084cd1ec601dcb0f44ed90be0f2a037c1e32cae413cafd905d2c6259747f4904b00de4184100820303fa411c82b90491cbe0b941b080731dce0acc27692bc9dcf59747f480bf016259a2037d65d1fd257ec82e80b100de059c036804b07974164110c45320c501beafd905d2cba3fa482585f3099a58c4b2b904f00ba078c1e5904703fe07e482b904905ca01cc03787812cc608821e5d5fb20ba133405f8ee703f6415c79983ca9dcf59747f49657209e3b9c16c96329dcf4124afd905d099a59747f49631017e02c47738549088e417c82a801f2bf159ae22a964aa57b598c95e566982ce599e2239665803e01b2b31c3f32c650f2eb2b904f2bf64174b18966303c60b941e55663817e01dc82d8411088d58c606b904aabf757ec829965d2c623fa2afdd65d1fd258940cf90632bf6595c827904d044a0c04153965d1fd20b6483180b120b2010c22b905f032a01b400f91db0c7e190c3e0877f04a15986067904aa4b7496c825565f81aa412ab2bd65d2cad593e16e964eacbb418c05f845b2c95596e2d98544acb3134cb0f5657ac8a3fa2b2ac16f2095594e8299651852e4152b27c6b70619593622d9058ac974dc482c564989b2591e230905c88ff132c203847eac8b0a6c82a5643ac7e08821bac1e703d2411c1ba9056aa8303f4aa0564187f22052b1fc16702de0574823563d837e06d2b0dc1e905b61f724bec97d2c3658ee0c6905492fb062c4be4ed185b20b7c8298ed120a125f6b10897d20b9586e7f4905f12fa117c82e497d9cd639a4b0d897d033558e620a91d69c9b10448eb440d881a3932b1bce6b1cd23c84033904d005e08cc01b802d081a4162b1ad05506de411a008c01104ed58ce829963185464152b17c36f20a958b61b59054a10301d4840562ba0a24436416904884fb09f440192a900064432b14c6b72c4e003c426562785b20174926562585424152b11d06103d6412ab10c4cb2c3f11ec82d561d85264152b0dc18920a931e604581e09333) (q (ReplayFast.packedGroup 6 0x123443844e9a7ee13a49d14af18b6a14143054a918d060c649dd4a7594ea385c34b8e1c94eb1a2c3488e129463386c71186891c4127b6aff901493b7137453a499d844a032c01d932a92fb007c8eb49579b1215cc52548918c1e4cb444890dc92331a2c9978f40920f241c35e415d8d22057245fc56329ed211ea3a9477146215946be483f8b7214fa276c53b09d9200e02a95f68ff357d420a47f1a202431c0b790128f9308ac8ec479586a61bbc2e74787866621ba3c1c00f0cb11dce2af90888d432e8c5b88b5b078a4d3a328c6510d42080c17e83eb07120c92357c427084a3532355cbd9076e3362350c2fd04060f9a34fc1e704391946101887300f6077477a85b1266518b60868115159906d60da81bb03fa168229eceef21b513b602a93810881134e20a8446899b009c01594591d521102253c3511d7112065488481021e045c4e84481946a04345c944718d16524a227c4d11d7910fe33f8fdc87973a04a3f43ad84da54a21c3c04d01310dfe20a844a82a309b43a181511d760d621bac9bf22150dcea918bfa86e3377c6ff436d9c060db433586651c010db67018e0b0c4e380ca6943678cce47121abc19124a10c361cc952485f71c4c9f394cb133a224c0b48fd485ef13d435e42f3908a1f7c7a3862c85cf16e4a0842df8cfe09849af42d78a46558215fc67f06421b4215dd53706b10ade215862a856710d48fc412f86720e1c097835682fb1cac0be879d10fd09f60838ea284ef097c4ac426b8d0a0b4a11fc5b30c1508ce1de83b515750886014801f027907d60fa810f022a2a520facaf1021a2e5a0e2ccaf076e2eba0d7c0a3177d06a62e08dd2834b32cc5d941739bba526c6f9416daad605b483f81791fe905b60b9816d1fd5066e33f86850a1d057632d860f0fe105567d6900482a310c421c853d2a51040e9a083e681f710fc02881e081cf106c2369496818b0f34199814f0ace08fa055c3c1238502a636f91f481470edc65f40a1840617a2037c26b02760d62030c02d236210b4ae1402f8d0a22fa007c6f90dd60de2006c6832b31001e4ed89ed07920f344f7400586c206a493995be8007000c8279651000a414a001c00305ce0ada002c00305b6415c16b905105ba419416c904f2c5a471a001c00300c2001405080e72c3e03ec823806109a613440034005800a000c05480fb208e028406280b300c23fa403780e5089e41748259065099a00340b79061209e4154b208ff720ad001600180a901f6411c05080c500c23fa41ae8005035e413a002c0a100c23fa4006905d01ca412c9c68004801b1334267906120ca19544384007857e4192001c0fb208e01847f4965501f6411c2768003209e001c05080c500c23fa402c924b005e00dc01a800f20b1001e03a938d20a1000e07d904700c23fa4b2a80a1018a02ac829800d07da000c3ba87610609000e05080c500c23fa403381030006001a006c00d01f6411c05184ed000d040e07d84ed208d001e05080c5016a01847f48059250a492c98d80071e66190a051c0fb208e028406280611fd201d403980a320a241248f593ca8157003407d9047014203140308fe92096079c9e5905506ba0fe4055807500e658aa055c0fb208e028482581e7018a02d40308fe900b2492c01b964a801b03ec82380a1018a01847f4905703e6412c0b780ab2ca6028406280611fd2016407d904720ae07cc08187dd0eda003405a815120b205548278361100618fc2f24155801a03ec823905703e601847f480590142031408187dd0eda054482c8155005e00d4007d04d04660284057800f081200b20aac00d01f6411c82b81f300c23fa402c80a1018a040c007806f038a492a0a8c0611fd200dc05080c500c23fa4007806f038a019a081d057209601847f480732092000c07d9047001e01bc0b7963d19a1003607d904720ae07cc05080c500c23fa4007835d0206413c0aa807500ee0034828905b0476057482c921d209a412c0b7815124de3c820aec0a100c23fa40ae905301ca115482e415d82aa01cc824800d06ba03ec82380611fd2003c037904b07e658f49de415586ba03ec82381f3014203140308fe900b21f7494287af258609dc07d904703e602840308fe9001e01bc82e80e52096414c1bf83f3209258f4988410381f6411c82b81f301420314030925b1fd103ee007806f02be58ec007806f02ca057c4be816706ba028406280b500c23fa47358e6901f64174072904b0336414c1b7836d06e60da4827905729120b640f4863f04f903ee82f806108be3fa2050c0a101f61394b1140fb81f64174030966b1fd1028607d905d00c23fa4050845520b10286204844701f6417405081550566413cb2f84e709be419482d86b900ee589a07dc0a102aa0acc82782d900c23fa4b2f806f09b2040c831960501860bdc82880fb210218fc22d81f481f7040c26c806f2c0a030c17e80fa8207088423d905b20ca1364037815d01f6398c82886710566413c11580a102aa0b64007907b0f821f2497b92470f0e0aec34f86b30a1e124c2408591034a040a0aec47b20b601dc26c80a102aa0acc82782d92cbe01bc110908102ba1e52110c63f0c89057605081550566413c16c80611fd2597c02c800f00de1de4401800706ba0d84925815d208d03ee82b81e92095028616f904702aa01847f4806f2cb2) (ReplayFast.packedGroup 6 0x357e38993e6890f121c6af4e198e16531a701c1e726211ac633d86b08473009c11c447f892a11fa4edc0e513b537ce0c887fe9afb16e4a5f4c3d873257b24afc67d12bd2f5e190942497ab0704ac84b958e462e525e9c67f20192f2e2d68e789787139c39c91fb0d5a005218ac0df06292ee633f954c862719fc18944899f9e1222267c4cf29512eb638693e4901315fc4044239803608e25d1c71324152e56384923e970b22fca744623867e188a5b8c4092aad08de029823696b7063c9284011a5864c6c0088c3c968707dc3a38f10952704dc093862093a7274c105821715b1274e9cc8a148a2710ac2b595d887eb0fd428948f98e723dfa47bc5171cf5203618084eb0d81004e009930a8f6b1ed48d447bd8b8e3e323d5c67f130106ae1e18d4c82971a0421994f11f921bdc30f95c31d0a4cf2009c01317722e8c0a5855f0ac22f5440689d2829706ac5e98bd702962f540098bb91746171c389876882972f5c5d181ab17a6004c5dc85c702962e1427a85f7106e46fca3487bc829720344e98ba311f22eb428d814b071a23dc5a1414b974620344e988f9175a146c0098bb917ae1c4c2e381ab17a6052c38e85cf0b0e13e43d58f8d08da0f0400a854c82972e8c0098bb917ae1c4c2e3814b03562f4c5e586a722dd20365d18bd700262ee42e381ab101a2f4a47cc8f924522d0a47cc5af17462f5c38980131772171c0a581ab17a60d740a788f70a2a168c7248e0321d923de5d1814f00262ee45eb85c70e9a0f345ad46a1829e05f22a6c7030b72479a181c14f15250bae97d90888357564c9448ba300262ee40d58bad05d6171c5eb42eb802619fc4188bd5087e2e540df8ba307da0bac5dc41ab974606ac0098bb90b820c0c2fb84eb057d0c0e5d1801317720f0441b91bf269e2f5a175c5170e1a15ac394940110ee21d443f85d3103e1f2c29891ff0a9a56342fb804103ce05a408c80d70f220baa0d5c0130aba2ee20a5cba30d42274c0a58bd32616004c5dc856106062f5a0a5cba30d42004c2f0814b0b0e14842d681ab09ca17a20d5c0130bc207f4a2b414b80262ee427c86b313a615842f0859117ae23dc47c84e50bd202c40f1820103fa02f48f2912321ca43f48d082150416052c0d586930d2a4a52549c3cd0666563a350cbc317a6004c5d185e117722f5c2ae876917aa20345b886a111261f2c9f0956d172a2a4c29092e68d432f5c00986a1177120360098bb909f20e84406889328d224dc5e5480d80262ee42ae880c9787004c5d18bb917ae2f0c6f98bd50abe35f26f9c0131772488c38f872f07422d0c2a9858116e22e54a0593e111252f0e0098ba317721bac6f98b950aaa484420d84271f922f0a70bd08927c221fa6f9c6ed00262f5c5dc855d1be62a4c9738b5b17aa2c441e083c5079a2dc4a5c8b429be735f45ea8997259935f60098bb921121dac43f86870f9619fc2fb84eb0d910c0e74c82bf0d0e13aca18401397462f5c6be801317aa0c0c2df8df31f96498439795b716862dc42a98583172a3a5c4e94df390e20c0a6bec01317aa0c0c38e88709a9b0ccc78148c98b6e232247dc57f1ccd004e0098bd68bbb1a144c043119d8e1c9a009c013287e0c421d4c5b70c150c4618185bf11f6387c4448877078220a45ad83c516e210041d485dd0622177c6a645dd860616fc2ee8d4d9746485c5d64863820e5292274c47b03790c0e6a6801317a62f5c6be84e90aa6218c5ea8f3110fa1d94360830126f22dc418189d31746100c1c48df31685384e14493929be703145ad4d7d8026385c431d30b174637cc0098bd317ae1c4c43191bf1afa1d2c1e094909be7004c5e98e031a9a37cc5eb4e038cc61ef26f9c6bd1afb1a443ded261179513063de877a88d71a44388890686072e8c2608e0316e24d145eb87131c2635340098bd3120e1a445e5830317aa160c38e8eae8607004c5e98bd70982380c5b893451a9a1c4c70989070d222f2c34a869302ce23dc47c8df3111221f42eb87990eca1b041819285001a4bd45e185631afa15fc5ca8edb084e3c842354d7d9afa1812709c0131c26385ea1f8bd49c27160c7dd4e0397ae1c4c6be8d4d00262f4c30285530b062f54336934b10fa1d941ce801324c62f4a260cd4d00262f4c2608bd51be621f43b2937916e20e2ca1f92629be72f5c389801317a6158c9a54d7d9afa2dc46e9c39d121d36262b7945e9afb16dc1de8a929a9b35345c284eb0b6a181a6a6c01309e62f4a274c4e90c0933462b394d080272d6c1da801316e132ce2be88f48027004ca358bd48027004c274c5b72511004e9448bd709d255445e186050cd6154c798887d0f3219fc27495511e762f0c41284eb170a1094970846b172a004cada4b93821e49d4298499b8b6655ba412c5b51ce113a64128505170a266c5ca842309d22f545eb8e511745266e38188250a0a19fc4cd85df040651f400a8442933719fc41285031fba17aa412c67f0d9213a45ea85bf0d0e266c30585531049266e34384e917aa16cc5ca8ba30ab22f542df88258ed62f5a274c67f0b7e2e8c5c985ff0afa2e5427486c917ae1a1c4128813260248045e1841b220d2096389899a89d32e8c5c9857d172a145c2ff85530b7e2f2c38b9227104220942e987a309d24fdc9808bc289d32f2c2ff867f0d0e191c2748bc28c8f183c32f86469727)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c683412f825e0eec975cbc9176a003c5cf412f9a3a341c0078d3082071c1419c812f0fde0df4310815b020506ee07a81ba8f07146c39087830ba21be42a54fe18ba23f82098c2d72aea051c098862108125582973c3b71589233e33588ce9fcf0efc590400f8a2e171c2af87210a961be4007837d07820524ae6454b8e121c8432c86870a961fa47f352e18b8e527a96ec3b714012c6e58d926387760ed45ae4c75876e32ea58dcc75076e2dca547c3bb174904a6094802c919f19b466288cf24c50bbe1de8b1a851b0f7414682ef07f5105620a8a8ea59b159c2ac8a32951f2a3c1db8abea4e70edc66447838ba2146c1bc837d078205243a64381a5462b521a0c7210a2a1bec1c081490a9d0bbe39082ef05e21e0a0acc34102b1233e391836d0cda49cc3adc721119e0ce4b02875b070a0a245fe5273a4e62f12963c721162249d434383c10f054b161dd83b516ad4a069408c6ea583091c48952bd878a470a40ec81d15a94a8e1de83bf16d94a5669583971a614a061db8b6c882b0ee41df8b568207040c20a9560825f099409752758b8e157c3b55273876e3312937cbc1162f0efc58b526387722c6a92fcb0b077e2ed292dc3bd162d495607a813e9e033c0435e524b873a2322404c39d10111e3e0b4878ea493097c4894ee38cfa3b8a91fd60d1edd489609c960d1ede491290bc0970b7a0772905c14f2b1d47ee099886681f703ec04b9512a3eb1a2c8a5492b8b6a3d62464cef5119224aa83fd07f1111077e2de81dea09f04cc82751eb8a8a41842928523296547a6187924881f716ec2a085470a4603ea103c2dd040e479e10a924e901b20347b840619d0a01828ecce3d1795222e155888b054d471e87c81daa38357d426942d78dee0b5a8dcd2f3058e0aa24bfc1fb23523cec25c8efc8ee707ec0ed459f8b7623ec096857f0c0a167c0ed476792fe1d9c3b946cf90ae1b3a8d4d5a91e75469615883011e3d2c0e3438b02a21b199c88651a182560a528cdc6d7056d236e342884e8a2710ac28986d30daa236c3155195a7de4b728c5c41b26ba17ea2cec5732219077e04b949703be11b42ce41198f4a1e4408c5179848e0c328b7c685012e0b428a5c7652bb61afa891c67f2c0d0e5618c8395080544369f792eaa1f746548c5859321f5441e33e91e8a1fb10b441f50ed826a54e2871d34b0cda469286dd54102bd430e30a95ce8d43159c350509384da1a0ca9e5081a5023c0a83fc5bf125541868308358a0df04e473686fb2b8505360a681f7038d418e8318358a0d305bc0b48e28a0cb156c8ff50638df6491282dc1392b853ad62d68eb48cc3198482d50618df615124c0c6831301417e12f8e6ca0bb159c10486a0a0b71c2c344831085d7157c1754913812e09aa3fac8190cb6244a1fbc7f507ed244e3078912a0b31d9c29850578272570c37d8354a0ab16ac30347898c1e18ac3c490dc9d1b19fc74650538d121af2828c60f0cb618aa2d4c5210b51413e1ce8f14a09b28c48c3504b89e213e464350498d0210cc2dc91b88d1b1a3427786bca08f16ec2a3500f8d123d467a886bca01b043c2984b15a30e45e4338914a8eb700a4912875b12b12c1e5838af90ba22c52802c0450b6a06f27fbd38d05993876a0a8e070cd238725c0cb9108462e0261bc6070b0910f6220843d0d02403a3f6c70d186d0f6e8d8854483df07bc1ed83af0fda4a8c0d64eef8e721bf4294c5291ddd3fd62db81da9ddf149c016453d9dde14f4834849b21c53b2e3858eca9fd74a3c5414a5da78e0eec52e4a9787720edc54b4fe98af6158c5234fd59bee37042e38e0c815b0d8405682db00221f627e7cbd52aba3dfa7d7c55929f5359e6a484271acd0d0e05880bf0a210ad615a834315913eb6a018df89ea312543394e35a36a47049ad4c359ea238d4a234c29a446162a4f5c14f151127860fa89bb022e27524efc9df185227ac2ac89e09853156c2b98c3493bf277c60f856718510f861f0915a9eff00cc067817500cd29d60728510946329d45184f6f8df6148c29294b31cd93d9e37786f90cb13d8e04b8685274d3d1e32f860f0c993c96ae886f71c813b4627a86c0810f021c96392e880330064a1a479384c60c747928793062a0b4a57ad31924aa2bd40868b9a969f19ac68a42b586860ad2596c36d22d52ac6129826100590d0e5588b2d15bd08f611e832905120d0a596c3cd15392c7658e8ed113852c76086810f169d28ee58e8669165926f64de95e1021e04345cc49bd947626f408b89d69e670f24790c3c516613c46a858b609e1319aca6c4ab1878a0f0c5584ee5a12640448614adb84162b6a771c5050da13b6e10b820915793b467688ab7022a26b2768c117021a27ca763cd2d076a331275ed38d05952b2e17282e1225d29761df8aca93a7274c6908b0f0412297275dca5f142e08444dd4eb99bf64b045964eafaa36585a754cc6f077a2afa74bc6ef0dce1bd437d95789cf74b141db83bf1589090637c86ef0dea1bec120938d2b7a196273cc1b50b4d39c62e394049cd70f349a74e69973e0edc64f4e639cc62d441dc8a889cc70efc1db8ab89cbf0edc6514bb1876e2ec261bc70f0e1230da417c703105d3946a64871b18c5388628d94191e1137d66ef8df49ab313e42798d588247048c098802c9123196c4484e1b8aae4f8207fc2e501fd) (ReplayFast.packedGroup 6 0x2f5c5e980df0a1a0254311d38d2755152e2b1857b0eb50f7658f8abf079a470a034c00d00d1052605e83ea82630e541db8bc480d301a4335866d1b82365c7638319072a2f1493b8e5914d101a6034866b0ac615bc6bf40698cd619fc0078d4100d230841ee8bc3026101a6335800f0a963714628831d236a21dc2e983351ade188c0a4924900d1188e31189590fdd152e3358d410cfe152c4f28ab117860c748da887710fe174c70d83351b452ac633f8bc31a0d27960078c2d13ca0c7460991bc8a9719ac6a08d9112b219fc00787ed063a1ca443b887f0ba62ac470d83350a96368e68e8ee319cd2ac668383bb156136460078c2d063a4224609c87710fe174c70d8335187e3b8c6094d41962652bc1ca8148978738d4343960694f71bd4354497d92fa01b20a4cdc507ba1fbc93b814892b31c1412f83992c3209041a94635884635aa311c66b0cda3834a5793628a97503c71a4445a9563002217c6210cb10dde218952686d70244aaf42d7885e57ca145c28928ca186c2049422846f0abc1b582a880c310ccaf9400f846e003c97080610e4625641a5861b285a0b5cab1868708621114145920304d21ab405e8553110a384c3368b5d17b64af45b9434b8cda0d2a11bc66d046d0a2e38096050c3650b416b95610516480c31a8bc32ace02f43118029003e11143a180c307b60bc49ec8df32c2102ae2dd86812092571409380aa851b149412b42378cca08dc97083b7199909a647d9406801f19b403092e1001e08dc97d400f8cda4b84030800f046e0a342b983b704d23332146d2e1046e003c6d48da3263a36142b391c307823d5c67e83c5192908de0068060801f003c1dd92e10cca29c469a838f121d056629485a0801f4b840309605285a559c05e84e701861ab4178800f25ba50b4390828909ce186cb02838f02b20a9c1bb961104ae062c20495f30c6a143c11b400f80c250b417886870c364b848db800f1b2236a493a8d84801f0a240078a4714be29ec28b85c70a95003e144838f06ee58440c5828d22a23434691800f1a814bee4ac834b8cca2f32134c70b0e5221dc2e981151f820d2c20d82470d0618ea12bc26904ae00b251ec339026654421a5c72910ee174c3ef934306950a2e30d87212c0a18dca32873b087210c41458a3ca5ef13c408143ad82520eb2975c1232ae902aea7887012c0a18d437b86f10dd602aa970c061259b5544963c67b0f2525661338958a50315bc57550a3a9e2112a108d5a10412084452d404f809e0b3a7e4c3c107f2503c8e14ee7ac0a18ec31b84391d0110de33d93fd086e3b9cb028fc8a037406c851817522153f260168e81085e3f22903c31d0d5219fc39c86d127d6481a936d2cd2bbe35fa91dd2c5250141561dc8ad49f670efc55f4fad877a2bea664c3b5199101863328060919f33241da8d3080c319ac03088cf281a09dc5e04e7987762f4270bc3bb1741375e2d58744919f01ac4674d8d9f5a375a5a7c5210b5a39e407a85a6862f581418b949501852c4e74c868723860f04ac944e181621382588c3bd157128f638191b12a59255e20d91fe8ff716843a086fc8ecf53046c643df8e7e1b42094c13b02510f1e204942086fb16e429191b1024610d42a343798bd207f42d34341a19a05bc80c42378e86182a098c66b19ed040e38485c3240902ae11b854480c3233c03583410156040c55881310ac60182098c66b16d90186467806b068202ac08187ef00c20df434391c3078a19ac5ab410385121c841bc40ab8682233c035806102062ac405585530ab204c43fd40ab919e01ac03080ab06fb0f7c28184e524da1b22055c8cf068201ac08187ef01560f1a1a0c8cf00d60eec3b38563119e01ac1dd876706fa01841448721244221d44ab83410d0e3d9c1ef8fb30a0641545a74341a44221d440f91bf0ece1c248e1942907822d3c1a085ab08f616824abc5bf0ed61a1c27283de82630e3c144872102b25814098475b8cd6290a1efc2890e4248ec7b386590dc6134a1c2c9570ab2159c51e406994da366c5c98b1e80c30a24390872300c22c4c2c6943d07be01a41bcc339070a0de2034d43d156201a458843df8fde1d6c1ef4b1380c20a241c781030fde2ac49638b118cd62ed2558c66b173d1fee3358b908fdf19ac5e44783877a2a22055c68701550f7e1c2837480c30a2403083bb287a0df41ef80690ecf19ac68343df8cd63472034d22110ea207c8df87091622357c2e383c10d0e3d9c03443dd8cd6366a0a4c66b14d901a6aee81490aa101861dd837d0cd61c8c3fd88cf078e0f041c782890e42056403496051a3a341c67b87830b8e4d3c38182d71a2a224c39c85ad0f96188ca028ce700c20c74153848715610186096806086fb19ac698412f8aea19ac9ff4069919e01a4035c3891d1d01a62b78069025e0e14335837c80d301ac034866b0ece2842035c069077604bc1c2806a86fb2f245da8e17173d04be03482890e4204bc19c837986f20df4a9f81ff26fe5352097c66b25d501ae2b7899926d6488443f87cb076a405c9708b5080d30a2439088cf2c0a0e3c0ac83c7025e0f7c1ee83272c2201ac03480c30c422c4a097c66b025d0f1e1c782890e4258143f783771ece139c0ad86a501860f1c0359610825f040c1c78289025d040e1c782890e420564b028102a5eb0edc63447679a3a)) (q (ReplayFast.packedGroup 6 0x324c1da8cfa81ff2b9463983b915b1031613b800d039e0a0c06280ff110d0a0e523926d050653d2062c0690fda1c9443a91bf018a261c3928877108a3d7479494e516860ed466f40c580d21fb439288750fc621dc2e980c5083a3ca419a8dbe883b36945068c24839f073c13b87ed04be003403494f920be4894b06906f0566154c20d872710ea46fc20e8ed5130f3b1c7578b13072e332220ec0690fda1c9c43a87e3001a107406289871d5e299c6df8cc31a9a312a062cd75144e355464280c5182d107666983b51a71073e13b87ed001a01a43a98b51039e57244c642838e460e144ef945129d5073e12f8c55039e0a0c20e4b5195ca285469e8c731a16031460241cf839e15ec2b1925313e92b961de83b5158529162bd85631489073e8d985b3001a1d4c13b87ed04be01a40e7906108363d744c38ae4839f01a413b87ed0e4a21dc422800d020e2d440e74ae595ca33aa4c3c069084a13cc4c34b51a36600343a9827729ca2b946788b5117ed2b961de83b51569073e03487ed0e4a21d43f188770fc221140e791b28db319fcada41cf8db2073cab946d996320ef469541cf80d21b6450a8ceb29ce2b642798425094a073c0be46d9877a2b944dc8b2b15fe3cdc1e486d91e050a1e143830f05490c6e342808f0635221e342825f1e2a201419d84c1110e0254216c2d3085a0b42260d16f122610b618782bc883b1a1440286f513090ace37d834d0565022624981bf012e41f401d84c1011103fe3428eed085a03fa0d3ce1f23ea21f207fc277001a1c8c12f834500d22e142c5912d228e08940d39193083a010c1ac824d043e1ee487592a901fe0f8c8c141a78e462e142c5825f04ee003420d87ed18d6069c00d802904fe0aea638c427084a287220ec0430e0a0d1419e8241069a05848a690b921d601d411380eb00b609343dc874f083a107ca4546218b722b4423d84bc850710b43428eed0b72097c13b87231e4e1c141f1828320c204ec3108c71107e1bb49184c718b72163423d801515a212f2216c25f271a0a5c10942838d0a3bb412f8f2704ee003420d842d086a00b415d82830a7631ae03481610fda069c2bd856314863b5452241a787c601a4875914723060d847578f5d034d315633f831d2bde1a92609c70500de52325f8c58b22d52d0e213842518f5282e2b18a0a946f3444a8b83c9076a2f8a28fc51f00861472506cb43146d0ace6be82b292931c3c6818c6b141a25245e1c3330f0e2f0628f851c85670cec09482b32a6d2d46387872510fa1d9443b8853239e184491e868b299e571c1e68f009687324c6c18b1f879a353258bc14f2b723c0a589ceaf2529077e20d81de8ea71d4c7544b0d9a0e14c467b4abf877a2c023a9c3b520a9185e3458d5e8a3b1f8c0a78f0306ca089417286430f821d4c30b851d0ebd2ac63458e3484e3004c5b7946717a1097609c906f2b8609c412e4a8fa562004a538c161043e149492241c98392128a523cfaf1b0a15cc5234a5b808a3b324f2c1071d69266e59e856b166d25669a983bf2791233e5478d0c903b4e5c6c647ef876e0eec6384793876e0eec6374767800e457216fc09105bd1d6e951881c8d4b3fdc15446a3803a094cac246659b6a053c52d454b96ce0ed45a844318ade1d9a1eec3bf17a10dae5db83bf16190d5667883c3191509561b5826504aa0d521b5c35306b604d4a9b4355a1da54dc1aa422f816602c405a83eb241d02ae26a8b4280d301a41b5872306da02ac00796050cda199462a86832182424cae991e107321be430e841b14e23a8c2bd91b5020e04a443b822f1b3d0dae03480ab001e0d2e33f961904be0c748d682d305520a9c1cc92f2815701a4335866501560d2c5e095510cd619949638bc081571994336866b06d601a400783dd1c023154708870f086202ac6b8854b0d06098ca78863b1dce106c11c8de908ea1ca41dd88771a6a1f84a5892da8a97158c6e440ab886602aa218c0690cca19b47f383dd80d20f74332866b2aa210c21eec06907b9013e02782cc86d701a4335866d0cca0dac7008bcd1b3e1a0c13195d30ade18ec306841b001e3154197870f1b3e23f428b8dc887bb19fc3c986650cd62c5a1b5c67f0cca19ac03483dd0a962f0418e826312260dac169454baaa21994335806908630edc66043dd80d24b1c332866b24dd0c5e7d3953484bb09748d8430d8c360182034c00d00d10986133830c826310c419d8128825f2d141db8bf080d301a4336866b1d8e01a4336866b198a01a4336866b026101a600680690e0604bc2d9867f0cd6003c3919605062e0f8c757831d0d961b4434385090eae1a8c129826123621a942a5881b074a470c04e8c510fde1aa41df83dc8d4b58142bf92eb0812051a351c0690b66003c1f1867f063a1b2c3ab87230d461a923abce8d2c321d5c00a46a584560b4a351c67f063a1b4428486cb0d463b8c2cf8447003e561218bc0690b6619fc3819605087e0c8474c82bf0e8a1a8c28493eb062e0054439929f03f618144cd92f30fee154c5898de4825f0034097422b874a4bcc157412f845619ac097800f1d5e448c34391c3119d08ae39180690eb60afc11587ab0de6067ca03422b9d1e3a643528293057e1a8c190806907da19fc12982a104c20af416780df01320c5c41783e507b2112411592e5100d1d6e74c86a3057e) (q (ReplayFast.packedGroup 6 0xc7433f82d32b6a4bcc04e42ef8a0a3d7a139c17d002e0d2a108c67f04be0c7416985b32b6a0f8c00a87570eb105f6391817d074a084400b9449254a4c8c13180690e4a21f43d189590c2a3b2c34486610562192418082cb04e652da0bec21104c60bba037cf2702fa18e437c806e85df3c7434194f1218218ec21c83ac8423005ca2480690e4a21f43d18211099a0bbc58c83bf00251336391801704220e94a2480690e4a21f43d18877108a4a94786824712b23864139844b003e222a108c0170e465124034872510fa1e8c43b884504221624266858d224e274c7a094e50836137c310883e8b1331346248c4b023a30b2266d44900d21c9443e87a310ee21142668f4129ca106c26f85890c42051a26fcc1909be3052266cc5318b2183c86e8c5c8423097c7938161002e1c8ca2480690e4a21f43d184cd0b1a449c87589d3042213be4a693ad25b23472108c21109de137c6918adb142d13be5098ad704161992108c21109be3aec10b814f1b6d133612f8017289201a43928877108a16cc27784cd0c3a184c7a046218a46112a30ec0691e4e058487585b329ce12240a78a6f1eaa184e20d85d98896104c29f44efa89201a4392887d0f4613bc177c2ef0a2734a4696811d1a0d0bbea24872510fa1e8c7d682ef023a496a277cd2b076a330a266c5b304be3c9c0b08017289201a4392887d0f4621dc42284cd1e82539420d9061020e16242778ce119da047467444ef8e4a21dc42294e509de144c55f45898b66097c830813b0e060c6c342806d06121882289cae720ba28a2277c72510ee21147a0841b29ca21f43d18ab109be37345398703029e1a8476c820915c61a1431044df8d12191a266c5b3289201a43928877108a2b946998f551e8e106c675844d09be19140de4489876a328a243c57f2495107e2b5851284831c3472842338dce0902011c02304650fc64c3825dac1a09721e5c505220d0d962d78486847300a411c43638e7a424216bc61d05ad0b862918d7c84970b644ce415381e2054a124c71b06c507c60f885d884670074266423181aa586a116c46111a508a6170823082ff4f5c244414bac12052a0a8cf1d02a105f678e83ca823b1c5c86141118c223d0478694e52bc6106c12380ef16f1019610f91c6802f1c0c00b82330e4616241d2806922d616347cc86a8802f003400b80690b121cac119863f00ca48ec084c3bb286e21dc429884510ea01a43088f411e1a539471c824b0836091c1a380ef10de2fdc5038ce1127e2f02032c0690e564a6c08480652475042694d80690e5621d440f87e302122cfc4e78b9f16da1a841f88b16821301a4395887710a621143088f411e1a539420d8247129603be8b794df292d01960838875103e21dc42988450a5606fc3088f411e1a38e420f841b0086570c28a875f045203bc08e878d0e9e016c2a788e4802f00342c4801300d21cac43a87e310ee21141198723074a18fc1dd94371a72539c6958a15180a255420f832f06ca01940838349022218bc116801680cb0cbc0e382e504e61cac43f879d10fa1d9443b87df26c205f40bf8247049207a402f80650ef20a9427792b8802f01a439588750fc650dca738a15180a25544a981c706ca042400b82e523dd107e20f86130c5508ce2c4823313571c8c1d2806917e1253656a89b5042e2c2a461caa5042e26aa460c8c1150627141058b6a91830ef49648a8c8a3f2a0c54a8ab1153108ce2c48723074a18fc034800d254a147c119872b10ee211443e800d129a19fc7cc95b48a3f1cac43b884510ea0eec1df9437159e23044618ad5153a26bcad386111e1a0cbc28f8e8a929b4be43ad94e514ba1a148fa92ce92972e1c5b18b3515622e2a4a4d2810ad6157c5744589872a073e06281cf0732097c61e8e270a3b15bc4c64283a4a62c444ef41cf818a0e64034800d04be30f471380ff131a1d4c0c0d5c90daa4fca089c9ef077a0ed44d6410b8fa204e47b794c2818b0314a1e82770506097c00680c50c7e01a4391872510ee21d42e9881f129216244f28181039e34746838a11180225344a58b0d1a5633dc637814f241a041c089810b0666345428e85b1238e43120e7c181018a18fc0068277129201a4141872510ee214c42288751416073c7a08f0d1c721844196804318ce2fe450489431785073e03482830e4a21dc79481ce941701a413b82830e4a21dc7948cf28303279431f80c5001a09dc4a4806905061c9443a881f076a060464889fb17d6327c28b814f0a9d06061da806905061c9443f87cb0f3a21d443b8845141628347a0832d191e27cc5f18217029e17ec22a8180865b18441964a0d876a01a465c81cf13fe144c748821723163212505c3b5108a328c4fa8c8d193a3d0410b93ef083617ec9ae8c7c93cb18fc062800d04ee252403482830e4a21dc3a98f291319252639182330272163407d423380d20a0c3928875103e21dc42988450ea603fc7a08f0d1c72184420d80430466277c50589ef144e483450689e51291289e5ef83b9153927be4d783b913dd2836392887f0f3a21d443b814f0d4205fc105805917862aca505cad3077231b24efd25318d108ce1de83b5157a2a6c55c89ad241a3b6c11989e50d41261eb06952e865b145c196949c910f15ec505441d8d0218da062c25f18aa0312141c70d0e1e50dc1da8be4839f) (ReplayFast.packedGroup 6 0x3a021d2c6150f0d0c8e33f80b306463a5c166435f901a244a188c2b3261e2cca13ec68b299e48f4a19908b0d7907d64f081f51471093e27984a484572a3c9ad8bda84270ccc5a5411d81360052062d4e519bd022627c8d60802f005c044862f023a30944f48c3117262aac062826702110316317811d011230c400b8c2513d22e4c55591bd10ee0314629944900d2312c9f78c1700d2097c4898301063a3164188869118b90476044811d0912342a08ec01701121c8c2c5811d142a0ed44ff411d80d20eb2044c24f00d218bc06294490e4a21f43d1887710a6174c04480170d060d2c109811d186609f4617411d84ce04744f3900d021208aa08ec615175a047434b8c6084fb1984a2383010562361a127c0690c5e0314a24872510fa1e8c0448017069651242c495e30427307c611944b184d05f628b870f06bd022604486830c5e099c109870f23c218dc20d86f904fa48ba084cf1d0d0618dc37c824e811318bc0628647042604248da887d0f461c3c00b87230b1601a4af183a50e462cb41a291b510fa01a412f808902fa137c0a783f0874b10ec1d2863523250226896891301120a5c1129146874b10ec8c984231ace04746a84213a36a21f43b2887710a6211400b87230b1601a431780c50c8e084c1d683a48c8f18bc062834a8c5f005c4d54621877a2a8230ed1cf0c223d742a8c247083603ba289c3bb166d0bb6176828e89bf1a141de8b0115fa2bec344914a842736146c086151d961984158830104be084c6c38d450d06403c7a08d7e82fb46d443b870f00d20ef44dd89b7136a3b2c33091cf27de0ac4180824702f90e9651a8a390c2a3b2c33082b10602097c1098d87143a1a0c8078f4114650426a1b801700d21c8c3928877108a174c2c5810917f227745fd900d27ba2a7460083a517f650dc392887d0f46300c08e9551180d042600b872300d2162c08483a5839e0e92084c0170e4650dc034872510ee162c43e87650f46211426f8cf31a124f746838513068a099c1a58d0d021244b2289c723074b0e948b544df802e50dc034872510ea207c43e87a309be2824509851706bf1854835864b06be48b226fc01700d21c8c2c583ad829e0fc41d644cd99f2047467e43f1a1d609fcacd90b9208605d489343ad875a566c668424fa8e654ea084c1091d961984829822701b20c14838824e875b334410f901a860f1c14a8142ef877a0ed454d42b387760ef453f4275a47e416a0d5c9b5077e273a0bec2131361042630a869b04e9005e084817d002e5124034872510fa1e8c0d582b305de0c1c1f88bfb023a0eb460343f1821201a415982ef002e5124392887d0f4605f40d5830707762ce408e8b45075b19ec85143078c2a5124034872510ee0c1ca6d83ad07764f9434b8c0a875b214c4228c2d1e1a539412380ef181d0c1e4298845167e3c347a094e5048e106c0778b3485df04240d58ec0856704240d5801716820eec60141ab82fa005c91f813929b6570a084c17d0b76005ca2480690e4a21dc42288750e061c8c0d582b3075a0e94177867f063a5544084861507e24f94183869714350fc66838f0d29ca091c4898ce082135124034872516de042469442ef8e4601a400b94490e4a05f40d582b3075a21d440f887d0f460bbc19783f120d61454266811d0a36285c68c814f0aa216fc23d950e899b137c68643f1802e5124034872510fa1e8c0be81ab05661c8c1d687ef05dd0eb62dd887d0f4621dc422960d0272097c26691eb07e2106c7a0851285675124034872510ea207c3f18a1529ce342c6998b170a9e154436b93e50e8e34f20d5c17d0b76005ca2480690e4a21d440f87e310fa1d943d18877108a1c0c39183ad05660e940d5867f063a55443108615077618bc5d6869713b20c1e40f87e30e46053c2a78b170a360c1ca81861c8c5f2e7c31792c11e1918be5cf94e516f518861dd93688c3b16340328cd0835706ac3918069002e51243928877108a21f43d1876510ea1f8c40f817d075a0acc30e83bb0c2a21f43d1811d151e2eb230ec4df119d184e76591a50cc1137e30a872510fa1e8ca6641ab8e4601a400b94490e4a21dc422887d0f461d9443a87e3103e05f41d682b303560eec4e841ab89be005c391806928921c9443b884510fa1e8c3b288750fc6207c0be83ad056606ac1dd8b5889bf1c8c034801728921c9443b884510fa1e8c3b288750fc6207c0be83ad1c2e0aceb06923f0272417c12f84cd2b863c541f8841b05663d0426f8613023a331453483c3162d184e6e08d510d123bfa26fca651b7a06ac66043ad82fa1c8c1d6937b099b16ec91f8139042252d21d6c17d002e5124034872526f621d43f1887d0f32005c034960d247e04e482f825f2b863c541f8841b05660eb47aa8d692a3a38121d6cdc714de06ac66542ef96ce2dbc08e8b7284e72c0c366422b955a2a8c08e8aa882fb005c391817d0cfe0c74139826305a60d2c1154273802e5124034872510ee21143918273074a0bbc2c6910b13a613bc46086111e82106c1d683bf11862a721d6ce8b0a2a150c10f83bf0776433c567814f135d0bbe139817d063a19fc00b944900d21c9443b8845075a55c49538b3f16822ce430894e5175a0bbc59a43ad8e4605f413983a5002e5124034872510ea1f8c95283ad048e473c3c98b57173e2db40d589ce875b)))) (q (q (ReplayFast.packedGroup 6 0x52c1be92c70341052e062811102960df4aa8800d0e1e01a43938875237e08ac30982708297052c38780c500d21c9c43b85d3056e0df41a48a5d077a0cd45444349877a2a1a15bc0c50222052c1be95510e1e01a439388770ba6252c15b8ab117520cd45cd42b7974a0cd45cb41c98392184c006835f176d07265dd8ba5172e145c9b741a1877a147a0a5c0c50222052c00b8337251d052e1be81110e1e03140348017029606842c4835f25f106860d084332c121c8c0969407235e0b8414641a18e1e01a41da926316aa412c1a4414b86fa044406280690342052c1de870f0e4e21d48df8a8d1512502c54c41a1822219ec1be80c500d206841de870f0e4e21dc4148a8d15122a147ee88d715150686aa88111818a005c03481c902220eec0d08b9f0ab22e420d0c70f0e4e21dc429884502ce184476a91d11c72106c02182470702156415b8b7b01de06821c0c563171904460e480c500d2005c0b3811106fa4b5c387872710ee214c3088f5d239e38e402181a18e1e1c9c43b85d310ea0ef496988b703422a22088c1112475068628b84210a6206843af411183921c3c06280690e4e21dc1dd8853108a0442175c41b1daa0baa109c12d04250df61dd80c486bf13e41a4c3f52b110bae2b185751b6507260e4928f01890726062801700d21c3c3938877076a04b414a884507764b14a728b4c818b03140e4848906be005c38780690e4e21dc7d18399099909ce3458efe84c314c420d8107087218e20e4c2731a0e072467b80690e1e156439288770ba614c408382610b32005a139c70f00d21c9c43b885310fa3b540e482eb09421a1413995e3069233f2139c41b04e50d268fa8d008393098417580c5002e15fc09985b30a82151c8fd870f0836148c28a813300d21c9c76a8877129e2b5468a81c9086a0df412c82ba839320a43f08ce708ea07248e442618c5e0314034870f0e4e21dc42283810c220d241308f4516c909ce342831d12be141413942618e1e098439343498ba61c3c1a48b670a622d92317c2eb002e031431746498c2218aca15875e8c5f01a4387872710ee21142d9857f07023b54a72841b14ba14fc34286f32b6913362e9826d1ef60d6c20d81070a6a2632175c0c505060bac24480c50e1e01a41af826d234e1c9443b85d3099a3a8c37c898d12ae18e2266d1a70e4a21dc2e981070a62263221cc6f91d450d7e00b8151826601be0a88f1d04da01bc7519559087254da175c0690e1e469c317872510ee21141758d0727ba33ca175c0c50c5e01a4244870f234e133439288770ba6192468e8b0d039a0d7c17546498e4a21d443b832d131918be2448621802e1876099859987323c52266c72710ea21dc5678ad5065a2b32244c0c5254e4a1a1afc5c71a610d2619783bf10de4f4c969426190ee211412ec3491e19084e2db81e101220a5447d857f1e9e411a062c25d002e1c3c034872710ee031419b84891f4655441af82610b6e0784aa883371f4602043f0870f0d060a5413182131a1a3384211824e8427174c28b91ff267e1834109886e86bf1c3c393887d0eca21dc2e987df020e04ac298922f16ce343420d842326c23384123835e89130cdc387872710fa1e8c6799551001a133219bcef511f604b42bf9047087243048d840c58e1e01a439388771052211412e8017066e0314244829509433e8c31044898e1e1c9c43b88530ba621140838b0d0a6218447a08f0d0856154467040c580d2005c12e870f0e4e21dc4228829066e214c67b8fa30c3a031219bc5b711f604b42bf88670a2a07840ed9047033a106c7a08d152392166467385bf096a182212ec25d289e1c3c034872510ee174c19b8cf51a0a0cd46728531020e0a5219bc33700d21c3c12e944f0e4a21fc3e588750fc621f43b281bf002e059c250862f2aa2025c9b686db0a2e47c44a38d0d0d1a13e424486bc8c5f005c19b82610c5d1226360868f0bf60354244462f8e1e0974a2780690e4a005c0b3887d0eca21fc3e58337094218bc97a8b668c5f1c3c3928875103e21f43d188770ba60cd40be800d19d112860df8cf3128a250caa884a119f917261308016866f01a4387825d289e172419b872510ee18862e9862119ee341c19a8ce68c4321140c080c48b9301a4387944f0e4a21dc67a8d051a3a145c308878718d90cde034944f0e4a21dc429861d012e33dc683851726d909768d3825c84d3148419b923284bb005c096870f04ba09a42e4955119ca348c871868b1a4d17262dd955908663ad47b142698c42347212ec5bb0e06005c03487230b92554412e84330d024ea413445c9802e04b414a870f00d21c9443f87cb0c42341c6988e7119cd0976387872510fe1f2c43e876510ee1f840df816704ba2504670893f19da128634684f90ed21af436085fb0b9218ba12ec5bb025a1c3c39184f103c2020425284a1083611d4134825d1d6a2da428a8d191d1619bc871462f8d1e4a42310c70f00d21c9443b88450b7604b43918611239e3b54a728247083609a48378eb50a2a148c7458f6316c5137e3108bf882170ef455140178c92137c0858017077a18ba324c887002d191e2b18a1e8c5f158c4d94589877a4f42085c723002e154c2c4810b170918b64e4856b1399162680b84df8af6005a109c32f042512262fd920503d64a321f8d3150c5a28221d6c137024e) (q (ReplayFast.packedGroup 6 0x297c2798a22881729e43348a6a87eb20fcb0491b087ab13c427c8a28856f50f415b43d3a1d2437c24d906c86fb35946bb8da72a0a37ea1afd193231a1184818433780aa1102196c4c7277104fe014801f027d0c8e920850e8627136453a414985fa0522188c4db0c090bbe17786691b86378c2e88e0e85df37446f885d11c450b463458906856f0adc2bb855d14910ade53085651b71092e112824b1b950ace3408984835312cc4c24173835205ca141ca61029e3112130c427242109663448b2482e736dc6fe85d102e506a6a4d81a902e508d606092fe8143080c05080c107d5084e59483b919a901be7bd853b00dd073e2bd85631485072642288531e8251e4a6b41518e1a1c245d4410b8e1a4fea017c9131e3e3dc40178235243a06cc9c740c582160314ab98017802e05448d0837c82a3042c0628c1702a2317400b80691862072419b82d11849072608580c51862305c0a89413002e01a462582b7042630920c0c3b70025054608580c518621c340348c430abe1c9443f8151184a386c62e4151821603146188c43002e04b40a88295182d054638680690abe1c9443f87cb280a171c62e412b86460264189410b839e05440958181018a01a426f81c902161c341af41c9a86e07241308bfa839f05442e4818082a3031418881510256031403482b30e4e0a5443b81070ba6073a0a8c12b018a01a43f6872710ee174c0a841cf839e0eec59c8531166d073e5fc853117f505460a883bb16722cd419a8b3682a32fe45fd833517ed04ae0c0812b018a005c19b815083932fe42ac8bfa830307240c080c5002e468417741c9818a072460083b517d507260c081c9018a005c03481cf04b21c34085943684b31c9c76a8877108a0a0c19683bd08562a7a0e7c181002e01a40e7861122f247420c0c069018a07240c0844506220acc12c43cb88562cd2159d43707764a6a141cbf719fe2fe20c0c445030215bc2898bf883031cac0c08877181a09b642294e48393005c30e8017018a04ac10983108257072414180c5002e0acc136812b05dd0ace0e48283018a005c034862105660cb42b583ca85670acc1e5cbff077a30f4552432d97f20ef461e8aa085671cac43a887705660f2c1e983bd154e2a8c386832c87a73004a1b832d17f50f2e04b936f11ee1b5412c8c2c85672fe46108c1f077a1c3412c8aa083930f541fa8283018a01a41e582b307764a6c0e442b388162fea0e4c3d305660eecaa881c888172ccc5fc83bf0a2e4dbc54e43f5802e031414183d5086616e40a8812d292e3dc4aac8eb527a90f561ea80c50aea0f2a1eac283018a01a4395887710a6211422286111e823c3420d824701de0c42141c0c505de0df42e4828287a70f2c4cd856b07762fe21e5cbff07762cf21bec0c506fa2ccc1db8bde82a3054418842ef85de289a0e7c1cf28910a0e1e580c500d20a0c1e983bd154a2a7c553841f15410f4e5ff8bf71802107c5fc42838c420a0a1e5c017187a0a0a1c0cbe317d22fac20f8be085070a0c062837d87760ed45984283818a01a45fb8c0117fe2feca1b855f084a3d7207fc58522750316062828301fd0d7e2ac8261a0ce0982141c017187a0a0c062937a85d7466c29942bb89ea0bdcb05927f0d8253f416e81eb25210a0e062870f002e01a46858283052a041c096872720b233ea141c0c51a160a0c690801700d233ac15d833719f634f4168c5592af63cc215dc0c519d6342c1418d210e1e005c0348d2b042633ec15bc55923290a0e06282831a7225544a981bf0e1e005c0b380690abe1c9443e887f0eca1f2c15b8ceb012e23dc67d9389002d0adeb0584f524fe0bdc0f586c10b8a0b749484283818a005c68582832aa2167c6958cfb29e60adc67580970a0a0f2c14a8af1005e102c40142b78e1e01a48ca4283818a1c3c00b80691a42157c392828319d6025c9c488f719f50a0e06280691a4225544a981bf002e059c69e870f0abe1c9443f87cb10ea46fc2e3934f1abe4fd42fc83d507a653f427b928c83bf3c1c8fb810703bd01f603e807905a109b6136868506b20a0c37c9454850709b478e835905761be495d42598e4e21dc42988450457184476a85511e1905f667e8ced1b1234620a5c3b718c904ce9b28b6882231a0c38088f8818b005c0888283029603142a9822b187a1472062c017018a0444141814b026646841de83b5131a156455c413382fa154c387806902661f9c20d8ed50aa6491429286fb0de61bb43f3870520c60964206856312e905f62a980690e4605f46c9822b826610cc3f3417d8e1e05f4218861123a2091c76a841b0e4e21dc42980ef077a25220bec5530e1e04cc17587e68297005c06281110506052c61e815100d20ed40e7822b077a05f20a5c11105061c3c06280690e4e21dc4228017056e052c1af83bd076a2adc2ac8ae119fe2bea15bc2830222031400b814b077a18744a44283856e0444034814b05061c3c1be426184da09820bec70f0e4e21d440f887d0f462ae40be8ac0850701a43a9870f0e4e21d443b898d065a0a0a1bec72710ee174c136898d0506098613091fe86bf04ccaba86fb0de61bb42d9857f1826151a15bc6210221052e00b8c3d02230df40a58111018a005c13882b7069315bc1c042b7866e0ef42b18a8884e315d42b18b9c8457158c64641a181da1f220a5c111018a) (ReplayFast.packedGroup 6 0xcb62c5835e863f0c7c53c42b7877a2aba141c25502520c7c9788c5b029e373a094ca7702524bbc53542559baa29f40a78c62825329dc53c868b14f90066010839907360e5400c82a3054204a412a8e6d04ea5834025954484ab4bcc90f858f04aa18f490a843b018a0d4a12ac58f243e06fc1f192f3008e2d6c03680b5065a0a0c21d835306b60954896912722ae1cd483e42838e0a474a094c39500420e6c1cc8019054204a414183590b1a1bec2a085430b72012c1bd428382520f8c0238b5b00da02c41be92790b1a0adc27092330842122c2fa828288430f8c1ad812b230504a61f1921f0b1e055488a918309de0d6c094437d81ea02c40db92551fba1634270884123b212bc5e5437188be10847f9435b8cda19ac763401980420e6c1cc858d003104a63348eb880330e54010839907360d6c00c839507c600841cd835b018a122c18585b91eb100661b888510032568c15b849b081205840948fee86e3142c1af435b80420e6c1ca83990e0a487c2c7848908ee474c90f858f09360f8c0aa8313204e4454176817521510d4e1be83d523190d3e76e86450d910cde5e58a5685db04fc19b416d8d4e03141f1816c82ab0ad451b815505d90cf619e83cd0792319219ecbe1078a2fda19dd3af098909562c7921f230505b6245837082ab043c00341218b16182a037cefb0a52168a010c25f00420484382806f14f60d4a037c12100de008405bc5b7016d01be4028021187a048401085b700de376c12a406f867a05840909603004216dc1ca806f06b6099c5b88b850b16126c0b6829f098101be00f833d02c20cec37c960300420e5409c834f081251fc5c2858b1116126c73984c100de0552260c3e322a21d9c1f1916b22ba122c75782650cce3344603449b87c6001c05c9182888b1abc26f437381824e6a090c021072a048412a8ddb002e16f42d887d106e626844c18967131651844b6412182422014b0c823306950dce39b922306e6161a090c121004200ac222424d849a4c746ce444584be13021b9c6ef116504862228021072a0f8c1b98015082600ac402825f187a0482222c4090042415c1ca83e30a16005cb018d930b0a122c1be917a82431bbc2c48120881734fc1da8cd8878741dc8bf849b22ed0dce03f841104a90d9665f8d270786311a132c265194d0a1e00f802b00fe3bbc9dc426586e60f34a918c68849b36a46d08da481bb11a47fd87248043201437c95d3100a1bbc911802080df0a647b340218042201437a892b04be01bc18e867f279901be0108f15020e01bc12f8e27072a0f8c21d82ed018a0f5406e836d14621a9c8cb40dd900a0cec37786f50df63c5412f826502ce1c141a2863f049a0374894424da79a09341b284f6849b1d0c05980c1050e066c0c8860a81bb0c3c06e82bd20ea452401d8227049a1ee43bf92a90ede41ec49691430532408a1b2c045055d04ae062848a80432014095839500de099419d802104be389c78a810707c60bb4062836486e30db482643658b0a364c2f0837123010bb6757848b146e0bb433584270a6a20643df879710fe1c94369862a825701bc12f8e27100a0cec1ca83e304ca0314095848b0876142c1b283d587aa102c6cc4365a2e2359475c911085db122c2b78a3684cb09947704121855e0bb415540218aa20d9401081208817108c2138d6c87ab10942138d4e86eb0ef469f42838bc236e41b8828321ad02e605c840a863f317c0a78dd080df01bc28980e3016a0e54a6e92f3065a02cc0708705100a097c37d86ef09ed070e3388e1c80df0e541f1806f0386097c78a8795043e0c7c5c2915c863f05540034313a2e6409c22d9182838701bc40286ef185104c639c8dd6817319b43358a6880df0e5403780b914e2055408940b9817201ba092ca19076a280a05cc3950afa3c5410f83e3018a122c4f68112816f1914438860680df0e5403780af0172144c09881251de202ec05b85e7038627b47ca890b124a248c49e41c3914a0ee444c41319de201e403d8fa1000e070c44c406f872a031440286ef00de04c42e783748263161c037c8050dea097c37d86ef0b120c7c19d8f15025201bc09890fd0626173c37d90fd0a160f52189ce3d169d01be78a8805067604a437a825f0df61bbc2c4831f072a0f8c29d831308222d3c2f0806f14ae001c8be917508aa40a2037cf1500de20141ca833d02c210445a785e10a3d0c4e40286f504be1bec3778589063e0c4c1574375a43e0f8c8ae951506e904c637c86fb0262111228fc3e31f2a27b428f81730cd23aba2c4c7050a264bcc07080b309ed0f560148161056e16340aa90fd07a91566881911b0d72444a2a8c3650b5e554c0164533a7063792298d4450b45147e80f910f02de434a1b8cddf06e237d42e08dd48a3b51243934513903601b4023835a89ef55e416544df8c6a365a196c73d0e721cec00a95cb06591336866915b06c244e21bdc0192a890cae200844902924c920f2c1e503ce0cac96a837a898f14ec8fe44a18b2640ea22fcee502ea42121afc45f06be118c22b845d205d10362068ffc8913142c21d835e88bf0d7c22f845908a2410222fd03508be4642222c53f0e86176a21cd11f21de40d2218c20312fd0d7e1af843108a611548214431a07a116c8cf4421a0223ff2206d0e908aa437a1eac5e107aa295c8ce43d587aa))) (q (ReplayFast.packedGroup 6 0x7f420d85db06a61bdc37886f90c3e047c08241fd8e120bbc12686910d1647dc6f34105820a39540ea842c82fb1c8ca8f4081851e0d34040817d03b200640fe899900d200640ec8b950e4e21f458d8765049e044c18a827326f5093e0348b950e4e21d48df887d0eca1a0c0ec801926ee533c3458301059a0ac461a8eff04ee0ccc6a941fd82220a3a0bed55b11f615fc292817d0e6502060ec8019056e02020bed2372b5207f430440818d0618ec1478069003207641a681110d0616dc20d9459085a02045ca872710ee174c414817d0fc2093c14143538d0618e430f8e81012210b2196c5b71ca905f60be83bb06590d36aa8828e86230c44305428385060edc1a5c3b516c50c5618a94fe8667320c7f08d5a862b158c18a4329877e2ad218acd0d1a123d9467043138ac615ec525428f83b20a3a152c38f22d5076618c81d8851715d46dd428180260edc66b42558e420a2a122c281048908069c682a483b3499400b41498716100a097c2012465044e2bd8646802f0c5400c806903b2044c00b955104aa55f40978149076e2f845f48bf5210e516a0a4c14906510956aa88312829315d459e411383b20c5400c806902920d2c088812f001a09541db811317d90ca659a8329167908161588eca83b30c5400c80690e1e05243418017069a0814aa8872710ee1f840068a9125fa076415880810692106c19983531d96093c5c183b719050d4e009824f076e3212199c70f0e4e21d48df833306a60edc5ed93171e1d0d4e6668caf1976336c34b94bc8667004c1db8cd2840b0d3418a801707da1a0c0a4870f003201a40068a910d624bf415880810e4e21dc4298333040a18e430683531d96571c33c835908ea37aa1a9c0131b1e0edc7458c930a3232b2102c00d00d2106c43b85d30fc20d6c102433380d21c3c3938877001a00648db8353076e0ccc009435b9d960d6425184a508ea13d46ec435983a221d48df887d0eca258c6b98d631a9215ac13e42059b1e093c1028d4a86a7336c6438caf25ee32ea137c26f06ed0ade15b8fa282930d2c18a85b70e021a0c1a68017091e1d1400a814906a30c6404d434d82220c52196cbaf170e2e5c19680128697554418a43498b7618e41d6958086672e5c5d78b5d179a14641d2432da8ba218c7834329a5362d243928ec528b50c7e1df83b71535095659e8b45166a2d0400982551675038607082d2862b0a3c34192fd1522003418c8a5a86270c6400686830e02110c098848f0d4e0472183c27d00250bbe35e90e31ab213e48fb8d4685db15d495b42b787760d22063c0c712590a3e00c9292850731ec8ff8c7c84ef338ca148ce084eb15bc8fb42678ae64652108c71b0421084e45582bb1439044e5f38be10226084c5f742558c2a095212fccbb190e331420f8c9484ab1a2423a84f5266108ce646910d18f9084e23a8f22842320449064205a3ee357200cc277003106f6410854e83774e1c0ee408989e602220aacf831f3504fe282858482571af4092c4eb0391044ea908be880431c3c8ca401980420064a31834a804300841cd839502560064092839507c600841cc870504be0c7433f82d3042204fc979898d0ea6044c18584270ae2245421d95fd22e504fe382830711f2005418593eb05461b42092c01900420e6c1ca80c50916055412f831d0cfe586416982b1024a0ed41de8bf3198e33745638715012e022c97786870d9d04961ca8021073603141cc8125091630246a18c77027e34920b6d4fd0b961daa09fc3332416343a084c3652c26585200cc02107360e54062840b0032099c084839507c600841cd80c5091606ec3538a31027e05b43319186827f031409f41bb801a00620b6c0c5077a2c8a09fc13f18ed055669d83b519a904fe1dc8adc827305bc86c401980420e6c1ca801902d904d68e3837082530304147412189b256b200cc01900420e641cd8129026a16dc97981e10b6e2d6c09c8120826b008409482a105460e649798135027e3c6209ac39500420e6c1cc801902520a8c15080c525e6011c5ad806d01625374ab3927905a60c6c3a193bf0c16131c0aa81bd037614f409a8669063d06ee60d8cef079235e209ac425026905560aa81bb14760a0c7058d2f041215620ddc3c322fe454c8c386b91aed04d61e995d7063d04a600c8021025216dc0dd825f026a50e41ac86ef0df208ccaa2801f01225804a114135837604a409c8135081d06ee0948395002e09d4010839907360f8c24582ec827f08cc1ac4129827e067c094413f82520c4c00c813f0b6604ec0a385450bfe06ea0decd2f189e0f2470741bb80420e6410f834d06a20e6c1ca870523ae136423d802517960f8c24581bb0616081419491e9055104ee29191d68253006409f85b32b5e04fc12f80190b66418409d8021069a0e6410f8f2706260e6c1ca870506be154c29c847b07c6122c5a780150c9e0ca4b02842f05521c1c09481bd04aa2c54109412988f60d7c2a982b10582344c09482559c3a28ec1778255050719a41ba42559bc6370c7108d6c8253103412a82830252355c0a782b71811055605c83c3145504fe0aa843b027e0c54259825f004610b209fc155087604fc00c885b04be1a140118359085a0144aa24313872a03120aac39500420e6c1cc83e302aa0bb62c58b85062504fe010839907360bb4196813f23ad) (q (ReplayFast.packedGroup 6 0x613480010516000400580fb1715002e0fe82690002002c08e814d02a21cac43f87cb10fa1d9443b87e107da028c93f960b1da2391417b83b709aa07ac16e80d51272493a051c1fd04d20004005811d014605320a8c3b719b50536395887f0f9621f43b283ed120a240c5df8bdb02a249fcb058ed105ee276426a8206801707f4134800107da0a0c00580fb876e322a005c72b10fe1f2c43e8765023a06fc0be8da912de25c46ca8c2b24fe582c76882f705760cbc26a814d0649000607d8575001604740df83ed1c3e21dc3f0887d0eca21fc3e580fb02b221d48df870927f200043f184f90d7a56240dd832f076e47c448d81c683770edc5f0400b823a06fc1f68e1f10ee1f8443e876510fe1f2c07d815910ea46fc38493f900022cd45a68e6b16f5000693f960b1da23914a2d82f70b86173406a82dd060a493c3eb80010016491c40584831c5d05660fe8159170e0edc64341599c3e03ec43e8799037503ee0ac826903b209c408e86270aa603ec2bd812d2ba90766134821305de07f4134821318ea07649c5421384d207f470f8875237e21f43b283ed177623ac476830683b3387c43e876510ee214c384935082b3076418c81fd04d239640ac416d90fe1f2c43e876510ee1f8472282ba82b305b40ac85790ad60edc4f9416d87da056470f887f0f9621d43f1887d0eca21dc3f08709023a06fc313816d076e097c1c0832f23e2084c63d89f1267608ca109d10d1da2391417b927f2c160a04109415982b20bba0ecc1fd04d20fb46e9870904ce07642bc862c83b3095438482671c3e21dc18f8e1f10ea46fc38493f910fe1f2c43e876510ee1f8408e81bf221a3b440ec8e4504de49fcb0588e105030b742e691e684cf099c5bf426986320ca40fe811d0b6e10041e08235064616fc101888907d602cc17a850f0752154c3f685eb0e4a148443b884505be091c165828104d210442d3428183a63ad420d8f4105010ca618c84011ba60ca20c2c1852456076a194c1fd0782047419185bf11120e141be872b10ee3ca41db8c98864708d479d91a906450c7e7948b7885ff162c1d441fd83fa04742dd8327295e10fc33f87ab2a9200549a083eb0ee60afc928830885bf2114786828083fb0b7c4ad81fc85bf189c21d811d064210042f682df295e256c0df822f00da0afc74c830905fe1aa476b8f1b1f7a3984214886083fb08bc190867f2a69047600c92930cd6006408e833306ed047600c831f1c3e21f40fe868523ea39ec1948e1f10ee211418f8f0d048e07f4342885310fa0c845eb87a705621a1c6f7846d1e8a0ee408e882e87730efc9594329863e387c43e81fd0d0a47d419492e715290ca634283210f4e1a1c74c431f80324a220e3c6950aea13e470f8875237e1c249fc887f0f9621f43cc87690bf617343a380d50fba071c3d78e0308d107f600c81fc84eb109c13a41fd83fa0c7c19441fd863e07f21d2c3bd1fd50c7e335831f077e0e64123929b07490c7e3358399048e0ee418f870f07490ee60348a7f0e1e0e6412383a58e4e21dc42284250c610e6600c92930043005c1cd8399003200841d292b70af20eb61478244874b01a400c872b251221dc30888450c9a07f4194c3b706510e6e00c841487330e7418c82af054e011475e437b8c221a2c466437795320ee45b0432585ba499a141cbbf1736107c5c54277944a108c51940219ba600841c483191c620c941578319008a01b4165801d0eb909b619395ba804300641368377002e0084141866d178909b633580219ba6005c01094ad06321c9c43a87e304da0efc4da8aa715f60cbc840426d80324a5a010c02107320efc2d987ed0e4e21dc43a884504ee1fb43938875237e21f43b28377073209b41f6837a84db0efca708ae70e4e21dc1368b268733006494d872710ee211400994e503f900866e98019002e10541cd83b7077e0c7c1cc92b500422ad21cdc01903fa09142ce92b286fb27645cd859d171509de2a9827706fa3c321ccd2b50ae60a3a1bec3470c910dee1df83b706664edc95588bb04f90dde193867f17a6374c97986a486eb1a8cade406f8b6201ba1b0c43307e909a62d6826880230d8400843658a4643f211ec01904790d6e38d8b1685930b248dc40ab85d202aa1acc7390ff50d4e38987bc869b06fc58e401185ca00421a4c1dd03c203d46d8425584aa2e1a199c3bf062b0edc56442ef876e32020acce1f10ee0564175c3b7191d05664228158851f0efc95f4283876e3eca0cecde11df905460df8903120a0fb40b3873302a206745d487271c56157c43e887f17661d943e5843f05762f6a13bc9b90ace2bfa137ce1f10fa1d9417b91c516aa0f3459e4103a97a4f6c0814267971e099c4e642559776107c5cb424f8d163d42122c9a90772270a0feca8507722d320ecc89d1136275415d89cc837715d4278842508c905f620f91950e1e311a0acc42b05d504462ba9404820b57d420b407f80f601fc2d24017802e095403e4081a106056203ec28f03b2005caa880810b761a9c3418981022201f4082848f0de21bd400a83490a7609bc04d934103760b0412241058b761a0c4c08111091e00549a0877307cd02060ec872301020a3caa88019020a487c0888b1b049e2662082c1d901020a3caa88017003201a4341811102fa1cac43b887d00fa174c3b28b1b1332) (ReplayFast.packedGroup 6 0x62c442402da26a44e4228913a804700b409d8023007a18242728882827700b401491d6810b115c89f402d810a44d401e913b005a008c22884592272404c0238019028a16cc09d853e810b00f489d819f00ab0ce489c403d804600f4042913500aa14ec204840f2aee16d4340817c823f047c809403d81ca008c0168f3d1e7e0e1c342803d15a244e201ec02301ca00b41c385b509d600f429d84e8807b13ac01180e5005a0e1c2da84e9007a0134204843d29b500f601180e5005a0e1c2da8f3d1e7e20ca016c03d004616dc305802d226a09e401ec02d226a057c01e907303a643c402681bf0046039479e8f3f06ae44ec26c806d0306431c0ad86a90a1d056e07885ed1e7a3cfc25684b9226e17f489e85930a9213440f8402d833e00b20a1c2c715a100b601185b701ca050c809802d0c15050e89c811f88c244fa01ec023007a44d408f803d033e44d208fc85f1e7500f601e80c9220100f601e913b010b03946f9815e807b106c01185b71e7a3cfc2a9803d218e1164809811f030629c40ad853e807b00f40df81430efa02142498499277e44da0a1c1bf004617b401887810d3e440208fc0f3008e060c0a140f7855a44d2011c0e501ee37cc8098023226a047c22a9138823f008c89a81b901ed03fe249885681ef06a489d8d931f76211a016c1912431008e02a81a91e7a3cfc2078023005a536c30d80f70e3a364c07f402d80322572011d60508120394011811f0ffe404c89f844709b2118489c4023835201542078409005a0aec01141a9835244e413d833fa2760ce622e913e84f714ec89a81a904f344e40728df30443115480941ff8d8e44c20d4c1a903df039442b41a99e7e07bc0d48f3d1e7e20fc37686fb2c7107be29d913503730d5c0afc2ad202500c6018910082b3114c89f403182ce0394018901302b2431c0b4815e82b3059c88e815882bf1ffc84b41598062404c0b380e502b2057a0d6c0e502bf565c9d0913d212e039490c9135008243c40e092f320e6032422f847b226d0566018901302ce03943ff403182ce017c0ba87f1212e03cc018816102be056413d406f89260e62018c05f02f644ec260913d02ea425c3f880cf02ce01bc83981ad067203cc22191350062115423d913923ae447489b822121e206fc22f41ad80be05d484b82790fe1050e00c814280df017c2608175212e1fc4067805902ce131c10f81f921e207fc899804d00f244f40f580f306ba0cfc19c9533027a06fc0379391225e2b2c1d781ad1936164c2089136835b0ebc03981b9075e01cc0d681ef25421752263c6f90dde131a269c14f1539131e79e8f3f02ce436c3f844c1a202130480940e581ca44e405a913f08a64dc489a42ad88b644fa072c0e301ca0ab2262c18710d513060b387f102ea4e9484b44bb9d663ac43a240e78c22025c73b84eb01cd0d46930946b29221a9c1a844b384c6005a257c71d0b1512ae38086830936098cae290c10e8a12ec21644a98aae3f0a252c31925250d9624d836483cb07941d544a3812e1a0c86082630859126e37895d2891f497491c4489999e0edc244448b902e55a2244c019179d120e389868b283d11de067884888eb122c0598eae88d7159491344658b8e3e246af40838efa020a22fc4070932113c3e78084888714ec283440d82ce0ccca6d844b0c8a00a40b0840c886b2eec32d8bb48867156c2aa89cc885f21cc03c8650885316442f0442180d247121b3d2c704d30c641318268846719749a686910d7a0d9c1199426883b186c20e8016882f01a496f440b80d251ea1fac1e103ba03d4acf43eb8e864c9a1f3ca932b850e161c2881d1b890f4e8ed835e85f715542e3851705f50f4623d864529b612f21e7c3e300290f0e8e0844686cb1c041b243b980d21c9a1c2c81d0a650e0625484aa86fb298c4f183c9141d0c26269963906110d9634091cc8677423c805816b217d0cce226844b016a599203ec07d086657120adc6ed02b50ca61c4890e864b003c8e2432383ea2bd43488480863f1c349d8430989ca181a183c5c315ed0bde1108f6a85eb170c90d8f0684d3244c00b412384d24c345af40618246187c03042d78e222592091c2d702464122146c3651e4a0a34ae842ef8b8e0b7e2fb895126590b4634887548577102412b428b8cc611aa0acc72102b10a0e8e5952a81cf2464073933085034f3c7e2426f8676142a134c3b5076e2dd2133c4f308d5097e16c880a84ab08841704233879e0f44ac3415b8dee1becaa1412fa23a04bc0ad4213884e2de2103c5711f81080621287b51e8d04de1b29527086a04dc2a341fd8a2e155c9f941d9952e2d7c1df8ac6838f171c44841bb8ad21c440d1c5c7242105f623d81a282b716b4290853082b34f7c0798bfc82a3109c2128cde82571a2c095414d82b6065a092c201059903ee04b85bd052a03ec0ee40b3818a028e00c80018cd60002049c68b072e0b44092888c811b4a0c1ff4001823a000405187032712025c342808d0166110c0498363029902ce000811d0146025c05983630bb902ce08e80011ee2525c26b8a750a223c7c48980b325310536a8183090017002c0364093826e024a07dc0f50a0d028e08e8001012e16f40ee80a31bc20c6478f40a3823a000404b85bd0d0a0c6497e83fb073a5422046c0970b7a077419095931bc23c7a005c0e30119))))) (q (q (q (ReplayFast.packedGroup 6 0x272c38985b305a216fc302402da02e1c8c059802d13a2004c308811b13aa276420b824704d9046e4ec80130c2201a43848e1f034e3b5443b887d0d0a214c3b2824f138d00b600989d70166046c4e289d90d2e00b208dc9d913ae4f1443e876510ee214c009861100d21c2c8e8824707da227444d86970cea0ac45eb89d50466270a086c4f3202e4984a4889d107820a2a07fc10d10fa1d9407f410d8cda0c7c4e540ff938e19b4009827313b1015636286c30a12015440d82d281ef0da40b040e78d1616f434280e681d3006459c40e5821e043459b40d781be066a064d2f307e9027e25184b28003027c2598000813f39ec25180008133004c041c0691da900065e2800106522c6a000c001163501ee345942e809b013407a81d3027901e603c8fcb138101e64ec835d1dc601e437489c324460f3415192af061501e62da941080b700344e8402d805a270a01fd3f7139d00f62de809703ba0e7418c82431e3d00e628c81de806340ac09c9118805b0f14192402580320bac5c7402382ce211a00dd101003600e483991390046016c02c90c720264bcc0c5833e804700b400d91390be6035c23d913709a207ac03b8023212e00c401281cd109100960129135078e450416e9131003600e483982e3058244ba012c01b02b244e200dc079004a067c89a802d03d611ec89b8023212e00c400d807b007e41cc06484991fc602143bd87770b824b0c08087c500b2431c80984d903f200f203dc47b226e067c89a8023212e00b4268807b20e600fe0728f3d1e7e00fa03dc40709323f8c3e7847c807f475c00f84d9033624c426c819b10ae540c04c401b803611ec89b819f226a101c0168023212e43c42c98bd50f52029c211844e8037008c84b819f226a0104016847b226e00c400d90f101da07042c9803f0235006e03c819f226a00b40f5847b226e008c84b80311e7a3cfc00d85ed010a41cc03d80d5028644c203dc0310046425c23d9137005a07ac0cf9135003617b4042907300f201ec86392350105021624c887a810701e430085ed004a11ec89b802d09a207ac2df80770062404c02c8477037e4d1c2d0852723ad01ee03c801b0c0217b40119097033e44d4020847b0f1e06fc8eb8029082606d200dc0e523ba067c89a847b226e008c84b80311e7a3cfc00d81f92906431c075819720e612dc03d80d503fd01ee011909701d6016c249802508f644dc0cf9135080e00b426881eb00ee00c472e9395248e11f48eb85c10ba20b846ca401b80f6067c89a80830036027c074815f010a41cc3598079004a11ec89b802d09a207ac03b8045246a1404863830f00b6493489840e981aa08341079131064e33d204fc083033e006c575809f01aa086489883271599027e018819f00f204ec012847b226e44d42038023212e010401684d103d601dc0729285272a1e44923811b01d206dc2c880ff08f9021603c8025033e44d423d9137005a13440f580770046425c06481cb093204ec0c1401ba26a11ec89b8023212e00c40728eb50b5206dc8fc801b01d202640d44083833e008c041952b2b85020e04184dd2245020e03c80e51e7e1434a51858480f3067c0429134807f46ec5ea4025833e44d401685bf08f644dc011909701ca0b5407b901309b2475c22680250826030c01f913b03323dac34c852d03f243c4248859329de362a01fc0f7202603948eb801f00da0b5426c8025018611ec89b8f3d1e7e062c01f90f1010607ec839913305b60ba489891410286276a01fc0f7202600b407291d7003e01b40c590c7013e11ec89b819f226a101c0119097006207042c9815317aa200401f844f0f5e124c03c81ee81ef067c07b41998046425c89d852d08f644dc01890c7033203ac97981a9832e41ca016d13d005a217c89a402d805a0216042913a832f126443641839a364e52016c02d2279047e3fe82310fa900e60119097039600e2016c0e50046060c42f84e5088e104c08f965b0059047e4388937023d056e1bc85e0823f056c27284470826007c07280230306217c2c2858d1d6a570c2f18099032e047c839415b90e2139422380e50046060c170802d02b5060e27285ff0a1a111c43885e10b5e2dc40adc9370b0904ee018805b00b22254863818b202501563548044807300e402a913a807344e40668023212e00e4018811f202611ec89b880f1d7d047e08f910101ca48640c590c703ce44e401190970062217c89e847b0be644dc24b887a823f44e40ac91348107008c84b81cb007200c486380eb03ce020c08f8791023614ac09d849310f617b42aa913b0b0a24dc322413ba18e079c01190970062067c89a849910f617b40f7411f8046425c0e580c9006203943bd87b31fc61a7c24985ed10ad020e01190970f8a47cc0414079806217b42ff821d03d644f2016c02d081201e40258441017b0034a6d4079823e44e2016d139226a00b403c822103c602fc89a85ed2272008c84b803101ca11ec2239137003e01dc265849500da44040c580d710f6431c839805b200a06fc34f88490f621edc923878508fe13fc34786b3017a450203cc02d226a44e48808221004611ec03c90c71e72062c0d64079a26a44e489b8495099601dc06b85ed0046425c01880e500b6079c43d907300f240140df869f10921ec43db82d5248e1e14061847f09fe139c3479140807b) (ReplayFast.packedGroup 6 0x108c01640a1801200641cf88c9075901ee00c807a805b47fc409802d237e1ce4502848313ed01ee03d89fb0012028480b407b8042197c4fe4021803204e4004ca030042280433681b710ea46fc43e87650f32008450089f51406281438488a31142158c4ff9433072e09cc346848300f6533c2eb84fb05b61f743c5876d014e06ec8ea847d08ce002403341bb914606dc43e8765004228044ff868d140a21d48df8a030e120e5c4fa8563299e0b6ca1985d7114201ec27d8e090fa61a2c43b88530ce619dc30c937c80434b344fd81bb036e21dc5018021038227fa010ca051406018401089fe8383211418e8ee329ca27c20ddc069140506e600c9016836f281470f8a02805b0cb41474021804206dc4228069005a02cc70f8f0d10fa091c33f81b906420e0c3d3800b04da1a5c03c41b9836e214c01688450e1201a40d5822b1e1a091c308862b0836405c83781b9083e27cc1da8a08837327c41da8a06835700641d6402d805a12cc00c93e8805f0edc4fd402d8032002c1db89fb09460eb2010c0690372006470f887d10ea1d948df81bb0d16102ca2d94330d7a0c042df84eb0042289401781aa804306e40dd80691c3e21f43b28875237e102c384868b0e960fbca1986bd0bde00b42f680b323ea1a1401041bb80324b74005402d80d22844453802c8373006400592dd001601a470f8875237e21f43b2945b0c2e0edc1df89ad0946287a0dbc70900d24c820d8d2611f960f8a02ac67f00aa16cc05495b680ab19fc1a2946b035a3f2c18e91230da2189c21d8c710dfe001c1f181b11f3e01520d8c4dd08de191432983c2835b0c7477141a99e4a005a0cdc4f905dd06663df86dc83071ce424741378b7604da07ec65f040103de07e80f682bf07b4ad9415980022f62040c657047901fe03f8080815f02bc117415384c612ac00b413d801e387a097c3b700c1024e04c8bbd260e024c5dd8367176a01ac0514099a60e024ca358bba8127004c5df868b01262ed43088099119a2dfa04cc099177a2efc0498bb5025e066204cc093176a1c8c03480990d0a069c5df4093801a2edc0499307152248a41588ecb1779024e9838093176a04f45de800d152208145db413d81262ed498380a186322a4413183d681272cf498380a3177a2e740508bbf0e3604bc049837b16fd024e34285b9177e01841e68092814302845ce412f8c4e1acc983843524c22eda050c0250cd207f204ccb7f177a2efc3848425013101f614181da80c3018465e80a100322d541df8abd030609a463640618032057c03088f5073e04f4a37406180c232f4050800d04c601f2030cfcb01420034050806102a60282030c0611975028600c8b5502b2006465a80a1197a0ca4097419981ce4ada050ccb51f9602820cbd051108a219442191bf0d223b7c0ae932d2196567435f412f96aa028c0ac40a1825e00645aa8197073e23d409e80a10b0d065e636818380320eec5aa412f816632f2050c9f9014204ba0afcb5502b30eec63641098e3a3dda030cbe9193a249465b866302b227e44cb8061190232fc084826682b3053c206415380322d541df8abd0b76098c75b414386420c5c15f413d993a1604012839516aa0e84914893724462fa465b86eb027a204c9808335240232d4b078c80827b3274012851727c6185465c412f825e2fa464e814f02ce569409e412f993a2fa40a7816725c632fc64e85bb025e32a42e8806521a104be097813da1920ffc08440a1866227e45f48c9d029e0f0441a8f030fca4cec1df8025157a02848688cbf07c6174465485210362023209dc9bd023a2bb208dc68b08c90436a0b920c8217390400b403f876e00fa07fc3bf001501e61db89fc80b70eec01fc019001500b6384872510ea46fc9fc887710a62114786807b08e250cca67839709fa089c1d385cd1dd10086007872b10ea46fc43e876510ee214c42283ed0c223d047868e39048e00840df803f049e00b4531403f915209f4516402d90fa1d9443b8853049e22d40b6400b801627544ec802d139a00fc4e889cb2876003438989cf2412004a01fc9d90016275401689cd09f2272ca2182ee805b00b402d800b13aa27642be8079139e03fc4e8810b0dda051c20d803e821700b402d857d2426405a07fc71d2b6d01e602d802d0afa002c4ea89d9113e046c14684f3138d00b602d89d9001627544eb802d139e03fc18689d113961a44085801280b7016c4e389d90016275408689d700b6002c07f89d480b7272c4e494ed0956273c213805b298a212a02dc00b13aa12ac4e789c925a2004a01fc6690f11002e4ec800b00b600fc96689ce807f00fc016807913ad016e00589c9138e4b344e7813b13a2272c98093551e8d002e005805b138d002e122813d287619f40a182e710621bcc2f08e8508f24bcc1b1800a8287275caa8802d139d04f62dc92cd0a0a273c01689d70afa182a02dc05b139a4b344e7802d13ae15f447a901680b72764a218493027a273c27889cb001a11944e88697002500fe02d89c9139610cca1d89cd0b0e386c43f803f2442275a01fce1b1126357c343848d13a206ec7ba842709d600fa02dc9c9139610cca1d89cd13aa050c4e784f905be016a0a1c9d52876272479689cc827b271c313813b13a2197c10089ca8277273c01689d70273498480b411b8afa046c24689d08237)) (q (ReplayFast.packedGroup 6 0x1962136c45b08a6395a135ce6105463e5a133ccdd19b21a2c66a4245818a01a4af541398272116c12241398272393c0ba8ea484b7114c7c542579fa23984413824f88aa3ef2122ce2d20d238ca121c4751f0d090697987ff1a2d08f624d832c843b006491d414b803208741dd814a84671fd48ff423197120edc6444051a6260142117c0a3073508a61598016837306e458383071609089e039851c809f0dd402741a9803206a45d0422189f2009210ec34b169906a61db8ca080e301c40d4411f80e2047a10cc07104f902ae03880aa842701c4267421180e21f72107c07125090836038924c840f01c4965420580e2493a100c425042507fe00c9372838b00640e241fd996200645d841f997560edc65541f7803204ca0d2c0190349074628590cc832f10044114183831a50840148c11027b1c0c37f858a81ef063441180f68277063487c410d937a003c09d40f98db61d3201fc0971a2d002601f8008813300640e0407780e2065a03ac54d0282025ca84407180ea00640c1807080eb0eec038c09900e20434034807500ee4d644864075813201a403a807101f2028c0fb813d134501d6086809901f201d4051890d0e1e01c41dc407580ea01de04c8071027a04344ca4075848e03e404c807100ee09b403a407780ee026403880f9021a2644051813d134d04360a9809880ef026403887cd01321c2403b8019120901de1db80990e1224ea03ad3c503a101ce00781fe80e301c40398877003204344298e3903f101ce03992cd126501ce00c83b701321c8c966815880e303e40fe88770132028c3f58071121a2654494807300ea0eca038c099014621dc03b898f0fd601c400c807300ea235448283b311b101c643b87e1076e0814038820080ef214c03b80750cee006448283b7127508161df88bc83fb03e41c4890f01f101c603881fc84031c0425195031236391403041ff80a61caa0fbcf0d10aa38e204cc09903ed07e60c0892e83ef006493e88dd03070ed446c410d92520edc47840f9922e0edc00c88dc80e301dc03880750e72267c07c8e75030639f207cc99f24f61ce404b92710eba0af400a80c12771026604c81f911ea160c2be8395021a16dc064807700ea03e439c899f07ca11cc0c1d38f0305043604c81f911ea0e542c18553021a07f40fb8859001622e4427810f0b563a7447441f791ea0e542c1855303ed07f646f899e83ef1bfc3dd813103ee225c9d988ae83ef045474e83bf118d043604c81f911ea15f41ca88c511c503e63dd80f8813302640fb81f9003223d42a9807303fe081408688ad0a3617049c2882b0fe6489c0fe410d821a01dc03982012356166c4bd420190561fcc1db926103a2247c28d85c108d5043603980770016239c28d85c1270a043441588d50fe60e34235820083ff07fc102c8e9076e24820ffc8f50b020e840ff83b7040d07fe0ff882b0fe6239c10288e2840f07fc41587f3123a247c102c5c10952080649b81d083ff01cc03b8ded235625a204cc989003204bc04c41fda4c207420fcc01903f107de00c81f703f323fc1db893483ef006437f81f710b223e49da41f780321eec37f88f9276d077663483b700322d9a06dc019260501b603680db03b905560aa833a83e34e74169411da67204743ad41ef81461052070d2f301c201b20efcb7d076e31fa0e9c5bd2525073e74f8ea10e89072ea6482411ba906e658385c7037103dea4080f70df90726211820680a310ec220805104d5070600583b7004106a602e95aa81cb28bc0728aa1022a29fa0ced4db06bd04b6169819d059504a6225844d005604a203ec56106a5014e2b1812d00fa014c0d48487209e398a0d4c12d00fa014c0628a3d0ac6167c731412d80320adc03e8053025a154c925412d80a6374c2b792d280fb01f4089c0190e463fe4a26407d803201f42af8083825e024a03ec07d0166006402985530aea024c6d98973077e2be473385250a46095c0d4407d8032014c2a980830716044c17685bb00fa399a089c053003204b41764083803209c41dd91a680a722fc04181c9148a020c45f855300d2072c0d481cf00a6096c1b083130382044c70f8ec504e5073e2a981a90b661c0c2a385410c664ea20e5c083039d07262a9939f04c606a2041ca45117e50f42d980830c2202cc1ae855300d20c4c3848e1f0d1651eca5d887710ea108442288530c9207dc1f782292b8d020ea1e86110e4622fc2a980690b66020ca71872723a221dc43a88450c920d1c00c8158810707240418709062507262a98af1084a044a0e0cfe9259a073a0ddc019012506e62e08b08836f438481b816f224106aea0e810d0b2a08420b5d5830416134a09cd0bd201205ac84640a78cfe4f0a050c3bb012501ee27c855d023500b600980691e19008601081ab13fa04e44f881b7014e280433e8a050e2202842a9802d00c201ec2de81b913ee170c3a4888d11261f2c2fb84eb037627ec0e489fe837727f409c89f1014e10dc50041b9827227c44fe80a7140219f44188008836f28140db89fc827327f45028139036f1a5c4ff4139805a0184278802d00c22814050855308ca27d2053c02d00c228140538a05005a018438884f905a1029e2e389f48143006480b88f5001100b60dc800900f602842a9857d13e60e544fa851700160eb44ff93f313f64b342518a0113e2) (q (ReplayFast.packedGroup 6 0x1409f843a806f040402180c701ba001408f845b23da3c6c38187010dfe14141ea85ed08b600dc2a986b3003e1b8439f80cf010a1b2c34381831dae05bc03388610eea06fc3b083990ffa0a4c8e1807518e229b208fc6ff0e0604fc37f87030b0a047c26893bf1f61047e78581211d9205bc2818509003e3dcc02c86b30dfe05147df9605023e3e7417e80c303f63bac7268fb10b263f3c75281930011051600f873f281d031e02180dd018e3b4c0a281211fad051606e84631fbd031e7ef87010e06116c7dc8aef08763c5c741849302de031a09ec5570509010e06e8101000a1bfc38180431b26001408080dd00861bfc38181398b0a3e4a021c7010e06141421d80431f1503763a086ff0e0604e40808703000a1bfc2c285050e0210ec72783d50aa613ac09e87ed00d2037209ec00f00e63fec23441399cb618146c94101800a015e00f83de800b015c00f82a90e021c0c08080051c9e10249894005800a040472b84531cc10406002813902023ed41368fd0820304e438087030876001402b8f4902021d0439f840915de4c4c2618e7f1e5e18fc1254139845a015c00f82a881bf1c0c380843b0e821cfc06f4101800a007c7bc8e4308c23e0206fcaef02f9015e00280570e021bfc06f836d1fa1037e09c8101003e037c02b813d235a08dc1b78461003e001402c8f811f563b5c0f9821304ae3f9209ec101003e1cfc16641398202007c1574101845a037e06f82931c8d037e02b8e6100d21bfc380801f1c86001472b86bb1c16269406c873f055e040416982cd096246b4729823706de132c7258e2d05b607cc106405781be015c00281390caa3f447f2813d1e6a0a4c7cb413d8d720b74380870308aa3ef421d8aef0926021c743413980ae398206fc057010b007c7c04057803e015c721800508c23de202bc00500ae1adc35d86551fa5015e06f80050e021c0c13684611f6a103c32a843b15de015c7e984931cfe021479740df800a1c043818e570d7609b4727843b15de103c32a84931c4a015c7328e37010b0b7404340058272021400280df029a051425a813c829b115c22d8e5a828b393c2318fb681bf001426c850f01be04f639f801f05a504e60428005003e1c0437f87030e0a0db415782a9051204840cf84d9027a02e4411813902820514489850e828b1cfc984413d89b2007c39f8193073a0474484850e823b1c0437f836d05121c1414a811c820338dc3148e4e810b04040428005003e0abc0a2801f027a39641f14145871e04f2042ce61028a04040428005003e0abc1548289003e3e047d580350e821cfc78d819703d20fcc0b381930446073425d4145800a3cd2090c6ff0e0606342c541019cc23f6407fc4d926e209f2042c0850e821cfc1e840859f56007c7c084011e360fcc38180db0e02477c7de842302a2339a002c79b024204040028e6104fa09ec26c86e30dbe0a4c48880370dc21bfc381870503063b5c03a858f0bda3c6c0b780ff10c101d600f8f811ea60b64068805902ce0e3c1ce91e300ce3c6c7d5876d03ce20541088fdf09a211ec7e3400582021364090801f0e021b8437f845b06da115c0a682930c7e396c71d81831c5a01d41c79555073a38a471980eb000a079c72582fd010a0d0c1f440858082059c2f6942108f6101472987c9010a38fc1618e2480eb04843a087010dc21bfc3818705017204e4253814100ea03d4a86850e8203048438086e10dfe393c7de827d029a3edc0808183073a0514764414d8e021b8c36f86ff06da0a4c32c41018e021b8437f8fbd04fa3edc14981831d9204040a2c0b902de3c2a080c01f1ee63d0c16c827d1f6e01640688167071e55548f18ea51e163e747bf88150eda3ee423d81011f610486090879b1f150486723804388b63e5a00fc7410e7e581400f812105e205340a284e726e20684727826d0ea21b14ad4817d00860b1415540438dfe1c0c00f81a1029a048427393711c9e115c72d858b0e821cfc13686c505e258143a895a902fa051471d9421080a3b7431f86e1053a064c0c18e371c5238b402182c101d61f2471f41a184e20a8c7c781210546139c9b8825b0299051600f8144829b007c135414585320a5c723412182421c0437f873f028a0a8c1a7836d1f2d05160a2801f00d239820a2c1210e821cfc1e8814482431b8c36f81210cb1051600f87010dfe1c0c0a241218e7e007c3a087010dfe1c0c14c82911cca398471b8069024205f40a2c43b07aa393a090c069003e11ec72987010dfe2bbc1608e4f1c7e18a43388e06803f1d0437186df0e7e04841e881a1003e0a5c32c401f838611643a0873f024205f4577847b292e1c1418c9605097a13648f491d700521c0c00f814500be1c0437f8283029a0f8c12141a18386116c39f847b0e8204840be8aef097a475c01486e5292e0b040da82c504e61c0c00f8705028a10141e8863f0caa3d4c25d8ef703423da20e1c73f08f61d04090817d15de12f48eb80290dca525c16081b5058a09cc381801f0e0a051420283d10c7e070c7b08ea51dd6195407687c91e85070e3a0873f024205f4577847b1f621c0437f8fbf05823ef47b0831d0385048638087030876017c18e8121049e11841368fb4849f093c7e842838dfe55fa13ec4632bd109ee7db827988b63f62139c037006a3caa138c2990dc61b7c26c8645260a) (ReplayFast.packedGroup 6 0xe1200fc005003a028c384801f0cfe52bc47c939f004a1ca443a91bf103e010461f8a59174636ca00fc709003a028c00f866d1bee35ac2ba84f11faa481200fc01d0a16028c70f887f0f96007c6fb8d6b1faa044200fc043003a387c18c81bf01460fb40448065273e01fc00f8d6112c201ba00fce1f10fe1f2c43e87650e123bfcac486930d2a04bc00f83b7124d007e93f960b003e07ac102407f916228940b68a5880cb06fc1f68167073a0fec884914f0782035444491c503d61a5410d87db06090076117806900ca00fc2db801d020e345c63c8319080610041e08235111241fc2df85530c0e035c7e4850e803b01a40328e1f10ee1f7c02180a3076e2fac66193612a9e091c6628bd7177202bc9c6801d275500fe0028685007e474c04b921724f64ca4a20842c80cb010c025c0a324e5010e051839507da23bc59f8bc90e1e010c5e2866d00964d2c43e88750eca46fc10c8012809723cc2bd85750ade002c04988091721010e1ca80a3179201a470f8875237e012c049832700862f240208414809700141ca80a317920c9c0348e1f10ea207c021867f167e52bc098800b004a2e8c5cf40438af639640054041800a0c8433f810311f20096012807f03ed00960208085004a059c02588f5011a161c2dd80650172010c61c8dab029e021c279946b1bb9021e04680b90926012c1cf946b03a1010e0d2808d0bc202e4249804b09e2021c02185c7073e51ac28591648087012c04680b9092636b402192cd0a1649841cf81a90cc6459a043c0b909e206940258425010e4984a3581a902ba36ba043c0b90096069404685e1010a171c07e808724c230ea043c041010a00940b3804b11ea02342c385bb00ca506a012c08d0172012c47a85530152021c4cb931f004a35ec1e084f106a60692043ca3f017202345268493009623d42a9926114a203f45278087034902a6046804b11ea14ac2c3804b074202e421180c70d6602a4069c93729b5031e025946b038902a604680b90926142c8af84f109e63772046c04b28d6012c02080850b6e0e7c1ff808d086202a439840b98172010402585bd06a2236a05cc39503bd02b628b819924d1021e9668a4d147e295451084f50236294a042cfcb009501fe1dd81fe8097006403f937300964d9a03fc0190266012e00c804b03f207f403ac329014501be3848e1f10ea46fc9fc887f0f9615d427c87c70ed256242fd86950b9a0354102404b83fa09a402040439b5a4b346d74041803201041db935680832aec1df8b52806f00645e4401f81b208542fd4005803e001402180370dc61b7c02086448087007c01b80050dc61b7c02580418536196200fc01f01be3e2c22b8f96803f00dc00f873f0d96010400286ff0e06010c0c5858a808700dc00287010dc61b7c37f806e808300dc00287010dc61b7c37f8041008601be7ec836d0cb20a6c7c94043806e007caf840418082001437f870323da217c23d85ff0b16065400f84030e7e1d0425e87010dfe1c0c12283d51f15010602180050082015e071897c8087010c01b801f0e7e1b2c02080050e820654302863c8087015c0218041003e100c01b801f0e7e1b2c00280e30e021b8c36f86ff1f2e0db432c84d9023a143a02bc037003e1cfc3658041000a1d0438086ff1f263e5c76183570172073c0b48f04808700140c88f9280830104021404b81be00dc00f873f0d9a1d0438086ff0e060db424f8fe51f023f447de84bd0d721112021c037003e1cfc36686df0e821b8c37386e51fb63df43018fd71f9a1ae40b9847b06b101063a086ff0e0630da01bc037000a1d0439f8041032a063c0218ead0976115c06f8ea48087010401b839d0e06036c0208037000a012c39f801f073a0e3c14d82cd031e06240ca816700861bfc382813d1e263df47678f4d015a3e9441695c12671012e1508004808300dc002801f0e7e0102021c0690096015c02185bf006e1a1c002887900de06547ec406f800a1d04381870501922bd202bc5630509012e01b80050e821cfc025818f00d212ea025c005003e1d04381873f0e0a4bcc15080c900de012c74d80031d260a6c25d8e950cda0b64043404380861c0c01b8005003e1d0438280c91cb20e3c062404b800a1c0c382818f0281010e0218703006e00143a087010e0a044c02b80851fae3f3403a928b1f6e0094049804b01a611044ae802b1d5a01fc08b81b8810b001437f8703032a163a03ac70302261c043828fcd25160094213925e80af1c0c0898037000a2d6c02b819500d23f6202bc7010dfe1c0c382858f1fb204347564043806e001400f87410e7e18140ca8041854257ba01bcf97006e1bfc38180df1f16115c09c4037800a1c0438180371f1e3e5c22995e71f1500de00280371f16012caf240378dfe00dc3808f9706da18fc00280e309ba143c00f87410e7e115c7c9865506ae006c15394d5039e062c02091d702fa3b0c20282c301d61f247ad40378e021bfc38180570a0a3e5c21d8f8b00d20f52002c0370086001407f8056808700dc2a980431c9e05347304037806e021472d4037806e01d4042885f1f6d021601b8005003e47b42ff83de80eb040400280750a0a47b413c4075806e01d427287410dca11ec2ff815a80eb1c04381843b00e900de01b80dd008601d613e827a8087067c08040378e061c0401b86ff0202)))) (q (q (ReplayFast.packedGroup 6 0x40c48a2806304bd00561ca94af001e487c2c78321259a03ac0a08015215a10240284015872a000421380b3077e014a007c06b001e10fc1ca8881064219fc08886d91ba60054921809b10e620940274015802a552427182552a950446a5795931d1e04440898bd325e60c84154823b0eb9044eac98e8f253a0446ac9843f004a003c190867f17ae0b3c15082bf1d32050c25692590a9a237c3fb40dd87920d4a000c00101b90436000826682170004aa341058002072a081c0010d550406000848881ff000409140fd80020762077c00107a903ae00089bc81cf0004a0440e380023292070c001174d030e0008b46816700045cc40a58002337204fc0011ba902560008dfe811f0004644407580023362039c001192d017e0008bdc80a7000457940178002335400c81808003005c000404983660092021c685012e244c7b8831b063a09ba016c5210049005e04f802d0652005a000c1530032000420a402d843a0006059832900e621dc4228019000253949bb400180ea0002015c3e70085003e01f87aa8003052c000802b1cbe00041df80b300e621dc4298611001e211478682471e82106c077802b15720edc000402b800202cc039887710a62114007804900a600ac3088f411e1a106c12380ef062900ae0248001016601cc43b800f00560bcc1db802c80570124059807310ee174c980802b0002003c083805e80a70124059807310ee174c980802b000221140078053020e097402fc3b7192600b40528eb480a70124059807310ee174c980870d005616bc000887d0eca214c422800f0d0a0bcc1db802d045604ac562843f256900b60168ac280930efc000402b80020edc00080b300e621dc0078053020e0bcc12380490d0a0eec0158c690712030a015c02b00a6041c0598001001e01cc43b861105e6009443a870d0a36017a015c001016601cc43b800f011e00ac95540538166003c03988770002023c0158345108a02540008053011e02cc007807310ee00ac1a291f92512184400083451cc6145400080b300e621d4386805f868e1d7a029c0b3001e01cc43b8001011e00ac1a288451e1a4a22015c5b9012e078404b85b9108a1a1408382f3048e10b401593a708363d040164049816601cc43b80010092041c029800f05e6091c02f409588363d04944405f808e017c0c882a4811f02cc03988770ba6009413a800110a621140078c9319321c2411592b480bf1a14070404980be02cc039887d0f32003c024841b00a6119a024c0b300e621dc2e9802504ea0004422800f0d0a023c123804904a63c341db80e31925023e000868501ce025404b808f01d603f431182cc81fb00041a28097252503ae1a284a481cf00041a2868525fa074c34293a7005610b2071c5b92aca0f6a061c3190249029620d8978805b091c489831926e900060008019016601cc43b8845005a091c42980130c22003c7a0841b01de4a4a000c019016601cc43b88450632000448982470059000600c801301660064007806b00021a140d3837681231684012408ba4660092032c35d067a0d5201fc01d0e761ce439e8025007e0c6448982cd00ca05242008403046a378492b93b903b6063c3fb4065807e1cec18c82d30122038401f873b06320b349c683ed08920ec41ec805d05b208940f2840125ca4c941028807057100fe6e9803f053e0a84201403f813a49ac39e87390e760fb41a483f9052606140f2808b012e0b0c22480a5266a4c94972842f08f200fc3599549040e1344239403f814a0fb435684c90409007611e83290632100411a832906321004921806506321004194890f007e374c120801d00fe10fc33f954926921a7401282030fed0076487839f0652007406e85b7007e006418c84011ba63bd4118842504820cac356850f00963cec21880c30bd60be407182c91a2d038e01f82390032374c1d48443121e0e7c194801d01ba02642db8319080206140db8267076e3c2421c4065921e374c2db831908020e7c1948019007e007421d80c907aa11bc0448065025a022c071850f05fd038e2db839f0b160c4206fc10f1202156c3cf40dd998e0edc00c8bc681b3139c04640d79ffe164c816406580ca5422063c66901cd0316012873900d100160028104817300143fc40af800a58e2054c0050611028e0028380811b00141e14089800a39ba043c005050d0216002837e81070014afe4081800a481a03fc0050d5101be002808080d300148e94065800a20ca025c0050e89010e00286fc80830d3455b8115150100f686b911702de40a200fc0190105005e00b82630039005e00e80170946007400f810b0de208a200fc01d00d2107400f803d044e21f43b2824d002e0064020836504421af2020c723266e056201ec01d003e006420e944900d215bc392887710a60314391803d02b20efc5488b2716422cbc1589452807b1074a2480690ade1c9443e8765018a0fb400b836515220ac401e8013077e2cac468806f161d00f62b78c35007a1a2c1ee8258807b1af427c836a803f4b3400ec0b3043a0e540f78043003a028c00f803d273e012c1db8061244221d48df804100ca13e466240658e1248142e38c9e803f010c00e81bf0e46028c1f6801f18a237e44c98d6f0e1e15d42788729240a21dc2e9806502ce52bc706866d02d901962df8d6f14da07246cd858d23b2) (q (ReplayFast.packedGroup 6 0x7402380b10aee00040088391003202c40b38141020e011c00880c1016601448bd805d21aa0094026911307ea05bc81240258032014400880b102ce05040238107018202cc8bd805d21aa45fc1a981bf21ea07b4078815f0f4a4b0c0ab87151f1a16fc02480250886129c37b91710c7244ac3148b9e81830bd404d40b180020064008809d8746002a045c17b02f2423a023c019008e024a028c0611e66541a023c061000201440088391008e3c84599405180020184008804707920e44a834047808e014202ec00107220e8c09d95a50199014600080110746002c04d857107220504028917b216220f402e90e480a30004030801107460504005839100a220f4a6e83732cce055202ec00b021e27ac0724051800200441d181410016026c2b88391214e043c0728a89029e4354020813b02c652042e880ee808f000400883a300160e442db80471e76569486a911302de032481240478002018400ec01107220f8a00dc06107c5004600080110e3e022a008c0010116042400d80110899006e00e829f2032459c22d805122bd004603084c9017e03048a783e1018e02c400d82d900ba0274045804701960844107876d002243340c58187203242847bf9108819707a488440c781aa442200ec001126e3f2c094800100c2006c04e808b018e062c8b38fcb126e160c76e8871089a45a48b283730c82133400e40c7855602c6000808b0e3e0424094409d80021a648b194db22be115c8b3408b813a022c199901881170274045916308b202c204ec0010d32022e04580c7013e02744388f3a813b022c04f809d0163536c8af409d811602c48508019013a07d48b3809f0cc6120204ec001018e022c02392cd126e02744388824818f161c045c045011502c600080b1126e022a058c00100324e0449b844a8117000423d857d008e21c419b9164808f011c884406d9f0a0002023c019008e40640b3817b02ea0d048b190a101e64e8423d911d098a038405f808b2702111a023c0010032032c09090a1008e031c0b380b10afa567c0a080f50b6e01b2058c167018e032c09090a10b0e1ffc05a80b10bd2111c23d80290012040c07040cb8002059c7c2959a818f0004884816722c605c40bb90cd21423d2c10f4073817e02d406084db00e5030e00c81ae801f003ca6d85d8814b00042be823e8137018406d40958e221c4c0d4408f81ea013408180ff097d01d61008b8080e74ab4004406384fe52042a2406191960002029c05300be0184031845b01d64002031d1890b2643da030c46108a6035a02fc05f08c2114c819405fa07e116c8c74053824643ec22a80f880a3034c000404b974a2dcc5ed81131689011649b8000807f536c322915908aa456a00ac0152a32298a00ac5d1002900760d48c410b8e315a00ac5c31481003e00085bb0e5e1bb439b800f0b72067c00a804505420faa007c0010a7e3db441f8019002e0e8c17b800f0e5e1c741e9804507d5005e39b8000801f0004150800e802b0004397871d0339003e24683d2800300540258019002e032c00b801900020edc02f4001802e000404a8329020a003c00c83b70126030c092855d2941005e007807500c2038c05284f9002d0006007801900a203f41db800100c2038c052904b002f043408b40018002026c3428ef9012e014c18c81f0801300b408e400182560d1407e803f002a00741db8061014a01cc00084a3001a049c080869100c6038a000c0150632000472c8008800300041db8073002e023c215803f002a007405280610ada3f042e98839021649fa00bc001076e029401f80c7002d04c621191fe824f018427a808e80df15a4245402bab8600ac093806f1ecd046e08d8818825b108c2b491f681df021c0778024825700640284125812613e40ac411fa02a047c22a80bf0bca456208fd105202a27b40ba9279213903e687f91a30b264662075d0390b2640fa029d38900a5038608f91608097374c02540cda9020092025c01d0096006407e40cb876e0382054c0cd0196426a04ecc7104ed012ea358cb3073e006405485b70192100c1ff809d00960ca42188e14815332cc930839f003202a40a080afa14a02bca6d909e815f114c32290a080430f3401040a9803a02a4057839f24c225dc00c8af509021c44747840307fe0c8c0fa830107821d2c3318868815f02a400e80191ba603aa020c0f90ec500860208020815316cc0548607020e0494b2d86ed0de61bec05741258b6602a4ad84123a08a128480140a9820e16cc42f965b0dda1bcc37d80a8824343340b49108823f45942c990f2823b026c048411b8f42523a08bc55d08c9044e2b083c92816053c124888e8223006473c40e780322dba01fc019007d027e2c584af2445025607380950b82027a081c591246d00962d1802481ff121401240ef8bbe0092059c5b10049026e2d68024810f16ac01240818e72009203dc3bb074900fe01f810280d7007404040698832021a028c051007e0562028c05f01fa03fc00e809300a2005a031c55508c9014e2c6813680a301ec070404f9be615142c28587032a488a01fc00f01fd005600c80fe801f19fc007801d06420afc74c8ee30a12013a007c00f06424b341f6867f295e00242c7921f002a06fc01f8069009603bc21d805103ae0754979877080a30c848aa8e8f07da2f4c83c82a10526) (ReplayFast.packedGroup 6 0x14ec90c801702aa00548be40178bda00c400a8016806300c401e84610be6401a015c065009e0162001c00f009a019400c847b0256023405f8163016a02ec06c8009008e007c2f68129000e170400184f100c200ac2a2804f011e014a015c04d0a7648641b884611f21000e0268065224a439c10b81690266000c29d802a808f003c0328019093e112c09580b8801f03f407b800e803f01b4023801e80df136404640478b66011c3028047033e2174291814680db02940dd80a5025d018e10b83f71d110046031801080d30a6c008406581f20042022c6f5008a04aa02cc05900ca114c22a902a80cb409422d917e80b345c4811846122ed0116034954a804b00940084029876e03ba008c06d008a0044225844d005202fc0b240218146142a00bd18508c240a2008c01104c6004400b86370dd6022a00bc683002300640228059002201bc00b80eb0352048473483bb0cc6109c07488e500ed005e010805900de00440228095003201940508065002e154c2e3807903364844ac584270f863134449940a80f3005c2a980791c02312427c80dc80f3005c2a98019084e1eb41dd809080cb005c2a9806500f202c405e84270f5901e62e3819b04c2036a032c0f101ae019403e406f8022011402c8017012a00842a9806f01d601e403d80f101ae01f43078427290d01ee2e381a3084e562c3e18893022e4d3a03cc0170aa6006404980cd0b8e0982037c08b0dd200440228059012a008400c8079084e0eec049807b01d20f240378089877a02240598a8880f7005c2a981a280f30064a558011008a016400b80950042154c00c83bb01262e7c2e3940b0fd2562a038c0b301110046008809a80bb308c08a8b4080b70eec055401180ba004400b804d00b20114010807100b603ac06080d5038e034a02dc011002e013402d40718032005c026801127d1017600c8017009a0044005802f0032005c02680110016011402e865f00f1017604586e90032005c02680110016011401095d510e2005c02687ab012d004600b804d008a0ccc00c8017009a01640228fa109da3fc402e801108aa21c42268edd203a408411a8747023d0176022864480b301641dd805d00b2008400b855300322f245a4865f00e2002c0268b9b1752145c21393f1002501c60618019042e2ea40a790ba80bb0164022811080b301640754027876e009a02cc045002e154c00c805900f60174065807101a20cbc307804d0136109ca4240658a2e005c2a980190c1e109c11991ff019e4f8c409405980f60114010801900ba01640658071065e0efc30780ed035602cc056809b005a019204bd10f22da010e0858108807f025c07d95090085008604f8021002e03fc199844d046a00fc80a40218032005c02380b701fe05040578af50042039205bc0b7013f005c02380ff013d049e2df85d1010e1812058c0b109f203c2048c09309f22f32032c47b10e20242028c0511e22032a030c065024e3072025c0610095039e03080e680cb0184032413380c205aa095c061079d00060d8800080ab0154000412980c20992093c0610679049603083f082470184949412180c2233a08ec061056904667e58000822f0184757400780c2001a086c0611331042e0309594821301844df410582fe0002081c0612a010406246800081ff160c00040fd8e5e000207cc72d000103de38e800081eb018467840f380c22a72078c0611a3d03be0308c6481db018456f40eb80c20772071c06119c903860308b6281b7018469640d780c2347206ac061142d034e0308a0e81a3018450d40cf80c22dca066c06116d9032e0308b76818f018469040c180c2284a05ec0611a5102c60308d34815701844ee40a980c22cca04ec0611801022e911800080fb01845ff407b80c2302a038c0611a61019e0308d3c80bb018469b405980c2349a026c5810001011e2be800080770184559403580c22f7a019c0611695009e0308c6e800700cc0008011053642641509095044a009c84d82d9216a0e8c97980030152213485b803525da18fc76e403580761f0498d877f0fb2094433492e8806700040308027213600441c88fed00b2034485a845b2156536c204885f26e218fca1090b306e642dc85386b70155009e000806100220a5c84c829d212a00d43b692a9009a08941518fed07220e8c755805d02c60584ad2883d03c6009c85990a700e20b9401984d10c861cb402380f7215e18fc312405d80220a8c0aa8001003200441d181c0806b0004026801105463fb414e9095006a42d41c883a308b6019c8559371017e058c0aa404d80220a8c7f680cf211d011e7f690b508b602f4855403380c242c400895a5107a423c04590b30c12429c2f8837c804b0e8c000401d80c2011c00c809b004a526400e803303b9007600c9499008e007404d802507922ce4019c5c70bee20ec3f9958a804b0004008856d013900760008033004a007400c8011214e435404e8169222500ce02681bf004a007400c80470bda01740288011214e444c8be807b22f605dc0058189204a00cc72490f5085203b408c8bd480f70634ad2405d802216fc2e180b300a201742fa404d800200441d180610032026c00e804700160134541820b021e423a026c061003201ea012c3c10032011c012800b00fa0126030854a804b0004030801107260f8a00ec00100c2))) (q (ReplayFast.packedGroup 5 0x24c10b81192932004c0748b8d079215b44b285c301020222009c003001a009400580930232044c59b82fb0d0e448a006c0070006026c012800b0026024c2b6800d2246032c343846501d500562e1946c8027000c08c80a9004a002c04d80cb000e06b4075810301c204c440987e3163e00ca007d2cd000d003627580a7000d00260408070800f009404c801900060024003801480130084086800f001a053c009801b06ba010409385bf0ba2019404080870012181a006c0030026059c0078015020e2e945c6810f151216dc00e800d223a3fd2006c1a9003e19a40068b9e803f000c0b380c906e10076001835d02ce198c06481348037000c2b885651719004e049800f06ba0054009801d042e006c88c401d8006008c00e80928027000c0118093002a004c10b801d8136032c00e80ea8027000c0118093001e00ac27c86690bf620dc8df80130cc6039c5e8801f26b5004e04984f90bf620dc8df8013001a00da009c715072e004a015c35d0095003e00a802b0232003a00ed5cd02d225aa007c0030126041c0b38b45169202a40728b37042e15b400789650bf20b5c36a883900ba174c006852f052a0f2c59f400f8006024c2e180b309f2003c00e402b805a00ac08c8b38805b04645a4402b800600ac08c8b368057004c389802b072e04645a2402b8ab600540878167111a174c015802d02322d1459a8597278202041968b3e805b04c4542402b80062234015811901c900ae41485d30072031200ac003002a046400c801300a20434a4c802b168a2cdc59c94a7072d00ae001809b0032046400a80510056156c77988130fc6207c1ad402b8032005402440218232014200fc6b70d6a018a00bc00300e900561dd801502320edc01a401580060eec04d80eb029e1c6c28b855b00234cec0de400f800600fc2854007822a026a002d2bf0015000e08c800f009a000c02b8003033e005c001800f009a019400d802b0022001c0028fa90011001600f85ed002a00140214011801e000c0158017009a019400f85ed0036085c10580eb004200b42dd80050022170401e402d807603b418180f28043008408e402b80ca00641d5806e8043003c09480170006019400f85ed000a170423c8009803201ba002c019010201cc0048005020a008200bc01f0bda000c214808109c2479441795308007003c0328003003e17b42148081003202e442e4003801e0134032801f0036000c37986f70df614dc29c9481005a148c0158129000e170400b805f06e100ae02c801780d2508c04240038032000c2dd81228007003c02680650032007c2f6801b08f604ac004808d016a02fc0b180030056) (q (ReplayFast.packedGroup 4 0x1c0028003004a16f40d6803e800b002400380030876002c04d8427000a0034001867f0002009418e8125028242b47538082801b000c0058005001a026c2138001023203ac8ff88190f4200a424e846d025601fa002c003013600142a98571020200940604009800e0024006c4eb014d0026001800b0136109c0028001001a03c407181010aa6031c1df83fd0012046c8fb400d8006002c04d8427001a000c04d801101e900360058001077e000c04d8427001a00240768011a8e203aa006c003013615a409688190f42523c00a80668017009c00040058006026c006865f0002109c00285710501001600680010016109c3078719000e009402a80050006211a002c001065e0efc47e851900120012006c003001e004400685710aca35fa008c001001e0094017400d8006026c000800b077603ac38c8517029e0042005c119001e0034005809c801b000c04d800d000e009400080130ae20152009c003004a211a006c001001a0464012805a801b109c32f828080170eec000c10d0002004c00340018232001c05381ad0a06002c035807f01ee0004022400b800600940058119001a026c00b8b4917522a6410480de802f00343c180030232526400381ad01364b3400b91230d0e00940059065102646fc028874a8027000c00680250016) (ReplayFast.packedGroup 0 0x32003c00083bb0246)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38300 : (runProg 6 (evenMask 217) (s38300,get4 s38300 0) p38300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h86 h93 h99 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,Z6774,(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R Z4823 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5437,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2491,Z5854,Z2491,Z2491⟩⟩,⟨⟨Z247,Z3864,Z7048,Z247⟩,⟨(R u84 Z945 84),(R Z4938 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1895,(R Z5535 u93 93),Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6084,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4308,(R (R Z7413 u28 28) u80 80),(R u65 Z430 65)⟩,⟨Z1182,(R Z5026 u107 107),Z1182,Z1182⟩,⟨Z2059,(R Z5616 u127 127),Z2059,Z2059⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6304 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4636 u117 117),Z7791,(R Z571 u28 28)⟩,⟨Z1393,Z5367,Z1393,Z1393⟩,⟨Z2284,(R Z5756 u107 107),Z2284,Z2284⟩,⟨Z3382,(R Z6526 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R Z6847 u28 28),(R u65 Z28 65)⟩,⟨Z783,Z4851,Z783,Z783⟩,⟨Z1720,Z5467,Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3993 u93 93),(R Z7132 u28 28),(R u7 Z306 7)⟩,⟨(R u84 Z1010 84),Z4956,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5554 u93 93) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2850,(R Z6132 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z469,(R Z4391 u93 93),(R Z7467 u80 80),Z469⟩,⟨(R u86 Z1223 86),Z5048,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u121 Z2115 121),(R Z5634 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z6352,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z606,(R Z4716 u117 117),Z7845,Z606⟩,⟨Z1439,(R Z5385 u107 107),Z1439,Z1439⟩,⟨Z2342,(R Z5782 u127 127),Z2342,Z2342⟩,⟨Z3441,Z6580,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z6876 u116 116),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R Z4869 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z5489,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2620,Z5984,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z332 71),Z4069,(R Z7198 u80 80),(R u71 Z332 71)⟩,⟨(R u86 Z1105 86),(R Z4974 u93 93),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1973,(R Z5572 u93 93),Z1973,Z1973⟩,⟨(R (R Z2904 u54 54) u64 64),Z6192,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z489,Z4427,(R Z7596 u28 28),Z489⟩,⟨(R u121 Z1277 121),Z5322,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,(R Z5651 u127 127),Z2185,Z2185⟩,⟨(R u126 Z3205 126),Z6416,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z653,Z4784,Z653,Z653⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨Z2402,(R Z5804 u107 107),Z2402,Z2402⟩,⟨Z3500,Z6628,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3825,Z6898,Z152⟩,⟨(R u86 (R u84 Z902 84) 86),Z4887,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u36 Z1837 36),(R Z5507 u127 127),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2671,(R Z6022 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z366 71),Z4273,Z7271,(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5003 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5599 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2950 121),Z6244,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z4529,(R Z7754 u28 28),(R (R Z543 u67 67) u107 107)⟩,⟨Z1358,(R (R Z5339 u93 93) u127 127),Z1358,Z1358⟩,⟨Z2249,Z5732,Z2249,Z2249⟩,⟨Z3326,Z6462,Z3326,Z3326⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4804 u107 107),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1600 u93 93),(R Z5420 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5822 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3570,(R Z6704 u116 116),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R Z6785 u80 80),(R u1 Z7 1)⟩,⟨Z770,Z4828,Z770,Z770⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5441,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z5859 u117 117) u127 127),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R Z272 u22 22),Z3880,(R (R Z7072 u28 28) u80 80),(R Z272 u22 22)⟩,⟨(R u84 Z952 84),(R Z4943 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1919,(R Z5540 u93 93),Z1919,Z1919⟩,⟨Z2826,(R Z6096 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z443,Z4319,(R (R Z7448 u28 28) u80 80),Z443⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5035 u127 127),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2076,(R Z5620 u107 107),Z2076,Z2076⟩,⟨(R u57 Z3019 57),(R Z6316 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z580,Z4667,Z7803,Z580⟩,⟨(R u84 Z1425 84),Z5371,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2291 u107 107),(R (R Z5760 u107 107) u127 127),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3388,(R Z6536 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z6853,(R u65 Z32 65)⟩,⟨(R u1 Z819 1),Z4856,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u36 Z1728 36),Z5471,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2576,Z5958,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z4005,Z7141,(R u7 Z315 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4961,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1952,(R Z5559 u93 93),Z1952,Z1952⟩,⟨(R (R Z2873 u117 117) u127 127),Z6148,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z476,(R Z4399 u93 93),Z7531,Z476⟩,⟨(R u84 Z1227 84),(R Z5052 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2128 121),Z5638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6368,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z620,Z4735,Z620,Z620⟩,⟨(R u30 Z1450 30),(R (R Z5389 u107 107) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2347,(R Z5787 u127 127),Z2347,Z2347⟩,⟨Z3449,Z6592,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,Z6885,(R u65 Z64 65)⟩,⟨Z873,(R Z4874 u107 107),Z873,Z873⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z5494,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨Z2635,(R Z5992 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z336 7),Z4092,(R Z7248 u28 28),(R u7 Z336 7)⟩,⟨(R u86 Z1121 86),(R (R Z4978 u93 93) u127 127),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1977,(R (R Z5576 u93 93) u127 127),Z1977,Z1977⟩,⟨(R (R Z2925 u116 116) u128 128),Z6202,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4437,Z7652,Z493⟩,⟨(R u30 Z1305 30),(R Z5326 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2196,Z5712,Z2196,Z2196⟩,⟨(R (R Z3232 u61 61) u64 64),Z6430,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),Z4789,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1560,(R Z5407 u127 127),Z1560,Z1560⟩,⟨Z2408,(R Z5808 u107 107),Z2408,Z2408⟩,⟨Z3506,(R Z6668 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3829,Z6911,(R u84 Z181 84)⟩,⟨(R u84 Z906 84),Z4891,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 (R Z1843 u35 35) 36),(R (R Z5512 u93 93) u107 107),(R u36 (R Z1843 u35 35) 36),(R u36 (R Z1843 u35 35) 36)⟩,⟨(R u36 Z2678 36),Z6030,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z387,Z4283,(R Z7285 u116 116),Z387⟩,⟨(R u7 Z1149 7),(R Z5012 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5603,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z6260,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z547,(R Z4555 u107 107),(R Z7762 u28 28),Z547⟩,⟨Z1370,Z5344,Z1370,Z1370⟩,⟨(R u36 Z2253 36),(R Z5739 u117 117),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3339,(R Z6486 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R Z4809 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1604 u127 127),(R Z5424 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5829,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3579,Z6713,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R (R Z6791 u80 80) u116 116),(R u1 Z15 1)⟩,⟨Z774,Z4832,Z774,Z774⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5456,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2512 57),(R Z5863 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u86 Z290 86),Z3884,(R Z7078 u80 80),(R u86 Z290 86)⟩,⟨(R u84 Z997 84),Z4947,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1923 u117 117),(R Z5545 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2830,(R Z6112 u80 80),Z2830,Z2830⟩⟩,⟨⟨Z454,(R Z4367 u127 127),(R Z7453 u80 80),Z454⟩,⟨(R u86 Z1210 86),Z5039,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R Z2081 u100 100),(R (R Z5624 u107 107) u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3029 57),(R Z6332 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z587,Z4683,(R Z7810 u116 116),Z587⟩,⟨(R u84 Z1429 84),Z5376,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,Z5771,Z2295,Z2295⟩,⟨Z3415,(R Z6552 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,Z6859,(R u1 Z36 1)⟩,⟨(R u1 Z828 1),Z4861,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1746,(R (R Z5477 u107 107) u117 117),Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),Z5968,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z4025,Z7163,(R u71 Z320 71)⟩,⟨Z1023,(R Z4965 u127 127),Z1023,Z1023⟩,⟨Z1957,(R Z5564 u93 93),Z1957,Z1957⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6162 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z481,(R (R Z4408 u93 93) u117 117),(R Z7578 u28 28),Z481⟩,⟨(R u57 Z1242 57),(R Z5313 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5642 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6384,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z629,Z4740,Z629,Z629⟩,⟨Z1464,Z5395,Z1464,Z1464⟩,⟨(R u126 Z2384 126),(R Z5794 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,Z6606,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,Z6889,(R u65 Z68 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4878,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u36 Z1829 36),(R Z5498 u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u99 Z2655 99),Z6000,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4105 u117 117),(R Z7254 u28 28),(R u7 Z340 7)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4983,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u7 Z1992 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6220,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z514,Z4451,(R Z7693 u28 28),Z514⟩,⟨Z1328,(R (R Z5331 u93 93) u107 107),Z1328,Z1328⟩,⟨(R Z2214 u35 35),(R Z5719 u107 107),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3318,Z6440,Z3318,Z3318⟩⟩,⟨⟨(R Z674 u46 46),Z4794,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1569,(R Z5411 u127 127),Z1569,Z1569⟩,⟨Z2413,(R Z5814 u107 107),Z2413,Z2413⟩,⟨Z3522,(R Z6682 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R Z6937 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z910,Z4895,Z910,Z910⟩,⟨Z1874,(R Z5516 u93 93),Z1874,Z1874⟩,⟨Z2735,(R Z6044 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),Z4291,(R Z7322 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z5018,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2041 36),(R Z5607 u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2958 121),Z6276,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z553,(R Z4587 u127 127),Z7771,Z553⟩,⟨Z1376,(R Z5348 u117 117),Z1376,Z1376⟩,⟨(R u36 Z2257 36),Z5744,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3353,Z6500,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R Z4815 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u30 Z1609 30),(R Z5428 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2461,Z5835,Z2461,Z2461⟩,⟨Z3610,Z6745,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R Z6843 u28 28),(R u65 Z20 65)⟩,⟨Z778,Z4836,Z778,Z778⟩,⟨(R u65 Z1704 65),Z5461,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),(R Z5867 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z295,Z3976,Z7102,Z295⟩,⟨(R u84 Z1002 84),(R Z4951 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,(R (R Z5550 u93 93) u127 127),Z1931,Z1931⟩,⟨Z2837,Z6124,Z2837,Z2837⟩⟩,⟨⟨Z461,(R Z4372 u93 93),(R (R Z7459 u80 80) u116 116),Z461⟩,⟨(R u86 (R u84 Z1219 84) 86),(R Z5043 u117 117),(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,⟨(R u57 Z2089 57),Z5629,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z6340 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z595 u80 80),Z4699,(R Z7835 u116 116),(R Z595 u80 80)⟩,⟨(R u84 Z1434 84),Z5380,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5777,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,(R (R Z6564 u28 28) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,Z6869,(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z4865,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5481,Z1758,Z1758⟩,⟨(R Z2610 u116 116),Z5976,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4059,(R Z7168 u116 116),(R u71 Z325 71)⟩,⟨(R Z1047 u22 22),(R (R Z4970 u93 93) u107 107),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1966,(R (R Z5568 u93 93) u117 117),Z1966,Z1966⟩,⟨Z2888,(R Z6176 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z485,(R (R Z4417 u93 93) u127 127),(R Z7592 u28 28),Z485⟩,⟨(R u121 Z1265 121),(R Z5318 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,(R Z5647 u117 117),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6404,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4747 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5399 u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5800 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,Z6618,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,Z6893,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z895 86),Z4883,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u36 Z1833 36),(R Z5503 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2661 u116 116),Z6012,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4259 u93 93),(R Z7263 u116 116),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z4987 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5584 u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2946 57),(R Z6228 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z522,(R Z4467 u127 127),(R Z7733 u28 28),Z522⟩,⟨(R Z1339 u94 94),(R Z5335 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,Z5725,Z2245,Z2245⟩,⟨Z3322,Z6452,Z3322,Z3322⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4798 u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1577,Z5415,Z1577,Z1577⟩,⟨Z2423,Z5818,Z2423,Z2423⟩,⟨Z3547,(R Z6694 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,Z7012,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),Z4901,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R (R Z5520 u93 93) u127 127),Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6064 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4299 u117 117),Z7373,(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5022 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2047 36),Z5612,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2962 121),(R Z6288 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z561,(R Z4616 u107 107),(R Z7785 u116 116),Z561⟩,⟨Z1389,Z5363,Z1389,Z1389⟩,⟨Z2261,(R Z5752 u127 127),Z2261,Z2261⟩,⟨Z3373,Z6514,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R Z4819 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z5433,Z1637,Z1637⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5842 u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3656,Z6760,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R Z6777 u116 116),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z4824 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5438,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2501 u128 128),Z5855,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,Z7049,(R Z268 u22 22)⟩,⟨(R u84 Z947 84),Z4939,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,(R Z5537 u93 93),Z1897,Z1897⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6090,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4309 u127 127),(R Z7435 u80 80),(R u65 Z431 65)⟩,⟨Z1202,(R Z5027 u107 107),Z1202,Z1202⟩,⟨Z2064,(R Z5617 u107 107),Z2064,Z2064⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6308 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z574,Z4644,(R Z7792 u116 116),Z574⟩,⟨Z1421,Z5368,Z1421,Z1421⟩,⟨Z2287,(R (R Z5757 u107 107) u117 117),Z2287,Z2287⟩,⟨Z3384,(R Z6528 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z6848,(R u65 Z29 65)⟩,⟨Z811,Z4852,Z811,Z811⟩,⟨(R u36 Z1723 36),Z5468,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2548 121),(R Z5872 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3995 u93 93),(R Z7133 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z1013 84),(R Z4957 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2857,Z6136,Z2857,Z2857⟩⟩,⟨⟨Z470,(R Z4392 u93 93),(R Z7479 u80 80),Z470⟩,⟨(R u86 Z1224 86),Z5049,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u121 Z2117 121),Z5635,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6356,Z3071,Z3071⟩⟩,⟨⟨Z609,(R (R Z4719 u117 117) u127 127),(R Z7846 u116 116),Z609⟩,⟨(R u84 Z1440 84),(R (R Z5386 u107 107) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2344,(R Z5783 u117 117),Z2344,Z2344⟩,⟨Z3443,Z6584,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R Z6879 u116 116),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z4870 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),(R Z5490 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2626,Z5986,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4071,(R (R Z7200 u80 80) u116 116),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u86 Z1108 86),(R (R Z4975 u93 93) u117 117),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1974,(R (R Z5573 u93 93) u117 117),Z1974,Z1974⟩,⟨Z2907,(R Z6194 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z490,Z4429,Z7597,Z490⟩,⟨(R Z1282 u93 93),(R Z5323 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2186,(R Z5652 u127 127),Z2186,Z2186⟩,⟨(R u126 Z3207 126),Z6418,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z654,(R Z4785 u93 93),Z654,Z654⟩,⟨Z1554,(R Z5404 u117 117),Z1554,Z1554⟩,⟨Z2404,(R Z5805 u107 107),Z2404,Z2404⟩,⟨Z3501,Z6656,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3826,(R Z6899 u116 116),(R u36 Z156 36)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z4888 u127 127),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u36 Z1838 36),(R Z5508 u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2672 36),(R Z6024 u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z367 71),Z4275,Z7278,(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5007,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5600,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6248,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u107 107),Z4533,(R Z7759 u28 28),(R (R Z544 u67 67) u107 107)⟩,⟨(R Z1364 u28 28),Z5341,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2250 36),Z5733,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3333,Z6472,Z3333,Z3333⟩⟩,⟨⟨Z705,Z4806,Z705,Z705⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5421 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2449 u107 107),Z5826,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3572,Z6708,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R Z6788 u80 80),(R u1 Z11 1)⟩,⟨Z771,(R Z4829 u107 107),Z771,Z771⟩,⟨(R u65 Z1692 65),(R Z5442 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5860,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u86 Z287 86),Z3881,(R Z7073 u80 80),(R u86 Z287 86)⟩,⟨Z958,Z4944,Z958,Z958⟩,⟨(R Z1920 u117 117),(R (R Z5541 u93 93) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2827,Z6100,Z2827,Z2827⟩⟩,⟨⟨Z444,Z4320,(R (R Z7449 u28 28) u80 80),Z444⟩,⟨(R Z1206 u22 22),Z5036,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R Z2077 u100 100),(R (R Z5621 u107 107) u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3020 57),(R Z6318 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z581,Z4668,(R Z7806 u116 116),Z581⟩,⟨Z1426,(R Z5372 u127 127),Z1426,Z1426⟩,⟨(R (R Z2292 u100 100) u107 107),Z5766,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3390,(R Z6538 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R Z6854 u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4857,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z5472 u127 127),Z1729,Z1729⟩,⟨(R (R Z2581 u54 54) u58 58),Z5960,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z4011,Z7147,(R u7 Z316 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4962 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1953,(R Z5560 u93 93),Z1953,Z1953⟩,⟨(R Z2874 u117 117),Z6152,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z478,(R Z4403 u93 93),Z7534,Z478⟩,⟨Z1228,(R (R Z5053 u117 117) u127 127),Z1228,Z1228⟩,⟨Z2136,(R Z5639 u117 117),Z2136,Z2136⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6370,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4736,Z621,Z621⟩,⟨(R u30 Z1455 30),Z5391,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2377 126),(R Z5789 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,(R Z6594 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R Z6886 u80 80),(R u65 Z65 65)⟩,⟨Z884,(R (R Z4875 u107 107) u127 127),Z884,Z884⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R Z5495 u117 117),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,⟨(R Z2637 u35 35),Z5994,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u7 Z337 7),Z4093,(R Z7249 u28 28),(R u7 Z337 7)⟩,⟨(R (R u86 Z1123 86) u94 94),Z4980,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u7 Z1981 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6212,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z497,Z4445,(R Z7658 u116 116),Z497⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5327 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2210 u35 35),(R Z5713 u117 117),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6432,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R Z4790 u107 107),Z663,Z663⟩,⟨Z1564,(R Z5408 u117 117),Z1564,Z1564⟩,⟨Z2409,(R Z5809 u107 107),Z2409,Z2409⟩,⟨Z3517,Z6672,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3830,Z6912,(R u84 Z184 84)⟩,⟨(R u86 Z907 86),Z4892,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u36 Z1844 36),(R Z5513 u93 93),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u36 Z2680 36),Z6032,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u1 Z389 1),Z4285,(R Z7288 u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5014,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5604 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6262,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,Z4571,(R (R Z7764 u28 28) u116 116),Z548⟩,⟨Z1372,Z5345,Z1372,Z1372⟩,⟨Z2254,Z5740,Z2254,Z2254⟩,⟨Z3341,(R Z6488 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4811,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5425 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5831 u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3591,(R Z6738 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R Z6808 u28 28),(R u1 Z16 1)⟩,⟨Z775,Z4833,Z775,Z775⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5458,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2515 57),(R Z5864 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z291,Z3885,(R (R Z7080 u80 80) u116 116),Z291⟩,⟨(R u84 Z998 84),(R Z4948 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,(R (R Z5547 u93 93) u117 117),Z1924,Z1924⟩,⟨Z2833,Z6114,Z2833,Z2833⟩⟩,⟨⟨Z455,(R Z4368 u127 127),(R Z7456 u80 80),Z455⟩,⟨(R u86 Z1212 86),Z5040,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2082 u100 100),Z5625,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3030 57),(R Z6334 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z588,(R Z4689 u127 127),(R Z7813 u116 116),Z588⟩,⟨Z1430,Z5377,Z1430,Z1430⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3417,(R Z6554 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,Z6860,(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4862,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5478 u107 107),Z1755,Z1755⟩,⟨Z2605,(R Z5970 u80 80),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z321 71),Z4031,Z7164,(R u71 Z321 71)⟩,⟨Z1038,(R Z4966 u93 93),Z1038,Z1038⟩,⟨Z1962,(R (R Z5565 u93 93) u127 127),Z1962,Z1962⟩,⟨Z2878,(R Z6164 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z482,(R Z4411 u93 93),(R Z7588 u28 28),Z482⟩,⟨(R u57 Z1248 57),Z5314,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5643 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z6392,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z632,(R Z4742 u107 107),Z632,Z632⟩,⟨(R Z1473 u61 61),(R Z5396 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2386 126),(R Z5796 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,Z6608,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,Z6890,(R u65 Z69 65)⟩,⟨(R u86 (R u84 Z891 84) 86),(R Z4879 u117 117),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨(R u36 Z1830 36),(R Z5499 u117 117),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u99 Z2656 99),Z6006,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z341 7),Z4116,(R (R Z7255 u28 28) u116 116),(R u7 Z341 7)⟩,⟨(R (R u86 Z1128 86) u94 94),Z4984,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6222,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z515,(R Z4453 u117 117),(R Z7703 u116 116),Z515⟩,⟨(R Z1336 u94 94),(R Z5332 u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,(R Z5720 u107 107),Z2242,Z2242⟩,⟨Z3319,(R Z6442 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z683,(R Z4795 u117 117),Z683,Z683⟩,⟨Z1571,(R Z5412 u117 117),Z1571,Z1571⟩,⟨Z2415,(R (R Z5815 u107 107) u127 127),Z2415,Z2415⟩,⟨Z3524,Z6686,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z6961 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,(R Z4897 u127 127),Z917,Z917⟩,⟨Z1876,(R (R Z5517 u93 93) u117 117),Z1876,Z1876⟩,⟨(R (R Z2740 u54 54) u61 61),Z6052,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4292,(R Z7357 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5019,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2042 36),(R Z5608 u107 107),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2959 121),Z6280,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z555,(R Z4596 u107 107),Z7772,Z555⟩,⟨Z1377,Z5349,Z1377,Z1377⟩,⟨Z2258,(R Z5746 u127 127),Z2258,Z2258⟩,⟨Z3355,Z6502,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R Z4816 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5429 u93 93),Z1614,Z1614⟩,⟨Z2463,(R Z5836 u127 127),Z2463,Z2463⟩,⟨Z3613,(R Z6746 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R Z6844 u28 28),(R u65 Z21 65)⟩,⟨Z779,(R Z4837 u127 127),Z779,Z779⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z5868 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3985,Z7123,(R u7 Z302 7)⟩,⟨(R u84 Z1004 84),(R Z4952 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1937,(R (R Z5551 u93 93) u107 107),Z1937,Z1937⟩,⟨Z2838,Z6126,Z2838,Z2838⟩⟩,⟨⟨Z462,(R Z4379 u93 93),(R Z7460 u80 80),Z462⟩,⟨(R u86 (R u84 Z1220 84) 86),Z5044,(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨(R u57 Z2095 57),(R Z5631 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R (R Z6342 u80 80) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z598 u80 80),Z4703,Z7837,(R Z598 u80 80)⟩,⟨(R u84 Z1435 84),(R Z5381 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5778 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,(R Z6568 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R Z6872 u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z4866,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),Z5483,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2611,Z5978,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z326 71),(R Z4065 u93 93),(R (R Z7192 u28 28) u80 80),(R u71 Z326 71)⟩,⟨Z1049,(R Z4971 u93 93),Z1049,Z1049⟩,⟨Z1968,(R Z5569 u93 93),Z1968,Z1968⟩,⟨Z2897,Z6180,Z2897,Z2897⟩⟩,⟨⟨Z486,(R (R Z4419 u93 93) u127 127),(R Z7593 u28 28),Z486⟩,⟨(R u121 Z1270 121),Z5319,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z5648 u117 117),Z2177,Z2177⟩,⟨(R u126 Z3197 126),Z6408,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4748,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5400,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2393 126),(R (R Z5801 u107 107) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z6620,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3820,Z6895,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z897 86),Z4884,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u36 Z1834 36),(R Z5504 u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2667,Z6014,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z361 71),(R Z4260 u93 93),Z7266,(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z4988,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R (R Z5585 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6232,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z525,(R Z4468 u127 127),(R Z7736 u28 28),Z525⟩,⟨(R Z1340 u94 94),(R (R Z5336 u93 93) u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2246,Z5727,Z2246,Z2246⟩,⟨Z3323,(R Z6454 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4799 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1579,(R Z5416 u127 127),Z1579,Z1579⟩,⟨Z2425,(R Z5819 u117 117),Z2425,Z2425⟩,⟨Z3548,Z6698,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,Z7031,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z941 u20 20),(R Z4902 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1888,(R Z5532 u93 93),Z1888,Z1888⟩,⟨(R u126 Z2809 126),Z6068,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4300 u117 117),(R Z7375 u116 116),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5023 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2049 36),(R Z5613 u117 117),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2963 121),Z6292,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z564,(R (R Z4619 u107 107) u127 127),Z7787,Z564⟩,⟨Z1390,(R Z5364 u107 107),Z1390,Z1390⟩,⟨(R u36 Z2262 36),(R Z5753 u107 107),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3375,Z6516,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),(R Z4820 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5434 u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5850,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3658,Z6761,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R (R Z6783 u28 28) u80 80),(R u1 Z5 1)⟩,⟨(R Z754 u80 80),(R (R Z4825 u93 93) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1659,(R Z5439 u117 117),Z1659,Z1659⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5857 u117 117),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨Z269,Z3868,(R Z7051 u116 116),Z269⟩,⟨(R u84 Z948 84),Z4941,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1899,(R (R Z5538 u93 93) u117 117),Z1899,Z1899⟩,⟨(R u126 (R u86 Z2818 86) 126),Z6092,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z436,(R Z4311 u127 127),(R (R Z7444 u28 28) u80 80),Z436⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5028 u107 107) u127 127),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2070,(R Z5618 u107 107),Z2070,Z2070⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6310 u28 28) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z575,(R Z4648 u127 127),(R Z7794 u116 116),Z575⟩,⟨(R u84 Z1422 84),(R Z5369 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5758 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3385,Z6532,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,Z6851,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4853,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1724 36),(R Z5469 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2556 u117 117),Z5954,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3996 u93 93),(R (R Z7135 u28 28) u116 116),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),Z4959,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5557 u93 93) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2858,Z6138,Z2858,Z2858⟩⟩,⟨⟨Z472,(R Z4396 u93 93),(R Z7480 u80 80),Z472⟩,⟨(R u84 Z1225 84),(R Z5050 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),Z5636,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6360,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z615,Z4721,Z615,Z615⟩,⟨Z1443,(R Z5387 u107 107),Z1443,Z1443⟩,⟨Z2345,(R (R Z5785 u117 117) u127 127),Z2345,Z2345⟩,⟨Z3445,Z6586,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R Z6881 u116 116),(R u65 Z62 65)⟩,⟨Z859,(R (R Z4872 u107 107) u117 117),Z859,Z859⟩,⟨(R u99 Z1803 99),Z5492,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2631,Z5988,Z2631,Z2631⟩⟩,⟨⟨Z334,Z4083,Z7211,Z334⟩,⟨(R u86 Z1114 86),(R Z4976 u93 93),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1975,(R Z5574 u93 93),Z1975,Z1975⟩,⟨Z2914,(R Z6196 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z491,Z4431,Z7608,Z491⟩,⟨Z1288,Z5324,Z1288,Z1288⟩,⟨Z2187,(R Z5708 u107 107),Z2187,Z2187⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6420,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u30 Z655 30),Z4786,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1557,Z5405,Z1557,Z1557⟩,⟨Z2406,(R (R Z5806 u107 107) u127 127),Z2406,Z2406⟩,⟨Z3503,Z6664,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3827,Z6900,(R u36 Z159 36)⟩,⟨(R u84 Z904 84),Z4889,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 (R Z1839 u35 35) 36),(R Z5510 u93 93),(R u36 (R Z1839 u35 35) 36),(R u36 (R Z1839 u35 35) 36)⟩,⟨(R u36 Z2674 36),Z6026,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4277 u107 107),Z7283,(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5008 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5601,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2952 121),Z6252,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4535,(R Z7760 u28 28),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1365 u28 28),Z5342,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u36 Z2251 36),Z5736,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3335,Z6476,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),Z4807,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5422 u93 93) u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5827 u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3574,(R Z6710 u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R Z6789 u80 80),(R u1 Z12 1)⟩,⟨Z772,Z4830,Z772,Z772⟩,⟨(R u65 Z1694 65),Z5454,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z5861 u127 127),Z2507,Z2507⟩⟩,⟨⟨Z288,Z3882,(R Z7074 u80 80),Z288⟩,⟨Z961,Z4945,Z961,Z961⟩,⟨(R Z1921 u117 117),(R (R Z5542 u93 93) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2828,Z6104,Z2828,Z2828⟩⟩,⟨⟨Z452,Z4347,(R (R Z7450 u28 28) u80 80),Z452⟩,⟨(R Z1207 u20 20),Z5037,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2078 u100 100),(R Z5622 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3021 57),(R Z6320 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z582,Z4675,Z7808,Z582⟩,⟨Z1427,(R Z5373 u107 107),Z1427,Z1427⟩,⟨(R (R Z2293 u100 100) u107 107),Z5768,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3412,(R Z6548 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3738,Z6857,(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z825 1),(R Z4858 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,(R Z5475 u107 107),Z1743,Z1743⟩,⟨(R (R Z2582 u54 54) u58 58),Z5962,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4015 u107 107),Z7148,(R u7 Z317 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4963,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1954,(R (R Z5562 u93 93) u117 117),Z1954,Z1954⟩,⟨(R (R Z2875 u117 117) u127 127),Z6154,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z479,(R (R Z4405 u93 93) u117 117),(R Z7562 u116 116),Z479⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨Z2151,Z5640,Z2151,Z2151⟩,⟨Z3107,Z6380,Z3107,Z3107⟩⟩,⟨⟨Z623,(R Z4737 u93 93),Z623,Z623⟩,⟨Z1458,(R Z5393 u117 117),Z1458,Z1458⟩,⟨(R u126 Z2380 126),(R Z5790 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,(R Z6596 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z6887,(R u65 Z66 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4876,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),Z5496,(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,⟨(R Z2639 u35 35),Z5996,(R Z2639 u35 35),(R Z2639 u35 35)⟩⟩,⟨⟨(R u7 Z338 7),Z4095,(R Z7252 u28 28),(R u7 Z338 7)⟩,⟨(R (R u86 Z1124 86) u94 94),Z4981,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u7 Z1986 7),(R Z5578 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2928 u128 128),Z6216,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z499,Z4447,(R Z7683 u116 116),Z499⟩,⟨Z1317,(R Z5329 u93 93),Z1317,Z1317⟩,⟨Z2212,Z5714,Z2212,Z2212⟩,⟨(R (R Z3234 u61 61) u64 64),Z6434,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),Z4792,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1566,Z5409,Z1566,Z1566⟩,⟨Z2411,(R (R Z5810 u107 107) u127 127),Z2411,Z2411⟩,⟨Z3519,Z6674,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3833,(R Z6915 u116 116),(R (R Z189 u67 67) u100 100)⟩,⟨(R u86 Z908 86),(R Z4893 u127 127),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1871,(R Z5514 u93 93),Z1871,Z1871⟩,⟨(R u36 Z2683 36),Z6036,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u1 Z392 1),Z4287,(R Z7290 u116 116),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5015,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2035 36),Z5605,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2956 121),Z6264,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z550,Z4584,(R (R Z7766 u28 28) u116 116),Z550⟩,⟨Z1373,Z5346,Z1373,Z1373⟩,⟨Z2255,Z5741,Z2255,Z2255⟩,⟨Z3351,Z6492,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z4812 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5426 u93 93),Z1606,Z1606⟩,⟨Z2454,(R Z5832 u117 117),Z2454,Z2454⟩,⟨Z3608,Z6743,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R Z6839 u28 28),(R u1 Z17 1)⟩,⟨Z776,(R Z4834 u117 117),Z776,Z776⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5459,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2518 57),(R (R Z5865 u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u86 Z292 86),Z3973,Z7090,(R u86 Z292 86)⟩,⟨(R u84 Z999 84),Z4949,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,(R Z5548 u93 93),Z1925,Z1925⟩,⟨Z2834,Z6118,Z2834,Z2834⟩⟩,⟨⟨Z456,(R Z4369 u93 93),(R Z7457 u80 80),Z456⟩,⟨(R u84 Z1215 84),(R Z5041 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,Z5626,Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R Z6336 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z592,(R Z4691 u127 127),(R Z7815 u116 116),Z592⟩,⟨(R u84 Z1431 84),(R Z5378 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2313,(R Z5773 u127 127),Z2313,Z2313⟩,⟨Z3422,(R Z6560 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z6861 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z4863,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5479 u107 107),Z1756,Z1756⟩,⟨(R Z2607 u116 116),(R Z5972 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4045 u127 127),(R Z7165 u116 116),(R u71 Z322 71)⟩,⟨(R Z1044 u22 22),(R Z4968 u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1963,(R Z5566 u93 93),Z1963,Z1963⟩,⟨Z2884,Z6168,Z2884,Z2884⟩⟩,⟨⟨Z483,(R Z4415 u93 93),(R Z7589 u28 28),Z483⟩,⟨(R u57 Z1250 57),Z5316,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5644,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),(R Z6394 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z646 u93 93),Z4745,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5397,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2388 126),(R Z5797 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,Z6610,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R Z6891 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),Z4880,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1831 36),Z5500,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u99 Z2658 99),Z6008,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z342 7),Z4255,Z7260,(R u7 Z342 7)⟩,⟨Z1129,Z4985,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z518,(R Z4455 u117 117),Z7708,Z518⟩,⟨(R Z1337 u94 94),(R Z5333 u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2243,(R (R Z5721 u107 107) u117 117),Z2243,Z2243⟩,⟨Z3320,(R Z6444 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z687,Z4796,Z687,Z687⟩,⟨Z1572,(R Z5413 u117 117),Z1572,Z1572⟩,⟨Z2418,(R (R Z5816 u107 107) u127 127),Z2418,Z2418⟩,⟨Z3545,Z6688,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,Z7001,(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R Z4898 u117 117),Z935,Z935⟩,⟨Z1879,(R Z5518 u93 93),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),Z6056,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4295,Z7365,(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z5020 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z5610,Z2044,Z2044⟩,⟨(R u121 Z2960 121),Z6284,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z557,(R Z4600 u107 107),Z7773,Z557⟩,⟨Z1384,Z5350,Z1384,Z1384⟩,⟨(R u36 Z2259 36),(R (R Z5749 u117 117) u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3357,Z6504,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4817 u93 93) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u30 Z1620 30),(R (R Z5430 u93 93) u127 127),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2472,(R Z5837 u127 127),Z2472,Z2472⟩,⟨Z3618,(R Z6754 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R Z6845 u28 28),(R u65 Z22 65)⟩,⟨Z780,Z4849,Z780,Z780⟩,⟨(R u36 Z1714 36),(R Z5463 u127 127),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u121 Z2541 121),(R Z5869 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3987,(R Z7128 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1007 84),Z4953,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5552 u93 93) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2839,Z6128,Z2839,Z2839⟩⟩,⟨⟨Z465,(R Z4383 u93 93),(R Z7464 u80 80),Z465⟩,⟨(R u86 (R u84 Z1221 84) 86),Z5045,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨(R u57 Z2097 57),Z5632,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),(R (R Z6344 u80 80) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R Z4707 u127 127),Z7843,Z599⟩,⟨(R u84 Z1437 84),(R Z5383 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5779 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3437,Z6570,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z6874,(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z4867 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R Z5487 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2612 u116 116),Z5980,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4067 u93 93),(R Z7194 u80 80),(R u71 Z330 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4972 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1971,(R Z5570 u93 93),Z1971,Z1971⟩,⟨(R (R Z2899 u54 54) u64 64),Z6184,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z487,(R (R Z4420 u93 93) u127 127),(R Z7594 u28 28),Z487⟩,⟨(R u121 Z1271 121),Z5320,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,(R (R Z5649 u117 117) u127 127),Z2180,Z2180⟩,⟨(R u126 Z3198 126),(R Z6410 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4749,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5401,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2394 126),(R Z5802 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,(R Z6622 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,Z6896,(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,(R Z4885 u117 117),Z899,Z899⟩,⟨(R u36 Z1835 36),(R (R Z5505 u117 117) u127 127),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2668,Z6016,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z363 71),Z4263,Z7267,(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z4989,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6236 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z540 u67 67),Z4524,(R Z7737 u28 28),(R Z540 u67 67)⟩,⟨Z1341,(R Z5337 u93 93),Z1341,Z1341⟩,⟨(R u36 Z2247 36),(R Z5728 u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3324,(R Z6456 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4800,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1584,(R Z5417 u127 127),Z1584,Z1584⟩,⟨Z2429,Z5820,Z2429,Z2429⟩,⟨Z3550,Z6700,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R Z7032 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z942 u20 20),(R Z4903 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,(R (R Z5533 u93 93) u107 107),Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z6080,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4304,Z7388,(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5024 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2050,Z5614,Z2050,Z2050⟩,⟨(R u121 Z2964 121),(R Z6296 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4624,Z7788,(R Z569 u28 28)⟩,⟨Z1391,Z5365,Z1391,Z1391⟩,⟨Z2280,(R Z5754 u107 107),Z2280,Z2280⟩,⟨Z3376,Z6518,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),(R Z4821 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5435,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2482,(R Z5851 u127 127),Z2482,Z2482⟩,⟨Z3661,(R Z6762 u116 116),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R Z6784 u80 80),(R u1 Z6 1)⟩,⟨Z765,Z4827,Z765,Z765⟩,⟨(R u1 Z1666 1),Z5440,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5858 u117 117),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R Z270 u22 22),Z3875,Z7059,(R Z270 u22 22)⟩,⟨(R u84 Z950 84),Z4942,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,(R Z5539 u93 93),Z1902,Z1902⟩,⟨Z2825,(R Z6094 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z440,(R Z4316 u93 93),(R (R Z7445 u28 28) u80 80),Z440⟩,⟨(R (R Z1204 u20 20) u22 22),Z5029,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2072,(R Z5619 u107 107),Z2072,Z2072⟩,⟨Z3018,(R (R Z6312 u28 28) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z576,Z4655,(R Z7796 u116 116),Z576⟩,⟨Z1423,Z5370,Z1423,Z1423⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5759 u107 107),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3386,(R Z6534 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,Z6852,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4855 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1726 36),Z5470,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2560,Z5956,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3997,Z7140,(R u7 Z314 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4960,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1951,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1951,Z1951⟩,⟨(R (R Z2872 u117 117) u127 127),Z6140,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z473,(R Z4397 u93 93),(R (R Z7484 u80 80) u116 116),Z473⟩,⟨(R u84 Z1226 84),(R Z5051 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2126 121),(R Z5637 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6364 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z618,(R Z4727 u127 127),Z618,Z618⟩,⟨(R u30 Z1449 30),(R Z5388 u107 107),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2346,Z5786,Z2346,Z2346⟩,⟨Z3446,Z6588,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,Z6884,(R u65 Z63 65)⟩,⟨Z864,(R Z4873 u107 107),Z864,Z864⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R Z5493 u127 127),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,⟨(R Z2634 u35 35),(R Z5990 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u7 Z335 7),Z4091,(R Z7217 u28 28),(R u7 Z335 7)⟩,⟨(R u86 Z1118 86),(R Z4977 u93 93),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1976,(R Z5575 u93 93),Z1976,Z1976⟩,⟨Z2920,Z6200,Z2920,Z2920⟩⟩,⟨⟨Z492,(R Z4435 u107 107),(R Z7628 u116 116),Z492⟩,⟨(R u30 Z1293 30),Z5325,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2188,Z5710,Z2188,Z2188⟩,⟨Z3231,Z6428,Z3231,Z3231⟩⟩,⟨⟨Z657,Z4788,Z657,Z657⟩,⟨Z1558,Z5406,Z1558,Z1558⟩,⟨Z2407,(R (R Z5807 u107 107) u117 117),Z2407,Z2407⟩,⟨Z3505,(R Z6666 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3828,Z6909,(R Z162 u20 20)⟩,⟨(R u84 Z905 84),(R Z4890 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 (R Z1842 u35 35) 36),(R Z5511 u93 93),(R u36 (R Z1842 u35 35) 36),(R u36 (R Z1842 u35 35) 36)⟩,⟨Z2677,Z6028,Z2677,Z2677⟩⟩,⟨⟨(R Z386 u80 80),(R Z4279 u107 107),Z7284,(R Z386 u80 80)⟩,⟨(R u7 Z1148 7),Z5009,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5602,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2953 121),(R Z6256 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z546,Z4548,(R (R Z7761 u28 28) u116 116),Z546⟩,⟨Z1369,(R Z5343 u107 107),Z1369,Z1369⟩,⟨Z2252,Z5738,Z2252,Z2252⟩,⟨Z3337,Z6484,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),Z4808,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5423 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z5828 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3575,(R Z6712 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R Z6790 u80 80),(R u1 Z13 1)⟩,⟨Z773,Z4831,Z773,Z773⟩,⟨(R u65 Z1695 65),(R Z5455 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z5862 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u86 Z289 86),Z3883,(R Z7077 u80 80),(R u86 Z289 86)⟩,⟨(R Z969 u67 67),Z4946,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1922 u117 117),(R Z5544 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2829,Z6108,Z2829,Z2829⟩⟩,⟨⟨Z453,Z4351,(R (R (R Z7451 u28 28) u80 80) u116 116),Z453⟩,⟨(R u86 (R u84 Z1209 84) 86),(R Z5038 u117 117),(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨(R Z2079 u100 100),(R Z5623 u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3022 57),(R Z6328 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z586,(R Z4679 u117 117),Z7809,Z586⟩,⟨(R u84 Z1428 84),Z5375,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2294 u100 100),(R Z5770 u117 117),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3413,(R Z6550 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z6858,Z35⟩,⟨(R u1 Z827 1),(R Z4859 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1744,(R Z5476 u107 107),Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),Z5964,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z4019,Z7158,(R u71 Z318 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4964,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1956,(R Z5563 u93 93),Z1956,Z1956⟩,⟨(R Z2876 u127 127),Z6160,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z480,(R (R Z4407 u93 93) u117 117),(R Z7568 u28 28),Z480⟩,⟨(R u57 Z1239 57),(R Z5055 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5641,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6382,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z625,Z4738,Z625,Z625⟩,⟨Z1461,Z5394,Z1461,Z1461⟩,⟨(R u126 Z2382 126),(R Z5793 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,Z6600,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,Z6888,(R u65 Z67 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z4877,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z5497,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u99 Z2651 99),Z5998,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z339 7),Z4103,(R Z7253 u28 28),(R u7 Z339 7)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z4982 u107 107),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u7 Z1987 7),(R Z5579 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6218,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z503,Z4448,(R Z7692 u28 28),Z503⟩,⟨Z1322,(R Z5330 u93 93),Z1322,Z1322⟩,⟨(R Z2213 u35 35),Z5715,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3317,Z6436,Z3317,Z3317⟩⟩,⟨⟨(R u30 Z666 30),Z4793,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1568,Z5410,Z1568,Z1568⟩,⟨Z2412,(R (R Z5812 u107 107) u117 117),Z2412,Z2412⟩,⟨Z3521,Z6680,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3835,Z6923,Z194⟩,⟨(R u86 Z909 86),(R Z4894 u117 117),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1873,(R Z5515 u93 93),Z1873,Z1873⟩,⟨Z2731,Z6040,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z395 1),Z4289,(R Z7298 u80 80),(R u1 Z395 1)⟩,⟨(R u71 Z1163 71),Z5016,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2036 36),Z5606,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2957 121),Z6272,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,(R Z4585 u127 127),(R Z7767 u28 28),Z551⟩,⟨Z1375,Z5347,Z1375,Z1375⟩,⟨(R u36 Z2256 36),(R Z5742 u127 127),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3352,(R Z6496 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z4813 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u30 Z1608 30),(R (R Z5427 u93 93) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2459,(R (R Z5834 u117 117) u127 127),Z2459,Z2459⟩,⟨Z3609,Z6744,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z6840 u28 28),(R u1 Z18 1)⟩,⟨Z777,Z4835,Z777,Z777⟩,⟨(R u65 Z1703 65),(R Z5460 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z5866,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u86 Z293 86),Z3975,(R Z7097 u28 28),(R u86 Z293 86)⟩,⟨(R u84 Z1001 84),Z4950,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1928,(R Z5549 u93 93),Z1928,Z1928⟩,⟨Z2836,Z6120,Z2836,Z2836⟩⟩,⟨⟨Z459,(R Z4371 u93 93),(R Z7458 u80 80),Z459⟩,⟨Z1217,Z5042,Z1217,Z1217⟩,⟨(R u57 Z2086 57),(R Z5628 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6338 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4695 u117 117),(R Z7817 u116 116),(R Z593 u80 80)⟩,⟨Z1433,Z5379,Z1433,Z1433⟩,⟨(R (R Z2316 u46 46) u61 61),Z5776,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,(R (R Z6562 u28 28) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z6862,(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z4864 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R (R Z5480 u107 107) u127 127),Z1757,Z1757⟩,⟨(R Z2608 u116 116),Z5974,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4057,Z7166,(R u71 Z324 71)⟩,⟨(R Z1046 u22 22),(R Z4969 u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1965,(R Z5567 u93 93),Z1965,Z1965⟩,⟨Z2885,Z6172,Z2885,Z2885⟩⟩,⟨⟨Z484,(R Z4416 u93 93),(R Z7591 u28 28),Z484⟩,⟨(R u57 Z1251 57),Z5317,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2164,(R Z5646 u127 127),Z2164,Z2164⟩,⟨(R (R Z3123 u116 116) u128 128),Z6400,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z647,Z4746,Z647,Z647⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5398,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2390 126),(R Z5799 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,Z6614,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,Z6892,(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R Z4882 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1832 36),(R Z5502 u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u99 Z2659 99),Z6010,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z343 7),Z4256,Z7262,(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z4986,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z6226 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,(R Z4465 u127 127),(R Z7728 u116 116),Z519⟩,⟨Z1338,(R Z5334 u93 93),Z1338,Z1338⟩,⟨(R u36 Z2244 36),(R Z5723 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3321,Z6448,Z3321,Z3321⟩⟩,⟨⟨Z696,Z4797,Z696,Z696⟩,⟨Z1574,(R (R Z5414 u117 117) u127 127),Z1574,Z1574⟩,⟨Z2420,Z5817,Z2420,Z2420⟩,⟨Z3546,Z6690,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R Z7007 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),(R Z4899 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1883,(R Z5519 u93 93),Z1883,Z1883⟩,⟨(R (R Z2743 u54 54) u61 61),Z6060,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4297 u117 117),Z7372,(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5021 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2045,Z5611,Z2045,Z2045⟩,⟨(R u121 Z2961 121),(R Z6286 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z559,(R Z4603 u107 107),(R Z7774 u116 116),Z559⟩,⟨Z1388,(R Z5351 u127 127),Z1388,Z1388⟩,⟨(R u36 Z2260 36),Z5750,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3372,Z6512,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R Z4818 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5432,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5840,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3620,Z6759,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R (R Z6846 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z782,(R Z4850 u107 107),Z782,Z782⟩,⟨(R u36 Z1715 36),(R Z5464 u107 107),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2542 121),(R (R Z5870 u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3988,(R Z7129 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z1008 84),Z4955,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1946 u46 46),(R (R Z5553 u93 93) u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2848,(R Z6130 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z467,(R (R Z4387 u93 93) u107 107),(R (R Z7466 u80 80) u116 116),Z467⟩,⟨(R u86 Z1222 86),(R Z5046 u127 127),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u57 Z2099 57),Z5633,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3048 121),(R Z6348 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z605,(R Z4711 u117 117),(R Z7844 u116 116),Z605⟩,⟨(R u84 Z1438 84),(R Z5384 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,Z5780,Z2334,Z2334⟩,⟨Z3439,Z6572,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z6875,(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z4868 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z5488,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2613,Z5982,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),(R Z4068 u93 93),(R Z7197 u80 80),(R u71 Z331 71)⟩,⟨(R u86 Z1103 86),(R Z4973 u93 93),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1972,(R (R Z5571 u93 93) u127 127),Z1972,Z1972⟩,⟨(R (R Z2900 u54 54) u64 64),Z6188,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z488,Z4425,(R (R Z7595 u28 28) u116 116),Z488⟩,⟨(R u121 Z1276 121),Z5321,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,Z5650,Z2183,Z2183⟩,⟨(R u126 Z3204 126),(R Z6412 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,(R Z4750 u127 127),Z652,Z652⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5402 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2401,(R (R Z5803 u107 107) u117 117),Z2401,Z2401⟩,⟨Z3498,Z6626,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z6897,Z141⟩,⟨(R u86 (R u84 Z901 84) 86),Z4886,(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨(R u36 Z1836 36),Z5506,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2669 36),Z6020,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z364 71),Z4271,(R Z7270 u116 116),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z4990 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5598,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2949 121),Z6240,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z4528,(R Z7743 u28 28),(R (R Z541 u67 67) u107 107)⟩,⟨Z1355,(R Z5338 u93 93),Z1355,Z1355⟩,⟨Z2248,(R Z5731 u127 127),Z2248,Z2248⟩,⟨Z3325,Z6460,Z3325,Z3325⟩⟩,⟨⟨(R Z703 u94 94),Z4803,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1585,(R Z5418 u93 93),Z1585,Z1585⟩,⟨Z2431,Z5821,Z2431,Z2431⟩,⟨Z3564,(R Z6702 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R Z7043 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z4937,Z943,Z943⟩,⟨Z1894,(R Z5534 u93 93),Z1894,Z1894⟩,⟨(R u126 (R u86 Z2813 86) 126),Z6082,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4307,(R Z7390 u116 116),(R u65 Z428 65)⟩,⟨Z1177,(R (R Z5025 u107 107) u117 117),Z1177,Z1177⟩,⟨Z2054,Z5615,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6300 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4631,(R Z7789 u116 116),(R Z570 u28 28)⟩,⟨Z1392,Z5366,Z1392,Z1392⟩,⟨Z2281,(R Z5755 u107 107),Z2281,Z2281⟩,⟨Z3378,Z6524,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4822 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5436,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2485,(R Z5852 u127 127),Z2485,Z2485⟩,⟨Z3663,Z6771,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38300 ok38300)
