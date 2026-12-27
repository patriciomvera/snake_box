import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29252 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9060679780) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 918833288083767348) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 134702926315582) (lf 112713566560397) (lf 112713566560397)) (lf 679987)) (node (node (lf 1695889) (lf 7822284264148849655836) (lf 1695889) (lf 1695889)) (node (lf 8855301943827363070096) (lf 1144014369366933558) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 135804653068487) (lf 87970863480844) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 6862900449933387776138) (lf 92367030386728) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124558541550600218) (lf 1053947873035321408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 123709957996704) (lf 3285391)) (node (node (lf 810742502202319010) (lf 8486421102795223040044) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14161584323) (lf 8855401042256591503444) (lf 14161584323) (lf 14161584323)) (lf 1071986469458493610) (lf 98965107015732))) (node (node (node (lf 9463472261) (lf 6715371533333206204444) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 9371954894725486215220) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 891789701160681484) (lf 7449731143) (lf 7449731143)) (lf 958549)) (node (node (lf 10805715085) (lf 954848890963263516) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834789) (lf 8633995063081749282874) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120885321) (lf 1044926382410612748) (lf 8120885321) (lf 8120885321)) (lf 3522861)) (node (node (lf 10805829783) (lf 1035920281325846568) (lf 10805829783) (lf 10805829783)) (node (lf 4362575901) (lf 1035944469373550664) (lf 4362575901) (lf 4362575901)) (lf 1603345245796859940) (lf 3473789)) (node (node (lf 8486285992611741450374) (lf 1035922480349102124) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954875284410613892) (lf 9371999948313946046548) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826438324271) (lf 1080963975456096310))) (node (node (node (lf 756683911430455428) (lf 774704905868115996) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12819226791) (lf 7822284278442500816950) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 747687707224096804) (lf 62128917192777) (lf 62128917192777)) (lf 16577781975)) (node (node (lf 14161207443) (lf 6862999535715749363752) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9371999934020294885434) (lf 135801968320663) (lf 135801968320663)) (node (lf 14899888330) (lf 936856484565352516) (lf 14899888330) (lf 14899888330)) (lf 3408193)) (node (node (lf 864779649745649808) (lf 6863008545114027376684) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200686117047) (lf 128649974808648) (lf 140200686117047) (lf 140200686117047)) (lf 135805726941383) (lf 1053928083772227612)) (node (node (lf 128104447385737) (lf 7822257255745224917044) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 1053965466160939104) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9372026984762366017742) (lf 116557292929096))) (node (node (node (lf 95118293082253) (lf 7527091322972686172188) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607919) (lf 7896161326730020814902) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 891817188951375934) (lf 1745107) (lf 1745107)) (lf 14093884496544365527102)) (node (node (lf 118209782145171) (lf 8633913988392851816488) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362510377) (lf 9371864829330008408128) (lf 4362510377) (lf 4362510377)) (node (lf 140202833862863) (lf 1044931881579446308) (lf 140202833862863) (lf 140202833862863)) (lf 3514795)) (node (node (lf 12013887651) (lf 864785691287486508) (lf 12013887651) (lf 12013887651)) (node (lf 1581121) (lf 954875279242330188) (lf 1581121) (lf 1581121)) (lf 16108036264) (lf 92368305848360)) (node (node (lf 129205167038635) (lf 864790092555223092) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509461699) (lf 134703328747588) (lf 129206509461699) (lf 129206509461699)) (lf 132507057856721) (lf 954875280517398604)))) (node (node (node (node (lf 1597573) (lf 126452897874022) (lf 1597573) (lf 1597573)) (node (lf 11068316686594672508940) (lf 8634031088580233429044) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 130305886822541) (lf 15570567285) (lf 130305886822541) (lf 130305886822541)) (lf 2007251)) (node (node (lf 1302663) (lf 8855301932278463594524) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 8265006138411358617658) (lf 3959873587) (lf 3959873587)) (node (lf 999917328870719638) (lf 792714907673296908) (lf 999917328870719638) (lf 999917328870719638)) (lf 3473693)) (node (node (lf 1279055281468424204) (lf 918826689671823400) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 105015911211163) (lf 1053947873974894656) (lf 105015911211163) (lf 105015911211163)) (lf 7181475939) (lf 3457393)) (node (node (lf 810742502202318980) (lf 7896161321232462676012) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15235342531) (lf 8486511196778003169364) (lf 15235342531) (lf 15235342531)) (lf 15906726093) (lf 98965375615028))) (node (node (node (lf 10000375941) (lf 6641602571436743295004) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 98964100382772) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 10738647176) (lf 14966989007) (lf 14966989007)) (lf 2023543)) (node (node (lf 11879456905) (lf 1035913683048103964) (lf 11879456905) (lf 11879456905)) (node (lf 134152566751396) (lf 954865382295502906) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120967253) (lf 114359276830800) (lf 8120967253) (lf 8120967253)) (lf 3424565)) (node (node (lf 12819095707) (lf 6715425585324827770924) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 1144030862041055304) (lf 1564735) (lf 1564735)) (lf 13208400242012121219110) (lf 3383707)) (node (node (lf 1384489) (lf 1144008871808794668) (lf 1384489) (lf 1384489)) (node (lf 116561924366468) (lf 8634085150467459645526) (lf 116561924366468) (lf 116561924366468)) (lf 132507192090799) (lf 102263642062906))) (node (node (node (lf 92368641532038) (lf 7084360458003596869660) (lf 92368641532038) (lf 92368641532038)) (node (lf 35737416605737) (lf 918834384642572342) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353741) (lf 792724803009511462) (lf 132506252353741) (lf 132506252353741)) (lf 1040507)) (node (node (lf 117108525670547) (lf 8264952085320225423400) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 963875879145504832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122059885199514) (lf 909834886935298116) (lf 122059885199514) (lf 122059885199514)) (lf 3293511)) (node (node (lf 1008911880453079184) (lf 7822239236948668891180) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911309471) (lf 1053968763756265544) (lf 105015911309471) (lf 105015911309471)) (lf 9076870068535266394310) (lf 1144000076319801372)) (node (node (lf 8560081976655523119240) (lf 8855274923874838855732) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4899528773) (lf 128650914381924) (lf 4899528773) (lf 4899528773)) (lf 9372026984762097385646) (lf 123154631229512))) (node (node (node (lf 112711552835717) (lf 819740902141902876) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 954863184614424630) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 936856483760046148) (lf 14430134467) (lf 14430134467)) (lf 140204243271902)) (node (node (lf 963870385950048390) (lf 7896071247040891846696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120606761) (lf 8486457142587358347328) (lf 8120606761) (lf 8120606761)) (node (lf 14967038111) (lf 7231979454286396899370) (lf 14967038111) (lf 14967038111)) (lf 3457381)) (node (node (lf 29140078370853) (lf 8486367059599694495788) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702576) (lf 112158239916108) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 13355992209000575352874) (lf 94567328710700)) (node (node (lf 129205167022243) (lf 963869282075738164) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 134700107661324) (lf 44535388921925) (lf 44535388921925)) (lf 1085498367919587504) (lf 1053958870097805396)))) (node (node (node (node (lf 1204363) (lf 128651921129578) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 963869283015376948) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 127555160989744) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023603)) (node (node (lf 1695903) (lf 963856087936204828) (lf 1695903) (lf 1695903)) (node (lf 12148170899) (lf 8855301948771138011194) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 909808497985142796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943)) (node (node (lf 87971467575444) (lf 954855486690852904) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155389082) (lf 954875276826345544) (lf 104466155389082) (lf 104466155389082)) (lf 15504007331) (lf 3252619)) (node (node (lf 88859811084653856798556166) (lf 954857687056285740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1035944469373681748) (lf 1613893) (lf 1613893)) (lf 15906480301) (lf 864791193073483830))) (node (node (node (lf 13221666949) (lf 774704902646890524) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 1053941276905127988) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 104463672082494) (lf 16040714443) (lf 16040714443)) (lf 8523800679)) (node (node (lf 14027202705) (lf 1053928082765594652) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 1008908579166224442) (lf 1499191) (lf 1499191)) (node (lf 991317) (lf 122056529313886) (lf 991317) (lf 991317)) (lf 3178809)) (node (node (lf 14966841503) (lf 7527082324569524437036) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 1080981565829988424) (lf 69823216705591) (lf 69823216705591)) (lf 135805726957799) (lf 810733703893778460)) (node (node (lf 3288670245) (lf 7822239241346715402292) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 1035945570093285462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203907735727) (lf 963875882433953856))) (node (node (node (lf 614411) (lf 7896017197248293535772) (lf 614411) (lf 614411)) (node (lf 91880723694654925561987088) (lf 100062269603894) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898670284) (lf 792727002032767018) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 208915397509180)) (node (node (lf 117110136348821) (lf 8855247895680004816936) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421737) (lf 1053947873035092032) (lf 3691421737) (lf 3691421737)) (node (lf 105785658228184424395685918) (lf 127557308694608) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457357)) (node (node (lf 2886000675) (lf 9371765739143089799212) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833775) (lf 1080992560946430024) (lf 140200551833775) (lf 140200551833775)) (lf 9076870068535266164902) (lf 92368037019688)) (node (node (lf 1400875) (lf 7527136372163099492404) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 1053968764695822438) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 202317723713616) (lf 126453166161992))) (node (node (node (lf 7527046280383705464964) (lf 8264979100320919928860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607913) (lf 1008906380142968886) (lf 132504104607913) (lf 132504104607913)) (node (lf 1531287650685304900) (lf 1071965572093034566) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1148553160883421374)) (node (node (lf 32437673631771) (lf 9371810772940340330536) (lf 32437673631771) (lf 32437673631771)) (node (lf 991297) (lf 8265105220901695832128) (lf 991297) (lf 991297)) (node (lf 140202699579551) (lf 1071984267414585406) (lf 140202699579551) (lf 140202699579551)) (lf 3424615)) (node (node (lf 55528894275589) (lf 9371810775139363586092) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953567392) (lf 1053954471044661324) (lf 12953567392) (lf 12953567392)) (lf 131407546245291) (lf 819754097288069172)) (node (node (lf 8633913990596238000266) (lf 1080962874132201524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104516) (lf 127552745070604) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 974965) (lf 1053959969877868630)))) (node (node (node (node (lf 1597587) (lf 131950724448368) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 1008905279289163828) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 82472768438284) (lf 5436465223) (lf 5436465223)) (lf 1108019663920054450)) (node (node (lf 3288473613) (lf 8633995046589074866204) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 963872580610621498) (lf 12550824099) (lf 12550824099)) (node (lf 712789) (lf 1071938084570775564) (lf 712789) (lf 712789)) (lf 3309867)) (node (node (lf 4228112411) (lf 963862687287787560) (lf 4228112411) (lf 4228112411)) (node (lf 4094124077) (lf 1144026463994478664) (lf 4094124077) (lf 4094124077)) (lf 55531981545509) (lf 3375485)) (node (node (lf 127005338443943) (lf 1035922479141126188) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042086981) (lf 1144030862041186388) (lf 55531042086981) (lf 55531042086981)) (lf 69826572574827) (lf 963870385144250422))) (node (node (node (lf 1122439) (lf 774704904525938716) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 7084387493895012302902) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 122055858126942) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 12013707411) (lf 6641602578033813061672) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 1144016568390025274) (lf 105015642841239) (lf 105015642841239)) (node (lf 991305) (lf 127554490105894) (lf 991305) (lf 991305)) (lf 3440955)) (node (node (lf 106113677893777) (lf 810742497637990444) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405471) (lf 1053965465221333064) (lf 106115691405471) (lf 106115691405471)) (lf 128108608413863) (lf 954848891969896476)) (node (node (lf 128104984289447) (lf 819754096281436212) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023044291) (lf 1080987063388242016) (lf 127008023044291) (lf 127008023044291)) (lf 140203773485263) (lf 1053947874981527616))) (node (node (node (lf 1663115) (lf 810733702887145500) (lf 1663115) (lf 1663115)) (node (lf 106114751783085) (lf 1144014369366540342) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653840) (lf 891809492369981488) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 69826438225983)) (node (node (lf 954862087519248530) (lf 819747495990444072) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120705079) (lf 7822338327135587500096) (lf 8120705079) (lf 8120705079)) (node (lf 15101321375) (lf 127555161292848) (lf 15101321375) (lf 15101321375)) (lf 3490133)) (node (node (lf 15235063971) (lf 8633913990591875072044) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751548574) (lf 1144046255204073544) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 131957033582760) (lf 1035920282600914984)) (node (node (lf 96218878664867) (lf 864790091213045812) (lf 96218878664867) (lf 96218878664867)) (node (lf 13758980291) (lf 1144042956669255786) (lf 13758980291) (lf 13758980291)) (lf 132507192107241) (lf 9060679752))) (node (node (node (lf 1187979) (lf 837755300651417628) (lf 1187979) (lf 1187979)) (node (lf 8855301943827497320616) (lf 1035927977907241014) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1098995421161226388) (lf 1071971069651173456) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3383707)) (node (node (lf 10537361555) (lf 92365688209448) (lf 10537361555) (lf 10537361555)) (node (lf 34638710399019) (lf 1008911876358930496) (lf 34638710399019) (lf 34638710399019)) (lf 123710025113761) (lf 3441003)) (node (node (lf 99517413531813) (lf 1080958476085690412) (lf 99517413531813) (lf 99517413531813)) (node (lf 5033730115) (lf 8265105231896812109908) (lf 5033730115) (lf 5033730115)) (lf 131407411765419) (lf 954862086109429812)) (node (node (lf 26941055131661) (lf 7896125296833490157620) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 134705073782878) (lf 114912724082885) (lf 114912724082885)) (lf 1007699) (lf 123154362990688))))) (node (node (node (node (node (lf 1138821) (lf 9329115236) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 7896161325630509187124) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 134704134275152) (lf 130305886871693) (lf 130305886871693)) (lf 111830139851395718072385586)) (node (node (lf 1302667) (lf 7896071240443822080028) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 864793387868880954) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 738671712144752652) (lf 122609976533143) (lf 122609976533143)) (lf 3293455)) (node (node (lf 1286173) (lf 1144006672785145896) (lf 1286173) (lf 1286173)) (node (lf 94905178115550791936065562) (lf 1080969471202197568) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15101198496) (lf 3375473)) (node (node (lf 774711505958748292) (lf 8633995055385167888428) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15235326147) (lf 963886876543598676) (lf 15235326147) (lf 15235326147)) (lf 1062978719843958954) (lf 98965375451188))) (node (node (node (lf 10000343173) (lf 7084306414808068325404) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 1035926877187637300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 10067542152) (lf 7449862223) (lf 7449862223)) (lf 958517)) (node (node (lf 11879456909) (lf 9371900838335818137628) (lf 11879456909) (lf 11879456909)) (node (lf 4094074917) (lf 918836586618650682) (lf 4094074917) (lf 4094074917)) (node (lf 712777) (lf 7231979437793722482700) (lf 712777) (lf 712777)) (lf 3211569)) (node (node (lf 12819112095) (lf 1053934679835361320) (lf 12819112095) (lf 12819112095)) (node (lf 4094074925) (lf 1053958868151468104) (lf 4094074925) (lf 4094074925)) (lf 1892455) (lf 3506557)) (node (node (lf 8486322021408760414342) (lf 1053936878858616876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112163408068740) (lf 1080980466855444564) (lf 112163408068740) (lf 112163408068740)) (lf 132507192090855) (lf 100064618807350))) (node (node (node (lf 79174032212100) (lf 9371720694350722990108) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 864791190724673590) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 765702105733611556) (lf 123709085573325) (lf 123709085573325)) (lf 16577781943)) (node (node (lf 12013756563) (lf 7084360464600666636328) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 1080966173204283450) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14899888282) (lf 936859783100235850) (lf 14899888282) (lf 14899888282)) (lf 3522881)) (node (node (lf 1008894837821505680) (lf 7084369473998944649260) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200686117039) (lf 131948912345160) (lf 140200686117039) (lf 140200686117039)) (lf 135805726941351) (lf 1080949681536499740)) (node (node (lf 128104984289417) (lf 8264979113515059462196) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035945575865442438) (lf 1080987063925211232) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9372026984762366017710) (lf 116557561364552))) (node (node (node (lf 112710479126669) (lf 7822239228152575868956) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766697) (lf 8265096208204882935862) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916739) (lf 936853185225162814) (lf 14295916739) (lf 14295916739)) (lf 140204310388927)) (node (node (lf 118209782210711) (lf 837761897721184296) (lf 118209782210711) (lf 118209782210711)) (node (lf 532533) (lf 7896161332227578953792) (lf 532533) (lf 532533)) (node (lf 140202833862815) (lf 1071984265669754916) (lf 140202833862815) (lf 140202833862815)) (lf 3375461)) (node (node (lf 15235113123) (lf 7527136367765052981292) (lf 15235113123) (lf 15235113123)) (node (lf 4362592317) (lf 1008918474770874444) (lf 4362592317) (lf 4362592317)) (lf 61030076604459) (lf 1144006673658003496)) (node (node (lf 102816082649251) (lf 9371810779537410097204) (lf 102816082649251) (lf 102816082649251)) (node (lf 15772278987) (lf 16442884232) (lf 15772278987) (lf 15772278987)) (lf 132507057856689) (lf 112159515148364)))) (node (node (node (node (lf 1204359) (lf 126453166309478) (lf 1204359) (lf 1204359)) (node (lf 11068316684945203691532) (lf 954862085102796852) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062963875027697860) (lf 16443572384) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007219)) (node (node (lf 1433735) (lf 864776898415689756) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 864793389747929146) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 855765302456598540) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3490077)) (node (node (lf 156134677913612) (lf 8855355982071061905448) (lf 156134677913612) (lf 156134677913612)) (node (lf 102816351084699) (lf 9371999937318829768768) (lf 102816351084699) (lf 102816351084699)) (lf 7181492323) (lf 3482023)) (node (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 8634085149367948017748) (lf 14161633475) (lf 14161633475)) (lf 15906726061) (lf 1144013270459334708))) (node (node (node (lf 11074117765) (lf 6715389547731715719196) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 1144013269855141940) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 91269532549158) (lf 16040730831) (lf 16040730831)) (lf 8523817079)) (node (node (lf 14026940553) (lf 1053928081826021404) (lf 14026940553) (lf 14026940553)) (node (lf 134152566751380) (lf 8634031091878768312378) (lf 134152566751380) (lf 134152566751380)) (node (lf 794709) (lf 15570485396) (lf 794709) (lf 794709)) (lf 3473717)) (node (node (lf 14966579355) (lf 6862999537914772619308) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244535) (lf 1008923970718318664) (lf 35738356244535) (lf 35738356244535)) (lf 131407277777123) (lf 3408255)) (node (node (lf 26940786663461) (lf 7084369478396991160372) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 1008923972329013334) (lf 1630279) (lf 1630279)) (lf 140203907735783) (lf 102263910498362))) (node (node (node (lf 106507) (lf 810733699665920028) (lf 106507) (lf 106507)) (node (lf 62125695672361) (lf 954863182198407222) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556881) (lf 891803994811842598) (lf 123709085556881) (lf 123709085556881)) (lf 1007723)) (node (node (lf 117110136283283) (lf 810740298614734888) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 1008911876090298432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 936856484699570244) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 1008911880453062800) (lf 819749696892747820) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 140200551866551) (lf 1080990361923141704) (lf 140200551866551) (lf 140200551866551)) (lf 9076870068535266394278) (lf 774711504212951080)) (node (node (lf 1044928033423917192) (lf 837768494790950964) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436416071) (lf 1144042956669141092) (lf 5436416071) (lf 5436416071)) (lf 9372022478413690945710) (lf 9060515912))) (node (node (node (lf 112711552966797) (lf 7084387479601361141788) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 963870383869182006) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 127556503273540) (lf 14430134419) (lf 14430134419)) (lf 140204243271870)) (node (node (lf 963870386419851398) (lf 864783494143279144) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 991285) (lf 8634031095177303195712) (lf 991285) (lf 991285)) (node (lf 17114587343) (lf 8781505956480817807402) (lf 17114587343) (lf 17114587343)) (lf 3506533)) (node (node (lf 55528357437477) (lf 8633941012189639344172) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691323553) (lf 1144026463994675276) (lf 106115691323553) (lf 106115691323553)) (lf 13355992207350703931434) (lf 94567060504620)) (node (node (lf 6862972516324592599178) (lf 1008905279020531764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 81373256704012) (lf 44535388921869) (lf 44535388921869)) (lf 1085498367919390896) (lf 116557293224020)))) (node (node (node (node (lf 1335435) (lf 128652189565034) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8634040095779488186420) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 1103489673596534846) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1859795)) (node (node (lf 1695919) (lf 1008892084880998428) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 864793391090106426) (lf 12550856883) (lf 12550856883)) (node (lf 6510272597) (lf 936830095749414924) (lf 6510272597) (lf 6510272597)) (lf 3260711)) (node (node (lf 87971467575436) (lf 8634031081983163662376) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816283967642) (lf 1035940071326974024) (lf 102816283967642) (lf 102816283967642)) (lf 15772442819) (lf 3449251)) (node (node (lf 100616656707747) (lf 8634040091381441675308) (lf 100616656707747) (lf 100616656707747)) (node (lf 46734412161093) (lf 1053958868151599188) (lf 46734412161093) (lf 46734412161093)) (lf 1080994218401956012) (lf 100064618414134))) (node (node (node (lf 13221798021) (lf 7527046286976412385308) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 9371999930721760002100) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 108861718593606) (lf 14966972615) (lf 14966972615)) (lf 8523800663)) (node (node (lf 7674638256168252833928) (lf 9371999917527620468764) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228309043) (lf 1035930175722520634) (lf 4228309043) (lf 4228309043)) (node (lf 8120967241) (lf 765702106538917924) (lf 8120967241) (lf 8120967241)) (lf 3227961)) (node (node (lf 106113677910173) (lf 7822230229749414133804) (lf 106113677910173) (lf 106113677910173)) (node (lf 96111964126363120197550110) (lf 117655797940296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 131407277777095) (lf 819740903148535836)) (node (node (lf 97318121824421) (lf 8264961099116549947444) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217821735768159698950) (lf 1053959968602800214) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203773485287) (lf 1008911878976176192))) (node (node (node (lf 1155211) (lf 8264952078723155656732) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491191848) (lf 1053942375476953142) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1008921229322190992) (lf 891806193835098154) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2007277)) (node (node (lf 117110136283269) (lf 810740299956912168) (lf 117110136283269) (lf 117110136283269)) (node (lf 450613) (lf 1080969471201968192) (lf 450613) (lf 450613)) (node (lf 15101321431) (lf 130857454190702) (lf 15101321431) (lf 15101321431)) (lf 3490125)) (node (node (lf 11208532131) (lf 7084387488397454164012) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 128650914381896) (lf 140200551833759) (lf 140200551833759)) (lf 9076870067985174806694) (lf 918826692289069096)) (node (node (lf 58827831877675) (lf 7822284277342989189172) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328513094792527882) (lf 1080990362460094566) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 202317723713584) (lf 128652189450312))) (node (node (node (lf 7527046286980976582794) (lf 837755299309240348) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030800529) (lf 1053942375477182518) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112149942421) (lf 936859782294929482) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 102815008792731) (lf 918826688061177896) (lf 102815008792731) (lf 102815008792731)) (node (lf 991273) (lf 8634040102376557953088) (lf 991273) (lf 991273)) (node (lf 9371954918370892693662) (lf 1071984267817238596) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3457383)) (node (node (lf 95119098552483) (lf 954857684640268332) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115624206496) (lf 9371999943915899535436) (lf 106115624206496) (lf 106115624206496)) (lf 130307900137643) (lf 864790093561856052)) (node (node (lf 8633913991695749628042) (lf 98964100153396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104460) (lf 16442900628) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 958563) (lf 1080981567642140758)))) (node (node (node (node (lf 1597603) (lf 139647037456504) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 8634085131775761973300) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 738667313829806092) (lf 7449747535) (lf 7449747535)) (lf 2007157)) (node (node (lf 5435957261) (lf 918820093944234012) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1008908577555415098) (lf 12550824083) (lf 12550824083)) (node (lf 6510272585) (lf 882787999732498444) (lf 6510272585) (lf 6510272585)) (lf 3375405)) (node (node (lf 6375596059) (lf 8855446054063609479208) (lf 6375596059) (lf 6375596059)) (node (lf 4094124061) (lf 963886874261880904) (lf 4094124061) (lf 4094124061)) (lf 1603345245797105732) (lf 3391869)) (node (node (lf 127005875314855) (lf 1053936877919043628) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289283) (lf 8634112170965712289876) (lf 117111747289283) (lf 117111747289283)) (lf 69826572574823) (lf 1008906381149601846))) (node (node (node (lf 1237127) (lf 8486276978811053899804) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 837769591081353270) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 15570485384) (lf 53331750395977) (lf 53331750395977)) (lf 17114783975)) (node (node (lf 14161191059) (lf 7084324435803647606824) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1035930176930496570) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005339) (lf 127554758541354) (lf 14967005339) (lf 14967005339)) (lf 3473723)) (node (node (lf 123705863938193) (lf 8633886968994110799916) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200686117051) (lf 1080987063388209224) (lf 140200686117051) (lf 140200686117051)) (lf 131407143526599) (lf 963856091224653852)) (node (node (lf 128104447402121) (lf 9371765743541136310324) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023109831) (lf 123153356193888) (lf 127008023109831) (lf 127008023109831)) (lf 140203773485231) (lf 105562176946240))) (node (node (node (lf 1155085) (lf 6863008536317934354460) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 918834386253217846) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 936845488643768368) (lf 1728595) (lf 1728595)) (lf 14093884496544902529118)) (node (node (lf 954862087049461892) (lf 8264961092519480180776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 450601) (lf 918839883811356736) (lf 450601) (lf 450601)) (node (lf 123710025162959) (lf 127556503470148) (lf 123710025162959) (lf 123710025162959)) (lf 3162463)) (node (node (lf 11476983971) (lf 8855274919476792344620) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588751483038) (lf 139646433427528) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131957033582760) (lf 1053934681110429736)) (node (node (lf 102816082665643) (lf 8486367063997741006900) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206375243971) (lf 1144046255204139120) (lf 129206375243971) (lf 129206375243971)) (lf 132507192107217) (lf 9329115208))) (node (node (node (lf 1187975) (lf 9371783744745506291740) (lf 1187975) (lf 1187975)) (node (lf 8855234388183685070992) (lf 1053942376416755766) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134154714382484) (lf 130857454076014) (lf 134154714382484) (lf 134154714382484)) (lf 3195149)) (node (node (lf 12550643867) (lf 1035920280117641256) (lf 12550643867) (lf 12550643867)) (node (lf 34638576050203) (lf 8634085138372831739968) (lf 34638576050203) (lf 34638576050203)) (lf 15101313232) (lf 3457387)) (node (node (lf 95119098552453) (lf 94566053642284) (lf 95119098552453) (lf 95119098552453)) (node (lf 5033746499) (lf 963886875201421396) (lf 5033746499) (lf 5033746499)) (lf 129207851638955) (lf 954862086377865268)) (node (node (lf 33538124898341) (lf 8265060178308352278580) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323595) (lf 16443572372) (lf 130306155323595) (lf 130306155323595)) (lf 1007667) (lf 123154631426144))))) (node (node (node (node (node (lf 1204357) (lf 139647037456484) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 8265096207105371308084) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 134703329050692) (lf 130306155323589) (lf 130306155323589)) (lf 2023669)) (node (node (lf 1433739) (lf 864776897073512476) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 7822284280641524072506) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 747678911399510028) (lf 135804116066455) (lf 135804116066455)) (lf 3375389)) (node (node (lf 156134677913626) (lf 7822338313941447966760) (lf 156134677913626) (lf 156134677913626)) (node (lf 105015911276715) (lf 105561170149440) (lf 105015911276715) (lf 105015911276715)) (lf 1859683) (lf 3408241)) (node (node (lf 810740302977712260) (lf 918828890037256236) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13624729795) (lf 9371909876321398472788) (lf 13624729795) (lf 13624729795)) (lf 1071985919098699946) (lf 1053941277911760948))) (node (node (node (lf 11074084997) (lf 7822176177757792567324) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 1053941275965554740) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 130851816931438) (lf 14027448523) (lf 14027448523)) (lf 2007253)) (node (node (lf 14026940557) (lf 8634085118581622439964) (lf 14026940557) (lf 14026940557)) (node (lf 11363716799950764785700) (lf 7896161328929044070458) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 991319) (lf 1071984264059142156) (lf 991319) (lf 991319)) (lf 3244337)) (node (node (lf 14966595743) (lf 1080956277599633448) (lf 14966595743) (lf 14966595743)) (node (lf 4094074909) (lf 1080980466318344264) (lf 4094074909) (lf 4094074909)) (lf 61029808136231) (lf 3539325)) (node (node (lf 8486322024707362447494) (lf 9371999926323713490988) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 116561454579844) (lf 1144030862041350228) (lf 116561454579844) (lf 116561454579844)) (lf 140203907735787) (lf 100064887242806))) (node (node (node (lf 756683911430455428) (lf 6715425576528734748700) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040583343) (lf 8633941017687197483062) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 792723703497883684) (lf 132505178595533) (lf 132505178595533)) (lf 16577650871)) (node (node (lf 14161240211) (lf 810740296735686696) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161190) (lf 1144016568390189114) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14899822746) (lf 15570567318) (lf 14899822746) (lf 14899822746)) (lf 3547567)) (node (node (lf 1008911880453079196) (lf 819749695013699628) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 140200686117023) (lf 8053882952) (lf 140200686117023) (lf 140200686117023)) (lf 131407143297191) (lf 85770967646236)) (node (node (lf 792726454291169416) (lf 837768493448773684) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486466157489704943750) (lf 1144037459111116896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8855513644349823500462) (lf 117656804573256))) (node (node (node (lf 112711552868493) (lf 819740900799725596) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390276241) (lf 954863183272247350) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916691) (lf 127556100620350) (lf 14295916691) (lf 14295916691)) (lf 140204310257855)) (node (node (lf 819742003734659206) (lf 864783492264230952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120705077) (lf 8265096213702441074752) (lf 8120705077) (lf 8120705077)) (node (lf 14967038159) (lf 1044931881713664038) (lf 14967038159) (lf 14967038159)) (lf 3391845)) (node (node (lf 8338730055520019054755) (lf 7822284272944942678060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592305) (lf 1035940071327170636) (lf 4362592305) (lf 4362592305)) (lf 13355992209000575549514) (lf 810742499986800684)) (node (node (lf 129204361715875) (lf 918833285130944564) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772246211) (lf 15570370683) (lf 15772246211) (lf 15772246211)) (lf 132507057660081) (lf 1008922873824018516)))) (node (node (node (node (lf 1335431) (lf 1080992562489983082) (lf 1335431) (lf 1335431)) (node (lf 11068316686594672459788) (lf 9371900851529957670964) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 936861435992506508) (lf 15570567291) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023651)) (node (node (lf 1695879) (lf 9371810766343270563868) (lf 1695879) (lf 1695879)) (node (lf 12550840499) (lf 8486367067296275890234) (lf 12550840499) (lf 12550840499)) (node (lf 1108003719927611542) (lf 882786900220870668) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522845)) (node (node (lf 88521223397525) (lf 918826691014000680) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155454634) (lf 1080969471739166784) (lf 104466155454634) (lf 104466155454634)) (lf 15772475619) (lf 3359091)) (node (node (lf 56628540153895) (lf 954857685714108460) (lf 56628540153895) (lf 56628540153895)) (node (lf 15235375299) (lf 1008922872817385556) (lf 15235375299) (lf 15235375299)) (lf 16175177933) (lf 1144013270727770164))) (node (node (node (lf 13221601413) (lf 6862963500321660567580) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 8634112153373526245428) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 93468555804714) (lf 13893198023) (lf 13893198023)) (lf 8121147495)) (node (node (lf 11879587985) (lf 85769960849436) (lf 11879587985) (lf 11879587985)) (node (lf 1098977826827436180) (lf 954865383637680186) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120868937) (lf 104464343269438) (lf 8120868937) (lf 8120868937)) (lf 3506485)) (node (node (lf 12819095703) (lf 7084360466799689891884) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956091) (lf 117654455763016) (lf 69823350956091) (lf 69823350956091)) (lf 128108608643271) (lf 3441023)) (node (node (lf 2751782949) (lf 819754093060210740) (lf 2751782949) (lf 2751782949)) (node (lf 56630687899719) (lf 9371954913417183887446) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058063) (lf 105562176553024))) (node (node (node (lf 221195) (lf 7527082315773431414812) (lf 221195) (lf 221195)) (node (lf 62126769446957) (lf 963870381587365942) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 936839991085629478) (lf 132505178579089) (lf 132505178579089)) (lf 1007675)) (node (node (lf 99516339626117) (lf 8486313014205142695976) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 105559827742784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 127556503388228) (lf 69825498701911) (lf 69825498701911)) (lf 3391821)) (node (node (lf 2617548835) (lf 8633895976193365557292) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 126451891093576) (lf 140200551866543) (lf 140200551866543)) (lf 8781695141208057757862) (lf 810740300963545128)) (node (node (lf 1044931881915957384) (lf 9371783757939645825076) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436416069) (lf 131949449314404) (lf 5436416069) (lf 5436416069)) (lf 1974385) (lf 9328951368))) (node (node (node (lf 6346382602072256233604) (lf 7822257242551085383708) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833297) (lf 1008906378800791606) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728707) (lf 936857583271673926) (lf 1728707) (lf 1728707)) (lf 140204243140798)) (node (node (lf 7896026205551422750854) (lf 8633941009990616088616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532521) (lf 954868682172563520) (lf 532521) (lf 532521)) (node (lf 17114587295) (lf 1071984266072408106) (lf 17114587295) (lf 17114587295)) (lf 3539301)) (node (node (lf 55528894308389) (lf 8855301941074556616748) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624206496) (lf 1035940072535146572) (lf 106115624206496) (lf 106115624206496)) (lf 131407546245347) (lf 94567060668460)) (node (node (lf 8633859947400709554314) (lf 98962757976116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 87970326421516) (lf 42336231399437) (lf 42336231399437)) (lf 1085498367650955440) (lf 116557561659476)))) (node (node (node (node (lf 1597579) (lf 1144042957273284714) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 963869284357554228) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 130857453920366) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 7600842271574581133446) (lf 85769960620060) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 9371810782835944980538) (lf 12282388643) (lf 12282388643)) (node (lf 5839167561) (lf 999880490532716556) (lf 5839167561) (lf 5839167561)) (lf 3309863)) (node (node (lf 86321998758028) (lf 954855488033030184) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362575931) (lf 1053954470104891464) (lf 4362575931) (lf 4362575931)) (lf 15772442787) (lf 3187075)) (node (node (lf 127004935774371) (lf 963864886311043116) (lf 127004935774371) (lf 127004935774371)) (node (lf 55530505183301) (lf 1080980466318475348) (lf 55530505183301) (lf 55530505183301)) (lf 1957999) (lf 954863185889493046))) (node (node (node (lf 319495) (lf 7822194192156302082076) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 1080962874669400116) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 111060741849162) (lf 16040714439) (lf 16040714439)) (lf 8523800631)) (node (node (lf 10134659219) (lf 1080949680529866780) (lf 10134659219) (lf 10134659219)) (node (lf 4228309031) (lf 1080966172667314234) (lf 4228309031) (lf 4228309031)) (node (lf 794697) (lf 792723704303190052) (lf 794697) (lf 794697)) (lf 3359035)) (node (node (lf 123705863954589) (lf 7896017206044386557996) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691405495) (lf 1144031961552699464) (lf 106115691405495) (lf 106115691405495)) (lf 131407277777063) (lf 864776899422322716)) (node (node (lf 92919941079177) (lf 819754094939258932) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393151171) (lf 1080981566367072342) (lf 118211393151171) (lf 118211393151171)) (lf 131407411994831) (lf 105562176782400))) (node (node (node (lf 1269899) (lf 810733701544968220) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491159056) (lf 1080963973643829302) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080978823360118928) (lf 936842190108885034) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1999084)) (node (node (lf 810733704834072708) (lf 9371756729744811786280) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120623157) (lf 105561169920064) (lf 8120623157) (lf 8120623157)) (node (lf 15101321423) (lf 127554087501850) (lf 15101321423) (lf 15101321423)) (lf 3539277)) (node (node (lf 11476967587) (lf 7822257251347178405932) (lf 11476967587) (lf 11476967587)) (node (lf 7084410014100092207262) (lf 1144042956669141064) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 132506789404841) (lf 92368037249064)) (node (node (lf 90067113590792198824411146) (lf 7896071253637961613364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 1144040757646000230) (lf 13893214411) (lf 13893214411)) (lf 1657386792661942320) (lf 131950455947336))) (node (node (node (lf 7527046286980775231620) (lf 8633913981795782049820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607889) (lf 100063612010550) (lf 132504104607889) (lf 132504104607889)) (node (lf 134154714497220) (lf 127556905926730) (lf 134154714497220) (lf 134154714497220)) (lf 3416479)) (node (node (lf 10671595675) (lf 954855485617012776) (lf 10671595675) (lf 10671595675)) (node (lf 11511308769138041061416) (lf 963875881427320896) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1843297) (lf 1071984267951456326) (lf 1843297) (lf 1843297)) (lf 3359083)) (node (node (lf 99517145063587) (lf 963864884029227052) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953452704) (lf 1080976068808933452) (lf 12953452704) (lf 12953452704)) (lf 131407411962059) (lf 864790093830291508)) (node (node (lf 26941055131685) (lf 1144013269854912564) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 16442982548) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 974947) (lf 117656804851798)))) (node (node (node (node (lf 7158066364012550996100) (lf 139647305891960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 792728653582860428) (lf 8855446060660679245876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 765688911594078220) (lf 5302214727) (lf 5302214727)) (lf 991349)) (node (node (lf 5436219409) (lf 954848889621086236) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 102262635036730) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967255) (lf 909809597496770572) (lf 8120967255) (lf 8120967255)) (lf 3391789)) (node (node (lf 6375858207) (lf 1008898683561574440) (lf 6375858207) (lf 6375858207)) (node (lf 4362575925) (lf 1008922871206674504) (lf 4362575925) (lf 4362575925)) (lf 1603345245797105700) (lf 3416479)) (node (node (lf 127005875298467) (lf 94566053871660) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289221) (lf 1035944470581657684) (lf 117111747289221) (lf 117111747289221)) (lf 69826438324327) (lf 1008906381418037302))) (node (node (node (lf 1368199) (lf 8633850931400998748188) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 837769594302578742) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 130851951149166) (lf 62127843418185) (lf 62127843418185)) (lf 17114783959)) (node (node (lf 10403111059) (lf 774711502937882664) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 8855491099955487916090) (lf 135802505322663) (lf 135802505322663)) (node (lf 14966939803) (lf 127555161194544) (lf 14966939803) (lf 14966939803)) (lf 3522875)) (node (node (lf 123708011454621) (lf 810742498980167724) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691372719) (lf 123153356161096) (lf 106115691372719) (lf 106115691372719)) (lf 131407143526567) (lf 1008892087498440732)) (node (node (lf 97318121808009) (lf 7084387492795500675124) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583311200390) (lf 1144037459110953056) (lf 963883583311200390) (lf 963883583311200390)) (lf 140203773452495) (lf 105562445381696))) (node (node (node (lf 42334217805837) (lf 7084369465202851627036) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783081) (lf 8633995060882726027318) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 127555161096240) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529086)) (node (node (lf 7822230220957683957892) (lf 819747499211669544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120623145) (lf 8633995066380284166208) (lf 8120623145) (lf 8120623145)) (node (lf 140202833862871) (lf 130857454272622) (lf 140202833862871) (lf 140202833862871)) (lf 3277151)) (node (node (lf 12013854883) (lf 837764096744439852) (lf 12013854883) (lf 12013854883)) (node (lf 9371810785588483047582) (lf 954875277900152908) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15638249640) (lf 1080956278874701864)) (node (node (lf 129204361732267) (lf 8633941016587685855284) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772262603) (lf 16442884219) (lf 15772262603) (lf 15772262603)) (lf 132507192107185) (lf 139647037456456))) (node (node (node (lf 1302673) (lf 864776895194464284) (lf 1302673) (lf 1302673)) (node (lf 8855301943827497320592) (lf 9371999931821271629878) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 82473305341964) (lf 1761367) (lf 1761367)) (lf 3293453)) (node (node (lf 12550660251) (lf 1053934678895558696) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665770) (lf 1008911877701107776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15101313184) (lf 3506539)) (node (node (lf 99517145063557) (lf 1144008871808401452) (lf 99517145063557) (lf 99517145063557)) (node (lf 13356277955) (lf 8486466160781729382484) (lf 13356277955) (lf 13356277955)) (lf 1071986469458690250) (lf 963869285364187188)) (node (node (lf 24741897609229) (lf 918833286741590068) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 15570468987) (lf 114912724082829) (lf 114912724082829)) (lf 811091) (lf 131950455947364))))) (node (node (node (node (node (lf 1335429) (lf 1053968765702455398) (lf 1335429) (lf 1335429)) (node (lf 11068316686594672508964) (lf 954862083760619572) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 130306155323533) (lf 134705073881182) (lf 130306155323533) (lf 130306155323533)) (lf 2007267)) (node (node (lf 1695883) (lf 8633941003393546321948) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 7896071256936496496698) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951430) (lf 765693309909024780) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3440925)) (node (node (lf 1279055281468424204) (lf 8265060171711282511912) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 105015911276699) (lf 1035933475465379904) (lf 105015911276699) (lf 105015911276699)) (lf 6913040483) (lf 3441009)) (node (node (lf 810742502000967812) (lf 9371864818334892130348) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161600707) (lf 1008922871475208276) (lf 14161600707) (lf 14161600707)) (lf 16175177963) (lf 98965107179572))) (node (node (node (lf 13221568645) (lf 756690507358601244) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 1080962874132430900) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 84672462782490) (lf 14027448519) (lf 14027448519)) (lf 2007221)) (node (node (lf 10805715081) (lf 1008892086491807772) (lf 10805715081) (lf 10805715081)) (node (lf 99517816152213) (lf 8265096210403906191418) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510256201) (lf 104463672180798) (lf 6510256201) (lf 6510256201)) (lf 3375413)) (node (node (lf 10671579287) (lf 1144006672785539112) (lf 10671579287) (lf 10671579287)) (node (lf 4094009373) (lf 116556286296136) (lf 4094009373) (lf 4094009373)) (lf 13208400242012121219142) (lf 3359103)) (node (node (lf 8486322024707295297670) (lf 1080958476622889004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954875284410613892) (lf 1008923970986836054) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507192090831) (lf 102263910105146))) (node (node (node (lf 92368171745412) (lf 6862999529118679597084) (lf 92368171745412) (lf 92368171745412)) (node (lf 1450033) (lf 864791192066850870) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 127554355789860) (lf 132506252353743) (lf 132506252353743)) (lf 1144050110474928310)) (node (node (lf 99516339626131) (lf 7822230227550390878248) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 954868679756546112) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14094516378) (lf 127556100735038) (lf 14094516378) (lf 14094516378)) (lf 3227975)) (node (node (lf 8265006124671624773776) (lf 7527091331768779194412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911309487) (lf 139646433263688) (lf 105015911309487) (lf 105015911309487)) (lf 135805189808295) (lf 85771236081692)) (node (node (lf 1044931881915957412) (lf 8633913994989921583156) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535120453701) (lf 126451891093604) (lf 44535120453701) (lf 44535120453701)) (lf 9372026984762365821102) (lf 117657073008712))) (node (node (node (lf 95118293049477) (lf 8633895967397272535068) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833321) (lf 8634031089679745056822) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761491) (lf 891820487486259268) (lf 1761491) (lf 1761491)) (lf 140203773386943)) (node (node (lf 963857191810515078) (lf 7822284270745919422504) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 434217) (lf 954868680830386240) (lf 434217) (lf 434217)) (node (lf 17114587351) (lf 1044949473899970598) (lf 17114587351) (lf 17114587351)) (lf 3424613)) (node (node (lf 1351717) (lf 864785693166534700) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 1053954470105088076) (lf 4362575921) (lf 4362575921)) (lf 13355992209000575549482) (lf 94567060275244)) (node (node (lf 129205167055019) (lf 954862082686779444) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 81373256654860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1085498367919587536) (lf 116557293060180)))) (node (node (node (node (lf 1597575) (lf 1080992562758418538) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 8265105214304626065460) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 1103489671851704356) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2023635)) (node (node (lf 1433759) (lf 954848888547246108) (lf 1433759) (lf 1433759)) (node (lf 12148170915) (lf 8633941019886220738618) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553853078) (lf 891794099475628044) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211559)) (node (node (lf 88521223348365) (lf 8265096200508301541416) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454618) (lf 1144019866925072448) (lf 104466155454618) (lf 104466155454618)) (lf 15504007363) (lf 3424627)) (node (node (lf 88858040197222780681601030) (lf 8634031084182186917932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8338874188302428700867) (lf 9371954912317672259668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177901) (lf 837769595577647158))) (node (node (node (lf 11074183301) (lf 7084324429206577840156) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 1035926878395613236) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 96767090688048) (lf 14966972619) (lf 14966972619)) (lf 8121147479)) (node (node (lf 14027071633) (lf 1144000075715608604) (lf 14027071633) (lf 14027071633)) (node (lf 134152566636692) (lf 8634085135074296856634) (lf 134152566636692) (lf 134152566636692)) (node (lf 696393) (lf 114359947919440) (lf 696393) (lf 696393)) (lf 3522869)) (node (node (lf 14966579351) (lf 810742495758942252) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956087) (lf 1053959967663112264) (lf 69823350956087) (lf 69823350956087)) (lf 128108608643239) (lf 3473791)) (node (node (lf 3288670247) (lf 7527091336166825705524) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 117655798054998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203907735759) (lf 105562444988480))) (node (node (node (lf 352267) (lf 7822230220953321111580) (lf 352267) (lf 352267)) (node (lf 62126769446953) (lf 1008906378532159542) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353681) (lf 127554490007590) (lf 132506252353681) (lf 132506252353681)) (lf 1007677)) (node (node (lf 117108525670533) (lf 8633886966795087544360) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362526773) (lf 1035933474257174592) (lf 4362526773) (lf 4362526773)) (node (lf 12913153249393488019486) (lf 936859783234453578) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440973)) (node (node (lf 2885984291) (lf 819749698234925100) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866527) (lf 1144040757645852744) (lf 140200551866527) (lf 140200551866527)) (lf 9076843046387410583718) (lf 810740301231980584)) (node (node (lf 1044931881915941000) (lf 864790089333997620) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1663051) (lf 139646433427556) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 126452897726536))) (node (node (node (lf 7526974222789667537028) (lf 7896044218846057807900) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751733905) (lf 8634085132875273601078) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728659) (lf 127556637491270) (lf 1728659) (lf 1728659)) (lf 140203706269886)) (node (node (lf 1269787) (lf 864783495485456424) (lf 1269787) (lf 1269787)) (node (lf 8120705065) (lf 9371900858127027437632) (lf 8120705065) (lf 8120705065)) (node (lf 140202699579599) (lf 1071984266475061296) (lf 140202699579599) (lf 140202699579599)) (lf 3359079)) (node (node (lf 55528894341157) (lf 864785694508711980) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953567408) (lf 9371981929517390020684) (lf 12953567408) (lf 12953567408)) (lf 131407546245323) (lf 94567329103916)) (node (node (lf 8633913991695816810634) (lf 1053941275965325364) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 87970326470668) (lf 44535388872717) (lf 44535388872717)) (lf 1085497268139327664) (lf 1008923973335646294)))) (node (node (node (node (lf 1335443) (lf 131950456012912) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 9371909858729212428340) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 81373256810508) (lf 5436465227) (lf 5436465227)) (lf 1728691)) (node (node (lf 1187857) (lf 7822338307344378200092) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 954865381221662778) (lf 12282388627) (lf 12282388627)) (node (lf 8120885333) (lf 127553282080780) (lf 8120885333) (lf 8120885333)) (lf 3195179)) (node (node (lf 87971467526284) (lf 8265105207707556298792) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094124085) (lf 112158239719496) (lf 4094124085) (lf 4094124085)) (lf 1053968771877191842) (lf 3219847)) (node (node (lf 100617059377319) (lf 1008900882584829996) (lf 100617059377319) (lf 100617059377319)) (node (lf 55531042054213) (lf 116556286427220) (lf 55531042054213) (lf 55531042054213)) (lf 62129856929895) (lf 963870384875814966))) (node (node (node (lf 581639) (lf 8264916049926136627228) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 1144013269855305780) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 114359276732496) (lf 16040845519) (lf 16040845519)) (lf 7986798679)) (node (node (lf 10403094675) (lf 1144000075715772444) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 102262635266106) (lf 105015642841255) (lf 105015642841255)) (node (lf 991329) (lf 1071946881200668708) (lf 991329) (lf 991329)) (lf 3391803)) (node (node (lf 123708011454623) (lf 8264952087519248678956) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405487) (lf 123152013983816) (lf 106115691405487) (lf 106115691405487)) (lf 135805324288199) (lf 85771235688476)) (node (node (lf 128104447402149) (lf 8633895980591412068404) (lf 128104447402149) (lf 128104447402149)) (node (lf 127007486173379) (lf 1144031961552978006) (lf 127007486173379) (lf 127007486173379)) (lf 131407411994799) (lf 105562445217856))) (node (node (node (lf 1400971) (lf 8633886960198017777692) (lf 1400971) (lf 1400971)) (node (lf 97318524526761) (lf 100063611781174) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670224) (lf 127554758443050) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2089087)) (node (node (lf 954848892909928580) (lf 7084369471799921393704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532535) (lf 1144019866924679232) (lf 532535) (lf 532535)) (node (lf 17114603743) (lf 127554758639658) (lf 17114603743) (lf 17114603743)) (lf 3424597)) (node (node (lf 12013838499) (lf 8486340038001930223660) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588751548590) (lf 131949449314376) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16108036326) (lf 92368305684520)) (node (node (lf 90068884478223274941366282) (lf 8265006135112823734324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 1080992561483350122) (lf 129206509478091) (lf 129206509478091)) (lf 202317723467824) (lf 131950724382792))) (node (node (node (lf 81605370723245044590002182) (lf 8855274910680699322396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7084346957107568115856) (lf 8634112154473037873206) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 134154714497172) (lf 127557308579920) (lf 134154714497172) (lf 134154714497172)) (lf 3482023)) (node (node (lf 102814874558611) (lf 963862685005971496) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 9371909865326282195008) (lf 1531963) (lf 1531963)) (node (lf 6510338129) (lf 1071984268622544976) (lf 6510338129) (lf 6510338129)) (lf 3391851)) (node (node (lf 99517413499043) (lf 94564711465004) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 1144026463994839116) (lf 4765294659) (lf 4765294659)) (lf 131407411962027) (lf 98965106786356)) (node (node (lf 33538393350187) (lf 7822338320538517733428) (lf 33538393350187) (lf 33538393350187)) (node (lf 1495239061920055308) (lf 134702926299198) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974899) (lf 1053965467167572064)))) (node (node (node (node (lf 2483134469) (lf 6346436651858344083484) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 1008905280631341108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 792710509358350348) (lf 6375989323) (lf 6375989323)) (lf 958565)) (node (node (lf 9731940489) (lf 8634031075386093895708) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 1144016568389795898) (lf 1482805) (lf 1482805)) (node (lf 794711) (lf 936831195261042700) (lf 794711) (lf 794711)) (lf 3457325)) (node (node (lf 10805829787) (lf 92367030616104) (lf 10805829787) (lf 10805829787)) (node (lf 4362575917) (lf 116554944118856) (lf 4362575917) (lf 4362575917)) (lf 13134604253569890156580) (lf 3441021)) (node (node (lf 6715398561535624495238) (lf 1144008871808630828) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 116561924366530) (lf 1053958869091172436) (lf 116561924366530) (lf 116561924366530)) (lf 69826438324303) (lf 1080963975187660854))) (node (node (node (lf 1630343) (lf 8855211860285916020764) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 864791188845625398) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 127553684701210) (lf 62128917192781) (lf 62128917192781)) (lf 17114783927)) (node (node (lf 12013723795) (lf 6715425583125804515368) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 1053944575440011322) (lf 135802505322647) (lf 135802505322647)) (node (lf 14161633435) (lf 909834886801080388) (lf 14161633435) (lf 14161633435)) (lf 3244351)) (node (node (lf 123708011454609) (lf 9371756731943835041836) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691372703) (lf 1144037459110920264) (lf 106115691372703) (lf 106115691372703)) (lf 127008828350631) (lf 85770967482396)) (node (node (lf 128104984289445) (lf 837768491569725492) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035941177349128326) (lf 1035951067651424352) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140203773452463) (lf 112159514787912))) (node (node (node (lf 80999653353768227677749252) (lf 819740898920677404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849705) (lf 918834387595395126) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150867) (lf 882809989696618558) (lf 14430150867) (lf 14430150867)) (lf 14093884496544902398014)) (node (node (lf 954862087519248516) (lf 7084387486198430908456) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 991287) (lf 918839885153534016) (lf 991287) (lf 991287)) (node (lf 123710025162911) (lf 1044926384021225508) (lf 123710025162911) (lf 123710025162911)) (lf 3318163)) (node (node (lf 15235080355) (lf 9371783753541599313964) (lf 15235080355) (lf 15235080355)) (node (lf 9371806279240076607646) (lf 8634031101774372962380) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 131957033582760) (lf 92368037412904)) (node (node (lf 102815948431523) (lf 8855301945472603127860) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 134701986570288) (lf 13893198019) (lf 13893198019)) (lf 132507191877809) (lf 139647305891912))) (node (node (node (lf 1433745) (lf 7527136358968959959068) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497287824) (lf 1080963974181027894) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 118211661586583) (lf 693635715870965772) (lf 118211661586583) (lf 118211661586583)) (lf 3244303)) (node (node (lf 12550627475) (lf 1080956277062434856) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 1035933474257403968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709957996704) (lf 3539307)) (node (node (lf 99517413499013) (lf 7822338316140471222316) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624713411) (lf 8634040113371674230868) (lf 13624713411) (lf 13624713411)) (lf 1071986469458690218) (lf 1008905281637974068)) (node (node (lf 33538124898317) (lf 8633995059783214399540) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871749) (lf 134706147524718) (lf 130305886871749) (lf 130305886871749)) (lf 811059) (lf 131950724382820))))))
set_option maxRecDepth 524288 in
private def p29252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a444c0250e291a560148dd28597039c32282c485870b0c30882ca8cf71a541d8404b809619ea41fc6491b391ca601f8d388e4b008c38a44898912122a1e9c05107a51c763248d9a8e2700bc6a04711807e3712387c64d1b0915ae3248d648ad3192c2b445678c9615aa2b2c64b0acd147e325856483af187c28f418f806a063a027c04f03ad0ec601b83b080bf012c02f43af806e0eba1d9c0370765064601a819087a301441e8470b887e0fc2152c623054911c631084708cb7192432d42fd8c9a0bf2181c64d06050c06326830085ff193417f465d8c921972330c6490cc11c06444883e8de30c7c67c45218c3e148228dc61f0a35147630f851c8dcf1c4c38746e18e261bc2366c7130dcd1b1638e86cc8d3b1c7434e46b38e221aca361c6c50d851af636286bc8d5f1b1435746a18d8a1a82346c6c50d191b6637086d88da71b84369468b8dc21a2a37dc70b0df51bce38586f28da31c2c36846e98e161ba237ac7290de91bbe39486ee8dbb1c0436e46518e4a1942391c7230ca11c8639086508e2f00d438b4ddd813e00846c04db3807a36ca32fc6490cbd354e02b8d529a97015c6a54d4d80ae35326a1c02f1a8506f605781bc80eb014c03a407180a601c2156c6270559067e01e819e87cf01641f341a7807a069a0d1c03d0345068601e81a0834b00f40d241f380ae07ca0f5c05703d507b602b81ec83df015c0f74d0f80ae343a0f8c05703e111de3128476877f00fc1df40e580760392075c03b01d503b601d80ec809300e4024406f80a601ba036c05300d901ce029807281d300ec07440e78076039a23dc62508f511d6312847488f3189423c42ab8c4e0aaa157c627055d040602a8100878300fc1e043c3807e0f0a1dec03f077934de3138d369a570e146954ddb804e349267dc03d19f5374e0878dd2880f101c32a4dd9824235fe01d8d7e9baf144c00e4dd58b12195234fc70b0d3d374e050805300de341c0364dd1807604840724d8b8b22087a199c2b506651a5e6c586969b9f009469243c5807e0f126bcc467098d1afe2d2866e8d2302bc22a4333845e00d408c83331af21a4438886be9b9b006400283a49b9702dc00e4045804a01126e4c1210129371e0a981828d0308fc2e540778d0201da6e2c0b1084e02526e1c0b11b8310a404a4043812a000c02143d386f60f4a38bc22d1af11b2e38b86ca9b7f015c11980949b7b09b404a4dbb815a050a6dcc59716a936de040827e9b6b13d426846838d0601da6cac44d01290f4e2b183d286670bec1994d6f80fa09da36fc03d1add1ade11b835a83ab013c0ea46998e3a1ada33ec6990dbe19f210bc0530146085c6ca4db3846a067a020c07d011201026d8c5950aa535be11a8d6e9b5f065c1624dad827a0dca6d5c4490bd5197e31984cd0cbd36a635a83749b4f008404f87149b0b0a2419882fe8d6b02846c246798cf21ad26d2c025008d368e21580949b43008c0234d8f813e363a6bbc07d010635da6cfc7110d21344639486b48e1b02441af46038c061944688870c9b3b1c9c32f4d9b8c3a35a4393c6511a221c9a6cccd050dc5365e698851c8e3f1c7c3284d95805601b26c9c7170d2d364609e83749b1f014c010806c8cff19fc03b46c78e221b1a34ac6950dbe1b226c6c0231a4934860128d208cf7017c128867b1b171c5c3514041804601026c4c0591b0f109404a4d8580a6043c6bb4d8386be048c1ba4d81807201026bec0a106e91a0e6be86829aff02d40724d7d831e19ce33986949af7090416446f78e56062638e86f68303060400381889af305440c74d77805201b26bac07d1ae701fc1af4d71807a09046b7c153033d011e01c80469adb00f4120815303411c2639786778ba60d6633b870886af0d64047835682bf16ac335415d82ba057c30c4d6b8c4a19526b4c62b1a5d1c6e313871a8cf319e438cc7190ca11c6e14582aa8ceb19d438d86509acf34b400e4d658c6a197a697c6490cbd1aa63288d2f0d511c3e38786029ac711342f54d618d0e1b5e38986d69abf0c3c188829903d935766ab86189ab71c4c3544d5984ea098404a4d57802e006428b4d5580c604ec0894d5382c608fc0f64d518272018c0894d4f8c0e19526a6c23d03d5352e11d81ec9a9316241ee840a88b31c9c394870288a3114404084589a8f0c3c189805702aa08f40f64d4586760c3a6a1c2a701720352154c6270551350606a8017030934fe0408091028534f61e58c6e9a7700fc1df8641077934e61df852d0a6e186269bc28d055134d6043808d003934ce30f85211a6319443738d2f8e261c7a696c15702b21862244c641091200fc21683be9a5700fc21683bc9a5310dc04a4d278c1a184c2454d25814e1c5601c80428db71c5436d4d23816a035a0a5c07b0112051a0a2c14b00fa05120dec4f90852115a022c039015206f40224d21807207040224d1f815a09f268ec2390b91123e247860f0911346e24584890c8234662138d17807e0df41df4d15807202ac0214d138c121952688c7290e31343e0ad81ea8dcb1c743724d0d840e342e328869f0e161c82684c6091a0f164432a4d058e521c9a681c6130c1e153c2a48243033d2226190832712d920fe444831f107d34062318465003933fe12685d699fb1934144832b062a0bf267dc15b0476069a67cc24d040d2d8e21e844116c5) (ReplayFast.packedGroup 6 0x20647a78f531ec20d7c40e85c719d6204a3f6c7e300ba200c3f180850106014c00a80031e9e3d4c3f683a706be20741cc833119453dd67a78f749eef0b4c3c44f758f2a1fec3f684a70fb5057e31d815e9ec718a47b14f738c420a24665c3311e41327e21e85d09937141c30f860287d70fac64f83e919350fae1f583ed19953d9e13d83748f3b050c1b847998f4a1e5602c8f6705be1e747a787951c62125c3cc4f7188be137431e848a9edf341432e4f6180b2014c00a80030b123d82675c33119d53db62ca866e9c23161c7084f6b82ce34ca7b4c05900aa13127b3c4a905be3d3c3ca4f658b0616142c385c89ec70ca43354f578b1a3d5a7b0c3a508213d7e2ca866a9ebb1ba43554f5b80a6015c1358f449ea3014c02a8f509eb339c4328474f8e9e05a40b787568e9f1d3c0b587829eaf01640298449081d3d56284851c9ea7016402a84d709893d4609e81129e9f016402a8f4a9e9b014c02a81129e9711842634f498a5618627a3c72106b217427a2c58f04413d0e0e983030aca3d0637d86ba8cef19dc3904f3f8e421ba428d4f3d8df6159279dce7d0ac93ce6393865c9e43193418c8f209e6f016402a846709ce1322708c05900ae384279ac64d1e413cce0bc82229e631af417f4f2f89ba13f2796c457081d3cae02c80551af13ca6008808301c93c9e11d815b03413c960d98dc6920b08d40a981b3034123d64888905072a23d2791c6490b3a19d43958f169e43074c6f9416182c2058c30c4f1f8c32058c1894f1d82a606dc0d04f1b814608440384f1982520c240804f178c62197278ac0ad1e27048c04a4f1187fe1952787c0ad024a0252786c43507853c2e119820f02aa07aa784c123046e0dac1aa4f0780323bac68080d698bb31740d78c4e890311a424083890c313bee01d8efa9e0b119c7444f0388be3932780c50903ad3bfe77a809500aa0c4a77ec3eb07d2323277dc03f091d3be621a86689def00bc06d4ef580ae08f404a4ef38b1215fa778cc3d0ac630d2777c03300393bb60a781fd03a93bae28786430c313ba613485911dcf01941104697844e094434b81d4809f089c0a781f5009d3b9604980811dc706840038d808b9f173c12a4ee188660f0a75fc42d1d7d3b7e0948309047a0d5276ec3091a991a26193805d07ee1a240844edb8aca3b66194828183a20c3213cc28100fe09e2675c1d30b3233aa76bc33505260c3276ac06b022d3b4e11b835e9d9f3b3c1ba4ed1939a0c8c4af4ecf9b86140a436c86d06422a12766c5070a393b2e283859b0a3a14a437786e29d93119c26140df816e040206cc0df000a0362763c5990cb93b1637d8e8e9d8708f41ae4ec18b0e195275fc385077d3af623084749d77146c75cc6cd0df13ade0b382a8875300c41d1439f873e00241d44eb58e420d642eb4eb3814a01c2758c6d90e453abe36883f49d5b118423b4eab87ba38c2754c28d06250c0619683009d4f0a341564ea5851a0aaa751c7190dea15a2750c64509213a7e32282c69d3b09c42f44e9b88be11e2685cd0b04153a6639086fb0acd3a5e22f84769d2b0a2c1564e938c4e1952748c1e106253a3e2cc85689d1b04f41b84e8b87ba1302744c0fb0985392e3138e4a9d0f09c41ba4e85847a0d6a741c68d0ca13a060bc8e189cff033c23c4e7d8dea1c6273dc461098136f612d8dbc9cf338bc3344e778b6216bc04a8e73089e13fa73ac5b1012939ce09d8135012939c634681069cdf03441564e6d848a1712735ce4709fd39a6135837486e709ac1b94e6786061a1668886849ccb07842bf4e638e320a1c68883029cc307841864e5f851a0c3272ec26b0bd5396e0aa81ec9cb303441574e5784c60dba72ac43f07e5394e332830e9ca310a422780949c9f14242b34e4d81a211da725c58b0ca9392621885c48d131b443444e4780a6028404a4e09815e38226e0c125015e3702722c50d0af9390e010806e9c8310ac2e24e3f817a374271ec4e51c77119c2604e39824e02f40804e378b22104271ac63d0cd538ce061828d020138c623384d309811a0e05b811f021a040208cc18103060a3c15540c5820203142604035809a00d411781190d0538be30286549baf14546eb45418a76150430c4e2d8a2e186203bc0770dba133a715c63f0cd138a626e84fa9c4f0e241c386189c4b2d4c1788ad09c4702a439243a187020e82710c427077d387e22f84749c3b16bc3344e1b886a0efa70cc28b05511aa635482a49c2f18f426e866c9c2b04bc0724e138b12160a708c5a50b01383e11c82769b9300ec6e44e0d8bca1952705c2190ca9382627c81469c0f163c1114e05867202526e1c2370262370a694c1311a51380e06b80df01720aa2700c50d0b0537fe05487149bfb169c04a4dfb8b1a19526fcc0e700320ef26fbc381074937d66e880050e2937ce33c82fc9bc710dc6f14df186fa0ef215fc2bf05721862694c2451a5137be2c385829bdb10cc1de4de38cce378a6f5c28705f917862f086549bd30df41d04de780360e8a6f2cd2d0305378e12285c89bbf031c0ba801c8cfb377c1aa405f8cfa017a6f0cd2d030d377e12286689ba7162c10f4dc5825a35fa6cec6c30ca1366e00b80bf0556061a6c2c37d074535962c5822087030e0c1c086189a8318f426e866880971c9c32d401f8132007c101804a9a7302bc2294cf98da6)) (q (ReplayFast.packedGroup 6 0x8ec0f9506d8cde19b431d9016a0d736fc08f83709ce3001c00281f3011e0402733c07f00fa07cc00b810098172e7c603c2d514cd300e05b80dc97eb0b544334be3894e12a42498b329557277451887f785b226da27bc7210e321bec688905b06022772108c8a105aa218a0a3c14707aa0f6402c80ff03be195410887e7003a1fdc05880af089a08940bd84f68fef104c0198225015a09b413284f78ac2302a108c00101ba00e45f1414787aa0f6402d821107fa01a403284f700b203bc32a873d0fce03bc39e87f71556023c06f814717e92aae0f98095002e047c06e8bf48fef41a41b747e783b603f404a473d8fee1dfc39e87e50c96417227bc21100b612ac3f384f690ef0b9444044f783a20f3c3f486231c72016483480ef03a20f3c32a836f0c0a418c3368aab0c9613dc3288e7110ed13de2f5823f03e6003404a811f180613dc6034aaba0c62aac733889ea0d308f478c81290016025243dc62320ce2aaa3f4ca07109e270450490570c3e142418d8e988fcf074402c83cf01fe077c00e87398fd21ce43bc83250c4641943f3485b90f20b5442d48778c96398c38c887710f61bd47475067862e398a832c64b0a123a62731c64d1cc5418e18b8325063a21aa733c2871cce0422830c7b520bf0b94400505d8c420c947ac4a4585aa291273ec23f0b8d32c642489e3137a277c18d8e7c995f32bc27b8cb0a0b7159c2ff85090606271282cc9c506362152180c9c7060228ca82bc64d0c96271a82ac4a909262852829c321062a211a467c2ef119d41463258ea2a09f19243258a329fe3192473ece7d1d1d377e0be8dde9b3702d46cd4fe38c623f8a7bdc3951ef53d0e18c8f428b9f02742e74fa78b163fc27c8c2f11f4d3c563128f90882f08dc78a43d3883a0f4a1bcc41706f1413609080e68a7718f429d4e09824a38226a9c5771aa5343e11d8d0ea09740dc8218070a09315541df504787ce11841bf8478a08b0f9c00d838b1d1207c2821c007001241060f6809307cd40fe334866f0c1e0c24261503d81f6131281dc0fb2073130c30b8312a06f01fc04081ed00360f9a81ac437047e0252819c113014a3dfa818c611061940be191816f041540b609e84fea05703ec7ff4d458c223512814c6cd0a39409e14982c4a04b35846ec502386823eca810c017000a061280fc1530345407630a854ea037185c1645019851a0c3a36fc1b30dbd405e218823f0af2171280ac63d08ce139c243501389ce3b22436c86d062a0c6c4405011862a0c6c4414db987323c0231bc325064e24f2317c6370c5e18cc5ea4b4fa01e36e45a7500f8b3616645a4500d85e20bac4e74d3d9a7a31da805c64509060b22479c399072e23ca5b7cb4f072a2dba804cb9d07322db2803c7ed0ba540160a6822f031d390e04f8e42a00720cc41c8399106940060aa81829fff11842614ffd8256037a7fdc61907020f46288801c86f30de41f483d09ff314cc70d4d4b82b6352a7fbc0a7009138ae1ad8e2b06a93fd62c4851307b615f27f9cff315ca125c57e4ff38926127457645c382a6069a2e0c5c10126170a7f8c1e1043d3fbe016806c9fdb126424f8feb894a2e327f4c0270e293f9e18e82850c05064629281908db708a41168c50899f1b6c2674fe583a633f27f1c59b0a4d3f86046807b080a3f5c22a4fdf98de0f246354fdd8b1e19527e6c6130c1a12322f1c5e30ac115463208fcc8a9b1544306854c9fb70f742be4fd98b2201ac2094fd7801e00042c683a28ed718ec3b54fd5811a003c7e9c58d0b0e0f9a3cfc79f0f353f46283851a8f3f11043cf4fcf801e00041d24fcd807e00ec22f848c9f9700ec01c8c289f93023403d84570b1a114a7e3c001001a16440c3476b807e00f42d585508eab1d543b2816902da1daa7e2c26b03053f0e01e803b05160b22624c03b007230da620c03d007231240d88c409f8300f401d834105853efe309861702c93ef60a68191846206427ddc47501b53ee669a83be9f6f14342c24f1d8a723c727dac5b50a1a15227d9c63f0cd53ec60ae819e9f5f11a47d6c38d0c313eae05c8007051e03527d4c3d51c793e9e17682e311a53e963138d069f4704fc7b8c44b09fd34662188575071a0f9a29dc4dd1a82385c74b8f2f1ee213ec6ec82b908be189424384751a3214ec30c4fa181de3e7e1e784c49f3b39cc27f4f9b8e421bec28f47559f361d540b487809f3705bc0b5874c9f3300ec073801101293e5e284850b16c91e8602e83270f413e562d58f938c7619a27c8c45f1f1f191430c4f8d872e3e2e284851a9f1318fc1a0866c9f0f119c2608ebf09213e161ca851a9f07118427c84c30d063ab27c0c1231de93dd61938f749eff044c088802900e13df61ee84109ef7141c28d83f11ef31b4c3754f7580ba380639086d107ed3586322848699f316642848ebb0a3d33ae14880cb05591c2e67c870a9947164403582208f43042c6b084708ebb016402b8e008eb7091c2e947598f1e3d6c2ac878f1eb61d743c78f5b1e52016402980570f420bcc3ac858b0b061d5c11082230b02141412381670b2a174c3f6851c8eb31d6404380850eb617142cb8cd28fdb1b3438347a18f4a0b6c3b0475d90321e8416e875c8f33014c02b82630f2b05e410e478f8f2a1eac16f878e8f2b3dd47a887990f2a021c042808300ae1dbc3a387ed1eae) (ReplayFast.packedGroup 6 0x51c03582ef1be607642b480ef01f203d41808671180201ac02c87390e7e188c0e88059079e059c0aa81f317ee08f411f817b20ce0b7239cc059180201ac39c82331b7e07cc22589c48e7301ac0e8822502aa2fdc0bd803313823f6455e8a8f11c210e432a824f17be2012338c05907b20f540358df30ad203e4177887b1182089216ec6230e7219c4467863f0c76272418e88df05ba28e24e4d06520a22ad42cb8ab28e731ce418e8a9515222aa454549c18c46419a402c623157a2a3c470831d100921ee180805907b201ac6f9856901ea0764177823310f6188c07781d1079e27344e0831714562ee42548a44938327044e48739063a2a542cc8a908e73188c83287391fe22ad24e6c0ef0c4607441e7906d1c5616544e690671381273631190671393188c4679051063a12a454448cf8c462adc8428a9290f703bc0e88c13119e0c5c55784a910f5233e1728a8e860301641ec806b1be60c042b4473f844a08cc6df8e731ee115a608a84c308de15a41128155005e2fda2b4c23303e6001c06d430183b20bbc6f98c0100d60f541ec81d1079e03bc07a830120da08f476f8ef503e618fc0aa82250cd2091c13280b10b2a104c1c8873f0ad21be40c486cd0e0a3e2c2e98a268e7f27744678a30860301ac0e8830113920894658873e9393300403582331b7e07cc05889c5800e424239fc1d1079e059c39f89cd138a0c544ef8aa913b127164e489c515533a3c4e3c50921150c0682b8a0913ba271c31083150cf20c02460c15503e62fdc03f88c083b337cc600806b07aa0f6402c8aa903b204e40998d9d9b7e0dba609c623157e0c5c84041d9980201ac76a81d902252aa6600823d155204a409981129803003404581f2918300cc22b8fd883b303e407a8aa903b208cc4608bf6955307cc04a8155122709a411249119b3a0da2460c02f04490bbe03583d507b2074402c83cf1be6300407780f901ea0bbc73181f317ee08f4119822502f60dbc46089130c46270418b9065122241da4e0c6231552421454249139382274c18a907a9183282457582e112250bbe02c83d907aa37cc03581d1079e03bc07c80f51cc607cc5fb823d046608fc112817b00663f64224866f06de19544608e7105dd23064608e7d1466271c4f78c13144939c67388317063a237c1748a929ce31884832908721292306841909685df39c473e831505de230273ec4ab13ad0bbe17789ca939b278c18a89cc9ce3415c310905a9ccf3ae42b34e63801a05546de82249be703ec600cd090985149e1d685268e7f419439f9050828f051c55c4bffa01e2d425fcc3bd0aa52fde0f9808b00392e561438df29573344c2614a45a0ca2f3c7f88bcc945741945ca8ff11731216e192831d1116205616a885c90230b94573480d960a0b3c53a48078f161ff61728a448f172c241678a7a8efb221c16c88668e930b241ae47438e5e197a39fca2b0b32289a39dca330cbe284a399c6fb0e5e19720efc2d91369051e0ef8146859b423457542b38f7209b6172881083bf0acc0ef8e7118060f3c0e880ef1c72056c1ea906b00b2399c8348c011cfa19543058605059a09b418b832510b509b6311826d20ca1ccc39cc6231cc62ae2136c26d0e672fe45fb865917fd09b63118e631581077e15983d507b2074402c83cf06121954302866d0e6609b473e873903be03fc3be473980021cc4601878a84db1ccc0ef80ff07b2016422484ff0e7201ec032826d00391ce607e81408e670c2432a86050cda0c2c15984bf07aa074402c83cf1f461f9c000803b007a00fc60182cd092213dc73e86230e721e2c32783250e821cfc3a487430e8a1cec39985091d1e18ac22e82850dce1be23c5c03d0c0e181401f85530c461ff44068815100e166c5ff44f7889213ea159c0ef07aa074402c83cf0f16399c83482b3180241ac27b4cb18c3a188450547e98b363c5a27bd0570fd213dc310905319621cd227bd05720f6188427b506b9cce112427f811f0202005c00581f31b7e08fc2f54c0187aa0164337906d047e11240f984ff001a2ef608f8094856701641ea878b1cce41a425f81d1079e195430586050cda0acc835836e8f1712fc1ea83d903a201641e780ff06160c240ef86550c0a19b4159877d8fce0074225806509fe104c0568bbc8567413c302861b007600f401f87810f0a1e1c3bc878b059a1244284862b0ee21df42b3845d0df21b9c1598c009d8b2e341728ae484db11341368413177b00cc1124bb98c9641943908bb91d8a2ef284bcbc105ca2bea84acbbb05ca2be2557c6231cc62aba438c317064a21c2849cbc105aa29ba848c3a508253a663258e98a11f0b945cb508d85ca2e7a82dc6510e421af437d905aa1173ae428e5089894e12a45a250878c42129c2548b4515aa421618e9064a107129c2548b529d6b0c9418e8886900b093c75a47fd8c96419439088051d8a1ff2488c2e1122126f682989bd06362122840ce63157d41fe4ec832110a941f683e8325063a220283ec84f0642274a83dca07141241e630f90648e6b215c19089dc8e631cd43b983210e612fce3c090650f091cd6192831d0e691ed63da90650f71051e0a38e71180638e45f98654a0ef188c7318a84a0eb279c2598a0aa0e70b544325071960a290e16a8a42a0df216416c884498270cb41cb8c12847709ac1b7415b82b6))) (q (q (ReplayFast.packedGroup 6 0x9b4310832120724246077908f8ca21a34082425b80fe024c12d83e704420024037461b84d6076410f822107ce00ac00d806f00fe029472e85ef0c36172a830c617097e0c4a300c60108e14176077905c9753192c3108a19175227ea738c64b0c4239c45828adf13c20e6419287230e421b4c3748bf49ce3192c31083210ca21b0c3468105021603bc02d831104420ca47384f798c9618845148a0117531c8c39083990da61ba41fa8ba91e0139c6123836897eb36e41fa8ba982ce016c1114ab99b722a267bc83f494ef0e3428b42cd859a28224d7cadf059e297a44bc9d105b226ba42dc0ef1d911e2e172887e83b310940ec473f88de03fc261426d828e216c5d4826d05de1cfc1358897173e1e2c60348978c4607440a583cf20ca142472783250df2225c3668f85111d216e5d4826d05de1cfc13581d1028e052c1e78a8910b622c43c58bf490b72ea40a3814b04da09ac177873f079e32bc0e88a8920c20e6431183250f1617e453b8bd914f619241428723054a1b4c42d4a778c460e6419282d514fa192455c872314ee1b6423887e708b639c2830cb710f160b5452e4a898c46419472783250df21bf436686d31512226c3c58e2f85aa21825d4c26d05de1cfc1358ba90f1629cc16a8bc896830e4c5a04ba984da0bbc39f826b03a2051c0a58ba91c5e0c94456878b20e538be325862304d60f3c32887231d32414435786d30bfe165472e843907e6016c112816705492ea65b4878b05aa296a3c5c33506dd0bbe19d82ee8e7f09b40a3873f0f160f3c0e88a091c9e1be4366850913ee284e7c289e68f17051c657878b146627fc5098a3095ff10941f34a1387320f3c55c8a2d092e284c2338e70957309ac283851b0dc61bac1b78d050da60ca41f88f170872165472e478b84d607441e78e4f0df21bf436686d30f162a261cc8db910b70fd40b3805b04491e2e0e883cf1382279239fca070ad328a425689ec86031c8c36983f500b63dac112426d83a2051c0a583cf04da3e54511830110b63e54180856920f21cfc3c545f98d5a1abc36c86510bf211c239fd0790ff915a67ca83011806188c2b4430186021cfc3c2873520fe393c37c90850d9a0c847c5839913a11e16310888d20f21e12511c34b0c7e19b2446ca25148a288a327c2e515b909b61368467028e32bc71784868ad329145e382e515fd0a861728ada84db418431181d102960f3c136907d0ad2423c83c908c84db418431181d1028e052c1e7826d0c9e1cd418e8325111a2214441887f0c661424727845d0df21b9c36682a11b7109b6830862303a2051c1e7826d20f21f9c5ec8b71176619241cc845d15111f9e24b84ad165d09b683081d100b20f3c5d48ab909fa13ec057842504da1f9a5d4c62303a22ea45dd908789262eba601cb0105ca2f2255ccab9180541861e78147029607441808caf0e7e19543048605090e41848438321092e2752843c49710a14216426885511c30e644705061952a18848329031892e2842773c2931dd532be1c2842d07cd300e2618617061d2ae61848ab8975312a424b8ba920ca2e9a3c0c64b0ce91cfe5148aaf20f228c20a5c0fb1571051e0a3903b02951cf61678a688e630b3c43442b3a06219b20abc62b0c622f1a0a5c059028e0f5481c80fd05661cc439f80ef02ae00040a58c030f02016c1fe8caf0e791e06000800d0442088c133818482db05b43a4415780b2051c1ea903901fa03fc1ec81568e93192c2848d968e7f112432a860b0c0a0c3439f803b007a022c3a4473f9b7a1e0477341579b7a3b9c39f821f0442055c1fe830d0f0309142f5473f9b7a007403482208e630f5402c865504d63ba4304860b043e0884261830d07fa01a407e83371cba17bc04a85cb001a186e2aa818485670f540a38059079e1cfc177834d0caa0cec30d86050cd21654773873105663e6c83087809f37192c2848f9a9dcf36f47738094a04b409424750838c7a1862840c6410aa541de2f582670ab941b621284faa0d70164680847508ee0dfc064801c93770b7c4dd4eb5896e12e459b4dcb80b211d423b837f1b951cd675a87348f6b1ed44df8315139d39fe1ce8e7ea0d31be482fc6cd1f152fce30e861f14511fde34184fc8f6b0c7418b8a828f0b1fdc4ee42b385661e12136d06917e61ed4136906520bd41a630e86230f0d419e094835aa0b700240c2505785ca0b545204a4385ca290a829c2e3161d403e13182249fe30b8c5844f7188d2007276aca0b1363274c16c89b083bf077c4ec4eb19772275a747c0db02293a0e17889d89ce319042434e67835a14a2731c6d90dd538ae31d85529be708fc3374dbf895212b459f4c1385ca2c2a600c4a9095a2cea5fbc6130c1a121a5efc0af08ad2ee616c89b2957b0d2c3c54ab5867641b2559c325063a222a557c85906422782554c4310b8d2a5624b848714252a3e741810a9517141c79f4a899d6211c2533c7050ba129162858e98947318c42cd865a9457050c1ba4a27816209fa446c325063a22324e6c5990b3a2d2a4e4c01d053627162358618938314247338f8c91c31424733851a91bf38bc70e48cf816a0b22460c46b01c23a8243dc033074920161678a668e7f0d3c1774739859e29aa338c2e105ca248a2b4caeb20ca2b9a180d07d20f50bbe717866c85bb11140ecc4310bd5051e02c83d907aa) (ReplayFast.packedGroup 6 0x24c40ef45fb92520b6449640dd81ba40ec0a385fb0dae228c4278835113a227c324862306461c7c366850902de147236bc1470bf61b5c4c78b5f00ba2e8450483cf1726192431183230e461b4c1fa839516451b5e2fd80dd028e1b5a4c9c02b00e91b5e36b8a0b0c460c944c8873596162e5a36bc61d0dae0c9439a88111dae2c2c41ec2d514c9204630e83251616204239ac2e512ca3b5c16a89488daf1874325893313ee281c19385090e6a1c7a2fdc0dd2076051c2fd86d7132620f2544c6491a65264e0a380dd207617ec36b83cf13261b5c42083230c960f3c44d864f1159264e81d864b13260c8c4d28ed71c5e193c83949a58c960c8c3c5864f05ca22124c9d03b05ca20bc76b882a8daf20a41e7904f10ae213442a864f109a21541cc8509210a19c628d81ff1511193e1cc86210e461c7c83286d30d9a0fd40fe8db88bf7051c06e86710dae32bc1e7864f064a18841e789a316e201742fc8bcb0c921c8c3698b4107e917e6310816f073217e41fa82a50da217ec39046ab87163eb2327c3250c42260c327805d0d56192439186d305aa0fd41cc8a731dae300a355cbcb07321aac76b8c128c9f2d9c5fa8ed70c9d260e19286211306266c4d283990c921c8c16a86d9129a11c424b845b1ac2264a36bc621079e413c4ff893b064e017439186d307ea0e4c4f746d58e421bec49c46718ce203740a38a948d9f0c941fa86cf0daa1b5c34684710212116c602c0ef09852a5654a8c050c960c94685862116162da2602c325130a24c44ce49478c42251a54ac64b064a0b5454a8b5d180a3b5c52d8d0ba072017482e4c05864a1884325865116ba1a341508ba980ba042a5d3c49709522e9a5aec621161705bc3a44a958c420c9416a8b0b1dae251e4a58a95128d2c2e192862116160b9454a896696170b944b14a95873222ca49cc50b0b3a147a459c5090c963cfa338c671028e18dc3258621079e1c8c3698a29140224f41cc805d07e9205639186d307ea0e4c4f6467181ba051c1e786710caa40e430580ef061a22cc2848329102a0e644988327127e18ac47083f1087224e432e86f70a3d24e62ca85eb06d60e7c60248e191c21b3a40ac64b102922ce325862113fa24e4193805d1eb119c63258671116624c4509c327064224b2498c3990a12192c3108f3e91c31b3428d48b38c9619c440ac62112620c9c38f86cd1f1a2792338c1030c4227f449c907f00ba1944346810701de3b2481841698ce2410c825881481bb051c3389043209603740b488b311c2205444f48e183a20f3c0a58835113a0c8c83c48b383a20f3c4fb8a09140e142472786f90e6b1b34509416981ba051c0e888b30c460c9439a86231a96074465783cf02d122ce1e7814703a203744554735931e2e845af8735172505a6325832520f22d744c6805d148a3a8c32887231722165435086d30a9a082c1fa855502d223d2455c933064e41ea3dcc6cd1b7103760a580dd028e352c65787b91133215c41ec8b3107a22644558649064605bc1cc8d328f7307441e788e10f7120ae16a882a91c3188432a86090c0a181c26180fb11c241e472783230df2400c82f48e190720c8c52290511b6222a23dcc1d10caa182426180fb210903760a386712086412c0e8810301ba238454a8b0b0f711aae19289a51752017475786aa8f730c9431087b8975326945d48a7c97eb260c5b98a5d02de2f7632482850d512c2e0e883cf16152ea60b7828505492c2e192862120ca19544ce8b6900ba2fa254ac3cf209e186c31083cf0c6e419451448e19a96074465783cf11c2188454a4ad985260cd41874abd8c86409a54ac3250caa18245ee90910985238682788e10c3724ec193861a91c323841938a9491c324e44708930952b18848288e9920ca1654282888d210240c240ac0fb1d1d1ee64d18bd916e22f2439ac16f0c921cc602e8d0a8c37188430d4671802e0064820461b927628944ff83990603017439186d307e90b367628a0484db00ac03741478602051c51182ef02da282c12dc73d15d905b682b89b0828f0c040a3814b04da186c166814702960c04136861b20fa096c65783cf0ce2188c3988ba50caa40e430586050c0e03f41868b9706ba3e6c2ca859d173a154c0cd816d12291cc6311864b05ca2b6439086e915ce14247c28ac68ce3192c65889f70e421ba450385091425180630082a4860309b418082b314460bbc3388aab0ffa2af2338c14704da052c12d830105660d3c39a82ef144619c4398888b102a2122398c14704da052c12d830105660d3c39a8671144641bc17287308e6b016446f83e7001e02546de844f1cd60882338c30104da0bbc0a383cf0ce239f41758e708ce30bbc1e7867105ca39c2338c3211ef212a45d4430184da051c2558bf50ce2051c0a5826d0c361cd43108059079e2c2c3dc8add15f6192481c80fd16020e64180906d1b7919c60a5861b0e6a18848308caf079e19543028a9505ca2f245ec8b710732192418082670ce12a5654a8a3097eb051c0a5826d0c36418465783cf212a2fd444586550c0a125c243888297eb192c31086550c0a425c18e87230e421b4c37482e5115a226c1cc8bf4a12f216424b848710a142563258147029609b430d862104b6418465790950caa40e430580ef01fa0c341ae9097064a423a84bc9e1092e35844ea50958c96)) (q (ReplayFast.packedGroup 6 0x188439f83cf0e421bec49c8b6905aa2d9452d88050541026e2c6888716d5017e0a380dd0b1e163414081ff0daa205437e884301ba163c42080dd0b1e194c7ea858d0e7e0f3c17b805f063a20bc402882a80bf0e6432586211f361c8483285a10dd21b446dc83f507e205c4776809b00bd1bf636a88150dfa051a40ac6d501ba163c2c68281028e20cc192864b0c420f3c832872303a21a2c41a90388dab03742c7858d0502051c0ff8fd50ca61cfc36a8805101b252c16a899c8dab2674172896683ff163c1e781ff0a121b541cc86fd1076210c75d89388dfb0c9449846d58c4216342c78981130e20cc2ce83251f3507fe32586210b1e267c41c8999064a1b520a3c64b01ba163c2c68281079e051c40688150732193c1028e4f03fe07ec55c420587321be437e86cd0da636e410283f4902b163450084ad13c920364fe8855064e01743108814900f0c7c32748058c86016456c8ed7097e410c0b08ee700390bbe1a48ef4828f051c06e428182d240ea0a3c58f127a12b449740dd8502201c17780dd1cf216540a383cf100a2b9c575880d12c92016140880701ba288c0a388051cf2165451182cf079e25244068a6490c703f41a784c3109b183c336480d8a1205bc4e3851e900f037414082ef10991de64b7874385aa250a39ac2cf05ca253a06ec28102960bbc511814701ba1cd443388568e6b39e42ca814b05de288c1e787350c421d0c3bc882f06463e6a3bcc621063a3e6a3a1c865059e221239ac82910920c7c42a8621079e3e6a06ec28101ba1cd41e782ef0e86288c40347439cf216545118743064a18847cd90708e870c943108f9b05ca203239ac2ef14462aac1778a2309ee39f43258735125228a239ac2d9095226ca140c0dd09ee0f3c14087350ef21d0c0a588259142220416a82e910c627044124743879e0a0439a8779211a0f3c14087350ef20b9416788a1174a2e5c5c68a6901f63c1481d850905262e0c0e887430acd1de6504884f141a281c50280fb1e0a40ec2618a0303a2185c7278743861e1bec19487428a4f142c2ce85268e6b037427b814705021de41928623131627fc39a8b9e93ff27fc509c4b7171527fe3118b0b170e12cc58f49c1866a22ae138836e8ef30f3c0a380dd050227041ea805912661de45048a0713a632c41938655115618243058f9b03a2130c186859501fa0cdc6ac8d63012927064ff89c0931726444c584b312e527fe846832113fe188c172873493ff0b944c849c1a0ea28124d7c4b313cd24b6266883e914b0a4c451c6430591216e2338d608ad3023c0a042818ad20a040a3885b029622c242dc14b10b62164420888786462d7242dc14b11591d06194883e8ad30a0406e83d500b2216c45188a5089213fc0a5874105ca15a444348a5829612a445248a3925a216c14081470296228c4d78323105e195430282e1105526be32586210e421ba47c68b0b106125ae13980949147052c4428655114641ca496c2e510b70a0406e84f7029612a442942e19dae0cd44a6406380c63a3a140c0dd028e0a0417083250c420bac42d8bc9134605bc5ec8bdd14f5216e171892d161115a632a8fa30c1615a23b2c2710bd515a609b8d59012a17ac19b876485c3192c0a380dd05020c94310856905c225ac38f8d5b0d9a216c0b78f01054a0e5c1428a5692d70b8446fc2d314e9218622484fe85c30b8432583250c421c7c3668b0b10b73e344bd42e18c960c9431082e10ca21a345828ad9106b03bc08242e1864a192c31083d500b20f3c32887210d1a1bec1708bcf1272200448f8bc7106a15540cd8643089217bc813841709fd20d65dd8493020a216c5d747779ab20dd22b4c14701ba0bac140c281146212b44f74281a09e20d44b582810ad11d9611f830c85031884140863711bd0a0628483d5079e1ddc1938a130caa182430584c301fa0a0428f86f90d9a3e34497428180b21d946ac83cf0b2a17ac226892f012a270419b82808eef18841ea8059079e41947cd871f03a216543668f8d139e1ddc81c80fd1ab212a42f5844910c125ae4b58929095213dc5dc496b936a0b6451449478892179a49dc27304be025241ad04f106a24ec82783cf128e24b450948a39dae0cd4451494d9a96409a4a3c62120ca1c7c0e886cd1dae3e344e7493b93b224b676b83350caa228e6a58605204d20d641a88a312530c8431088df8e3e1b347c689f291470c84310871f0d9a12a427b88619f1a27aa41ac2f11451037606e883510c20bbc51188a314820b5457648a394460b9439e486181ba0bbc41a884d94463b5241ac14701ba228c1778a23106a2134430886790ce0b3c443486194460bbc451892911be0c744568931059e2182494c2e511bf2214417887f064624c2426c62111460bbc426882910ae21544248399063e22ca451d03b11be411241ac0dd05de288c0a3883511460c941e7892915ba25ac2fc8b0092530c941e78929125a0b3c4a685f980ba17e2496c2cf14b924a61678a728d9f0e6402e86ce9147051c06e883505de288c1e788a30c960c9431087230da624a449889ae92532384494805d07ea0e4c56682cf14a124a64a582cf12cd238652d82cf15b5228e19282d5128e2d74521483585de3e541e78835113b27fc49d8a25145a0e6402e850711c20fd241aca230dae284c500893114511b5e2fd8327112e) (ReplayFast.packedGroup 6 0x142479e4b7381f62dca685c4eb07aa13124d2c9a5101933fe2388e631f1532c607d8938982703ec7a547b98f721c7a607c45d1591302e0b38d3698070e041d14a61859e29821e2ce2707892fd630f874896d7001c00b8b6a97c70444089802901b52f761218fb0979702042794b8781f62e1a5d0c49313292e6625a8b2697270ca40e88e5e972311a48414b8f88d218625c5c3cf0722102a33bc24d0ced2e1e1468b739a8e34da5b5c0db03912d9e1898ec3061d2d9612685d2934b001c00b89a496bb166431a865a92730cec49c473989261ce25a0c6490c962f62595c42f07cd2c2e16a8a609603132c81e41c9822204540508070804f009c0e44aeb89ce3c12572c82b13c20c7c49e4ae1895612bc59e4add896e2e3a55ec24b040d2ae66ec8d1a95572aac57249a581b6269255ac9f3143e129c50549af956a12ac4d74ab593d612b45024aab89662b1a531ca63095a293a54ad00d13e60b8c56a489981062262539c42f09e52976029805900f2021c7964165801a05940f18094892b12545f184b71fda2e0a24aca5d148a125252ecfeb16f1296e2508b1c948b125c2568b2a94830ef42a64a2d889a103a512c0550026203224acb3d092a2eaa507cad9066a03cc07382c293cb10fc22089e4940f24d418f89d493ff26ac50f849f142927f628585970ac927de4dc82d713c1276614689c781a20aaa4d5c4b7094a283a4d2c94d061e048c088498b861e0c4402b898a933f015402b8310933701e404181491e99266607b880c931f129425c8b2a931b10f4700498b85320a6c00e498780aa014c08a493986220c3c02b8611127125fe171897e93073514494498186760dc24bfc2eb05a6291a4b3c44119fd25360888115014205224a5c1d1062124e619d8d5f062224ce11f866a92630c346a9861892530cec33648e185a61e8a457c37f07cd22a61698a709143142c2ce8edb1e2d227e19a9026913b10ac22b489b8a9e152c21a83bc9133023c0988d5e906b0a4c41a45f58b32147c2fa865c912f0cd476b864512991aa631186a8911b0a4c1a5830e910f0a4c1a5830c910b05bc1918d3290ef0a4c433c34b0c7e20d21f9c43f00ba0fca432c63b1ff5215e19a837083ff2ad40ff485581ca1242427c49d09662cba421c25f038920f6191816f0d5120ee086837090730c8c4204835929a0c32415c31d064625ba412c6430a22186240ac35d1abd01b6051806c90230bac741419f901a18442a9819f1a960904188480d86260c3c11e81ec900f18946fd41098dfe1a34084480585a6297a02fc05f0c4a19542c683a882130c9c08443a988c20ea23c5cae100ba25c23c2c62301351df6167894e8ef3190430c43a988ea3ab41bf83a88e870b7c4d5410980ba042239ac6431ff51bf62308033005e11e236bc58f1cb91b5613382248d9f24e437b82108bf30b644ee419f8a92154c2aa819e8b430e641cb8b1485030e5c607425b85e2278a108c59d0c62196a0b8c335028f066c55e4107864605bc38f86cd1e020e5c5ad40dd85aa254204dc3231615017e06e858f0b1a017c04d8a2310c6186c0a3833b02e2041c108884e82e3302c50441079daa096c408894905b2259204dc05f01ba16342c78281013605c45d08b5f0c92227c4c7805d172605bc19186230e421c8c34f868b0416074481c80ef020d05c604d80dd0b1e1634140805f02e2228443b8361104905c60b8809b064a188c06e805f172e2c2c2c7899082e3026c02f80dd064a188c39f858d1faa163c32981711616194c2c78fd50b1a1cfc0b88509064a192c311897f0e3e1b347c2897282e30c943258623079e2e644c687190dea24e44088b91100a20f204dc0dd0b1e1634140805f1266413c4fb884f064e0174503861f0b1a27dc1e787210da20fd41ca89e680bf03742c6858f079e017c7ca8a2310c6051c19d861b013605c42d0877d116116863fe8b7117921b3c4d14171913a215a04dc0dd0b1e163402f861b10c6051c19d809b02e21684191858d079e17e4456864f113517e6191858d079e17e43c5864f8c96193a30dd03b208a10c481f45f99446290a2d0cf950c42163c1e785a1108226844b7903b063a074452245a19446163c150c2e50e8505c64318147067616345118f950b1e0f3c0b8864b05422804514880713c10a8632582a1112e193c18f82051092393c0e8903a854321544ec903b063e07443c241718bf624f20a3c58d1faa163c02c866f056610c42d890370129026e06e805f14463e54310858d0b1e0f3c04d8325028e05c47cb8e9903a20acc19d8b5d11c1051e1928a230c42203483281d105660cec39a87788137192c5118f950c4216342c7809b064e051c32790651402074444b81ff86760aca0a3ca230c4222340e882b306761b5c514409b8b1e24f42c78a230bf60cec33785dd06dd017e06e858d195e163c1e7828100be22642c6858f0c42026c0a3832503fe05bc1508b730c920fc6390871f0dd2356c15285ff0a390a8619285f883ff260c4d14147a09e186a04dc62116ce2f2c512899b00ba19241928a8e80bf0f3c325814700be0c8c04d864f01ba163c2c6828103fe051c02f8fd50ca622b41e788af0646188432587210df624e4454873f134a201483941ff8136051c02f817180ba0c8c3258621151d026e0a3805f01ba163c2c68fd50ca6026c44383230c96)))) (q (q (q (ReplayFast.packedGroup 6 0x26c14985f70e8620ac325809b05061aa2200c479022a1004823474381360a344ff45d59dae352c2ea8a0e81372354496877d0e86026c1718afc91b7190430c83d18a1e0f421fad02b07ea139c46d48d5820e1df617587438e86026c3be88d4925b05941fa47438efa026c4eb82f10e85243e412801c91b7189423080fb07ea36f432283108efb271c3a1809b0efa286c46d8e7d05be29ba46dc09b0efa1d0c1788afa91ab1d0c2ea87e585be29944d9406380c60c423bec77d013628143a184ad13d51df63a1877d0136175451282a902ce236c17988d51eaa1b8c68286f5114212c431387e5171239c410848db948a296c5bc48d58962243a44bc2df11b520f61cd84788efb20f404d8aeb0ef920f61fa809b059a1df65b98a208e87026c38e8a1e8e7700cc1d1801b03051c764e381068c9f0b7c44b89b68bff0bcc46a416985e21d0a04dc09b02ca0fd404d828516e603ec56c8169093a12a45854169893a4154501409b813605a432285ff0c4a117c32745ff82d2026c5b980638baa03ec2338f05061e203426384e909ca0d1c003800d00360f9c0318efe82d30fd43be8169050a100c24e84a91311100e191816f0c92187c354871f0bfe40a20b4c3f50efa0a145b98169093a24d20b4c0fb06260744187832902d2195c324861f0cea1c8438e872b0df6132c39d8f9f1c9d05a618f8a070926274a04dc09b0cae0c441fa8168862303ec1888f0482d3026c32b8b7301f636e4187831316ce182444c8123098a05a408984030ca9026e04d877d205603ec57583108efb0fd404d46f7896a27ca367c97f13ed17de3be896e850b0a142fb8165944a03ec6a3880d0626352c0b24285820e1894367828501f6041c32b8b67113240aa142c6f716e625fc0838a3701f6404c14246f7820e1894367c5f708be1914327c0fb1b7917de08383f581f60a12188c4e916cd0a16187862508c240ac6dc86651b7908460ba817d0039067e6a3810d0555037632288348137041c166819f170e39e4108861d01ba026c4dd421194fa0b5451940dd81ba24fa102c2e513e9067e08382cd095203ec6a38aef1a6e0b945064107859a2d040838bcf133a2e5c31082050c2e182c30a828d05320a4c51483230cea1cac53a8635179203ec74484c7099608445ae865b178e2f342ca8dfb195e067a102c107059a2d045e78bbb040a2c145cb8621133a200c07d8b8715b20c3c1898d47101a28a453a83291a9605941918635125a2eba102cb970c422f244ce831f0cea1c6439586f511422f1c2ea880101f60c3c189880d0652001c00d865f175e3c142338641113213942638dbd1dea0f9c3138062820f041c4cb8b87143e05bc1918bc1059a26c430f8b410e421ba4741410793620b344d28107040a185c30586110c2a0a4c4a789a30a121dbc4d480fb1b723a2426384cb113213941e786cf13420a146af8311047e07446a586f70aa6269c6fd8cae850b1dbc3b68329066e15ac04a872b1aa204e4362898502260e6402d83f4840b1dbc07d83131a8e20346a58ba102cb03ec189816300360c3c19c8f0508ce139426381651aa20f9a083c9a513622e1c16682850526182c14186170c3e2d04083883d137228c428480fb1b723a2426384cb113213941e785f714020e64102864e8bef1e1c3c48d511bf6025451a833712961bda142c9a5170e0b3414241078c3e2d0451b810717b10a165a080fb15b22f8c2fb8a31050a29ea2fbc0fb0626074418783290c3e14245b583230cea1aa4832872b0bee0f3c5808d2e96d703ec1898d4b101a351c5128b6b01f62b644dc831302c6074418783391aa205941ea84c7207a18242658dfb0dee28d25f1ca37050a2a024d2cb87134a03ec166861705260a6c6dc8e891e5613a440a807f17c53a0e7808397167939f61468e798baa2992738c4690a1e1de26d8c59903ed2ee62348eea93630b344c889b1170e282c5dc8a69196303ec56c4bb996820a161428af186461aa2532ced7066a352c41a8645141d1bde2cc8b5d0dee15924d8caed170e1d261718a0a859b0b344d8874919620bc457c49b18e920b3425482df10ee29923a4c2cd172e2eec5759086859b2bac166473d863e187c75b87488bf736c437842a1854217ea338c5ab1f2a17a46e185e683ef187c0fb86750e321d2438286f50ba607d47004205840a19c42b341fb85ae2b520fbc1f70e0a1b940c48f5503f6380239cd0691c010b366588b870e720b3439e89b105ca21dc5c38739059a1cf45dc89b197822eac50f89b110ee29c24d8c45d0a12192c30f86391fcd1cf67f98af08e731cf42548b870e7a26c482a80fb111a1ce24d8c73d095226c23dcc61f0c961ee24d8cff315e91cf65c38e710e7a21dc17289b08e7b282c07d888d0e7939c67f98ae29aa70e544f549999ede1c0a34ec24f200e3d522eac01713310836284872b0e5e1b9434e818906b23c04106851f1aa617525f1c14917c539ae14286390dcd398e265883e840336647aa41f78a12174c0fb8201211638026a9c05b07220f3c6a94b93849a0da45c98c0b0de1397630f88b29c5f166470046a982de1aa24a6c111129a023c0918d5e8e671ccc700c5090ac936c66d88f549b7b3c7c406416981f605a42624db981f63a24263889914e5269607d8d471a6e26926d8c6a10dd9354e21c840c9a8b06346734d1b8e42) (ReplayFast.packedGroup 6 0x164553494182620c3a197c32f065a25025bfc9ef16e52de621484f2859b03e41664b7388ce3e3a520c997148109de049827696d708cc11c857e966308cc0f54127824e039a585c2df147d2c060478d6e95f727c47074277810209da57cc15503e12bde16d82e713712bc609380bd01c92a9e1bf801c8bff0bac2ff4a25944a2a6c2568aa6944b12a4512493f86320c5c49f4ae3812607aa570c26b04492b76122835e95570c5c6f540ed847a07ca060c03b025a03047b880ec94c711e430b82aa94870b24162812d01cd252653184b314852056697856b129118be317881494fb09040d048c385d60bcc4614a7394e6131a537c2450b9529b621983be940f281c4d44a67958a0cac5404a6585163e3a165c2cb058529867108e1b0bd9291e23780f9148e296e59584c6948f130426183e701f234d2522c0f50985290e5258a4f0952295a4dbc64313de18623c2c785136d159637a856494670df44fa498f896e263a512c4b3152d286e1648a0f81821862506c07f00fa0d6a504c9cb03a628c2503cbd903a62b12502c645138927fe2c185a903d527de063801c93eb0a3c148801c93df0a544f749f180fe02042e549ef852e00724f1c42908a5277612181a0938f12c425b8b1c936f2a4c1988a46936b2b845cc8b8c829308340a449b18c8a11ac14b8618934b340400e80c908ed25ae4b58dbf15b92626035840e92ff3584322877d8c2e0b1212dc97f04b61df24bfcb0f05d6278a12dc2e504b525d655584ad09522b2a4b5cb5b174a129c5e249498c6229e23fec7fd1f220b9c477489991320b5c17688dc9133291c16d88ee8f0b0cbc1968a3c8d5303d426345f781c63a82203c0b90176186219bc29705890bbe19687e885ab018408942cd88de130a150c4df01c6124214dc45708250a1619b8e04833f067c154414982922bb2106c4b1041904d623683e68117022c031813d0a0603ec14d81130c16101a045c1350115078e56b84a115ed04d6149806301f604d46aa8313101a0c3c221800d05dd04d607d8313101a04d40f18284840b25ac25784991665052624c8af48117022c6fd860b0599022e045814913b205a20b6c4b913dd052604582d505420b5404586a90292192c0b684ad0bee36c41028ad68bef12b43c289f08897192c6d844018972279a1a7c4b1097225ca16ac2d5011612c44b282d712910b56045814905aa0d3625884b916450b56258828d097225fa0a4c06302920d3429d834f09720b521a7c4a120190d360a480630802137470b8efb069e0d343b980110bed100620084ad092e0b5652682d513d1100610684010942298450144018896279a0a4c28d138e018c1468a2501e6052420087e78fce12b424b89748fcf262425089728293137471481491df6026a200c4010e7b1f9c59184a116fd10061468401095a125c39e8ac8880312e42528b1a841b2b1c2508ae28117022c367413580c6226409a85008117022c4ec820d0802018a4cbc6410a950836146894d12d60834257899589322cba106c4af09322b245988a4d041a2cd24bfcac7164a292c1068b2881170a34045496b9706128c593494d932212644ca494b891a385424349338a123e120b4c2eb02d124b607d84c691bf164c6b548d59fe228c2433c135021a2d9a415c4050a0520563188bb08ffb3e444f047e580fe01f41ae477da0a628da3b9c09b09f6140c2708e728edb0df41e04743888e113c77f471d8a12147a188c1cd1112071a14dc0fb05360c42354c6a905b20b944db46a98ffa2772327cf9502be1554327834d1ca1193e7ca85ab02be13842f6834d12d5186e10882a883bf0e640ef45f98bc2140a2fbc00301b6261a2eac4d71d11112e1678a4a8803134c78243f58dca299a106c31f0c6a0cbc106431180c604f440683130226001c78d8374859b163403180fb059a0034406420d8b32093432e8eb704190b3607d814b061e0c4c6aa84d509b23bd214dc0fb061e0cdc19c8285944a018c07d880d1aaa003404a83d509aa40f2079c34f01e60c3a0efc397162d059673b866882930d346f9830c820f165c0fb40dd869a24cc186409b8896110c04a408b80c6289407d84d7061e2034431903d069a003430d8d551a160252031c08b00c62eec07d8b8714320b541728a6d15b22be2031c08b00c6026c149828d0291018e0318107066a037403185d5020f041c04d808b0291041e4e3810682930b7c17589b4820f018c0b281de80c7026c045814907ea0a1408380fb08ce0c44031880d062619143138160850b0fd40efc08b01362e9c24e8b7a820f041c045809b02930a4c1468a4303bd041e43b897f10ce026c04581df138e0b3204dc08b013628a414282930116237a04dc28d0e39022e04d828d0526022c08390931435041e08381490116026c149828d05361f94758410785d60522045c08b05d6022c200809b05260b4c53d408b81360a3420085f71462041c30b8db90c9e022a2fbc40101360a341498a31136e03ec49c85f8820f100404d8293051a041c2548c071411100625b814885330bc43b941498bee041c04d828d05320a0c30b902b01f6131c2728401019e0524354876d20d51aa63258af082931e1c835408b93360a4c14d82990c2e40ac07d84c715d613a44a68815019e022c03f801d02920f6403881128bef026c30b85f701f624e46dc45f78e86)) (q (ReplayFast.packedGroup 6 0x434618f83211061433e0548fe8a19b0f1c63550cb88be1de2864c7df065a1e9a79ac0d1130d3c7e18a828906563cd2703ce071e3e3d126f7c05900ae37ba799c05300ae3cca703c05300ae381a78fc00300263c7c0c2414f813a053a3bac2f105d61dd2488c3151221310e042808306be310a863cf2b218b039c1634cb586820b1a0fec05300ae35920fcc1fd03f232d2861c58b0eb93e6e30f8f9a8f3330743cc878e9f6f016402b8fb6a03b184430a85488acb081c0e985650d353d960cd81cc9e8b014c02b8f44983f014c00180570026061410e4c1b86820dba101c2031eca306c0fa8c1e9ecb07e40fe8c449de30214041878f06a93aa6308901c985b3bc46164c51810e021402c80571ec9310e4cf8e570f1d307602b80551d51080e60e8c4304063142842c63b0a1a42127bbcf770f490e9e00a80031e9e0e9a264c467099133e600c846d0d2f131c34b84c08827104c2078391079e33e2860c39b07b238da85fc3d5217b135426050bb83c23e9c11180a3814601ba85cc179043d42de1938674a16b154c695857ca1670b7c52a50b18336155a857c5530ab942b609e84fca157078476b4e299c2e35047148f2f06860d1474150a9834e0712853c2e513d142962d78d40a14713bc70e45e98b6217a2850c6050c1200ec01f848c932f15844cb49838c6a1924198831b1e7108061008ec69263162c286857e8977047c6dd4125824a047c4c1430b861612ec498509f84ca089284ec2471dcd426e2a99097056e186284cc16b1ea9425e1208fb0a12b0d4c07350938c4a0b14164812d14363c5407350918682395a846c33b06dd422e1a581469ffb131c7fe84c0840f0c64103508782fa0aa2842c5b30a91379e0038de6a0ff00a403a4a05940a007283dc3411f12408c1b8836f1ce310dc73844f18c7a13c4336494182562502038c037186500860108070a0eb3a5c839c03108e941c6198828905f93ace21b9068971314345c443fd87fa00a47594ce58b4639123bec057047e3a0a393cbb109322e722fac60f0ef917162e085c5086e19b22f9c23f03e517c632585f10df6147c2fa85f30e4d17c639787210be21972670c4270785337e66f81ad0362339266fcce1035e337a837c19b038d41b6728866ca0d713ec05784fc8edf200c3b7816f0f1141a612285c69e3330c478c8c2ca0cb05840f540c582520c24062506183f2089c1284d4d82c2353282fc07d01221152457c425115d41761e784c0a0af040414ec0050539415614482fe8d2f04ac080414f829e07d434b429d80320e8a093c01b00320a741c040bd817a049a829c1811b8e4146145802f055536de11c8db71a392cae1bf8b2aa09f369c0e2504d8b1e087a825c3dd098d411626b84c2a08702d40745041825a03aa81fc4d520da13026cec2851b3a397a81bc033030d40c628783b90a9d40ae068871aa053059c70c438d8c26130c263838d1655401e31e84e70cd1401630b86110915400e0688eac929b1f9c4a64ba18c4e2e821fac59907ea3d527fdc43d072a17443f6851a9fe7029c0a14e658e0a1cac2e98e651d8d3fc619e836e914f229c25c88929fdb3df47328feb8b36401c7664fe78b9e3f5615a8f7c9f5b066c1614f9f8a1a152a7cbc1d90b4e15f27c8c33f06d93e3e194818b05891bce379872e9ccb0ca47324f8d87ca13027bec7e91b323b32773c5090dd21bec773851c9ef300cc5534f6f89ce38ea68dc61f1a35262e01d898b017a00726c3c11f00aa02bc6c34f59823e04021d7c15d034507be20e837b075d058e0f781eb02c615f279fc5a50bd13cf601e803900020034138818703893cb62d2857e9e3f099c0c34f1b85321e1a783c2eb05c61eea782c50d15653a263bf84b7093e1fd2729c6110c1e03ec7298e8885330bac14c4191884205340c84eed8af20f9a3fcc36b03991fbe47087868f3719147e1477f9dda1fbc782879b0c8a3f0c3bf82eb0ff13c1616f87f89dff00f401d8ef78c2a18341644eed894a1fe2773ce0102ce074410f4edb8b1e09ac2f44ecb8c863f0a732c24706dd2ace2c58e64955f2acc55745cf8c623b2a115c22b0b9d2e262c38b889dab01ac71b4ec58b123df2560c64915812fce3118bf29d8702d48264ebb80363c1a33dc2b520090646292867b03213ade1338179039d3ac6134825901290e8601883a09d5f135c3364ea382f20aa274cc63b0b7e19aa747c29105553a0e0578da29ceb04fc7284369863e09341b445af8b5e39d273ec1791a6d39e606284c49cef3944335866d06e20dbc738c2391e1d39461a283430129383e26b84fe9c0b1cf42698a138962284a463c2eb05e6231a489c061122537ce03f80810b8d37ae0298059082136fe02a8059098d36e6070848d14da122a502c9ef140936c63de82e30f11027e321819b113501c604f80709adf349408b46cf827a3a1a0b4c1690d9d1f2625b84b90f91357e30a860d058d1f1e25284b90f8d18be315862e8a87150c30c4d5182620d6a685c4c1098e38f40958094980f190c2a74be382720dd25e2c117022602dc77b4a479e56291c00e4a6794ce2c3a229c07b011a114a5c7c469071d230e3228b8e8ffb1ff47c888c2974f0bcc46bc2df11ad2e861458eea840f074c1034b9989a63b225c6c8c509662322560c64d0c962b025c4c5a30afd271632089c49707015402b8312954f) (ReplayFast.packedGroup 6 0x714623c241034d0d76094835c90d73e241a0886a982f0d042684bef90d619b25f6c33b10d624a25f5c4e708ce3a2a5f4c2510c26412a32fc32d0cbd17762ee865497cf120c28b8d57000e03522d7c46107ba3ff423c44f19ca213c42d744e18c7613842de866890d70dc41b78e710cd520be435882f062a20b2435c31f063221aa519c32706362572484c03f146523d61f58cc891e723cc47a8908877b389c1de4b13800e005c06b456980fe15a247ac8f511e60e4c47c4a0f819a031c1e848f391e623d24c4c0a100e5243e6cc8f8a91971694811467d8c7619b208ac67d0cd900ae017802b022922be0e989fc90770e6467f476981763dc2340c68114de0c323b3c28b1742243a398c58f1ad51ca6050802900dd0b3e56a8a57059e27ca36ecc4f035a311a36ac4d914891b262c48fda8d8f18146834693803607ac0f8823f1fe91a3e28a82508cff005c00281828cf7162c0f082228ce710fc2e846598b1e05ec36a45e98b4a19aa04fc45f08c6027a2cfc25f0bd115e62c7826b0bdd15962d48dfc8a870e7423c453da0a23862299c28b05523a7c0bf80e1003914962c8822489a30a2c70c871b06de0b140178f24897710f47a344838032002406a443592320b9c50a4423811e0682210c50d0aad106e20d892f05d625ea20dc41b0842258419a894505be25ea20dc41b12c21086178897a88373a9420d80b71a6e00bc3b387691cbe055400e842101ae34042118371084f12ec1b7442386e20dbc056811f0466025472d83e12179108620d883b1d4910764a282d712c1106e80c830f125e0a4c169894488332fb45f78a8e835700f40d543b3850e0c940b782a486030c9c18043b1864e1cc21bcc26306e9072600280c703910dde2c581e10b050be6762839b03d3007428a81e904a1094e06986fd1d4d09461ee8e12846305fc06982ac845f16444c4422d8c2a1834162422b8b2e142c2b241ef848a3c4a0eac5c10b9210c42c141c38b1239120d5c15300a1063e683845482a305740d0414d8a66155a04ec0b10139047629f85470c3103ae29e8542813b08e46d1404f82c207ca024c09100fa115a01acc81006a305a021c8cb05d6247a01acc970092323c01a8043191501260538049190a06ec0d580091b010126053804919323fe40048714809331f40538d2119063fdc0d480eb191619ec6cf86a5038632241b2822b1926109c34986dd024237e438a80091b69010e0a88c85009e3fda01ac049193202746428ff70382070c6418c89008610ac01a8c92813b029c08e809d1b01047604e80070482068464b85390a6a323c0248c9881d703ac021409d8376325a027c0a71a42320c0d4867b1b3e1a943478d93038632241b2822f029a012464c804f190e02740908c7c813b08fc02b80a700721df464980350129013e02480a71a42320c5f38beb03ea0754129825105f202747a34043814e00e4091804f191e012464c82450085013e01c80a71f02321c6908c831fee070c644822d029a06a40918377031e1a3c6c9804f0d261b741bd8c990ac6324402c8ebf1a5602540f78ddb1a563afc2918c990316047463e40eb81d632140dd85391dc903ae21684270072029c091837b193208c40758c88846308c40538d21190605346488c93035e376c6468377031e1a3c365837886f709147fc8435002a02521bbc2b1014e37d463e41ef9932024c03f841b0846324c64a81ef1712134c22b41ef9d2e134c273896b0b3e38145a98bc1094e2e7a05fc0bf141d06ae29c8ee5077d064601c80a9012901461c08eee806f04bc073403583560534114809d086e10c464a8c911902014420c8037084200d436486c70ce619fc0c7811b056231f471f8c7e806b00d464b41518092326405382430a6a06ec771404981d6012464440eb83863fda024c0a71fd232341bb80eb014e3fa46468151004a320c0c88c85037601220c8c1ab0766149436486731f790546053847d18fa05447f4837719190546053812101ce0014075cd151b020644649403586f610740f783b1006a32642928c8503763fda01ac47d090631f409080a701ce02f40758f99000a31fc1588239048a08fc1218d151b0232246458c87190a324c0d4809d02a200d2241c47d012231f407380051a4910861e38c171bb632320c8c191182d105e11f84310af2405c1f3801b1fba07b21fcc3f9115d06460d481bb038232146418191078e32346ed8c80823b029c44480490e2a000c00280091ba2048474d8483192a11fc23e803f17d23a5420b811d191a0eec213840d07d2324c1e68b12882f04842418c9508fe11f401f8be9085a047604a89b509ea350408e865919160ae420b872906210476268825b023a0cf464543b38a4a0ddc21083b29b6b11f42419049192a115c2118659023a36d2298c5311e91274631f834b0cd6169441a49b5936a271e25c89c692e30aa438d895f805e035a4a8c95105d60b8c56f495193a20bc450049438b1e099c85c432f865e250c4a9833112e10cbe19789510656257a0d2d0df0349299e3c28a66a1bf170c0e750dd93de3a7a77ec0e31987191424545458a8a3c32660cefd19810fa61f48cc307da324a1f4c3ef07d232422f3c55d0bcd436e8048bc6a1b3138470e50d784ce09ac31387fca1ab03f480c4f9f8b463e7a869c31302520c32061c0c302012a7e324864d153d))) (q (q (ReplayFast.packedGroup 6 0xb0c19a87a91f82206c1948eff007e29943cd84cb0f0e0a943538d051a5e1984318859521f51e8e25b877e8f270b7c3c945e38532002c00085e285031eb414c800b00020a042f1cd9101ad0a06140877f0bc61d5625487c08bc700fc01c81ac850300fc01c87d9035b3f3c1e4400d85320bcc0d4803d007600e40d6800d0f460b9c161878706d61ec462e41ad85320bcc3ec81a9001e000440090fd1f8a06b42f1826b1ad63a4c32a87eb074a1d54140400d835200f401c8001001a158436e910503091e8e16d87a2a1fb000400690fd0f22060a882c2990002003474983750432060a881cec100c544062c68e928eab06a43aa50ff8c66080287ec001001a06123d1c2f30f4543ee84088089f8b0a6401e80390002003462e8fc50db93a8614c803d0072098c7504fc39f820a62343c6cd0d0d3c6e14690e29e0f185c23b452580d61492750c1790389310618a832a94cb00fc01e803b18ce3a823ddc0d114c50a663dd8299007a00ec6208c671dfe29941788c458fb2128c3fa4c4185320bc416b87a28f773c1c78d47b19d96157a0d6c039188206b40d78c448f5b00ec01c8c228f23163c74942998f761e443d687bb1f860a623d6c7bb0f5a1ec432287908f5b1eb425087ba8f230b7c3c84efb89ba3bea715c50d0b6638aa16ac13905a90ece37686af07652fb619d899f17d943e62758ffe98df31bc63b4cf1806604625eecc8f19e1153e30a86110c2e153c5ee901ca19b08f47724c6fa19a31ba71ac3271a6533d61d68cf489e313c47288e349bbf0064005871b1bbe38625dec055177943de19f83709dc7029c1ba42078d42081a667cee3166506d60da8da4993b020c60e835a8be316642f84ba18c8a12347e6861711850926124824f134d188630f8621172d281668084789187230c50248f58c320fbe237846d00390e2e1c58ba087d70fac47a8c9d07de333a87ac925117a09344774041816a010407350f38cda13f46c984faa1e30ddc2188ab2a1df0c6c18b885893bf0bc417589dea1db113c2f550eb961a0b8c51a50e98c92193456250e783c23592872c179055d3bb62188eeca06b015c81a430782520c1c06150e386760c3202fc05f1cf520b618b882ca1c3119c24550df933a269c4d48f7d1341432e28983e50b0942f64a782d3127942e626a84c4960304b4090837116013246058845688fb11f44c7849f1679323e6488c8ea14f0dbc73a83749cdf185c2318465042239ba847c321211d428e4c78b33096a2eaa7f7c6110c2a152a207c40f1fde102a84ac5071f093abe31f8eae83870f740e14e9986a23a6283ac3bd0aa5418621f85d6a0a3016c10e504d9a5a0612338c5550ce140c62d98e44a04b27bc00e85151e293fde09181149dfb137c77e4d7b80a6087220fc2f11fed01de04289ef1af50136026841f00ed406e0b9817b003935ee3228d7b21b9405e835814109f93c967928e969fef0b8c4e54fe985c6287a14dc069073a0a6a195c32b20a93f6e6828f169fa7030c6ae810090933f4c42c82f110913f4e17582e31115122671884d309113ef6233848909813e6623384e7202618f471c848a837306e40ad821c8913119c7648e3909113e5e81f8c949a3334642604f7190223bba7aec0ab03893d2656689ed05ca2d12796c48f09160e142168d3a9e4b2e6426987f69e27119c2739007202618f473d8e3909223e1c2d98cae9df316948034a1985d62862777cb0505c628a2772c6110c16185c02744ef89de3be22f9c6150c22185c0b0815b0be6152a438c87110a621c418d89c29dc7429c5644d93815e364a6fccdd51bf13b3e31290ca99f30f6467c4cb58c7e32d275dc09920c13ace2c38f968ce319c40af46678cce3aca738c26b209939ae32090309c7f161c796462f8cae18ba570c58f15c11ca608787289c3b18f48514ce58b0e33926d8c45f20e9366e00a8eba97270c7c5c94d0b88ce342a40acd691029286e14b8a1a93ff161c4ff41f78c9607da0cfc28d033d041e32581068ed7188c73546718ed619c26b3c0051b3529963138a648eeb1dd46d842a18c8a0a82102cb1b0409218e2768862904b0a5441242dd8b1a0b721c3c37d070e11e2636c02f1acd31a606a80d900623af2633c60f20350f2663383cb079231a2633cc67079a31b2702c0cf01920f42488c64d122137f62739015195e39ea4bfc2470872175a1d5c3ab031625fa6fccd0700c52f8e1378be2899b1334198883e9beb04e43bb4a3189d638720b6c16d1461376e282851a9ba33b3c7464db58b2235aa6d1c4370b8d366624183a29b2710ac0f74d2186421c7a55ccab908e9345627d8f8309f933fe30f85071a623e12664c3270e3d1e861cc845d0f4132661bf8fd2992f118437e8de4992b41ac22a84fa9927311c67d830c8a3b14747ae82a4992332445e9859d17ad32462cc859b17a1323e5ea8bdb0b2e2f62646c12d057635fa645cd0b07c60254644c4e91489321e31f82c5212a0b22642c61f0c422c7a641c3dd1ffa11bc06b803100523b125c2c4b117091bce2838a390de63f8a640c5830afa08fc2e449999332174258dc4b9094a12c458d473588c23d3c3128e9709a62e647189075016e3bec1bf83f9091214046ec8e39204a0a4c39a8ebe957313ec55c84fc98ff123405a894a854b0a1c18b82a4901b03ec4064151858e0b24120815098fb) (ReplayFast.packedGroup 6 0x1c14307863d0cde062474584c10b2a0f3c38e873c93cf135c27d45d180023e8c21c84430ba239447b6420d841a2b1c3d6c67d0c7e1eb2106c4970cfa18fc31e820d05b229324bbc3cf1f3525ae4da892989ae19f464a860f207d21ae1788ad29037000431d84e120d91d5631f867c849f2c7c4358c8508a62c7c1278acd163e2d1400087cd092e206a127cb450eaa00f418a872106b221ac5a28b4305b2294431f84570b2a2d942e98977049e3a0447c47cf89ae13da3d1c0010c0a182426b90bf1f4641b2229c7cf152e2a743d184d7215a114a427c58d109e1952470c2eb05be26b2435d089166d213e0008e110b4a1634302860721ae17a43348e3f1d6617ac098823d1b29206e7148b2c840f081c7aa4817800221aa404c2d314ad07de28481f71e42180c2ca8f6290030c6418b897b1f4a27ca3fac2eb13591fbe31f8c168fd7164403582228fbb0d6484e85d28fb30bc45a247d585b229523e7ca9d05e22a0a103c2070dd91f2e000907a8f8b05e413182af039e36341ba47b185be29423d6c2d914951ea617589ec8f472a742548a9a8f3f0c5c74989e68f370c6418a89608f2f000473b826f214d1e4e28685b30b091e1e16f8a4a859f15c432a41e993e6279c24b89e882970e6c1ce81e8807b192401e864b16aa0b3c0a5877f8c4a3b02167c77f007a19243258b550f0e2ca475582cf16691e1e1cf803d0c922ca45a38b1907322f843258649007a2d54760814a85f3000417c839d1d891dfe324803d12d50b3e24b8b5a8297192401e8b5b029612dc59f414b829600f43248b5b09a6129459a414b8c96192401e8b55029625ac2308e7b1d160ea20a5c64b0c9200f45aa82cf1652118473d8e8b02950b3e324803d16b6192c5aa8497166a3aac718814b87c63252062c3dd04a20314262403d807a192c0a58b5314261cf431e867c83bf2c9c0ef8b448297052c01e849508ce139c80a84c1070a10b40d683be856700041f78f8d0039052e15982cf09ae218c0a585728ee3135c33e860f1d163e5a3afc4d70c261834260857508ad15ce26b9016829740f40a58573207500f601e8eac83d300041d1904b01fe07a23aac2e513d91d163a88618871b3d3c3a8838c807b0acc3aa8745007a192c712403d8c4a195426b856f007a19ba3a2c74508f91d563a28e7b09ae11f23a8c0011bad1d1615982cf09ce404c07e873f04a61d440d687448ea3139c31e8f87144635fa39fc001202603f4273873f1cf618f45758f4f08c2189406a828d11b63ebc7c3801d1afe058444347458c962b440b682e516a519f600084d71ea643cc22b461b88da3bb422b44eb8002186a01ec2cf06960acc275803c8bc700040ba82110a2623d2275c2cf069600ea24ec4bd0af9018603090e685670acc26b82b3059e13ac24e80010676267c5f6908d1302184478781e721c511f623e90a2893b0acc273864b1672213c5a944178b0e3cfa159c2cf03ff24a4302860f067619f433782b3098219540ff858d082d0b3e3268a9d153e19341678f991532114c24e8a9a859f193416782eb137d0b3e3268a9f059e2a0c8018a2509ae42b22a8c4d709f9114e26b84fd09f63e647c18a99092e2a5a167c64d05e22a7214cc4e7091506b62d98f92817f2b2c26b8ad6811b0e6c23a4089800203344fb407b815a08cc13f403f807600f65858ad480770bc401cc2d714ad003e14f82e5059d003605a80e6801702fc073400185320004007800d011a0a642a88271192200e40058001007a00ec01f82eb05be3f2c1b582c30ee21e7c0688ca8807f003414c803f06d63f2a01fc00b007a00ec16187928073002c00682990aa209c4046803f007a00ec01c807b192230a41b582c31f9e0f243c9407b80020a64007c13d1f95002e0008299007600e42f187ad01a2002c09e8c2880171f6400682990aa209c4046803f007232440d64001807600e4614845300160004007855105321eb406b845f001a09c4044807b007e00ec01c8143091a3bec70f86110c823a4c7f082a90aae34f43e581670faa1f747f687ce801f178c175800d053200f401d82df1f96003c3b8445388a61d123a6c2eb02d9178e3c3800d053200f401d8fcb06d60b0c4704453807a00ec22982c31c323f0c765832902ce1e8c00682990aa209c440b880110363df4404445789ae19a2229c7511889003e1b582c2801b178c006800f0e9a1d7a007c7550bc6003c14c808d00f63644744845708a642846838f3c8eab178c3a2c03b0072002c00080d51845178e01d80390e8a1d542f18c228eab003c31386551fc23af23a8c2df094a1e5a3a2c00f0e8a3f246b547458efe1d143f584a70fb11d163bf84b30ea91546006875085031624749400f801a0a6401e803905021e6c2a887b10ebe36440e2874502ce003c7508ea5055620043d48a330c2e193423c87c1872234ca007c625007a00ec3f7800f18ce11e23d8ce970f45003e007800107463f1c32a4551801a15443a8c75109721d7a2a8c7b105321e6c6c8800100160354140803d0072073474987d9094615443fa47b185021e6c14c803d0072002c0008503027a035474981cd0aa21e8e25c84a50f8915462a88e1f1fae155a3a6c2eb0e991e6e3d6877f0502003414c808900f600f401c87a30fb21d7c0e281670f361fbc06881431d0e312422088168f373a2414c803d0076)) (q (ReplayFast.packedGroup 6 0x138c23e43ff801e18940938ead0d06195423a83ff098d10260078a33024e138c204845f08f910263128655081211d2271c6250caa04f426b8e0f07f639ea212c4e30cd9049e21281270b7318f423e4127801e3d3c2308a051466205c09344259466003c09e84d71c1e39ec212845501623642052c5b901491e5e270879694cb0ea460949e993e612944f44a55968a1294596497f92fe3f62093c62508ee11d406781270745294654e831515a9291e1d48e7a93df27bc4f94a33940a2a52518c1cb1bfe071a509c625024e11d2507c1cb219e071a502d003001d27de78382aa813f184c04f4191838e06440e549f58c26185c83a49ef82de25ea4f3d0b1039d02963ea844f012a029408b47ad85e22d5a278cb13055900e670e84f0801f003c01c87ad13ce12524f6c33b211a260486a826f0285279e31e897893930c94193892e8f5b003c01c81ff89ae07fa01cc0390f5a26d230dcf9509c6186a3d6cac70f5a2c9a01cc039136900060008a04936f000481a49ad80022ef24d2c001174126560008e7691eb000447a43ef80020fba4bcc00117d925de00090f291870004461496b800240924b0c00118d924ee0008e6e9253000480d4077800201da46dc0011c0922460008c8a90d700046c948658002374240dc00117dd2006000893a8a670004299476980021da23eac0011f390f4600083d08f9f000446d47c38002283a3b3c0010ecd1596000856489e30004278437b80020dea3dac0011b11014600080508f4700047bc409d800202720f7c00103dd1e7e00090dc8f3700044db477d800227223bbc00120d91dce000877c8ee30004758476b800239423aac0011ce91d0e0008e828dcf00046ce46c18002291a33bc0011a15193e0008aa68c7300045bf428580020a12314c0011349186e000864e8c1300044fa409b8002026a302c0010e85180e00089ee8bcb00043bb4211800208422efc00110c917560008dca8ba300047c044bd8002366a254c0011e1d11760008ef488a70004723444f800239ca20ec0011b810ff60008d2886d300046e142ff8002356204ac00101290076000801c83bf0004680413b8002340a01cc03909622b52079c4d7144500e654a8039001e189c6fd80f30276321401e87230d161b6417881df112a11c4082845b01de411209dc32105e22252079c001183a0a3407982051e5e04ec852403980720bfa16cc31d0642212a09ac5131721037605e82c6807326d400080dd0c7a13746a080390f5e43ca01cc929001e037426e8a231a8204d41b480390b2a003c5118c850faa00f433b82e505b217421b4c32b063a0c842c88e93109504d60078aeb01bb12540078c85026a0374494877106d22b244488b2f06422fd46058cce86d311743b8803d06d2125c56a8b53112a27cc2848d210ed61d5452b4369807a189c683832b0cea194436086a1092e2d5c56a8b9312f50cae868887d064e25820d6c4d71d1503760008135001e06b4195860b0c0a2e0c07980dd0ee50cae6838dd5011506b600784d71ca603ec2ea903d0c3640e209acb45092e2cb2080c129020211bc7e9411189ae411409a84c4801f06b400784e71ede3e5475f9014801f06b400787cf0929003e0d68453001e2c7c17f811106563e6424a432b80021f0c26b832a82230bfc0f4811116460ff41b4849487fb0c643cf858f12e50bfe17f8ac686d3401c4bb8f6e85ff0bc4593400f85fe3e6424a8001001e06b426b8f530657279c22784471ca241b4337860f0b62177c82284c11b0e0db217fc001001e06b417f84670c7a139c79b8e1d148a37d483642ff835a003c0f48494822300042d285871c223b043028607146217a4334857d1ca212f413a813902220b5408983fd0bd507a600084d71ea640b425486550bca113c2238e511b59003e00789b482cb169435f86690c1e183431f84c31dbe38fa007c165035a114c6428f99001e1e44195400f82ca06b47cc8f490f6a08342298c85007a07a438c82871a221bd44ca850905fe18a431f8603001e303a17fc4d708ae19b42ca83290e3a3e8417f432b841a1d541b441658656059424a84670c7a139c7b78a45195e358408a4165865606b42298c8509ae3d4c2548fdd083a0da4000863f0cda0d4c0b2441d80023d4c26b84670c7a1072254c0011ea6135c3048605083b1b540b243698f36107401e87191a220da456a849715910da64ca81d319fa295c24b8a4c865706b477c820d0929093e3138ec0841b169426b84570ebe1afc307863f1c7e3b7c82241f782d62af20d6c453190a093c4b5820d065606b426b89ac835b2d5c7c48a5705122004593803d0952341c4bd83691666117431c8c9b169a07dc0d68b52895318243028e8b098219a44bb8b5286572d5c19589b486d3119c5f584c116a60f3c0e9907886570cac314867c8657135c56a8315007a19d438f87190d8234441958a570c7e19b41948a9506d23e944bd432b862a00f4144832b19fa03bc0e8904517d2116c5a985090dcd08361068b250952135c60044a990d60834592896b049e114c3d184a916751e8e0008f8914aa0a243eb8fa30f46206c5a589e70a0e110c8368e51031e183c3378979208a3a2c2ca80ef1e862d42435c20d10d526b6273849492ef16544bb45d1928a3e944d6420d936a0004127896b09ae3d4c1068fa313ce110c2e8906d1ca2) (ReplayFast.packedGroup 6 0x18ac30e87410ae5106622f8ab91d2d0fb626990e086770b7c0ae803f001e281409e8d911d1a39a47698131025240b4430903286073b242338e3b15e23cb20aec00f007a05741818b5b168a295c54e861f0676225418d83ed0e310fce0e9873286770c0c52b833b09c50fb61988d051a2215ac26583ed20a90cee0ae80d106062a7419d8b45007a1eec15783911ed50fb60778ffe8677295c18c831712f627cc06890e505b62402181c2df02ba1cdc25b8f25149d0b460e98e2e83d3098c827900e82bb3214007815d03d22d6c52b8a9d0c6a0cc416886bd0e1e03bc1028e631d910b4601e865083d307a40ae8c85001e00f4181862b05a212c45258679111e41c40e8870f01de0cc4592803d107e260c39084cb0b2a166c2cc86d116422c8c286858517d224c41f183cf162225cc1f98c9516390b4654b8a25092e2a645cc84d31c623ef471c8385091d07a60f4803e82bb05741688a9d06362252168c15d05a20c6c258888e861716643ee415d83d20572181c4b116510b462588a9683ff28ec18d885e83d326d40c6c13d1ea22194856415f8962292a0aec15d096229420aeca97062a2b1a084c5b50b6e025205fc5b51f6a10b472240b382c207c201dc05d0831003e059800f0c4a00ec084815d067607a41818939017e27cc0af8a5711560b44480415f867618fc7c4830b204502fe0ae803b03d202cc19d800f03fe0c0c49c810912f6201c58b80bf112a01740af8b4d0fde3c6c4888af114ae33ec480855d031a33144c48ca0860716942c385e90d7e1844306849d061d083613a8d6282bb04240ae889503d225ec54e8b450166003c4038b17041a27cc4f783030efe2d4a181c28700ba0c6428481d304160fb434d83030dea03bc2b383cf1e9508360ae820d001d057608481e912f62a745a2803b0166003c3128d6b100e3b0458b8b53200627cc4f785b902ba295a2dcc1d307da0c64144830301de118487c84c7193211d21f6c5090d721aec366869f0df6075c81783ed0acd138e16989f2821300ec007862502120cec27185b90c7e3e248118ad906170c2c76b45b980760424059833b0ae722ac46244e3816600ec084833b0475042601d815d02120b7c502420d88c23ab41d480cb0d2d07a60598731001d057605990230682003c31285dd06dd04260ae803b03d2083408488e103b7135c7c44109801e1894059803b1fba1fbc6fd8ec109c60b7c0ed8a4914a6074c23084d7208a39ec07783cf0212393a271c2df128908362dc803a83d302cc0f4803a82bb15cc01d41018e6202fe31291028077003c05f815d020602cc0078101007611f2080c8071e2500ee007803b017f02fc2718ad4817f0bc43bb403b82ba040c00780b30c4a02fc56a803b0c7e0834230904509ae040205fc15d0206003c27a80b30c4a195c16f86af05e218fc1068461017e4114080cf95020219b239fc4a5153107ee2d88fb282bb057416f81fa82bb057454a473794ae1294526415d801e1abc815815c8d5f00ec51f42fd82de0a9217dc26f04ba02520edc73703b507de31d879683b71f2c42f40b381662d5c3eb82fb0f9642ca059c73f0c3e0bec01e87a70ca21abc05981db13e60b4c1738a57120218fc848897913de0a9454e41db807a187c390835905be1d6c3fa40b3807a1cfc30f87a70e421ba4328868d0e32344443182fb001e26fc3ed87cb14ae02cc54e828905b6240446c897b03b618ec40d832920aa0bf479080ef03a22d4c3c98be90751076e17d87db0f961cfc0078557169a3b340b382a9055e184414780d31036311c51840b3937e1cfc30f803d0f4e194435082fb01663c6c48881d11202076c0fb897a83b73c6c0e8833b007a07840ed8b530c763d7c68d4a05896e293a4dfc2fb0f4e1cfc30f803d001e1c841ac875b05be129425b8a4d0a76293a462c2df11891d6e1a0902306de16543ad48d984c605e41548e5705060ca417e810b03a24142462c2f311b11e9e43182fb064a0c6c3d389c913e626fc19d82f31cae23123d3c86306360bec05987a7153a1f6c48887cb13db240416d8a568f4f218c18d832705f616e478d841b1a6e083c84645b98f4e0b7c3e58a3a83b73c6c19d81db03c207fc2dc89778b8a19aa488c1ff13d9239637186f51c01218e0598737112a0bec3e587af85be217a39fcb4505f615ce3e687cb0f610bee2b98ad505f61ddc00745738e7e0bea1fdc8630ae50bee17d800f15aa0fec25b8aca8f5b117c3e743fb8a760fea17dc00f0fb2187c05987ad00762a5431f828b05e22a7417689011d0225ec12687af028a244419482c7058a38e4687819b0aae335c17d8cd48cd325dc3344893912a12dc44947f7968a12dc59b47af88c23ab482284d70fed1dde3d78625201a0b7c179828d1a6e3a9451f88e5005e032c31f834b1d02178c41a473f801e138e54a803b051a34dc752863f0696223401782c70e7e02f2204c63b07a218621ffc1291ffd0fee2528ac88323002c161415d912a0bc443e414d810202440a040b3946602cc00789810c4a04f46fc8a64824f1d442c240b3801e11840078a33024e138c2dc8409001e28cc1ff8113024e3ab40688f4d0192033c31286551a0e378450284e71ede401c07a8fa91f1219b450983fb0eee2bc41a1801d092205740a680b30322011a059c0b304de1b7446282eb120128160078a33024e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e541a1841d0bd9057e33385e902be307430d85550ffd199e33389488fff0d7412f8a588ccf263c0af8c1d051a1f020afc4b902bd17a63338b470c860a2c0cd82c916a238646b385e912e206345d045e98516190c0cd82c5059204b43e1861d0bd2387c40787ff072222ca5d0c28b0c86066c16282c9025a1f0c3e485e896a32d1c145864303360b14164812d0f862d1c59a8b5090bf0f4442f4b91983a0a347528b8581961eb25c1c50f17212dfe0428c9c8ccf2d1c145864303360b2459a8b7f1c32359c70c81670516190c0cd82c5059204b43e1862b065217a425c86668bd338640ba853d0e361da42f446678fa608043e645e98a7a0a2c321819b058a17a41e883b91ac2199c8404b518516190c0cd82c90c4e03845dc8b51183a13aa5a8c28b0c86066c16282c9025a1adc506835b16a202145bd4b7f8516190c0cd82c5059204b43e184b916fd2e0679584670f9d2dfe70c87df16f52df669b87c316f70a2c321819b0592189c0708bb904212d4674a872503892d2e31389090f9d125e60e8496968f12e420d4b438c760b141a987da967f185c41e8b3296773cd4588839b0f752ce635d8211055d2cde1dc8b0a966b12e40074b33851e1aec2a18608965b16647324aa19fee19b24a4c2df1291119630b846512b3118c27548758c9a192c4ac8bf110ea01745504b2984c6073a3f3c7e716430c7c0a4410f821e0872574c10d0a01236603e88d88b7f135c2708f930b7e1f524dfc5931d2526f61e887f4930300641f3492b894a12c45c048478c7619f2414c92b10520c6442349579c2e39b46a04947825a19b232cc0670cb122ee83189bc9037163c4df8e708a9f182c2a741a5834a0732092c981211a04946dd4755928e0c7c18a89568bcb223c2738114868b206c86c83450eaa1792411c4b115d1207e45d8823063e207a58fc271039e07342e1824106dd2c7618381291633037c155493f927e3b42588caff02fa05d45734195832a3efa42ac88f08ce0b3442a4b0b8c2e0a444a54aff85520abc066860895cf182404482aa940b04dc502485d85be0bc442e435d851a34dc56a835d1a8d2b561468ad51a6d2b5e1cc8f7495ab396c186495f85520aac33f895e89e30a3c2784ad38672397a495c327063624aa566c4d308312b2e4df821e94a318345284ac98142088237dc4cb0df52af64318eac95733a5c241875a81fb0a341388e87115603f452c81370c0a16b42f647c19d9e144628887c0954f135c183866c953f137c20c47ad8c4a1eb254dc4cb00bd235e17888d6917f0b7c45f4a918c121aec15548bf85d622fa061c45f0982131c3fa84e9018525b674b875b077231fa07ac0f509ae04524adc96d062a0c7c4ad496d92da0c6454849c981b200d2425ce1709ba3e8c3b54831939220c4191884a91770c9c19088ba95330c9c1918846952f369c0e74a8d95ce12b45664a8386be296603f81990621294e0a981a092b31934325895894a3184c26b8d1908ad293e040827c949b08e40e64a4b880e035a524c4e71f0d07ee1a881fa947f137427f4a3b83be11d2519c2631b212896265905c86d30dc427e83690a05284e03e827a91a30bac468489d9be622724e9c2eb13a5281626c84fe9407065c04a49ef88be3bf24e9c2f113a5277679389dd0afd219619f8864939f19146dc49bf84da08822bcc2f31045113676d857910d608ea222c44d088a02524c4cd57080d109631f8353084925ce17589da92d312942588b7a92a712c42528b7c928f25a418c8a8c928b0a2c4b88d57136120be077832702091abe17986ae8f2f20bc3cb831b064e254a49cc01b0012060a475c0bd0585233617588cc91c3117c248442f9ffe10bc43148d9826603d47bf488f88ce32220b1c1630b0121f623d90571ffd2196099837090c711847fe485f83be186242dc07d1795010e17980428feb189423086188fbb18940ef879a898b17b407586530bdd11be236846f07ce3d6426244bd801212f23edc2c90f870a2c07380b5055517563bb85d48f83184c28784770d77034c35d47b18c26236c23b47af8c26143c3bb83a308e91e9e14980dd061d1e5e190882e8f0f184c29f84908ef316344a34777a0e611da3adcdb10746387a23fc61308fe301a013c033004d1d0625884a514051cde2528b848a97152c2a6850f1bd91c3e25284b717591bee1e78e7a8cf3118433c46d192e22c4c07089a48cd3137433446bf89a6216a35dc0cb00391ae6137836c8d5f0bc4475469f89aa130485f902d07be0f8c57f469b8b7e16f404a46798c4a1bf46f045e985161c6c46785e88caf286c52145e98422386216cc2d910fa0c944e744979d4a0a34154817502fa39f43138769092e1f3c3e1850d019615ca24bc7690ef1106e470815d1a6e3a940178167183a125c3d886570bd2231420d87af02ea0c9c0ef803d0f8211d232bc15d1d4a03442f4c4b10f0d177623487ce81fb307414682a91a8e03f437385b9827e09bc1ba4573851a15ae154817d1a8e3a94271c0b701ad12760ef808c892f05744708e7d118907fe2cc867282bb05740af8a57153a003c5ad8b4509c60a2430f833103fe2c9c1278b530e623c844bd41ff849e1e445a98f7312f5057e16f803f06760574007815f03fd10b62d18e9c83ff23144558e87024635cc0a1415f801e296419d81ff02ba00fc0af8d150996) (ReplayFast.packedGroup 6 0x11cc065806f0eda05d40f887a31dae1a5a3b6c06f034604ec2f9871b0fde1cec8298c030eda170474984050a0634f476185df19a51f4660e878e8f9b1f343eb87df0b9e1f420f8c1ed03e201fc04780930dcd085e10b8da88be715842ab81b7180501b60368da88ab72fa41f58b1488fb30743ac41a3975611f209dcebd040903f62b081831b8e006c5208c0680df0814037813b1c320aa469b8c53051e03f40d1855b0dba21ac0ae40fd840a04ec15782a9051e314c69b8e1900de3e9457485f301fa0dd4394821c81fb1854308825904d236cc44d801501f90c161ba836f0e520c1410e4549876e0db209dc2050e62081409d816700de189c2ad865504320dbc1948d6d18ba1524435c4b917c11ebe47c890311f63fb447f45df939a284a2e3cd3f06e904ee1028731191205fc0bb820500de189c09d8e930b220dbc1ba83a7053a0e8c0ef876706fa305c2e384770ac20a9c2a685df10d609146d184fa8b8f322409d8e93040a01bc0bf8591053a05dc1d381df0ece305c1d1837d06de0ca40b384510ac2317469e854991ee23f21dec39b14ba1aea09dcc8902fe05dc102806f0c4e3a4c2c8836f14c6032c15384750f5e1584307846303be0ef469a8085027615241a085c69757263c5d54c89840a321610c8d6a964f162c8074ad7968a2254593897b15ae2c5a3dac39f0c9e384a093c45508561ed404381268e23115482f87110856153263fcf0d0b0931f61f2838e83ab07542bf423f847e07aa63ac5811a3a07542898d348b0315fc2c080590ea131ce637815c98db36341574bff84e2073c2aa8bfe806300c45254c5580620e92629ce7104760c141544c4d92be312e1538c22889b3d6c2264c4985520a3c5ff4c45805e3792610cc4d0796312a60bc6df1ae20dba609c37d1a79303e00c800901ad0ede03f808f028503f63088fef1d5203f41db85c69483024c11c8a40980f060c13d801b02b2020444d8a410c7637ca601c28b0c860b1419f87db8516190c3ed43bd9c4e34d41de48f7801e23fc48188f721fe23e25a7c0870e1a03f47c98433213527365a789cc98030734623836e97ff31f41b74bef8c4e035c14880bb1ab92fb60188033055d158e2b183cb1842316475d8c528ac731e4639856318a92fa663a8c570ac631ea5f0c4a312312f7e27d8d3d086637c2036c59300da10325e5c8890e2a034c1574bbd8b32266254cc39b15312eae25a84a317552eb6232847508ee0e6c0658ba192c613aa5cdcda11b4a0aba5c5c093010234fc7b34b7d8dbe36cc1548fab055d2d7e297909a96b318541c749cd939a2d625aac1d313212d4621d8b74969732445ef83748e1b024c3864b3f85520aac0178d22966714fc1644ae980de1582509cbff16a91cd61ba83711da608dc50943f99d2e387c7188b9909a61cd41fc8ae888af18fc22b471d8dca06247c58b8b0e392c8e2308a5b06fe131a58cceeb07a21e6a575c5250fd608cc02745e595d61792567c3650ba52b1e121866a84ff014c03c808504fe088214cc4670c7a0a62111c05700a6088a553ce331631179631e85e4818303042474aa582ce08022f4c63b0bd2186254fc599193d2a664b182aa94b7118452d8ffe950f12e401f4a8591422b3a541cb3f055501ee292807b0fd528b67ec864f045d27d672c80d119e21eea4bfc97f0a4927be6ab9082933f2e6c5af9095164526264c480d692db190422f896c932b05e44c5c58f04ce25924b8c235034d259610f822519f6413a4b1c617166516fe7a985be92ab1634516420d8b1a08323c3c60d0f0d19a631e86688be7182c2f945e98c2217a24a9c9ef153d252618c8a9892773cd449d44ef8c7a13ba459c28b1969188630e8620860b0c14866483d88c620f2448c64b1e751d9e313876691030a2c4b846e7983a1b9a43fc46711211f9e3128c968e4f192c68d42f99e9e0be235bc58b2175186e4a987268687267c4c5433ba0863a3c074406fa1ca034c73e82630d6e186c037815b06850cae35d8e96815f0cec3f380af06563c0c1a7831f10df12c425c8ac686570cec3f380af0f2e307414687c106560d3c2568327063e2202436c86d12ca0c64542486d863e0c544aa480f96f6386219dce7d1d02203c25c833a901f02bc3f38e7d101e12c4436480f9d0205e43208e9708be33ac0698c7f1c3e0ee41d185911e662d2a3f3c80f015e1f9c80184b9065520ce419887f064e258a419c31f064220ca407c0af1cfa203c8018149062a217e25884a51549203e407885f094a404242fc4a5150d203e1908315094a21ba3ffc60f13e906e62c88065213d01be13190e502f23964069861b037235f403747958b2205e48728ea3051e1ffc7018069044a1e5411147ff8fd614943cac25703e51ade0bc8d8b02b6186a057c0af0ccf3a045a3461b9d4605e40e28da70e2a1e5403f8ee4885f218c1f3809101be10ba2f4c617154e41122decda7044916ae048887c8a97185c23a44c58c76217a1a1c179152e1e520afc6270462300a07ec5bd132902be2f48555015e03f438d82711d0e36347b240fd815e17a4145864303360b14164812d01fa2dfc5be855506b61adc52c40fd8c86066c2aa85ab1f2a1534805854a815f17a42aa815f0f3209c474388ab02460d0c20e828d033e15cc23080fd0aaa050c05380af098a073220ec8ab04e2155454143438b56)) (q (ReplayFast.packedGroup 6 0x189c22f8c448123025c13a81f101221e740f88091023a025c13a804d04d61f4401c82711da60a344af43d38c820f442a94261895240120f8c09704e209ac13082750fa20254580811d009a07c41b884a9200a257a0f8c3d3012e098413a826b0fa202540268627050a04c409484c908ce0e140f88d3b1a990f4e04b826b0fa201341e9827104d6098413a809516020dc4254848e87a7013413582610fa209d404a8467026204a4261411d812e09d4026826b0fa200e41308271023a024469f83711da603f4752802f1afe2e442ae8c3a84ab2fb448441f1995e2e2475f411d812e09ac13082750fa2025408e8371023e12a47ff411d812e09ac13082750fa2025409883fe812f0dbc1ba8123028601e41db804d0c4e025c70c871b0a7a0a2c32283350d06047469180e105760e34849411d8c8a0b240a989a50ed23c74713811d14c1025e026836f06ea048c1db809706be0a64092cdd91d1e039204bcd3702ce0dbc1ba81231d4a35fc0178125051a050c04b80791a7e34e41db83290b9a01341b0862708ca06a424b8b1f1cfa06dc0ba87691d8207c42b985cb1a8e032c23a80ef0baa291c1c88d17099609543fb88930a421b8c3758d050d160414193881512f9095661086db0a56095435186cb1e3230cc61e83d3186914ae62d83cb18b1119669b828d08ca163c4af873b1d79119669b8ea5005e013431385ef0bd6157429586411722292a214cc13074902c628184fd016238342148454889b23cc66d4235846a3ec221dc093010209ea210cd3d1bd20cea037c06f18bd10766a0842b12ad0fa628683c6879b12bc48a43c7938a177400e43c187d2330465f43b18aba1144637841b0316295c03a8d4516990d3e2868ece867731ac1e68c76859f0d3c2578990837b31dc0de843b0882242a0dec91b087a241a0c5c41b1201049e25c84b5123904666e78c6c81fb386469b835e809b01340c681a281d73cd40688a98813325c40e7407596ae2c5c21f8b3c80df31841e38c62809b08140268bcb173609bc771404d840a01bc3bf80fd00de0814026807501322fb40758ceb1c320aa469b81cf0f320a3c484860902ba2cc412e826f0736049c69e40eb813201bc0758281074d03ae07e804d040a02640ba811b023207345f6807500de189c2328a910a260df40c58c0114b242140de828d01d616141b78edd098d08a601e841b12f62d1458b88950c3e0ec20decd8306dd062e00c862705160cec028411b97da01641bf8a90823303f4137825d036605d404c8bed009a01bc102862702321e64548801906fa0e6c08d818b051a24443238050831703f4102809902321e640ba8bed152200642328696824f417c093411b8c4e153438881091a7a05741678ad2823303f40d982050e360464431409981fa013403a806f040a026470c82a91a6e0abc0e781cb0f32185c147815d01a609741378a91034e06f469583e107b611546374099809a03f403782050c4e059c0be8175023607341148c010e360a2c04c80cb00b2107204cc1cd031601d43f78421002a014c03c80870782026422a8c6f0f99108638d80cb0516189c20ec4650ea2186419dc2bd06dd08a607e804d023607340ba817d00de01d41028f6514b21e642328a9107ca06f62868627071e04742a38545051a41942c2411b80de046c10280fd02ea05f402c83e51521046e07e81b302ea05f4026807500de081420e871b0fde300c06581191e16046c76190f701cd046e14582c918ce1834628829f071e2a4208ccad9066a23aa04cc589082101d60bc8b28809b081408c8bed009a33ac1548d37055e0a3c3278862809b081407e85f30f32119423b811917da03f40bc820500de17cc3cc8bad00ea05d4548837d06fe11942ab833b037e06dc0b384210722189c15385310b0a0dbc76e83750346013401e841b168a225471a897a809b13d40268071889a30da026c1bd00e230ac2518c27185e30d461c8c19023608a404c804c889b0f2c6194119840a113408c44738ade154a226c0fd040a17cc20ec79908e50a7e6958c7e81fb01bc3138ec101fa0aa430886171c3234dc2b0815d083a158a09dc44d1cd103f6037813b01fa00cc14f454b8b1635aa14fc73b0306400434740fd9c9601be102806f01fa386415482af0fa20a3c0698e9315220a7c1cd859317fe03f469b8e19055e081403787d105520a7c0ae8e9301a60a3c548839b0b260df430a86110c2e10742a585638dba21aa2a5c5d9215d0f7e1ef8094883b189c5be909706dd0a7e10280fd0233152c15440fd840a068c037862701fa04643e8829f02fa05d4455827108ca2a442b18405039a15542f0847709f60a9c1c086650c8d1016743813704e222ac0ba8627188e09040fb841d051a18142024563840a0a7c03781190fa211ce2328474880b06dc62380eb0bd90a7e03780fd040a04ec403873a842f23144f6411981fa08140d1806f06c2189c14f82b10e3614f414580cb042e04ec23988071bce1cec1d183a703e21e8c0d48e87115609c42dc838306fa04dc761833d0c3202546b582bd088e07342ec8119185a2d4c2528b2e8233046425c84a31765046625c82f50d661a942b140fd80de1db43e88205034604ec07e8bad137d03f60198627182e1cec08c818308e605642b08e931a5a10145ef800f0836191c48080fd18b91db6102813b0e36) (ReplayFast.packedGroup 6 0x6a401786df009a0d841b88137012a136c20c80d7016e4064785833280630abc15482351f4a00c41ba8729044a162c1824031807a08d47d2862700620dac0584031855218441b88617009a0abc6ec848d046a3e9431380490c2a1584051825500620fa64798ccc84ab387c1be875a846b34dc01e804d046a025c1b742358fa2012415486150c22185c1578d37007a0134313843b046a08dc1b5827b0e6a01f429d8d4109ba212c6bf8a4b006212440048ff90146113211ac2af0552189c02486110c2e08d421d87d10c2a01341b88dd9015a123413d82550472387c5258009132e0efa024c04d00920ef63cc82a90c22185c15783751892376407ec0fd09190126024811d007907c63138bad016104760268d37012f2c745cc404984ba0abc154803d0b721e643088617009a0dc46ec8137091a02541dd8484807b00f402680490e3614f404b8e81023a3d6c09d880703e2157208ec0491c32025c0bb803d0b223a040268645051614f438d8627023a29743b481f1167e05420f8c645074e07c210bc75d07d104760248e19012e05dc01e8591009a1c6c22f83bd08e9025e02680490e36386401e811d2202025c024804d007a189c10b82811289085e04b80491c3205d4026828b0a7a1c6c01e8f150196085c28b80151759085e2c48a5d0ea1025e024804d0c8a00f404b8807042e0e36145895e842f0a2c743855503360faa04bc049051614f470c804d0c4e025c6e381830ac2228c23f8824834330747a2878e81fb189c048802f054e05d41e3852d0a7e0732048c1cf0a720712024c049136901b6098835e80cb368c1e94049807a013488080490122068407e8ebf042e019415582551d35019602680fd1d7e440431380d3019601941df8fb902ee2e2a032c39b12720ed40368e3700ca063a10bc1a1009a0abc15480d304aa258c1da8b4b00db102c20685910b1201b207ec3b901f9068660e81a10f1d03f628889631d9d012601e809101fa11f4541803d2202024407e82170196157c69e804901ca157c61d40fda202013422f86270c8203f469685610a9e0aac76780d30a22060c0d0c59114b903f623282a8812300f43cc8bac807b013401e8645051614f438d8e190122114431380fd1c4e06841c6842114da292c59f8d26884301340488451007a386438d853d01fa06841c68645074f0a2c3138a4b167e2cca1c6c28b0c8a189c713845f019634b44b08fb900ae01641d38561069e150419d8be90fa50686145804d0c8a189c713853d1c323a040ba80971f7229b42358d67198503f601e853d0e360134210809108a200f41c68e19009a125c2af8d3d0c8a0a2c313845f1e2a054469680e30abe38640b3800f01fa0edc0a181a1015a31743d740fd9c3214f438d80cb009a191414580fd058a24141b64497809a00f429e871b08420a2c3138bb917220d3c217438d807a024404b85570a7a1c6c026838d0843035c00881f0871b0244228803d0e3634f474087ef0516013478a80cb071a34fc1db85c9084201e4041814288433a043f7853d0ea2177c63d43eb8ff20b121c6c03d1c320e340d98374871b00f438d80cb0516013478a86450a7a0b1407ec335163a0e3204bce1905161c6c026819b02e22dec451805910c62cfa01ec09108a203f404b825d04c60fac24b848502fa06fc31084210079125e24b80970f32013422f84e902ea05f4548837d08e913a61f580fd012e097404884858aae121201ec03d083601d456b449787d603f404b825d012211442ab848502ce1b7c69e800f083601d45ab8b4d14ae2d145ad8fd519cd0cce62b8c4f187e0ccc63244858552072c14781a687d7025c07e83eb009a1e641dc825d04de0eec04a849709d23ef21f5c097009a125c07e809108a20fac242839f18e512160268641037e2c2c15443eb812e1e6402685111d9e19045854097812e26d2051c2a90dba0a3c6d94097809a0fac0518ea50556184430a80971d7e030a04bc0a307d60abc0488096814702441f5855f08a201340518611051a0a3c3ac815d0d7614ac1be833a8147024407e80d30146032c1f5855f08a2013431382a90a623afc13a820f043205dc7dc8e2706fa0ed41c4863d090a3474640833b0ab509d621d82748a6302441f5809781fa189c705809687d7024402683eb055615842a782ab1d362fb41d3890887d703f4026809101a6032c1f582a70f5a3ca42b08c3a87d7034c0518b7d08a20134154828f0ac212a436e86bb07461d4c02c8f2907d5062e6ec848c81fb26d4026818b01fa0abc0ba82ab052218543088ea5055e11ec3d180c281fb062c0488531051e0a9c0e280fd188e15240d340fd8122062c29882a7038a034c0e787990c12184402683b9033214d41b78c8d11c204c480380fc8a63032c0698799009a0aa43d681750763155c600418b8b8e0244228804d03160abc75282ab051e0ec40bf83ff0ac2057454884a9203e06f662e81bc89530ee42a743b1855e1f441d882ab0ac2153c12a847a83170ffc0c5828f051a18440488451009a1aec254855f0a560df419d815c8a57032c22f894a89530ee4232c5610a9d062e06580d301220134154856107fe1eb480f8c5d024e062a1ffc079010628aa1d8c09704eb24e41df4097a03e1cec1d84091809a025c138826b0122386438d811d851604744af41f18516189c368411d8c8a))) (q (q (ReplayFast.packedGroup 6 0x123c27589c51c410496027807d95e22e64821406f806200fc04c8c0f06760f2403e814d209201ba03ec031007e0f2419d8099181e013c2808433209201f2037c0310d6a15a431385571a3e14b429b806f02fa292a090c1210249062e1df818a837f3a8c8728617051e1aec04680b8813327dc06581bf08ea026405c420394ce30c20dfc61712b102661cd8ba080df00fc1ab81cf038a155c687853900de080c197404f806205140278079008a02467948c28809f26d40278ea302f2185c146861101520ec414790e50062051406986bb051e026404882f881730ea443140918c222cda027c04f136901f66148b1300622cfc8218d7f0c220a9c585807d011e09f40488332809f00c405c8145009e0a34752835d053e01fc5e58c28809f013c15782ab14c605f430b8611052218241be894b0345013e01881450196013c6c78d77037d013e06980cb00620d5c5438145077a05d410881df011a0da40278c290382331a1dec0d305521084304804500fa2a9c1de885b1ffd0ef630883bd161510860658031028a0da4614440b811a237a202c6ab10c50fae283837e809f05141978785009d0fa62ab8a3087bf01fc0d343bd870a218a1d8c1791316155475b40a98c4e01146d380a900fe00f205cce4b01710ebe06b80bb016e412a0f9c28d0c121a4c0f9438d911230a21bfc61f1b2d0c161df8e1b1d7e024c0b140b9936a1dfc05c40c38b0e27fc2be40b9817205d40be8a91003200c40618305008a216c1594305803203a40a28c2885f300640748c28845300640d040c3806202e40ba817d152200640ef8167028a030c1468ea51722155c14f837f008a369c055807d0fca2d9c18680ef05f2074423a822907223344182838d0e0210f4419438d871a3034604908e871b0e3469986490f162fc21c6cb03087a2b6a1bfc0b902ea05f4061828d1d4a0a7c5c88557187509f6047807d04f90a7e5788dc5061d030e548829f0556184428983e501850da65788e151ffd0c1642e886905ae222a14fc239152102e614f82af1c06008c01881450172410c61440b9853e0abc701802300620aa405c8145060a30a2199c27d21510c165788e151d910a7e15482af1a6e0a3c13ac2390d7509be1e18ae3053d02662ab8099146109567aa8ecd17a108e61f28862831f063c4d342358c4e139c80383ef09920f942ba8609210507ce30a80eb0c1107c65eb8bf5179906f60f581d483430f9434b418f96ea2e8c45a8bcd0f422ed20afcbb716ee2f3c5d287a1116d05768658de30565047662888c281fb144c2c08d350b9103ae1ed8e12816329cc261409787c638f2027c8b716ee0c9c01d404d911e0f7c33b404591121c5401182ae807b0874112858b009d00c601e8031008a04641ba403d80620abc6c683750062388c15740318062063401e8031009340ac4da403d8062063401e8791007a00c431380490006005403c80870f32307479a818f0ac205741d2833a809300c402489d913690126018803d0146012404b804d06e9028e57f817702fe2b9a026c031026604e40ae803d009a189c00d80190012028c6518a2d0ee6063c7fa809303e5028e23485610c4e11444da80d10556184425483af0379025e01e8031136a321472c40498062013458881791d46098c3e2801908d21844024403d806200f41ba8133024a308c01880d1136901c6214833a809307144a585390aad00f63e889b5006201343dd89f517da03ac1d1837f04ba09bc33b40399c3e0e043ad40318062013401e803906de0cd404b4039809a00c4322828b007a00e41b581370092134470f8fa502bd00e6018803d009a189c1b8833f00720126322828b0a7a1c6c70c86271102292c59f8011059206cc4828787071a136c3b840399c3e02c441586548063189c0188fdd007a01241ba8627006237ec038813700720494026873b1c3e3132038c03d009204741b74039807a01241ba8137024a04fc01881a106de189c02683bd02f205d40be80fd05561da420280a30622178401c828509b610642b985870aca1d9201cc03d06ea04fc09b81250342013401c836f06be1c340ae82450bd6161c0f88d1700e107c60268e1f01ae2fbc00c8d3b079103f6026803d00920ef41ba8137024a312a024c03d00620134138826b0fa2012409b82ff09b610644af8e3317310126018826b007a1f441b44031807a013401880491f4a05e460b856101fa0dd462e8137024a2b341cf83e881fb00c402480ad84323a4a024c031007a013431387d100920dbc1ba8137024a02b475282ab0c2e184430a8291051e123407e8235182e24e40f883be846b13bc38641f1827e2d3c0f7899681fb013410883b9076102b601e80490fa200c402682a7015a2b344af40ad805e0dd409b8125009a05d43b483b10147190407e40498fa2012405182ab052202b411b836b04f601f40dfc0e5185102b63e8804901460aac30a86110c2e00c401e804d0dbe0dc4056813704f6049411c848d132e09d2051c04d007a0aac2dc825d00620a4410881bf06d63a940f880a3013604b461441f1947e13fc26f8ed2837f184430b8371026e025409283b5091901263e8803d00920dac1b44049809210ec01e804d06e202b409b86e70d062e62024c03d009a1f44018804906d607c401780d7016e2e62051d05f08aa10ac6a08ed2809306fc12e803d0b72) (ReplayFast.packedGroup 6 0xaa40ba863f0c4e2c444618e2717ee13744da4489876a18fc0d5862713121c6a23ec85f0e7a25a40a4894d08fa24aa130c26112d10d0e31f83511b5d06ae1da828b0062189c2448c1d1a6e3a940b3817502fa06ac17c811d0ed2144c4e7875085f31cdc4b48149129a24ac17c861a835718fc1a5888d204e0b1c05b81ab0686389c24b4489889a05f41da803109be09bc32284890e3610ae063842a8913189c01883b509be09bc145844d02ea05f408e8513091212a2274c4b115dd09be39b885f02922534495861b05de166c13741a182ea0fbc0d0821089bf13241da44d1896221b2264c63f0cfa26d2254c2f112e9125e0da81b7091f3f7c00744858c86066c057850d212512061458d3702ea07b456a81970595119674a80d3077a119223ec1d30bf5119635d819307d1116623083dd1ffa3ab2226ce19076910ee31f87510c32424c0c981de86af3d3c1ab41358c86066c45180af058a04b43e1850d16e5037631f8877111a0d2c09a80dc88570a2c01886270bc6020c5bf90c688532dcc53b8f6e88430aa401886270012266c2f141258a0a04921efc5070a510f2621b8c80853310e438e40c59d5e109426b845706a2392473c400989ae3d4c1668b11003600241594027818a009a08ac4e70c7a0a644a38114878b11840688ffc877f353433543b580622a1a13ec461004218ec28687f5051e0a44055402789ae1d7c2308229098617a42ab802701be1a0c82f8e0e804f11ec43e8de70746023c13e81a7004d031626b875f035a031442643938b1235aa1c6c2890c6a187c328883f19361af4265845b180a41521c3c9b507522af21c2c9f121d90cae22f808d06550cce4508b0680fb01f4199896e86bb3afc73d8a6d09023b821abc7510fe90cce03e8332860b11d43bb8d8483db023c0f690d2854f3ea41ee8c80829f053c2e941079612041c4b7426f88b22d9212fcaad062a2bb2121c6d50129057e0af89a884070e544c641bb837610a20f9c5cb0bd5030e75f83050036030a0f5ce1f034503f628a80fc834b034c51d418b94ea0b5c582412185ae297a08ccab703a62672022c305008a144c13740fd8ea203f402b8580809f2cac2d59046808b3afc1828389076a3202010c04f004201143138ec11fba2e1a074c421154502467138d35078901160228179009e03a4048803106ae2a1c533820501a2329a074c627004237ec0188045007e013c31380211d822a1c5338f0302f22be41ab839f023233a425783c8808b013c72c8205009e0e4c154861107090086010828d1a6e05d40278ea3101a07ac010c0e9004217040188a8706ae299c0904021809e008415580d1040a013c01082ab018e0aa40be817501d201145888d3500aa014c62881130c2618340c540458726013c01082a902ea05f415580c7002a134c1594021809e03a430a8c5116220024022817903e60a9c2ab81a5219600847858d0f0399011602780e90c2a31445888009051e155c12f8a3107be01120d2c0e900620692074c393009e00c421d80e9051a34dc7528ea32086219c101835d00fe0e32101c0e903d7013c60e842b162106ee18c831f152503a602780e90556034421d820481d3185c027820308760efc0748387040903a61df81bb0c2e0e4c21d804f203a3aa412180e91b462aa426040e9855e3aa40da901d0486005414880e90b6a07aa1dfc43b009e034410241bb8c2e013c0dd82039b7e2c420ddc43b009e06ec1be87bb040906ee148843b01d206ec15781c1184507ae2278c2883770a4421d80e900621854308835703d6154c0dd8a87040507ae21d829101d200c41ab81eb150e37cc5338045186107ae153804f01a2002400a8291051e185430b83930b6a16dc36a83e5012a0efc3da839f037207aa21dc04f0c4e10ec15482ab02fa031c5c0443b809e0e4c32083858c2e36fc71884d316220e1442a442b81f611b41f284c6834b0ec402281a48853257418a896e88432b7c52f89851fca2dc2010c0211add0f2e2aa899487932e7c5aa8aac871f183c306838e877f185c5ac43bd8d2603aa1d8c07f0102172207ec5c10ea215dc2b6808501f90e4e1c9804e8187144c0614393a00626d20d2c1a5048629320d2c5c9149e06921b4cc79079631c2025c64900950cce1908840865f1c045e68a8917b50be61268fea8243155c5ee4119823204845cb429f956e2f345828bcf05de2f1a130c61f0e3e2fd469986cd0b42267a12fc1cf12e2072a11fc61f0e3e1b346998ecd16dd050608c8ecd1e022f42092c5891c2608fc2be412187260e5c5b44119872a0e5c5b0407596c601d2055cf4f04522ce2048cd6701d101f6193831f111501be3098c5103bd013e027806f02320114055850280df01bc1468ea5053e34dc0be803100fa035c05b8b67061e048c614407d80de34dc0ba828d1d46013c018862701223b041ae856904be17e403e4099887a1a22048c06f1a6e05f460e817503be3a9435d808d051a00c423a837d053e30a40a68691007e34f42ab896d0972128c57a82d714d501f60e68a59192501be018806f00f2020c0a0809080df00c40278627013201bc751817921ca380c014807d0c22185c614814d0ad20814130803c80df00c40378c2306ae04845438a67195901be04c8c0f18aa00c404c8c0f00de04940908e09040a189c17c4125824a30a217cd0051a4e)) (q (ReplayFast.packedGroup 6 0x2640138d37051a3a8c6a380ff01f60084240834704723a9460e817d02ea0fbc0b3806f0062189c1ae88df0c0a01f475e903f0a060e443408d8d168202e46998bc9178e2d142ce83688133093c04c80fb004e34dc0be8167051a3a8c752806f0062030a0aec3e50bc60acc1cf8ee1071d030e271815f06260c3c32481d10652030a04cc6271d82009c69b817d183a05d41f78a9107ca131c75280cb051a03ec010815d06ae06d40db80271a6e05d40be8ea5019630741f78a9107ca131c01880fb01de01bc1468ea300fa1d440b3862706ba0c241c88be5065e34cc5b488ad133a02645a240fb804e34dc0be8ea50c4e068407d863d131218f40be8175051a307431385e301fe08d20d0c0271a6e05f40ba828d183a189c54880fb0c7a063e7d78f6e81f7068c01380df80620fea061c62100fa052486f818f049a343205cc23f179d009e0138021017203ec1c3802700423a0405c81ed00de03ec23390e900621e5c0eb8587136a030c5cc82a101bd03ee01380210c8a0a2c31381ed0196034c0d080fa8173081405c8404853b1c5442141a19e9e00840d08e18809f013c14e8696887700841458b3f0591075e0378021006240a431086750e421cac374829f03ae3b3486d4405804e07b21d1ce19004106f60c98197037907b638d8020828334c40a040279f32009a074c62102420efc07441d78e461c8436c86e903ae17f42838471173905365e48bcd178e04644fe4121960a2f2455b8a751e3e267208cc1191791044653a8bc9156e3f944ce40fb880a10ba013c0fb092a04440138461085e032c06988630036193c23a411181f63ab424a40fb804e00c40888550815718fc16380370cd9009e102802705220a3c30b80aa804f009c102403b94a23d4c47a40279d4601bc018862708c208a47a783a320fe032c069821108761d440138e3f19f603ea013c797004e05140f6814d091600ec09043a388c208a4156847b02fa0e8a247c46b13dd113626b810d089a2a8220bc2670b1e250c20b859f1dc903d630b861101e911be007839f19c23f7a0d3c1a7188e2b1a0a6c2d7129d044626b814d08de044426089811eb107b60a2807d03d9122e16b886889132c1c16b8a78889b183c82240e98c3e194439086bd0dd203a47c290950a122f421dfc64d0c962afa083cb0d160a041c5834389934639744ce432b86420c5443c41ed83da25ba07ac0f5208909862b883be83db222c01d8ade80df199c03741e3803a1da405a848a826b13b452240af8d6e00a433d406f806201bc09a8555015e168c2c38fb70ce20084321819b1f3d04d60f183b50c8a09847528d37051604d46a380b7183a05f40ba801d0c4e3ebc037819f1c6201440f58388833f191441a8347051634dc0ba81ed033e018c302850283c70ed4037826113a204d41458d3702ea07b47528d47016e30740be8167006211340ef848106520d1c4c7832b08ea0e4429086e31a0a181427d84cb1ad20bc40f1444d826a0ed414582611a6e05d44068389876a098409a828b0ad50e1e313894483cb000c0f2438581a6127435d426184c24404037427384e60e12130c3b504c240ac1c48f25070d0e261da8261006204d481583890f8e0cac5608797089a05d40be81df08ea0e4430e8a8b1cba12e45a44389876a09848158f99076a04d4145863f04c2189c1c44261806213440188135089a059c1308ac1095200c4244448596e629dc718426184c211340ba8135076a0a2c313842888173a4c2ec8d4084c30ed431f844d02fa05d409a828b0c4e102c130871b018e0ef41d08091036a123a130c40b089a059c09a803113261e5c43a82608817113409a83b50516189c0db83bd8c7e321c6ab8656874b09bc0d5435791d60c3a160c2c118750c261f78c7c84730d2486a41e5802a0e946f541ab8ea20ef400e4165a0ce35442614135849e01ba07dc5870b4a384406980cb0ea215f42c08d37006208e40b283e30d7613b40f28801012a3d742f5406f80620ed414580fb090a0ed407d828b00de191438d8e1902ea04d40d280150a2e3c5209ac3b501f601bc38d80cb01a61914145835680df1f1c03780fb089a05d40be81df076a1c6c20586ba80df11340be8175026a00c41da80fb205601bc38d80cb04de0c240d5432b89722952184c71b0d760a2c06582b307ca250401b84c70aae057413a82ca82bb0c240ae426f81062dfc62880e71abd04d61da80fb026a11340ba817d092e0cac1378dfc892f14ec3e44135876a0a2c31f80fb0c4e04d41c4c44d02ea05f41c486190f8e077a1c4c63f1aae145c1c18389092e290a23ec4a50fe5069606580d30c4e00741c081a4826b0ed407d863f051604d40ba817d04de00440418a4301ce06dc13ac1b5187509be14586270876006454841ab9e9e09d47564135876a03ec14586271d2a034c06587c7087503ee1da828b0062189c09a83b5051600c431381ab08fa09bc32284df1a6e3a946a3817d01f6262226fc3b5006211f4137864505160aa40b3851109be14044ad84e90ea9144601884a88a0300c41da828b035611f4154816715821222274cf7d1f1e173a26fc2f109d112a625c87d9151912261bf850705e2208a17ccd511d3d09be1378c0b05f111f60d583b510ee0ed4145908703560ed4145803109120aa40b3847d0952021c25b895705e21eca254c3b50516) (ReplayFast.packedGroup 6 0x18fc14580090c4e19542c9817f02ee050406380d1001e321c53e80aa8283261c52888f48263009c08880cd01a202e409080a51c9604a609080b90c7e04742338494814b18fc14580090c4e19542c5867f014a03340c18dc7002619a452140a5884a261c26b84570b76029205bc0b721e902461f78766804f024405c802709ce288a090ce190171047600486271bc9045631f808f06a625da088c71b017103060608486820f008448c849f123903fe28690b481f7226407ac2f1174d02de1248b0d049202da074c8e51ea9037e6968e2c81bb03e40e440b98062002444c82f30012235a05bc24b12dd02a60e9872680df08c41548177152101261798896804312dc2528916801300240248c1d051a0084321819b11461c6c70c80b516f6290a010c02100de139c764802100de189c024828d08ce420c2738af11a4d01be00480210c7601bc0548495108e0022054c049051a30740048253019626f2037cea5009300240248641006201bc145819b058a02a479b8b7e8153203c004409981a61eb2037c021009200c408a404980120264024828b0012066c5a1404980de400c7a781bf1d5a189c23080090c7602a40598f4f0196034c1e280490c1233e41d440a984fa0022037c06f0929026604c802080df01bc00480998c860a2c0cd82c5114604b43ed406f8012211c010404980120f4431d8627098a18640ba8194808b0cac445831b15250026004806f0062189c0228c1d051a01247408e1902ea05f40548645118602648158ddf162218843a880dd1682067c0458835191e2c145e7899d02ae0ca418f8f38815301140248e81001201bc3138099205637540458baf09322e5a04cc009008a012470c81750e363a041468099183a351c05b84eb070a303a04cc0491c3205f438d800907260eba024c0090c4e37ec022828d1d46002402480990042011414686270502018c15589d9019a003a024c0451cfa02640108045001202a45f5863d051a3074313848f0092063c1084049851a189c75384f1181e0122054c021013218f4022828d0012189c22f83931b7a2bc45244099808a0a347518045013201bc07a80090062022c0c540998346008406f8045817200c403780e901ea01140108e1902ce3a0431081bb21d2041c38f81f10d9a095407f404581d2002407a879501ea01143138099051638640ba8428801f18f420e8957147e003c2ab8df709de3634637409981d218840188009220203d403781bb077e041c38c86f501520b5c4a78a7914fe22bc53d404580120114037803101f60084740871b1c320334063816702ea0e948808c8f01322f6c5868ac3134e2f345eb862f065a0fca04cc09912de2c145878b0715262c2476681d31d7238ba04ccc8f01fe0264088811d17aa2f44317832d0e65047676686e30dda341435082ef0de226a2088cc8f01fe0264503832d21be3df40e98bd08133257404c87ed16c903ee074800901ea1e5407d80e9099103fe55b8bc7133a2f24126822a81f70114074803101f6125426b844d09f903ee0378009008a440407a803103760efc07489870c420aac1578b110c2e059c1ec84c701de03ec38f87190d9a344404c8ecd14f2310408340fb960a04447a0814c81eb0a0400440e980122cec022c0b90089030e0b3837e808b03d40b3809100de011464785c10062008474087970aae3054874871f0e321b346828255053d0116048802105163a0400480310b12030c32281ed01d210ec0cb81bd0c2603d40be804481eb02441d14045962619142c480d7016a0b1c1ad8131008a17da074c28b1e2a032c06980fc8187002404880c3190600242c480211d0200c406580d304de03f41d2817508c9030e04881ec8173189c6fd800881532a4c16b8a3c81332aec7668ab681233e64013c1a30062009a024c4670a2e420a013c67d09ae15443079017023e130a004c049051a3a8c69b802702ea002440640498012012401080271c3205d4815828b0c4e081424289b480930024013803100923a040bc8ea30172185c308828f0152069c0e28e930436095c4bb83551e1204a40894049804e02640488048813300c403780090132059c061800f0c4204841df81bb0281030e0618f03004d030e04881a281330024013806f006239640dd80e9001d024600480270c4e195404c828b0c7e1c6c8158e190742164c06680c702ea02446a084dd0816176c27f800f1b9e0cea048c63f077a02440da81b708de31bc00740998c4e009c32a80090062164c04c80d1040a350470b84dd1c3a16c42ed8ef10fa9026607a82aa8013009c018862701320024061802105161c6c70c80cd018e05d408e899b0ea1030e04c863d004e030c06680c701f60a2c21040fb8132009c01885e48187009c04c82ab055e0a3c148817d130e139c15940098132009c00480210e36386432280cd085502e67408ea30796105a04cc0b90132125205cc099004e00c4313800900420a2c38d8e19019a031c0ba826f02ba2c42004c009004d0266013893b1c99009e013828d1a6e3a94751817d0172351c271802701f6008404c8645051a34dc60e8175034a3a9205cc027051a03ec0108d3702fa189c60e81750132230c32285e301fe0c4c2bd8d788133009c69b828d1d4602646a3817d1d4a138c01380fb004208e47528031001a02e40a283a9185239ec42d8bca8173)))) (q (q (q (ReplayFast.packedGroup 6 0x98c8078ca303ba02541eb8ed5045e1d0c7fa887a84af006c4b042558b1a353a129c3dd1259006e00d905a815f118405741ef9886162413186551cae16e41ba86070e1a07bc2e88ef2835f06bc2e7424d889241dc3bc414b88c2052c6a440dd8b223d8432a860b0c0e0932036c84f1eb6112476086d70c16181c06e85a9049a0dcc0368860824b11841ee85af0d2e0e4400b81250a35093e3b285e6841b11245028f570b1a08342f5840f07aa0bfa126c1e11cc243c4774828481bb04dc06e424b9d9a3f6c37142299eb61b5c11d8e690b4e04fc0f741fb87663d520cfc2711cae07ec331834481eb155409d402d845200b201cc28b0c8a189c01c402d805a204407a8e19033d092657984a115a1067e016819f04920c844244249805a067c124824b09420b62125c9d5064a220a124c02d033e03d445d864505260b64256907d0c4a00e20cfc229005a067c4a8424385d6275a0cfc19f005a00ec11fc4b9152908e61788578833f067c114ce1901e9067e0cf802d0c92187438f86cd0e9a24cc54a419f805a1ff411480f5005a067c321850d0336424c30b81f2833f19240cf823399fe2a52114c22905ca08ca114c02d10dd03fe31f85b3033603fa0c8c50d0f3503d601680f5005a05d6004816881430cd456c842710ad00b61798175005a028470c80ab896e02aa088c5070d9a1b847338ecc81570bac46440a1805a0ed4104402d966a05d475a8175005a002425b82eb144100b617580ab0142064425b800902ea27ec50e811110e200b40b685090b323fec4f54111801227ec324861d0e4619d4369870513d6044454f805b164e05b2055c2eb014205d400480ab096e00240ba861d0c921c8c36989fb114e24dc50e805d022327ec6a98110814305d4050800902ea02ac175800902ea06443bf816d1cba0e440048e1f1355076e2c385550859064617580090465028673880a115c105d65a38e19045206445a38007168e076c0ba4235827e1ae20bac2eb047208d45a38e19047e05d42dc8293066a05f456c8857061a079c0d0c1a1135908fe5a38e19046a08fc2528a16847f2d1c70c82350c921874391868b094a27e44288ba9126908e611a8b471c320bac3a04235968e386455c82eb046712c42004191968e38640c8822984522ae40984191968e38640c8822884570bac2528a1084530bac25c89e883232d1c1088e311d7e1afa0a0c3410c7e3e2410d90230b76065c0a081908437066c7d68337006d001e1318e570b720cd400389e70389001e1318e430e2a2c9c10e800701d90846138855520dd06fe0df9058841718947568ebd18d20e446ed840684130bcc45f41fb9eb6163c36b90ed088e1dac33784f906e507ce23b87771b3211d2026c015009907c6230822883db00245cd41d3825a074a075c51301d50236231808c83af18cc266411d823a37820eac26b1035074e3e1904083933da415940d1a0621e4c3298260815f3d4434f8242805b00b4057847a814339a411d8d3f01421742027c46101a2013c0bc41bf864a0c5c43940198a1a1f7400c8e450c9e0f8400080950e523e420decf270ab2337a0ddc58b03c22acc869810903a906765b984670339069e7a7846108ae3abc26b81a709820d44218844e834f115c7578e0f06a239020d0c4d507c639ea0cfc2f112e5067615c8490832b26ac1748020831f04dc7c8418b85260cd441a817d0c1a3c520bec293066a3b5c6a5835682f3034423d417590522524192882c82c30f1c00e8617077212420afc4f316f210dc2f5415d876e34fc69c81f282af3a5c6d8845f0906273c06a4151866a03b20a6c15b01da0b120a0c60d0c2a0d041a18976825f04bc7ff413582663e42098c4b1118d04a61b682c3026e3d645cc80e6805700ac105411182220fda090c92f096624da088c43d13ca27aa06ec13f0ac90346241842e817318ac59640ab906212cc05588370646214a055c327064a24da052c2eb137501ee0b08d4d16620db2016c6b7005a19ea028c4b909622c9201dc00f00120bc417988f0805706c410440278c7e0d2c3d3400f805602e40138627014a003c4cd8d070fdd003e01380a52202003c05c863f0516002431387cb0076044406380cd081201ec063828b0c4e05dc044805107163b5203dc06b00f614943f581130466289c25f822e8077009c05291010172003c31f828b0012189c0558b8300760444066808908120674164856108fd02ae00780b9004e18fc1458111018e0334048819d1485029601580b9004e029400880831e6e266c07388b2814b02e40078027014a044406380cd0516189c204846d0145029601380dd014a009c00780b90516189c5c080cd0e35029601380b901ba0a2c004812102220334055403b8172009c31f8005018e11ac08e82ae805702e431f828b0c4e00ac7d2812102fe05dc01d402b801e138405c8e99084a009c00480a5024200ac02a809b0b7d00ae0158d550306004c04a40a58c4e195470c80a50b26135c7ca400f8c4e003c68381210222009c06680c7017218fc14580091b8e04742338a428157371c643400f801e1e440888027017218fc14581210012003c0fd8a53018e290c06684670239003e05c80270242002400781110c4e18fc1458031015605dc098899b011211b42148151026a0032055c027022203440668129001f04c409080b9004e) (ReplayFast.packedGroup 6 0x1a5a010c7c90002002470c81770e360a2c4e380210c8a069200dc17701d62a4200cd0c31bde24141164001847e00040c680190262016411f813b003207942a5874d1ad61644019802d06de059c1a08f550bfe1b9405c4019847e000402c83610352098c2dc81c71cae364400c85910b1600b41368151003603641588cbd197600d475d86a51b3e1c5c65c82bb1955006e000823f04c6364400c8591005a059c2c58e570652016409d90911572006c18282e8803708fc000801900b216441318d91005a05ec0e381b68033000411f82631b2201646b580d917f61952000c23f0032098c098801b00b208fc09d801904c607940008d6b0b161d347a786250f9617fc3158b2d032a1b943d88e9708be3e2c4d880cf07223eea00dc23f0032098c019801b026100ce2c882190059006e11f801904c60bbc3128059047e04ec00c826303ca09a400086430f9617fc315801b08be043c016882500661d3418585990e5e196c74b808d0eee132c0f140338c86143405f829b0371006e11f801904c6065200cc069026201a411f8c1f0f9617fc31580590276079400086430c4a00642c5836f06ea1d341948335067a08040ca81671d2e117c34a803c8033006c3128069047e307c3e585ff00b204ec0f28135000202ac22f8033043e0894292891303a2019c41280190e9a05442cc873906da0e4439484788033077408480188067117c31286432042209412b8185006611e2055c19500d308fc00d800100b241bc7b2806900f22222034d06f1eca00940cd831105f2373c16a80bd1989006e11f801b07fe04c402c800120de3d9401282f90155006e000823f00b204ec00d81e5183e1f2c2ff862b00d216442c5836f005a1d341948aa480d3016411f80010036307c31280ab08be043c016821f044a01a441281b90a1a143c1e8815101bd06e622f862513620b943cd410f88be189441286fd030902ae02c823f0002065400dcf6506de0dd419f8ff2800308fc0008263026208fc00082630656141c02c813b03ca0964123801b0bfe166c2e987050dca146c1c881ea803718fc6b590230682162c2e240018036000411f805902760a7c3e581b903ca0cac2ff862d0262166c055858b06de0dd43a683290e6606540e8810f1d2d02ae0008059047e04ec0dc821f037a02aa0dcc23f000201640e381cf0b7a162c1b781511b4e087200dc001047e016409d802d0b22088c3e5801b048e098c0f2832b0bfe141c2cd85d30e0a1b9428d8391032a387c098401b803604c40008db50059006e000802d0b22089402c8a96800308fc02c813b0036098c000401b82ce079400d81b906560654098864508be205c3bb830f0bfd0006000823f02e60abc2c88ca3014e36d411781511cad0abe11f8001055e0c9c2c58375131e117c74b8475021a2c8a000c23f065a098c00040df81c21e7a053c05700a60882000c059047e0cb40bd8173064e0abc329858b06de0dd419f814300f2029c0ef81cd057a0adc30c80df17ce0e0c000432d8e26065432281310c4a3a6c22f803320990cae17988cc864f35ac157430f8c0613a217cc19b1cd628c430182f91251071e0c98173038d0c366da89508397283c0e58a31004611e2184c87f009a1b02182c62b08fa080425287f083e70bcc3b1405980b21e440f942ff851600440418b7f218902ee321828b0c4e220459f80bb11460b1c29a853916bd0bbe0dc822284fb02543b88ff08487191414582a902ee1c6c6078b3f0a6635b4164402185e6008202cc1f300b21cc409841f380b215820f2c2f311a106e600980030309016600481f3048601642c78e07037216e44e08e69047604dc19e8095088e136c3b2822906f6056c46081e9125211a46b041b980122a542c78d6b0611016612181f30aae06e42dc8e57067a0cfc02c85911ad6079404a809b09b613ea02cce57067e0cf41318d910b7242440048ab9000e0e7c06c826d04fa0164043845507821f8425687be84fb05ec0cd809509b60eec46083d112520f4c5c78109155106e62ab819b048607cc0048a950eea277c177859105fe06e4182825b04fa0c2625689d284fb18ac3ba86451b620234301834f058a1d34194827c860b3504212869a85ff00240f98775152a066c0b9817b095a274c74b82811a86035417cc0e111450bbe0048a95095a274c22f83050d7d090e4da8731048626d2172c0d51079090e121855703e6189422f80ed0f920b92174c2eb0f1903b60b8819b04c607a40e2858b06de369c41280ed04390b960f9824308be155c131817b05d203841e8862505c90ba60bd845f0aae066c32288a30c060ee424642e5857e0dba122c0e105f223020f9c1f3131e28cc122424380122a54259824283e707cc16ccdb504090b5e321850d0fba424c30b877683e70814004802d02f605cc3e381b783be07ca0adc1b702b639c2122c009047d084e44e8aa90819024e049824517f103ae075839b07b6084c20842b397ea05b2157c00905570bac4d742a79fb210e44bf85d702ce0d9c76689da854336fc85f8094853f015c6bd424385e2090a14cc017052a064c52142918a121472147c3c90af9094e2c48d1304a50a3609e86270caa08641ba41c9859a0722117c06b0b12403c1178bc485030234314427d8b323b1c5de82990e5509be4478fa905f509862c482a6845f04e4099859100d6)) (q (ReplayFast.packedGroup 6 0xca054c43309e5024e04b82fb17c60dbc19e887e80bf06340ab40538b120984025d04b01f203f2013c0bd025e014a005c0090002002c05a84af1529002e0c9800b07f2189476081930016387c1c880090a76096c00090eb004e065428386310b363f443718d050dde1fa451c8fe307be0ca426583aa804f000400490eb0016064c29d825b0c9236c422f86250c3e066c0c8850d152a02341dc908112a2165425d400b8016009c0058001001206940c9825b0096065404980a911aa002412d859d0c66002402f84cb0cb61cb43708527152902a63128fdd015211240a540a98012096c32480108127002c004825b009600040d281090002002487580930329012e0008009034a18cc14986250c86066c0a388a50532424c1948349001a184c286847911aa0e4402590eb0aaa3f7481b81ca80971664487865c8017189400480010356002c0258dfb12a206543268232809700040c9800b0096000400490eb032a118426b80c5035a39ec54a8951079e10f47bd404b801206940ca80d100122354025825b0b3a06ac31280a90301034600481a500121894760825b032a187c87581b301be254421e8a948017000400481ab0c4a064c0cd800b09c2034446a850908c2115c26b8eaf0986165473d832901de02f41e788a30a3e0a0c79886fe8017000400481a5001623540b2804b84b618cc30f90eb0b32012a005c00b032503160d380c481a3066c31f80ff1c5616cc2c58d2b0ffe03420c0cfdd03010426000800911aa096c2e08001001243ac0ca859d034a064c230810912a242fc54a8557078633d2084c59d0a0e0422049c00904b6166c28381b3012625420d9c46104b63a2c54a84cb075a1bca0b2c5550336190c230803702ca08dc52c4037866e0b0c05e80370985042600480939ff62a52005c19b0c86143484986170c4a002c04784d902ca23ac261400b8a1a066c321800b058628341ad8e850212432c04941ab883e2a4a025c04b0df63e6a0d2ca1505c62bd20cacb0705c628ba0c9c009152a000425a81859fd22bf20c0c93d05c625ba05ac74915d9022614b80b50111058600287770c2e290a0acc16f03f5032637186e51a0a1c14064414985460c9407488b0826343bc4e5832510f104ae095893d0632272a095c323062e2572090c9f3153a0bf44bd40eb888203aa032c1ab003a05841dc8064823715547b2410f946e0c7458740eb8c3e037e324859b1e8d03262cd80c881b70c741b38a1f20c2280206bcb07063a28ba067caed063a282a064cacf0fd102fe5bb8399174902e654e80ab88820fd2034c19b001201a40e240878b1a111404289f1049d02162c68445012a01e616e840e80eb17042288557191e33dc03a8bc316a22d5a038c29306963982034c16717ea01640b640339d161b24128904b10b604ac4db402d9cba00b41c440118066004430f87210dd200cc7668069130a0e544bd40338c3e00cc54589a080d305bc28c8a011f0a27ca02bc6430c4a11846b585930a1a186414986971a5611ca029c461016100d651b816d145e282403440338c3e22145458a2e805b0efc0434011969a0e545b64001800200cc0098057000600440298079010a02e40c180bf00e238643fe874f01b602ac7a8802d1eae00d4659827b03f102fe179874a817301c4019800905d612c43bd40ab855601c67a7803280a3091c103403380a200c40198131006601440388b1b0107063432284d31732119c1f684fd20d640fc71c8dc9032e227a019c03300e201440c68001030200b431280831d7a3c4455e403380e20144000818d006602ac31284611d7a3ab455e877718d2005c0c38f11005902be6c88be304ba02ba055c62505260cd40c5835706de37540d9802c80e3014401889c700a21f2c0008071017217fc3248ebd072202aa05cc2eb05e622e2055c88505e62e32038c4610eee3ab4038848318d2180c05a898f02ae02260cd88a280e30004044807105d60482044c4610eee1894403808d0502263c31c8193104a05641f4407180a232c47568ebd0722000446c80890c9222144d58071164605b40868f8b1d0e1b8c37a84b713860b4450e40898002014446c8cb11d7a0e44756870f127e01c472e8ac1010f22140b640838726062a038c0c9019e025c4b582fb07ca35e4086837480d3167439c40598c3e0fc2028c23f00120bc417980510962239a028c001047e002402882f3103e0bc4145862700b2191422f8db11d2e387c06583910e8a3974476405985e208fc00482f3094a23a2028c23f05160024313800120560aa438d8939011205641788b73029100f6154871b1272022401dc15916e500ce3228db11d2e035414b80e10592066c0ab4021914602d4521401582123bca000c001006200cc02b80210002002401d8001001e00cc0428e190012020c145801116fe0b2c52990c300b21c6c01780791b0207cc3158c1d010e014c02a81670c4e005406b8fdd022601441a6869110de080403890c8802b00040048033001e021470c8083051600445bf82cb14a6190c17f80150eb500ee2c88f5704fd00ce000803100660bc443740338002386438d802f02ee077c145862701962c64018803b0c9240ac004823902ce00cc23a81a5072219142908d330dc60c8418d8d050dea092425c8a850e7d00ce70c81770e3600bc0ef80cb20561d4423a811b06ee) (ReplayFast.packedGroup 6 0x614012908b021e166454a84a71ff60c3406740258002002401381ab05262b948758aaf01ae165c011825b110e07444fe873901d21be40c4839105461b3438282a701b62782011c597004a0a8c01189e0803f0a4c73080711d220d1c00f81bb04ca0182013c315062e2782012c59d04963b64074402386c60d9c3848f16803f144c07b87511252019c33d400b800a0024000800b0022098c72b8d91066a04c2008c63702560cd4746883910b1002e0048001003a00143e5800b00220004151831700460cd400f4023862e0a8c131800106da007c1498ed715b205c40e8811f191e17040a480f7021a0b2c65b81b51849007e5588ac5157e02e4561401180120004008801d8dee287a008c005062e002c8558001156212d454e400b800a002400086370256002c6588858801700041918cb110810016005801d002209c40c786cf1382001411d813b0b1e16e413e84470bd608a41fe815b00be07a427b826c800b002c00e801100120004002801f1156008c01640058022000400587cb138243a430f87230e3e1b646ad800500122704012812100520e5c3004005801600740138004805b282c25789f2804709c40c786cf0f960cf4004893d138209c44f98023010e28041ca8034805305bc167897a804f0044005801d003f2704138818f003e0cf42dc80b4803f27042c38271031e1b3c11a836d0aca02d42f5819709f20b0c2fa8e3909850046005801d031a0004005801d0022098c0c785b904fa10543e58e57066a43a419484f506c200240d4861f0562007c391871f0cea1c643458d5b0e563444014802702da28d451b82f510b23b1c2cc86b1020a03c431984cf0cc100a65628ac3157e21e42f88105079e03bc85c402784c60a94555816703a2087c2c88006803f00242a5801f1416025c013401fa1d2007c0b38058803f162c131861f164e087c02d81d1003e2a3c43c401f8c3e2e5200bc58b002e0a940b38225043e016c0e8810b0d0a2aaa00bc6a70d5a34443458aab0216074402d8d6480230004004800b0f96004400b80291682187c38f8d5b004a007c0164029801600740088004802f0b84322817c8023000400587cb002e00440b890e90002002430f871f1ab6009425781208023002400b80d900020042013c499142900462ab8bfb17fa375400840178002002c00e87cb0c3e189400b80270c86066c0b8850d21d2286c38f86cd024a015a013c00b003a1f2c0008009004e0cd476b8ad903ce215c11a81a0804f43a422c8010804b282c55682fd1321007600e89b4803f0e5c090401d80160004019801d1dae05c44e081d10f96323c3938bc117b22f5c5e880eb16a50076019800b0002007400f80250f9609c4455833d067e008c3988086804b09c460d801f04e200240118025077e0042012ce690b1e0572011c2710c4a190c07a85550422046c04f80250239007e403801f10ca2f8c455833d012a1cc471e8caf0099007e3e58026803b00cc0058001003e0074011801d0165008e3128001004618fc1a0807e8047323c2308ead1ffa0f3c7cd8bc1093e2eca00ec053003a008c1a080848047014c00e845f0336190c1df86250102021419e833f0112228c77b8295052e01941ce85430052008c10980690aa60eec17d4089803a117c07082b908ea0e743d640859f5a038c049401d8c860a640cd808d02c2077c00e808908ed020613180ed02f60be40e0806880a71894004846102f22c8c71c80a900a618fc0428fd280a700240bc8b231c7202a403a401f800200cc00587cb003e00cc000800b0f96014c03a405f844208940aa815080a7002c058803300020efc30f800b0e3e1b343e5862508c2017c029804d01da059c5fa852116e20e545a9405f8336020402f8036816b161c04a856503b2058a042c4ed1f1100ce0058033010a068c059c00902ad024e1b783711a7e0bea042c4610c4a066c0b8882503e20b5a019c00b00660cf40d18be310fd00ce23086251d821f2c04283dd1cfe1aa40498032810b0214058c13504c62362042c1a3012e0212049c093006d02a60cd88a3060e3eb2042c2fb06dd02060cd80850c8602042a940858c263bdc05e80b0810334ac054804e80bf41a421b8431009f130416680e718cd00de0cd86431f5a086c2fa80bd0985005e004805f1d2e36c404480d4800b02bc312800907f202040278d0708c202bc00483f90102013c85f87cb006e02cc138820d0b1a09cc0c7808514de065c0948017000a061c14e40b3800202bc1fc808108c2002402790bf0f96323c05985570f96170423090bf046a02d40c78a03062102d623090bf05f604dc66e4037815e0fe404084610012013c85f8643033600dc059c33d067e16e404a4081866a395c0be407f92ee04540a0401f88c218946588e7f03461914137801f00d62bac65190c102e6180c0a6401f84de19144038cb1020611843128361001206a4059867900fe1704647855719de073c6718ced044e369c00f8ca480ff09bc32284611cfe201c6588625033620940e28da71a4a1c54089811706da01fc07c88db057e0192029c4611d7a1ddc6f3837d0d81013632280090cf2223c658862511be084474388ab17c60cf404a804d09ca296c0ce86830a2e379c23d402788c2009c23a8a471d5a1ddc591885b0e2a1a0c614404b8b1202041eb8443081d00ce2c480530096))) (q (q (ReplayFast.packedGroup 6 0x1945fa80450efa0e9c7e6406980560a2c020802700d21c6a013c02b007a38640bb817f0e3601043b4864502ce0144145800f0c4e0014000807b0486031c3a2802700ca3d543718d050dea01fc5fa825f05da12ac57e4027968223bc49389211246141c2ce802706fd01ee015803d1c3205dc0bf871b00821da43228167001e01441458627000a000481580cb0e8a1864282807b00e201947aa86e31a0a1bd403fc2ed06662c3a038c07117ea248a03dc00f168201141bf4041800a0144020407191de0c84413405585da2b7a01dc03b117900f601580510516189c0028071007a0144038805500560a2c002895f0c8a00143f3407587d62482020c001008101c600080050083041c1768afd093e2bd201dc2ed12dd00a6028802b0516189c0028001008200a470c871b005e015c01d828b0c4e1c6c0638e19005e191405184690e8a059c815800f177215642e08c8f1a0e0e04679900909d202fa01dc03b0305015e58682ed124900a602086450056001400080570e3601c40148e19005e0a2c5c240719c3205dc38d802f0ed21914145800f0c4e090c06587451b6a01d202bc04100a200ac14580050002018402b80550cfe00bc3d6888080d3032c04c405784f202dc2ac8070808300ac020902b09290106020802b00ae1c6c145800500d20082014c0bb005101a6321871b0516189c03484bd00de00a2034c6430e360a2c05d852f0fe9010602b80510081014e2e0805280cf00945834041800a15640158e19028a019c02080ad00e101060028559005638640bf800f0002091c02081d3187637746c090e70762323c66e4067800a00ac70c817705161c6c005860d0002003c2ac8167008a2fd4033858b00d201c46db820f0afd01c60a28cd880d300142ac802b1c3205fc00782470082074c5068d811875019e491806585da2c22020c005005638640bb828b0e36002c2ac800100ca0b0c0208c6518ba0d944774065836a0b0202bc05500ae190c002867f00560a2c5218dc7005e018638d802a80af001402a816700a209e400080b700fa00ac007861f0ab2304438c86510e420dfc68286c30d420d642838b07177e2f4c5ea8bb11342259c32f8b931539015670c802a8043190c0104053991e33ba028c0310055013e2c583e5051e0722015c005000200ac3b082e70f11013630f8718806b07442cc8726806718dc41c402d8c920162015c04f006a00143fe802d000200ac1358e690f96163c11d813b031e04fc51b832904fa111c02986d702da16542d68ee7145e1cbc78b402b806a00ac0008a0b000a00cc469402b8002001401a88d3127a05ac027802d0ffa01544e58051005601340b640558c4a3b040c5402b800200d442c804f127a00143fe801111a600b4028816d1412142484c86e30dda1bd4350856700560f3c02d805d140216342248955081d01463128ec10059013e01a8001143e00b40288731009d014e2c7826b03b233942ae4051806a000450f804f0002001401a88d3127a05ac016862500a204040958ec10565014600287fd0142000442c8637000a234c49e816b056600044e5864d10b218dc312800511a624f40b58a1f0ffa0dfc283849f145e10d43218b8908be01ec1db9064806b00d401680050ffa014c1358e69047604ec0c7813f067a025422386d70b5a1572026c0511b2100d602982e7000a1ff4016823b067e0cf4734858f04d600d4000891d122a124c0268435027202540ec867680a700143fe800105ce22f420187cb124d00d601687310069013619a88e3062e0cfc19e8329104e34fc229801700bd00d601680050ffa00041738625117a05bc01a882702023b044718291124500d620189270c7e232c4bc892302b2238a016c005000200d4469802d141600ce2578032805b00143fe802d031a000401a8a3511a6014c3e5854b146e05b40128a2f0c8601545968633009a10d202ac6e50415014e0168001006a00143fe80530f9628da029c001146a0014469893d0ffa063442c8025145e190c324861f19921b34105402d800200d400288d3005a12d4019404f8956282a01ac2e7006901366da8ab8806b00140008035079a240201ac00500021ff401a818d009a3a5c6d8804701aa15840708c3a809b21ac4804035800a0004093890080670b9c4f9402d85ce287a006c28b001a1c6c00581771c3100a670c828b167e09d4164402786c6092a012c6310b36044438385d3036206ba011c0c91d990036145801f001a0ab433f8a431ada294c163808f01cd007e1458e190e3603340638dc714850036589800b801629f44678a4280170b1c1628423001900160048001000a1e2402a877515b21eac18b864d0016204c284801f04c6030c14f401f8a121e243b7851c801700243ba800b04c607f2005c0090f121dbc18b864d00b100160048001000a002c00f8ae50b1e35ac54a84af019d007e00487cb04e2270474388ab025604c409c8133067a04ec2c7813d0cb2025400f815b00be07a403581730256163c04a81d902620c240af804e803f163c13881d90aca3acc36b861304aa278c260400b800a0024000800b155e43ac572802703560a4c00f88d5004a03cc0878023033622940a3812d068e2a542cc85091ff6254403585910136104a011c027035643ac01180d6804b0004004800b000a2abc57280270356007c46a850921d6) (ReplayFast.packedGroup 6 0x2852020c02505be002416989f3096a009400b82d305be0b6c50f80091239009600b8001004a29c400082eb009200244d940258086004c0188001137212d4012403f800202945404017808200040218f77007e01040218013003616e400b87251d2e013c0194017807e01040218013003616e400b800100a6011c1bc8e5704c604dc0e681cf02a6311c0cc817b0c82025426d83bb0181014e01f804100860144009801b0b72000402983791cae098c3638d09026e07340e78153188e066404a809b09b60eec20c848d18de3734072405380a63ea417d813706e204b461d40538b7200041ba836f039a073c09b82410b86054c04a809b206e0eec6374051804a27ca027c4af0045011e00090bd007a01cc022805d13923a5c4a98d7f1831011600088051401006e000820915ee0004104801a808700045a3403f80022d1c01f800114d6128c52b40418062004a01fc01305a60b7c16d803f0062234a01fc2df05a600244f982d305be00242518a14807b00f416982df05b621640048826807b000443482eb05e621140048820802f0634009400580023754045800514ea0b4c5144013802e004a01dc25300c500de01b8001091100e6763872f06b21ccc100814f177900de0188a2f00020b4c53c4033941600041698a68805f04dc56e836e802f002400b402b968e29fa014c09d086e13fa013c0330c6e2162011c023004b0bac00088088047008c0188001083627ca011c001007d00862cd86351a0a1bbc3f482b507bd007e2ce824a8037237416988d2803321a44a78ba914bd005e00080fa802700040b4401182ea2262007c395193e1fb4290400d82de05ac4dc800911b9000e454800180060004007800d0f6d003e17182ed0f0600243ab400d80620004001878305d6200a001c003001a002400086af123e0bb4582400d8062000a005c36b000f2b24565400380060004021800a8007003c0018083000e000475a400780022eec25a8b44800700340008f71000e000c00880011452163c1338d91027608ec4e0818f0b7222b40df8329067a2adc00b815b00be07a41368d09054100460008baf1776000424d8b44800f00047b881a30006098c6c88011000e05cc0bd81b70409004616c8002801f00047b8400d800208aa001c0030002001625c87a88007000c000800a8007000477780050106081400287cb000200445f98a29133a000c32486510d1a02bc456800d17522da2006c00f000228a45f980110019003e31286550b1205f2006c0010006267455b828708b200345e48bc71e420ca401b400b8016247a002c001000a1ea400280011689003608c8bc90a161674448400b85ce28a2002c4b5000a000450c4005896a00045dd400385d62f3a000c001000a00ac0058013000630743d58e1902ce060c00690c31026003c3fd80190f7a0c545fa401982ce30743d5828d0e8e0c6c5fa400f80020014015800b1c32059c00980030306003486188131eaa1b94382800f103a1d8400c88191eb60bb43de40198b3207fc2e987e3048e1644053400d800a002c0098001101600ac0018e190306059c60e87ab001e20743b0802510323d6c7a287bd16fe0c5400c8bf51025002e015828b0c4e002c006801b0e36031c0668b8080370034005802b001e007c00d8e1902fe1c6c1458b3f0062303c03b84e31102190c31383a7048a0c4c10a8654803f0034005802b051600144af801b85161f02006c00b0c8600ac002800d1c321c6c06380cd003e05dc048400d840a00ac006828b00161c6c31384bd00dd0036015828b000a257c005802b0516001438d8e190042034c6e3400b804e00ac1458627001600c4006902b1c321c6c066801b004605dc24240238c8a00ac145800f0c4e0014000861f007600f46e382c50652008c032802f023a37ec22d883b00a9008e47789271242248c18f8f22803700ac0068e1902ce1c6c06680c7000a002c01886450516003c31380011d821d1402b855908d21da401180a302a609e46d08c5c801b0014015800b05160034121895e801b009c00683f900150036005864500560a2c002800d12be189c74b80cb08be36c43a2400d8516162c1218e190462006c01c400b8056003c313800500020144005902b1c32059c00680411fba37ec01d802900ca01540178b210f7100be1768aec805323bc4918915121a0c7c3dc400d800a00ac005902b001a183470c81670e360334028800f0c4e00047608057004600a40518177009d00a63138ec10ab203346e382790051002e028806100160004015800f000a00bc70c81670f22010602b8c8f0046019434e8067161d00be000802b001e2d04313800500fa00f470c8167005e24e46d08dc7200237ec03a80650aba317413b8afb07ce2fa201ec559016e09e4029400b80c20144015828b000a00f470c8177001618343c8802b1c3205dc002858b13ba059c145800f0002015c2ac802300822cfc161832905da2c3c7be8b06808305dc2c589dd02fe032c0238c5d041e2dac63a403d80c20144015800f0c4e00140008e1902ce3b0402b803d004723bc4938023124100f63138ec104f215640178dc7005307b462e402780560a2c020803d1c3205fc3138177004e1c6c3b48029018e1f3a014c06900560a2c0208029007a163c70c817f0c4e05dc01382170e3619140b38051000a000459f8c0f00e2)) (q (ReplayFast.packedGroup 5 0x112403c8284801f004c00a8009001e22ac51a400f802a000400489b9003a28dc4e58331001604ac85e861f0c6a19240078045003e287c41f81d709960c0c50a401f8c3e00240098e8d007a014402e8202801f000400489b9003a28dc00590bd139604ac0108037001e00cc2ca81c2802b003c004800b0256272c00090bd003a28dc4dc801f146a008401b80330b2a070c00a80090002007451b800b217a007c51a80510c3e19240098045087a0e547ba88d90079005600480011372007451b800b217a272c095801f146a008401b800f1aea014401985950a1a1c3430f86490f12004c769845d002a161402283cf072a1c2c1808a1f1b2200f2019c00913960004005801d146e26e409586350662192430f8f3880430cc42cd8fe70fd2008439587030d32174c0fa9070803f000400e800f0012002c09589cb1372004c0ed8037146e0cc4324838c801f000400489b9003a28dc4e58289001642f430f8ccb02d9002e00080091372007451b86350352004c5148bf3001e28cc1bc8e57003e00cc51a80410262002c0b687811659002e72b8379146600040f7858b00150106194836105ee00e40b6858b0a96037400540398b3200e2019c01d001e007c0098a331cae16e4000858f01ea07541268d0900da42fc537401f8026395c1948379024600245148a370002074411e835f03c2007c0b6400f8026395c007801d002600cc0208e690b1e048c0058ee90285010600e800f0652002401e801317e628a400089b9146e18d40d48361146a01040b68599130600e2020c009002628a400e800f00660ca401e8a1f17e6098c00089b9146e18d43c4858b1ba635940b3805b1fce00dc28689310b0616542da83cf130619744e5872b050a1b147748e55008900ce1948009002628a451b8649000226e40e8801f02da07844e5813120e23444026401f800200244dc86350e6616642ce8a3501ea00da007c009003e272c0078009003e272c0808ab4801f002450f80131452098c00e8a37000226e451a800f006e00842cd8fe70e06059c3398032801f00740048a1f002628a41318a3700a2003c0b685090b3202ac7fd816700671494022400f9f4e439c782816700d616540078044803f002450f8013000226e400e8a370c6a0cc400f858b006603d451a8051088226642ca81c31c8a0ea44da40338066155c020403380121cc455a401f800200244dc801d146e0cc40098a2904c605b4019858f01ea259401b8167003d00ce0048013145205b400089b9003a28dc1988a1f04c618d451a8ec70b321cbc399835903a2328c3398044803b002400e803300a10076004801c806712bc25180330a76) (q (ReplayFast.packedGroup 4 0x4c00586cf000229d43d28009002a00643438ecc800f002c00980010e1a35d451e86cf04e229d4743802f0ba2007c00380090a39007e2c68daa803b005c1758051000712d4001401b8a3a28f200bc0430009004600982630015001e2c7826b000e39a2006c0430019003e00080108007000c002400d800242f2004c94f001a29d2002c013000a0022005c013001300c400d4005801228a40008009001642f400e8a370c92187c0078005008a005c51a801f143e10fc02889b5072a3dd4532803c803f002400b8a35000a0114000800b217a007451b864913e6004c30f8395087a3dd40c6803c802f002400280450016007451b86490026007c00b86cf0aaa009c01b8cff00a1007e0048013001e22ac19480010016187c4dc801d146e18d455a862502023b040138a9b107d00160048005003e201c55a401f8012001450f800f0002002c85e861f003a28dc32489b9146a00ec01e8027216e1944395868d093e2854233801f02da16647cd8a2516b9007e1ee882f1af10016009800f0002002400590bd003a28dc3c489b90b72005451a801f027a3a346c8800501160ce414286530c0e0f5c014857c803f004c2dc8635001206a400f836f06e2097409b80950096112c0b6401f85ee0d8419482850072012c0b640158b7209c4455858d0d9e) (ReplayFast.packedGroup 3 0x2180010062003a000c00105a60b7c0024001800e005c17580250002004c00587a5006e155453a802b000600340c6803d001200440fb803f0c92188c02c872302ce1a2c085805b164e087401a8a7a8007005c175800300450026009800b000229d43d28009005a07dc540400d8016004c1918325001a28cc01e40078a46005c1758025000229d42838557003a0064003800b002609c40008a750f4a067c84680148033004c455800a802b002400d4007802e004c29180250aae002c00e86cf007a0c941758051000229d42838007002a1cc42578a68802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29252 : (runProg 6 (evenMask 217) (s29252,get4 s29252 0) p29252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h52 h54 h64 h76 h94 h100 h109 h110 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u44 (R u28 (R u12 Z556 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z562 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z565 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z566 12) 28) 44)
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29252 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4686 u114 114) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1087,(R Z5371 u124 124),Z1087,Z1087⟩,⟨Z1957,(R Z6198 u11 11),Z1957,Z1957⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z322 71),Z4981,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1234,(R Z5508 u124 124),Z1234,Z1234⟩,⟨Z2232,(R (R Z6886 u10 10) u16 16),Z2232,Z2232⟩,Z3386⟩,⟨⟨Z646,(R (R Z5136 u100 100) u124 124),Z646,Z646⟩,⟨Z1471,(R Z5639 u114 114),Z1471,Z1471⟩,(R (R Z2505 u108 108) u128 128),Z3823⟩,⟨⟨(R Z912 u114 114),Z5263,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1694 65),Z5758,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2769 u125 125),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4906,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),Z5402,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6724 u4 4),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z362 71),(R Z5019 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1293,Z5538,Z1293,Z1293⟩,⟨(R u44 Z2250 44),(R Z6969 u52 52),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3534⟩,⟨⟨(R u71 Z736 71),(R Z5185 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1516 62),(R Z5667 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2586 u52 52) u54 54),Z3877⟩,⟨⟨Z966,(R Z5305 u124 124),Z966,Z966⟩,⟨(R Z1760 u100 100),Z5785,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2840,Z4360⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4935 u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1172 71),Z5433,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,(R Z6793 u4 4),Z2047,Z2047⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z428 65),Z5074,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,Z5583,Z1387,Z1387⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z7147 u10 10),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R Z805 u76 76),Z5208,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1586,(R (R Z5694 u100 100) u114 114),Z1586,Z1586⟩,Z2656,Z4106⟩,⟨⟨Z1012,Z5330,Z1012,Z1012⟩,⟨(R Z1815 u100 100),(R Z5848 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2872,(R Z4474 u100 100)⟩⟩,⟨⟨⟨Z287,Z4955,Z287,Z287⟩,⟨Z1217,Z5464,Z1217,Z1217⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6849 u4 4),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R Z3235 u64 64)⟩,⟨⟨Z535,Z5111,Z535,Z535⟩,⟨(R u28 Z1405 28),Z5607,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2435,(R Z7520 u52 52),Z2435,Z2435⟩,Z3763⟩,⟨⟨(R u65 Z854 65),(R Z5235 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1606,(R Z5715 u124 124),Z1606,Z1606⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z4184 u124 124)⟩,⟨⟨Z1058,(R Z5350 u124 124),Z1058,Z1058⟩,⟨Z1909,Z5923,Z1909,Z1909⟩,Z2916,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4702 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u54 54),Z5378,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1969,(R (R Z6341 u16 16) u52 52),Z1969,Z1969⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z327 71),Z4988,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z5514,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2237 u108 108),(R Z6890 u10 10),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3455⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R Z5142 u114 114),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨Z1487,(R Z5648 u124 124),Z1487,Z1487⟩,(R u57 Z2512 57),Z3829⟩,⟨⟨(R Z916 u114 114),Z5268,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1701 65),Z5769,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2806 126),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4921,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R (R Z5406 u114 114) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z6749 u4 4) u11 11) u16 16),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3018⟩,⟨⟨(R u71 Z366 71),(R Z5042 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5545 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u44 Z2254 44),(R (R Z7048 u10 10) u11 11),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3566⟩,⟨⟨(R u71 Z745 71),Z5193,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,(R Z5671 u100 100),Z1553,Z1553⟩,(R Z2635 u52 52),Z3881⟩,⟨⟨Z970,(R Z5312 u124 124),Z970,Z970⟩,⟨(R (R Z1764 u100 100) u114 114),Z5798,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2855,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4939,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1193,(R Z5443 u100 100),Z1193,Z1193⟩,⟨Z2070,(R Z6807 u4 4),Z2070,Z2070⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z473,Z5081,Z473,Z473⟩,⟨(R Z1391 u92 92),(R Z5589 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7266 u11 11),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3649⟩,⟨⟨(R Z809 u76 76),Z5212,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1591,(R Z5698 u100 100),Z1591,Z1591⟩,Z2660,Z4118⟩,⟨⟨Z1019,Z5337,Z1019,Z1019⟩,⟨(R u44 Z1820 44),(R (R Z5858 u114 114) u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2876,(R Z4488 u100 100)⟩⟩,⟨⟨⟨Z292,(R Z4964 u124 124),Z292,Z292⟩,⟨Z1222,(R Z5471 u124 124),Z1222,Z1222⟩,⟨(R u121 Z2123 121),(R Z6858 u4 4),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z543 u76 76),Z5118,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1409 28),Z5612,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u109 Z2440 109),Z7652,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3780⟩,⟨⟨Z875,Z5242,Z875,Z875⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5741 u114 114) u124 124),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R Z2743 u54 54),(R Z4208 u100 100)⟩,⟨⟨Z1067,(R Z5354 u100 100),Z1067,Z1067⟩,⟨Z1925,(R Z6030 u10 10),Z1925,Z1925⟩,(R Z2926 u128 128),Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4714 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z5384 u114 114),Z1105,Z1105⟩,⟨(R Z1975 u110 110),(R Z6527 u52 52),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z331 71),(R Z4993 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),Z5518,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,(R Z6895 u10 10),Z2241,Z2241⟩,Z3501⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5151 u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5653 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2548 121),Z3854⟩,⟨⟨Z940,(R Z5275 u124 124),Z940,Z940⟩,⟨Z1712,(R Z5774 u114 114),Z1712,Z1712⟩,(R u126 Z2818 126),Z4318⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4925 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R Z5413 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R (R Z6755 u4 4) u11 11),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z370 71),(R Z5052 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z5570 u124 124),Z1341,Z1341⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z7079 u10 10) u16 16),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3581⟩,⟨⟨(R u71 Z751 71),Z5197,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,(R Z5677 u100 100),Z1566,Z1566⟩,Z2644,Z4058⟩,⟨⟨(R u28 Z981 28),Z5317,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1788,(R Z5809 u124 124),Z1788,Z1788⟩,Z2860,Z4434⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4943,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,(R (R Z5448 u100 100) u114 114),Z1203,Z1203⟩,⟨(R Z2077 u100 100),(R Z6818 u4 4),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z485,Z5085,Z485,Z485⟩,⟨(R u28 Z1396 28),(R Z5594 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2426,(R (R Z7285 u11 11) u52 52),Z2426,Z2426⟩,Z3675⟩,⟨⟨(R u1 Z823 1),Z5221,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1597,(R Z5702 u100 100),Z1597,Z1597⟩,Z2664,(R Z4142 u100 100)⟩,⟨⟨Z1023,Z5341,Z1023,Z1023⟩,⟨(R Z1893 u45 45),(R Z5864 u124 124),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4496 u100 100)⟩⟩,⟨⟨⟨Z296,Z4972,Z296,Z296⟩,⟨Z1226,(R Z5492 u124 124),Z1226,Z1226⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z6868 u4 4),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,(R Z3263 u125 125)⟩,⟨⟨Z602,Z5126,Z602,Z602⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5618,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2446,(R Z7796 u52 52),Z2446,Z2446⟩,Z3787⟩,⟨⟨Z884,Z5246,Z884,Z884⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5748 u124 124),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2749,Z4254⟩,⟨⟨Z1074,(R Z5360 u100 100),Z1074,Z1074⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6095 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2933 57),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4724 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R Z5397 u114 114),Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R (R Z6714 u4 4) u11 11),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z337 7),Z5008,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5523 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6900 u10 10),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3524⟩,⟨⟨(R u7 Z719 7),(R Z5163 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1509 62),(R Z5662 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2570,Z3873⟩,⟨⟨Z950,(R Z5298 u114 114),Z950,Z950⟩,⟨Z1729,(R Z5778 u114 114),Z1729,Z1729⟩,Z2827,Z4336⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4931 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z5418,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R (R Z6761 u4 4) u11 11),Z2030,Z2030⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z421 65),Z5057,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R Z5576 u114 114),Z1379,Z1379⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z7105 u10 10) u52 52),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3593⟩,⟨⟨Z798,(R Z5202 u114 114),Z798,Z798⟩,⟨Z1582,(R Z5689 u100 100),Z1582,Z1582⟩,Z2649,Z4082⟩,⟨⟨Z1003,(R Z5325 u124 124),Z1003,Z1003⟩,⟨Z1805,(R Z5840 u114 114),Z1805,Z1805⟩,Z2865,Z4454⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4950 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,(R Z5453 u100 100),Z1210,Z1210⟩,⟨(R Z2082 u100 100),(R Z6832 u4 4),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3231⟩,⟨⟨(R Z489 u76 76),(R Z5090 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1401 28),Z5598,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u109 Z2431 109),(R (R Z7442 u16 16) u52 52),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3713⟩,⟨⟨(R u65 Z847 65),Z5231,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1602,(R Z5706 u100 100),Z1602,Z1602⟩,(R (R Z2714 u114 114) u124 124),Z4172⟩,⟨⟨Z1050,(R Z5346 u114 114),Z1050,Z1050⟩,⟨(R u109 Z1902 109),(R Z5871 u124 124),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2905,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4977 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1230,(R Z5501 u124 124),Z1230,Z1230⟩,⟨(R Z2187 u110 110),(R Z6877 u4 4),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3341⟩,⟨⟨(R u109 Z632 109),(R (R Z5132 u100 100) u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1449,(R Z5632 u114 114),Z1449,Z1449⟩,Z2489,Z3805⟩,⟨⟨Z901,(R Z5255 u100 100),Z901,Z901⟩,⟨(R u1 Z1666 1),Z5754,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2761,Z4274⟩,⟨⟨Z1079,Z5364,Z1079,Z1079⟩,⟨Z1951,(R Z6158 u10 10),Z1951,Z1951⟩,(R u57 Z2943 57),(R Z4666 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4688 u114 114) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,Z5373,Z1088,Z1088⟩,⟨Z1960,(R Z6214 u11 11),Z1960,Z1960⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z324 71),Z4982,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5509 u100 100),Z1235,Z1235⟩,⟨Z2233,(R Z6887 u10 10),Z2233,Z2233⟩,Z3388⟩,⟨⟨Z652,(R Z5137 u100 100),Z652,Z652⟩,⟨Z1472,(R Z5640 u114 114),Z1472,Z1472⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3826⟩,⟨⟨(R Z913 u114 114),Z5264,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1695 65),(R Z5759 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2770 u125 125),(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4908,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u94 94),(R Z5403 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R (R (R Z6731 u4 4) u10 10) u11 11),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z363 71),Z5020,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1299 28),(R Z5540 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z7001,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3546⟩,⟨⟨(R u71 Z739 71),(R Z5188 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 Z1518 62),(R Z5668 u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2613,Z3878⟩,⟨⟨Z967,(R Z5308 u124 124),Z967,Z967⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5786 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2852,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4936,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1174 71),(R Z5437 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R Z6794 u4 4),Z2058,Z2058⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z430 65),Z5075,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1388 u92 92),(R Z5584 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z7158 u10 10),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R Z806 u76 76),Z5209,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1588,(R (R Z5695 u100 100) u114 114),Z1588,Z1588⟩,Z2657,Z4110⟩,⟨⟨Z1015,Z5333,Z1015,Z1015⟩,⟨(R Z1816 u100 100),(R Z5850 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2873,(R Z4476 u100 100)⟩⟩,⟨⟨⟨Z288,Z4956,Z288,Z288⟩,⟨Z1219,Z5466,Z1219,Z1219⟩,⟨(R u121 Z2117 121),(R Z6851 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3255⟩,⟨⟨Z538,(R Z5113 u124 124),Z538,Z538⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5608,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2437,(R Z7566 u52 52),Z2437,Z2437⟩,Z3775⟩,⟨⟨(R u65 Z856 65),Z5236,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u28 Z1607 28),(R Z5736 u124 124),(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2735,Z4188⟩,⟨⟨Z1060,Z5351,Z1060,Z1060⟩,⟨(R u109 Z1911 109),(R (R Z5958 u4 4) u10 10),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2917,(R Z4548 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4704 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1101 u54 54),(R Z5380 u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z1971 u110 110),(R (R Z6342 u16 16) u52 52),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z328 71),(R Z4989 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),(R Z5515 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2238 u108 108),(R Z6892 u10 10),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3456⟩,⟨⟨(R (R (R Z678 u10 10) u16 16) u46 46),Z5145,(R (R (R Z678 u10 10) u16 16) u46 46),(R (R (R Z678 u10 10) u16 16) u46 46)⟩,⟨Z1490,Z5649,Z1490,Z1490⟩,(R u57 Z2518 57),Z3830⟩,⟨⟨Z917,Z5270,Z917,Z917⟩,⟨(R u65 Z1703 65),Z5770,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2807 126),Z4310⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4922,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z5407 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R (R Z6751 u4 4) u11 11),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z367 71),(R Z5043 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5547,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R (R Z7051 u10 10) u11 11) u52 52),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3568⟩,⟨⟨(R u71 Z746 71),Z5194,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1554,(R Z5673 u100 100),Z1554,Z1554⟩,Z2640,Z3882⟩,⟨⟨Z971,Z5314,Z971,Z971⟩,⟨Z1765,(R Z5800 u124 124),Z1765,Z1765⟩,Z2856,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4940 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1195,(R Z5444 u100 100),Z1195,Z1195⟩,⟨Z2071,(R Z6811 u4 4),Z2071,Z2071⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z476,(R Z5082 u114 114),Z476,Z476⟩,⟨(R Z1392 u92 92),(R Z5591 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R Z7267 u11 11),Z2401,Z2401⟩,Z3663⟩,⟨⟨(R Z810 u76 76),(R Z5216 u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1592,(R Z5699 u100 100),Z1592,Z1592⟩,Z2661,Z4124⟩,⟨⟨(R Z1020 u92 92),(R Z5338 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u44 Z1823 44),(R Z5859 u114 114),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2877,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨Z293,Z4966,Z293,Z293⟩,⟨Z1223,(R Z5479 u124 124),Z1223,Z1223⟩,⟨(R u121 Z2125 121),(R (R Z6861 u4 4) u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z544 u76 76),(R Z5121 u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5613,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u109 Z2441 109),Z7659,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3782⟩,⟨⟨Z877,Z5243,Z877,Z877⟩,⟨Z1640,(R Z5742 u114 114),Z1640,Z1640⟩,(R Z2744 u54 54),(R Z4230 u114 114)⟩,⟨⟨Z1070,(R Z5356 u100 100),Z1070,Z1070⟩,⟨Z1928,(R Z6031 u10 10),Z1928,Z1928⟩,(R Z2928 u128 128),(R Z4582 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4716 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5386,Z1108,Z1108⟩,⟨(R Z1976 u110 110),Z6570,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z332 71),(R Z4995 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),(R Z5519 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2243 44),(R Z6896 u10 10),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3503⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5153,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5658 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2550 121),Z3861⟩,⟨⟨Z945,Z5281,Z945,Z945⟩,⟨Z1723,(R Z5775 u114 114),Z1723,Z1723⟩,(R Z2821 u114 114),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4926,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),Z5414,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R (R Z6757 u4 4) u11 11),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3030 57)⟩,⟨⟨Z386,Z5053,Z386,Z386⟩,⟨(R u28 Z1342 28),(R Z5572 u114 114),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u44 Z2259 44),(R Z7083 u10 10),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3583⟩,⟨⟨Z787,Z5198,Z787,Z787⟩,⟨Z1574,(R (R Z5678 u100 100) u124 124),Z1574,Z1574⟩,Z2645,Z4062⟩,⟨⟨Z997,Z5320,Z997,Z997⟩,⟨Z1791,(R Z5812 u124 124),Z1791,Z1791⟩,Z2862,Z4444⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4945,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1204,(R Z5450 u100 100),Z1204,Z1204⟩,⟨(R Z2078 u100 100),(R Z6822 u4 4),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z3204 126)⟩,⟨⟨Z486,(R Z5086 u124 124),Z486,Z486⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5595 u100 100),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u109 Z2428 109),(R (R Z7292 u11 11) u52 52),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3677⟩,⟨⟨(R u65 Z840 65),Z5222,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,(R (R Z5703 u100 100) u124 124),Z1598,Z1598⟩,Z2665,Z4148⟩,⟨⟨Z1032,Z5342,Z1032,Z1032⟩,⟨(R Z1897 u45 45),(R Z5866 u124 124),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4500 u100 100)⟩⟩,⟨⟨⟨Z297,(R Z4973 u114 114),Z297,Z297⟩,⟨Z1227,(R Z5495 u114 114),Z1227,Z1227⟩,⟨Z2171,(R Z6869 u4 4),Z2171,Z2171⟩,Z3326⟩,⟨⟨Z628,(R Z5127 u100 100),Z628,Z628⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5621,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2452,(R Z7817 u52 52),Z2452,Z2452⟩,Z3789⟩,⟨⟨Z891,(R Z5248 u100 100),Z891,Z891⟩,⟨(R (R Z1656 u94 94) u128 128),Z5749,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2755,Z4262⟩,⟨⟨Z1075,(R (R Z5361 u100 100) u124 124),Z1075,Z1075⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6102 u10 10) u11 11),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2935 57),Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4730 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1118,Z5399,Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z6717 u4 4),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2965⟩,⟨⟨(R u7 Z338 7),(R Z5010 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R Z5525 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2247 44),(R Z6909 u11 11),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3527⟩,⟨⟨(R u7 Z720 7),Z5175,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1510 62),(R Z5663 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2581 u52 52) u54 54),Z3874⟩,⟨⟨Z952,(R Z5299 u114 114),Z952,Z952⟩,⟨Z1743,Z5779,Z1743,Z1743⟩,Z2830,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4932,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5419 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,(R (R (R Z6762 u4 4) u11 11) u52 52),Z2041,Z2041⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z422 65),Z5060,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z5579 u124 124),Z1384,Z1384⟩,⟨(R u109 Z2334 109),(R (R Z7116 u10 10) u52 52),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3594⟩,⟨⟨Z799,Z5204,Z799,Z799⟩,⟨Z1583,(R Z5690 u100 100),Z1583,Z1583⟩,Z2651,Z4086⟩,⟨⟨Z1006,Z5326,Z1006,Z1006⟩,⟨Z1808,(R (R Z5841 u114 114) u124 124),Z1808,Z1808⟩,Z2866,(R Z4462 u124 124)⟩⟩,⟨⟨⟨Z247,Z4952,Z247,Z247⟩,⟨Z1212,(R Z5458 u114 114),Z1212,Z1212⟩,⟨Z2083,(R Z6834 u4 4),Z2083,Z2083⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z490 u76 76),Z5095,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5602 u114 114),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2432,(R (R Z7466 u16 16) u52 52),Z2432,Z2432⟩,Z3750⟩,⟨⟨(R u65 Z849 65),Z5232,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1603,(R (R Z5707 u100 100) u124 124),Z1603,Z1603⟩,(R (R Z2715 u100 100) u114 114),Z4176⟩,⟨⟨Z1051,Z5347,Z1051,Z1051⟩,⟨Z1903,(R Z5872 u124 124),Z1903,Z1903⟩,Z2907,(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4978,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1231,(R Z5504 u124 124),Z1231,Z1231⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z6883 u4 4) u52 52),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3373⟩,⟨⟨(R u109 Z635 109),(R Z5133 u100 100),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1461,Z5634,Z1461,Z1461⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3806⟩,⟨⟨Z902,(R (R Z5256 u100 100) u124 124),Z902,Z902⟩,⟨(R u1 Z1672 1),(R Z5755 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2764,Z4276⟩,⟨⟨Z1081,Z5366,Z1081,Z1081⟩,⟨Z1953,(R (R Z6162 u10 10) u52 52),Z1953,Z1953⟩,(R u57 Z2944 57),(R Z4668 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4690 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,Z5375,Z1093,Z1093⟩,⟨Z1962,(R Z6318 u16 16),Z1962,Z1962⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z325 71),(R Z4985 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),Z5511,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R Z6888 u10 10),Z2235,Z2235⟩,Z3451⟩,⟨⟨(R (R (R Z675 u10 10) u16 16) u46 46),Z5138,(R (R (R Z675 u10 10) u16 16) u46 46),(R (R (R Z675 u10 10) u16 16) u46 46)⟩,⟨Z1484,(R (R Z5641 u114 114) u124 124),Z1484,Z1484⟩,Z2507,Z3827⟩,⟨⟨(R Z914 u114 114),(R Z5266 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1698 65),Z5760,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2771 u125 125),Z4298⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4911,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),(R Z5404 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R (R Z6747 u4 4) u10 10),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z364 71),Z5038,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1313 u10 10),Z5542,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z7036 u52 52),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3547⟩,⟨⟨(R u71 Z740 71),(R Z5190 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1519 62),(R Z5669 u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2632,Z3879⟩,⟨⟨Z968,Z5309,Z968,Z968⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5788 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2853,(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4937,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u71 Z1175 71),Z5439,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,(R Z6795 u4 4),Z2059,Z2059⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z431 65),(R Z5076 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1389 u92 92),(R Z5586 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R Z7200 u11 11) u16 16) u52 52),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R Z807 u76 76),(R Z5210 u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1589,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1589,Z1589⟩,Z2658,(R Z4114 u124 124)⟩,⟨⟨(R Z1017 u92 92),(R Z5334 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1817,(R Z5852 u124 124),Z1817,Z1817⟩,Z2874,(R Z4478 u100 100)⟩⟩,⟨⟨⟨Z289,(R Z4960 u114 114),Z289,Z289⟩,⟨Z1220,(R Z5467 u114 114),Z1220,Z1220⟩,⟨(R u121 Z2119 121),(R (R Z6854 u4 4) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3256⟩,⟨⟨(R Z540 u76 76),(R Z5115 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1407 28),Z5610,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u109 Z2438 109),(R Z7586 u52 52),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3776⟩,⟨⟨Z859,Z5237,Z859,Z859⟩,⟨(R u28 Z1611 28),(R Z5738 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R Z2740 u54 54),Z4190⟩,⟨⟨Z1062,(R Z5352 u100 100),Z1062,Z1062⟩,⟨(R u109 Z1914 109),(R (R Z6023 u4 4) u52 52),(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2920,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1102 u54 54),Z5381,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z1972 u110 110),(R (R Z6343 u16 16) u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z329 71),Z4990,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),Z5516,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2239 u108 108),(R Z6893 u10 10),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3458⟩,⟨⟨Z679,(R Z5146 u124 124),Z679,Z679⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5650 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2544 121),Z3833⟩,⟨⟨Z926,(R Z5271 u114 114),Z926,Z926⟩,⟨(R u65 Z1704 65),(R Z5772 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2812 126),Z4312⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4923,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5408,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R (R Z6752 u4 4) u11 11),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z5045 u114 114) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1339 u94 94),(R Z5549 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u44 Z2256 44),(R (R Z7073 u10 10) u16 16),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3569⟩,⟨⟨(R u71 Z748 71),Z5195,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1557,(R (R Z5674 u100 100) u114 114),Z1557,Z1557⟩,Z2642,Z3883⟩,⟨⟨(R u28 Z972 28),(R Z5315 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1773,Z5801,Z1773,Z1773⟩,Z2857,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4941,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1197,(R Z5445 u100 100),Z1197,Z1197⟩,⟨Z2072,(R Z6813 u4 4),Z2072,Z2072⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z483,Z5083,Z483,Z483⟩,⟨Z1393,(R (R Z5592 u100 100) u114 114),Z1393,Z1393⟩,⟨Z2407,(R (R Z7270 u11 11) u52 52),Z2407,Z2407⟩,Z3672⟩,⟨⟨(R u1 Z814 1),Z5218,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,(R (R Z5700 u100 100) u124 124),Z1594,Z1594⟩,Z2662,Z4126⟩,⟨⟨(R Z1021 u92 92),Z5339,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u44 Z1829 44),(R (R Z5860 u114 114) u124 124),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2878,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨Z294,Z4969,Z294,Z294⟩,⟨Z1224,(R Z5488 u114 114),Z1224,Z1224⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6864 u4 4),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z545,Z5123,Z545,Z545⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5615 u124 124),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u109 Z2443 109),(R Z7687 u52 52),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3783⟩,⟨⟨Z879,Z5244,Z879,Z879⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5745 u124 124),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2746,(R Z4246 u124 124)⟩,⟨⟨Z1072,(R (R Z5357 u100 100) u114 114),Z1072,Z1072⟩,⟨Z1931,(R Z6041 u16 16),Z1931,Z1931⟩,(R Z2929 u128 128),(R Z4584 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1109,(R Z5388 u124 124),Z1109,Z1109⟩,⟨Z1977,(R Z6709 u52 52),Z1977,Z1977⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z5000 u100 100) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z5520,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2244 44),(R Z6898 u10 10),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3505⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5155 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1504 62),(R Z5659 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u121 Z2551 121),Z3866⟩,⟨⟨Z947,(R Z5283 u124 124),Z947,Z947⟩,⟨Z1724,(R Z5776 u114 114),Z1724,Z1724⟩,Z2825,Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5415 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R (R Z6758 u4 4) u11 11),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z415 65),(R Z5054 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1346 28),(R Z5574 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z7084 u10 10),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3589⟩,⟨⟨Z788,Z5199,Z788,Z788⟩,⟨Z1580,(R Z5679 u100 100),Z1580,Z1580⟩,Z2646,Z4070⟩,⟨⟨Z999,(R Z5321 u114 114),Z999,Z999⟩,⟨Z1802,(R Z5814 u124 124),Z1802,Z1802⟩,Z2863,(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1207,(R Z5451 u100 100),Z1207,Z1207⟩,⟨(R Z2079 u100 100),(R Z6824 u4 4),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R Z487 u76 76),Z5087,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1398 28),(R (R Z5596 u100 100) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u109 Z2429 109),(R (R Z7305 u16 16) u52 52),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3679⟩,⟨⟨(R u65 Z843 65),Z5225,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1600,(R Z5704 u100 100),Z1600,Z1600⟩,Z2699,(R Z4166 u114 114)⟩,⟨⟨Z1044,Z5343,Z1044,Z1044⟩,⟨(R u109 Z1899 109),(R Z5868 u124 124),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R (R Z2902 u54 54) u64 64),(R Z4502 u100 100)⟩⟩,⟨⟨⟨Z298,Z4975,Z298,Z298⟩,⟨Z1228,(R (R Z5497 u114 114) u124 124),Z1228,Z1228⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z6872 u4 4) u52 52),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3331⟩,⟨⟨(R u109 Z629 109),(R Z5128 u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1416 28),(R Z5623 u124 124),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2454,(R Z7832 u52 52),Z2454,Z2454⟩,Z3801⟩,⟨⟨Z892,(R Z5249 u100 100),Z892,Z892⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5750 u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2757,Z4264⟩,⟨⟨Z1077,(R Z5362 u100 100),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6110 u10 10) u16 16),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z2939 57),(R Z4614 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4732 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1123 u94 94),Z5400,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),(R Z6719 u4 4),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z344 7),(R Z5015 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,(R (R Z5530 u100 100) u124 124),Z1282,Z1282⟩,⟨(R u44 Z2248 44),(R Z6911 u11 11),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3528⟩,⟨⟨(R u7 Z725 7),(R Z5176 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1513 62),(R Z5665 u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R Z2582 u52 52) u54 54),Z3875⟩,⟨⟨Z958,(R (R Z5301 u114 114) u124 124),Z958,Z958⟩,⟨Z1756,(R Z5781 u124 124),Z1756,Z1756⟩,Z2836,Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4933,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5429 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,(R (R Z6763 u4 4) u11 11),Z2042,Z2042⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z424 65),(R Z5071 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z5581,Z1385,Z1385⟩,⟨(R u109 Z2336 109),(R (R Z7126 u10 10) u52 52),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3596⟩,⟨⟨Z800,(R Z5206 u124 124),Z800,Z800⟩,⟨Z1584,(R (R Z5691 u100 100) u124 124),Z1584,Z1584⟩,Z2652,Z4094⟩,⟨⟨Z1008,Z5327,Z1008,Z1008⟩,⟨(R Z1813 u100 100),(R Z5842 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2868,(R Z4464 u124 124)⟩⟩,⟨⟨⟨Z267,Z4953,Z267,Z267⟩,⟨Z1213,Z5460,Z1213,Z1213⟩,⟨(R u57 Z2086 57),(R (R Z6837 u4 4) u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3233 u64 64)⟩,⟨⟨Z491,(R Z5100 u124 124),Z491,Z491⟩,⟨(R u28 Z1403 28),Z5604,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2433,(R (R Z7488 u16 16) u52 52),Z2433,Z2433⟩,Z3754⟩,⟨⟨(R u65 Z851 65),(R Z5233 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1604,(R Z5711 u114 114),Z1604,Z1604⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),Z4180⟩,⟨⟨Z1053,Z5348,Z1053,Z1053⟩,⟨(R u109 Z1905 109),(R Z5883 u10 10),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2908,(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4979 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1232,Z5505,Z1232,Z1232⟩,⟨Z2189,(R (R Z6884 u10 10) u11 11),Z2189,Z2189⟩,Z3378⟩,⟨⟨(R u109 Z641 109),(R Z5134 u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1469,(R Z5636 u124 124),Z1469,Z1469⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3808⟩,⟨⟨Z904,(R Z5257 u100 100),Z904,Z904⟩,⟨(R u65 Z1689 65),Z5756,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2766 u125 125),Z4278⟩,⟨⟨Z1082,(R Z5367 u114 114),Z1082,Z1082⟩,⟨Z1954,(R (R Z6163 u10 10) u52 52),Z1954,Z1954⟩,(R u57 Z2945 57),(R Z4682 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u54 54),(R Z5376 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1966,(R Z6338 u16 16),Z1966,Z1966⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z326 71),Z4987,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),Z5512,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2236 u108 108),(R Z6889 u10 10),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3454⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5141,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1485,(R Z5645 u124 124),Z1485,Z1485⟩,(R u57 Z2509 57),Z3828⟩,⟨⟨(R Z915 u114 114),Z5267,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1700 65),(R Z5768 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2800 126),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4919 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R Z5405 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R (R Z6748 u4 4) u11 11),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z365 71),(R Z5040 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1322,Z5544,Z1322,Z1322⟩,⟨(R u44 Z2253 44),(R (R Z7044 u10 10) u11 11),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3563⟩,⟨⟨(R u71 Z742 71),(R Z5192 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1520 62),(R (R Z5670 u100 100) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2634 u52 52),Z3880⟩,⟨⟨Z969,(R Z5310 u124 124),Z969,Z969⟩,⟨(R Z1763 u114 114),(R Z5796 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2854,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4938,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1182,(R Z5441 u124 124),Z1182,Z1182⟩,⟨Z2064,(R (R Z6804 u4 4) u52 52),Z2064,Z2064⟩,(R Z3069 u124 124)⟩,⟨⟨Z472,Z5078,Z472,Z472⟩,⟨(R Z1390 u92 92),(R Z5588 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z7263 u11 11) u52 52),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3645⟩,⟨⟨Z808,Z5211,Z808,Z808⟩,⟨Z1590,(R (R Z5697 u100 100) u114 114),Z1590,Z1590⟩,Z2659,(R Z4116 u124 124)⟩,⟨⟨(R Z1018 u92 92),Z5336,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1819,(R (R Z5855 u114 114) u124 124),Z1819,Z1819⟩,Z2875,(R Z4480 u100 100)⟩⟩,⟨⟨⟨Z290,Z4962,Z290,Z290⟩,⟨Z1221,Z5469,Z1221,Z1221⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6856 u4 4),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3257⟩,⟨⟨(R Z541 u76 76),Z5117,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5611 u114 114),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u109 Z2439 109),(R Z7625 u52 52),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3778⟩,⟨⟨Z864,(R Z5241 u114 114),Z864,Z864⟩,⟨(R u28 Z1617 28),(R Z5739 u114 114),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R Z2741 u54 54),(R Z4206 u100 100)⟩,⟨⟨Z1064,(R Z5353 u100 100),Z1064,Z1064⟩,⟨Z1920,(R Z6029 u10 10),Z1920,Z1920⟩,(R Z2925 u128 128),(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,Z5383,Z1103,Z1103⟩,⟨(R Z1974 u110 110),Z6370,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z330 71),(R Z4992 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),Z5517,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u108 108),(R Z6894 u10 10),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3500⟩,⟨⟨Z689,Z5150,Z689,Z689⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5652 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2547 121),Z3837⟩,⟨⟨Z938,Z5273,Z938,Z938⟩,⟨Z1706,Z5773,Z1706,Z1706⟩,(R u126 Z2813 126),Z4316⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4924,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R Z5410 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R (R Z6753 u4 4) u11 11),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z369 71),(R Z5046 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5568,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z7077 u10 10) u16 16),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3570⟩,⟨⟨(R u71 Z749 71),(R Z5196 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1560,(R Z5676 u100 100),Z1560,Z1560⟩,Z2643,Z3884⟩,⟨⟨(R u28 Z975 28),Z5316,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1787,(R (R Z5805 u114 114) u124 124),Z1787,Z1787⟩,Z2859,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4942,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1200,(R Z5447 u100 100),Z1200,Z1200⟩,⟨Z2076,(R (R Z6816 u4 4) u52 52),Z2076,Z2076⟩,(R u62 Z3183 62)⟩,⟨⟨Z484,Z5084,Z484,Z484⟩,⟨(R u28 Z1395 28),(R Z5593 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2423 u45 45),(R Z7278 u11 11),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3674⟩,⟨⟨(R u1 Z817 1),(R Z5220 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1595,(R Z5701 u100 100),Z1595,Z1595⟩,Z2663,Z4128⟩,⟨⟨(R Z1022 u92 92),(R Z5340 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1871,(R (R Z5862 u114 114) u124 124),Z1871,Z1871⟩,Z2888,(R Z4494 u100 100)⟩⟩,⟨⟨⟨Z295,Z4970,Z295,Z295⟩,⟨Z1225,Z5490,Z1225,Z1225⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6867 u4 4) u52 52),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z599,(R Z5125 u124 124),Z599,Z599⟩,⟨(R u28 Z1412 28),Z5616,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2444,(R Z7732 u52 52),Z2444,Z2444⟩,Z3784⟩,⟨⟨Z882,(R Z5245 u124 124),Z882,Z882⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5746,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2748,(R Z4248 u124 124)⟩,⟨⟨Z1073,(R Z5359 u100 100),Z1073,Z1073⟩,⟨Z1937,(R Z6043 u16 16),Z1937,Z1937⟩,(R Z2930 u128 128),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4722 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5389,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R (R Z6713 u4 4) u10 10),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z334,Z5002,Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5522 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2245 44),(R (R Z6899 u10 10) u52 52),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3519⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5158,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1507 62),(R (R Z5661 u100 100) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2556 u114 114),Z3868⟩,⟨⟨Z948,(R Z5296 u124 124),Z948,Z948⟩,⟨Z1726,(R (R Z5777 u114 114) u124 124),Z1726,Z1726⟩,Z2826,Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5417 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R (R Z6759 u4 4) u11 11),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z418 65),(R Z5056 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R (R Z5575 u114 114) u124 124),Z1378,Z1378⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z7094 u10 10),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3591⟩,⟨⟨Z794,Z5201,Z794,Z794⟩,⟨Z1581,(R (R Z5687 u100 100) u114 114),Z1581,Z1581⟩,Z2647,(R Z4076 u100 100)⟩,⟨⟨Z1000,Z5323,Z1000,Z1000⟩,⟨Z1803,(R Z5816 u124 124),Z1803,Z1803⟩,Z2864,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4948,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1209,(R (R Z5452 u100 100) u124 124),Z1209,Z1209⟩,⟨(R Z2081 u100 100),(R (R Z6827 u4 4) u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3211⟩,⟨⟨(R Z488 u76 76),Z5089,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5597 u100 100),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u109 Z2430 109),(R (R Z7432 u16 16) u52 52),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3710⟩,⟨⟨(R u65 Z845 65),Z5230,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1601,(R (R Z5705 u100 100) u124 124),Z1601,Z1601⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z4168 u114 114)⟩,⟨⟨Z1046,Z5345,Z1046,Z1046⟩,⟨Z1900,(R Z5869 u124 124),Z1900,Z1900⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4976,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1229,Z5499,Z1229,Z1229⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z6876 u4 4) u52 52),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3335⟩,⟨⟨Z631,(R Z5129 u100 100),Z631,Z631⟩,⟨Z1447,Z5624,Z1447,Z1447⟩,⟨(R u44 Z2459 44),(R Z7848 u52 52),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3803⟩,⟨⟨Z895,(R (R Z5252 u100 100) u114 114),Z895,Z895⟩,⟨(R u1 Z1663 1),(R Z5752 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2758,(R Z4266 u100 100)⟩,⟨⟨Z1078,Z5363,Z1078,Z1078⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6134 u10 10),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2941 57),Z4658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4904,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),(R Z5401 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6720 u4 4),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z361 71),Z5017,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z5531 u100 100),Z1288,Z1288⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6912 u11 11),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3531⟩,⟨⟨(R u71 Z733 71),(R (R Z5181 u114 114) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1515 62),(R (R Z5666 u100 100) u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2585 u54 54),Z3876⟩,⟨⟨Z964,(R Z5302 u114 114),Z964,Z964⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5784 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2839,Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4934,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5431 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,(R (R Z6777 u4 4) u52 52),Z2044,Z2044⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z427 65),Z5073,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R Z5582 u124 124),Z1386,Z1386⟩,⟨(R u109 Z2339 109),(R Z7146 u10 10),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3609⟩,⟨⟨Z804,Z5207,Z804,Z804⟩,⟨Z1585,(R Z5692 u100 100),Z1585,Z1585⟩,Z2655,(R Z4098 u114 114)⟩,⟨⟨Z1009,(R Z5328 u100 100),Z1009,Z1009⟩,⟨(R Z1814 u100 100),(R Z5845 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2869,(R Z4472 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z4954 u100 100),Z268,Z268⟩,⟨Z1215,(R Z5462 u124 124),Z1215,Z1215⟩,⟨(R u121 Z2112 121),(R Z6848 u4 4),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z492 u76 76),Z5102,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5606 u124 124),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2434,(R Z7499 u52 52),Z2434,Z2434⟩,Z3756⟩,⟨⟨(R u65 Z853 65),Z5234,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1605,Z5713,Z1605,Z1605⟩,(R (R Z2717 u100 100) u124 124),(R Z4182 u124 124)⟩,⟨⟨Z1054,Z5349,Z1054,Z1054⟩,⟨(R u109 Z1908 109),Z5911,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2914,(R Z4512 u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4980,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1233,(R Z5506 u124 124),Z1233,Z1233⟩,⟨Z2230,(R Z6885 u10 10),Z2230,Z2230⟩,Z3385⟩,⟨⟨(R u109 Z644 109),(R Z5135 u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1470,(R Z5638 u114 114),Z1470,Z1470⟩,(R (R Z2504 u110 110) u128 128),Z3809⟩,⟨⟨Z907,Z5258,Z907,Z907⟩,⟨(R u65 Z1692 65),Z5757,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2767 u125 125),Z4286⟩,⟨⟨Z1084,Z5369,Z1084,Z1084⟩,⟨Z1956,(R Z6166 u10 10),Z1956,Z1956⟩,(R u57 Z2946 57),(R Z4684 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29252 ok29252)
