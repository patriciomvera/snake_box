import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19357 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855473088855513284672) (lf 155653) (lf 155653)) (node (lf 132504104607917) (lf 8781650092559614853200) (lf 132504104607917) (lf 132504104607917)) (lf 15034212566) (lf 3457387)) (node (node (lf 3288473609) (lf 1130496974353940492) (lf 3288473609) (lf 3288473609)) (lf 4094124077) (lf 7449976907) (lf 8265060162915189489688)) (node (node (lf 1677910025) (lf 1130525563401519142) (lf 1677910025) (lf 1677910025)) (lf 1663051) (lf 991349) (lf 131954281152576)) (node (node (lf 1335331) (lf 7453151215494289850380) (lf 1335331) (lf 1335331)) (lf 990910679573217476) (lf 3293463) (lf 117659824472116))) (node (node (node (lf 1409359877) (lf 8486457149184428113996) (lf 1409359877) (lf 1409359877)) (lf 4094074901) (lf 843875) (lf 3187075)) (node (node (lf 12013756563) (lf 1130525562193559572) (lf 12013756563) (lf 12013756563)) (lf 106115691405495) (lf 16175177933) (lf 7084360458003596869660)) (node (node (lf 118757524684948) (lf 1130525564072607792) (lf 118757524684948) (lf 118757524684948)) (lf 114912724082829) (lf 16577781943) (lf 98967589650476)) (node (node (lf 810742502000967812) (lf 7969759128750899150860) (lf 810742502000967812) (lf 810742502000967812)) (lf 9076798002144061571222) (lf 3195179) (lf 7527109351664846848054))) (node (node (node (lf 1122313) (lf 9150593984532266614870) (lf 1122313) (lf 1122313)) (lf 105015642742935) (lf 129757540286628) (lf 85772107743256)) (node (node (lf 99516071190661) (lf 1130494776270176282) (lf 99516071190661) (lf 99516071190661)) (lf 1581232) (lf 62129856716849) (lf 112161729380396)) (node (node (lf 18143888236565) (lf 1130534361642156102) (lf 18143888236565) (lf 18143888236565)) (lf 6375989319) (lf 16779149532) (lf 8855301941074556616748)) (node (node (lf 24741897609229) (lf 8191327227616722354196) (lf 24741897609229) (lf 24741897609229)) (lf 119311441764505) (lf 3522881) (lf 8855446061760190873654))) (node (node (node (lf 112710479093893) (lf 1130507969201946632) (lf 112710479093893) (lf 112710479093893)) (lf 8120606745) (lf 9076870068535266394310) (lf 8264916047727113371672)) (node (node (lf 10256777044239291973655) (lf 138001997414432) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 14295802051) (lf 974947) (lf 1490998)) (node (node (lf 4228128799) (lf 675614713043927048) (lf 4228128799) (lf 4228128799)) (lf 5839167571) (lf 3227913) (lf 9150539918246993887276)) (node (node (lf 1958065) (lf 1071961172301299744) (lf 1958065) (lf 1958065)) (lf 190221820444698) (lf 3539285) (lf 123158187999296)))) (node (node (node (node (lf 548883) (lf 136353133035596) (lf 548883) (lf 548883)) (lf 3959873587) (lf 1843297) (lf 3457393)) (node (node (lf 5436219409) (lf 1130514566540247052) (lf 5436219409) (lf 5436219409)) (lf 4362575901) (lf 1630363545496207434) (lf 105563585773596)) (node (node (lf 2214797333) (lf 1130512369530224682) (lf 2214797333) (lf 2214797333)) (lf 13691871426) (lf 991351) (lf 1753174)) (node (node (lf 11208532131) (lf 8559955859918876213260) (lf 11208532131) (lf 11208532131)) (lf 1761367) (lf 3490077) (lf 136351522422836))) (node (node (node (lf 4630683653) (lf 9150593979034708475980) (lf 4630683653) (lf 4630683653)) (lf 12148162724) (lf 15504007363) (lf 3416479)) (node (node (lf 46732801155093) (lf 1130493676490096662) (lf 46732801155093) (lf 46732801155093)) (lf 4362592317) (lf 15906480301) (lf 102265050841116)) (node (node (lf 1269787) (lf 1130517868430622782) (lf 1269787) (lf 1269787)) (lf 8117504253868195217548) (lf 13872496543863466164312) (lf 7822239236948668891180)) (node (node (lf 1324114369164140578) (lf 6051225691885624573972) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 53332287348821) (lf 3211569) (lf 8486367065097252634678))) (node (node (node (lf 145137145610249) (lf 16845283360) (lf 145137145610249) (lf 145137145610249)) (lf 1107989974220161174) (lf 61029942616103) (lf 100065759117336)) (node (node (lf 117108525670533) (lf 1130511268944838682) (lf 117108525670533) (lf 117108525670533)) (lf 5570617411) (lf 13577312605488510992432) (lf 131952938975276)) (node (node (lf 10478020867438799962132) (lf 1130534361910591562) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 62128917192781) (lf 210014640652350) (lf 117659287601196)) (node (node (lf 97318390292645) (lf 738675003700281370) (lf 97318390292645) (lf 97318390292645)) (lf 123709622493337) (lf 3162439) (lf 8265006138411358617658))) (node (node (node (lf 112160656171140) (lf 1130517864806744072) (lf 112160656171140) (lf 112160656171140)) (lf 34638576115739) (lf 9076870068535266164902) (lf 102264782405656)) (node (node (lf 118209782145171) (lf 138004682096672) (lf 118209782145171) (lf 118209782145171)) (lf 954875284410613892) (lf 13651122103079349665842) (lf 136351656640566)) (node (node (lf 6375596059) (lf 7969930263337716285448) (lf 6375596059) (lf 6375596059)) (lf 14295916739) (lf 3195149) (lf 9150593961442522431532)) (node (node (lf 1564839) (lf 7969930278730879074340) (lf 1564839) (lf 1564839)) (lf 15101304989) (lf 3391835) (lf 8486421113790339317824)))) (node (node (node (node (lf 1335429) (lf 136353669906516) (lf 1335429) (lf 1335429)) (lf 12148170899) (lf 1585320401457315920) (lf 3424627)) (node (node (lf 1812127763) (lf 1130488178797658132) (lf 1812127763) (lf 1812127763)) (lf 1564735) (lf 1941613) (lf 123155772080156)) (node (node (lf 48930482233353) (lf 1130525563669954602) (lf 48930482233353) (lf 48930482233353)) (lf 1663170) (lf 974935) (lf 2031736)) (node (node (lf 8338730055520019054755) (lf 7231817308207136849932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103367511432038939215151126) (lf 3293473) (lf 8265096207105371308084))) (node (node (node (lf 13221568645) (lf 8486466160781729382484) (lf 13221568645) (lf 13221568645)) (lf 1499191) (lf 15235326117) (lf 3539325)) (node (node (lf 99516071190675) (lf 1130507970141470742) (lf 99516071190675) (lf 99516071190675)) (lf 35738356162593) (lf 7584211023) (lf 117658213859356)) (node (node (lf 10404224882845128286226) (lf 1130534361105285182) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8707854109071898083468) (lf 136905708339416) (lf 102266124582956)) (node (node (lf 1400875) (lf 738671705165398036) (lf 1400875) (lf 1400875)) (lf 53332287348761) (lf 3424565) (lf 123157516910646))) (node (node (node (lf 10201669764) (lf 1130480481410842632) (lf 10201669764) (lf 10201669764)) (lf 4362526773) (lf 61029808136231) (lf 112160387203096)) (node (node (lf 7822122132367603810436) (lf 1130522264061280282) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 15235326147) (lf 132507057856721) (lf 1474612)) (node (node (lf 121506572181645) (lf 1130534363252768862) (lf 121506572181645) (lf 121506572181645)) (lf 101553901350691461298487312) (lf 3195139) (lf 7822338316140471222316)) (node (node (lf 792728653582860428) (lf 8191327230915257237530) (lf 792728653582860428) (lf 792728653582860428)) (lf 1008925627905638552) (lf 3457357) (lf 131953878499386))) (node (node (node (lf 253969) (lf 1130534357481406472) (lf 253969) (lf 253969)) (lf 105015911211163) (lf 197919610052710) (lf 8265006119719660945432)) (node (node (lf 117659959222418) (lf 1130496976098770982) (lf 117659959222418) (lf 117659959222418)) (lf 1468229559387742274) (lf 2023603) (lf 126456320278586)) (node (node (lf 35736342732825) (lf 666609712812425228) (lf 35736342732825) (lf 35736342732825)) (lf 963886882651390098) (lf 3244303) (lf 102266661453876)) (node (node (lf 62126769446957) (lf 7969849220534656024624) (lf 62126769446957) (lf 62126769446957)) (lf 1008927826794610844) (lf 3318163) (lf 9150539929242110165056)))) (node (node (node (node (lf 1597603) (lf 136353804124246) (lf 1597603) (lf 1597603)) (lf 12550824099) (lf 123709958095064) (lf 3408249)) (node (node (lf 14161191059) (lf 1130500273425743892) (lf 14161191059) (lf 14161191059)) (lf 4362592311) (lf 7584194637) (lf 94568469331996)) (node (node (lf 119307280507029) (lf 1130512369932877872) (lf 119307280507029) (lf 119307280507029)) (lf 42336231399437) (lf 16712130791) (lf 136353669906516)) (node (node (lf 12148056227) (lf 882782497342226444) (lf 12148056227) (lf 12148056227)) (lf 122609976631495) (lf 3260711) (lf 8855446060660679245876))) (node (node (node (lf 11074183301) (lf 9150621005030519259220) (lf 11074183301) (lf 11074183301)) (lf 34638307680295) (lf 15906414757) (lf 3441023)) (node (node (lf 117110136283283) (lf 1130525562327777302) (lf 117110136283283) (lf 117110136283283)) (lf 12953567408) (lf 16175194343) (lf 8265105201110486532124)) (node (node (lf 12483526811) (lf 1130514570432561222) (lf 12483526811) (lf 12483526811)) (lf 7449747535) (lf 208914994790460) (lf 7527136367765052981292)) (node (node (lf 102266125508770) (lf 882786895388737556) (lf 102266125508770) (lf 102266125508770)) (lf 66526426865689) (lf 3244351) (lf 8486421108292781178934))) (node (node (node (lf 42334217805837) (lf 137997836353544) (lf 42334217805837) (lf 42334217805837)) (lf 8120705079) (lf 127008828350631) (lf 126454038577176)) (node (node (lf 47832447000599) (lf 137999849668640) (lf 47832447000599) (lf 47832447000599)) (lf 8338874188302428700867) (lf 1085498367919390896) (lf 131953475846196)) (node (node (lf 990878240020267148) (lf 5534689829625983565832) (lf 990878240020267148) (lf 990878240020267148)) (lf 15034097868) (lf 3350935) (lf 8855355984270085161004)) (node (node (lf 1062946280693858444) (lf 999895880608120864) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6375956507) (lf 3342673) (lf 9150593969139103825978))) (node (node (node (lf 1140957193) (lf 1130488178260787212) (lf 1140957193) (lf 1140957193)) (lf 1126002723126591642) (lf 136905372803303) (lf 117657945423896)) (node (node (lf 1677910037) (lf 1130512369261789222) (lf 1677910037) (lf 1677910037)) (lf 14362927298) (lf 1859795) (lf 116561118134336)) (node (node (lf 87045020344130017658339344) (lf 6493920523659648335884) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12544308436063486509076) (lf 3195157) (lf 8486367063997741006900)) (node (node (lf 1369155863667154960) (lf 8191327250706466537534) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 6510338135) (lf 3228009) (lf 9150548936441364922432))))) (node (node (node (node (node (lf 286725) (lf 9150620994035402981440) (lf 286725) (lf 286725)) (lf 131954281685164) (lf 15034212566) (lf 3285391)) (node (node (lf 5435957257) (lf 1130500272888872972) (lf 5435957257) (lf 5435957257)) (lf 4094124061) (lf 7449976875) (lf 8265105198911463276568)) (node (node (lf 48929945346057) (lf 1130534359494672422) (lf 48929945346057) (lf 48929945346057)) (lf 630859) (lf 958549) (lf 136352327729216)) (node (node (lf 2617548835) (lf 7674512144379207122956) (lf 2617548835) (lf 2617548835)) (lf 990910679573217428) (lf 3195163) (lf 123157382692916))) (node (node (node (lf 2483101701) (lf 9150539935839179931724) (lf 2483101701) (lf 2483101701)) (lf 3557072917) (lf 1892579) (lf 3219847)) (node (node (lf 14161240211) (lf 1130534358286712852) (lf 14161240211) (lf 14161240211)) (lf 12953575607) (lf 16175177901) (lf 98966515908636)) (node (node (lf 972861642219094152) (lf 1130534360165761072) (lf 972861642219094152) (lf 972861642219094152)) (lf 112713566560397) (lf 16577650871) (lf 7527082324569524437036)) (node (node (lf 161631833481250) (lf 7969786150348663422988) (lf 161631833481250) (lf 161631833481250)) (lf 9076770979996205891734) (lf 3260715) (lf 8486340043499488362550))) (node (node (node (lf 1188963496839159812) (lf 8855473106447699329120) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 135802505322647) (lf 129757942939812) (lf 85772107743256)) (node (node (lf 117108257235077) (lf 1130496975293464602) (lf 117108257235077) (lf 117108257235077)) (lf 1597507) (lf 62129722499121) (lf 117659287601196)) (node (node (lf 18143888236557) (lf 1130517869235929162) (lf 18143888236557) (lf 18143888236557)) (lf 7449731143) (lf 7986864191) (lf 9150449846254446313516)) (node (node (lf 26941055082509) (lf 8781650059574266019860) (lf 26941055082509) (lf 26941055082509)) (lf 136904298930391) (lf 3547567) (lf 105565599039546))) (node (node (node (lf 112711552835717) (lf 1130511267736879112) (lf 112711552835717) (lf 112711552835717)) (lf 8120705049) (lf 9076870068535266394278) (lf 98966247473176)) (node (node (lf 10256777044239291965458) (lf 138002265882656) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 14295867589) (lf 974931) (lf 123157516910646)) (node (node (lf 6375612447) (lf 7969669054559328321544) (lf 6375612447) (lf 6375612447)) (lf 696403) (lf 3260681) (lf 8265105209906579554348)) (node (node (lf 1400999) (lf 999917870841004064) (lf 1400999) (lf 1400999)) (lf 190221015138330) (lf 3424599) (lf 136352327729216)))) (node (node (node (node (lf 548899) (lf 117661971955796) (lf 548899) (lf 548899)) (lf 12282405043) (lf 53332690018337) (lf 3482023)) (node (node (lf 1204243) (lf 1130525561656688652) (lf 1204243) (lf 1204243)) (lf 4094074925) (lf 1630363545496207402) (lf 1277980)) (node (node (lf 1677893641) (lf 1130514568553513002) (lf 1677893641) (lf 1677893641)) (lf 13691871426) (lf 8121147495) (lf 1835104)) (node (node (lf 11476967587) (lf 8781316788803793485836) (lf 11476967587) (lf 11476967587)) (lf 52232775721031) (lf 3178785) (lf 7822338320538517733428))) (node (node (node (lf 9463472261) (lf 8855473095452583051340) (lf 9463472261) (lf 9463472261)) (lf 12148162708) (lf 15504007331) (lf 3441021)) (node (node (lf 46732801187861) (lf 1130494776001740822) (lf 46732801187861) (lf 46732801187861)) (lf 35738356260913) (lf 1957999) (lf 7527109337371195686940)) (node (node (lf 1946378259) (lf 1130522266477199422) (lf 1946378259) (lf 1946378259)) (lf 8707800064226900869260) (lf 136905708339416) (lf 8264961094718503436332)) (node (node (lf 127005875298467) (lf 6125012668180596998164) (lf 127005875298467) (lf 127005875298467)) (lf 66526426882133) (lf 3244337) (lf 9150449851752004452406))) (node (node (node (lf 10201669764) (lf 138000118751274) (lf 10201669764) (lf 10201669764)) (lf 1107986125593821334) (lf 57731273252903) (lf 102264782405656)) (node (node (lf 117110136348821) (lf 1130512368456482842) (lf 117110136348821) (lf 117110136348821)) (lf 13356277955) (lf 13577312605488510795824) (lf 136350985551916)) (node (node (lf 86322065875085) (lf 1130525566220091472) (lf 86322065875085) (lf 86322065875085)) (lf 62128917192721) (lf 210014640521278) (lf 123156845821996)) (node (node (lf 97318390292621) (lf 747682203089240090) (lf 97318390292621) (lf 97318390292621)) (lf 136903762026649) (lf 3227975) (lf 8486367067296275890234))) (node (node (node (lf 112161729912964) (lf 1130522262853320712) (lf 112161729912964) (lf 112161729912964)) (lf 34638576050203) (lf 9076870067985174806694) (lf 105563317338136)) (node (node (lf 100065759912082) (lf 1130496975964553252) (lf 100065759912082) (lf 100065759912082)) (lf 1630279) (lf 2056439) (lf 105565599039546)) (node (node (lf 4228112407) (lf 8191327221019652587528) (lf 4228112407) (lf 4228112407)) (lf 14295916691) (lf 3244301) (lf 8855473077860397006892)) (node (node (lf 1958055) (lf 7969786166841337839658) (lf 1958055) (lf 1958055)) (lf 14832804045) (lf 3440987) (lf 7896161332227578953792)))) (node (node (node (node (lf 1597573) (lf 123159664394326) (lf 1597573) (lf 1597573)) (lf 12550856883) (lf 1585320401457315872) (lf 3506547)) (node (node (lf 10134659219) (lf 137998641659924) (lf 10134659219) (lf 10134659219)) (lf 35738356244535) (lf 925805) (lf 6641602571436743295004)) (node (node (lf 5972959257) (lf 1130534359763107882) (lf 5972959257) (lf 5972959257)) (lf 1679437) (lf 974903) (lf 117661435084876)) (node (node (lf 1351717) (lf 7969687071156861091852) (lf 1351717) (lf 1351717)) (lf 122610110881991) (lf 3178789) (lf 8855392017465150701620))) (node (node (node (lf 10000375941) (lf 8486511196778003169364) (lf 10000375941) (lf 10000375941)) (lf 4228309031) (lf 15906709701) (lf 3359103)) (node (node (lf 117108257235091) (lf 1130512368188047382) (lf 117108257235091) (lf 117108257235091)) (lf 4362575905) (lf 7584211047) (lf 136349911810076)) (node (node (lf 102814874558611) (lf 1130512371275055172) (lf 102814874558611) (lf 102814874558611)) (lf 5436465227) (lf 16712007896) (lf 8855274919476792344620)) (node (node (lf 3959791659) (lf 747678904554356756) (lf 3959791659) (lf 3959791659)) (lf 66526426882073) (lf 3522869) (lf 136351656640566))) (node (node (node (lf 1245321) (lf 1130484879457419272) (lf 1245321) (lf 1245321)) (lf 3691421721) (lf 131407277777095) (lf 116558433779736)) (node (node (lf 7822230218758660702340) (lf 1130525562596212762) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 13624729795) (lf 132506789224625) (lf 112162266251316)) (node (node (lf 86321998758028) (lf 5460866824533992112136) (lf 86321998758028) (lf 86321998758028)) (lf 12396716473473078771728) (lf 3252619) (lf 7896125292435443646508)) (node (node (lf 1062946280693907620) (lf 8781650062872800903194) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1117012018962530456) (lf 3178833) (lf 136351925076026))) (node (node (node (lf 647185) (lf 666609718516678668) (lf 647185) (lf 647185)) (lf 1126004372998078634) (lf 1621361844068098150) (lf 9150449835259330035736)) (node (node (lf 1253401) (lf 1130500274633703462) (lf 1253401) (lf 1253401)) (lf 1468229559387799623) (lf 2056419) (lf 131953878499386)) (node (node (lf 53328528777241) (lf 6051198665889813790732) (lf 53328528777241) (lf 53328528777241)) (lf 48933972254741) (lf 3260687) (lf 8855274923874838855732)) (node (node (lf 1369129474381414416) (lf 8191210149419573297200) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 1826911) (lf 3408225) (lf 8265105220901695832128)))) (node (node (node (node (lf 106663500726404) (lf 131956428636256) (lf 106663500726404) (lf 106663500726404)) (lf 12550824083) (lf 123709958095056) (lf 3449251)) (node (node (lf 10403111059) (lf 1130507970007253012) (lf 10403111059) (lf 10403111059)) (lf 4362592287) (lf 7584194605) (lf 7822194192156302082076)) (node (node (lf 119307280507017) (lf 1130514568956166192) (lf 119307280507017) (lf 119307280507017)) (lf 44535388872717) (lf 16712130775) (lf 131956831289446)) (node (node (lf 12148121765) (lf 936825693675978764) (lf 12148121765) (lf 12148121765)) (lf 118211661586583) (lf 3309863) (lf 9150593965840568942644))) (node (node (node (lf 13221666949) (lf 9150666041026793046100) (lf 13221666949) (lf 13221666949)) (lf 34638307581975) (lf 129757943185604) (lf 3473791)) (node (node (lf 86321931657349) (lf 1130534358420930582) (lf 86321931657349) (lf 86321931657349)) (lf 12953567408) (lf 16108085478) (lf 100067101294636)) (node (node (lf 102265051635858) (lf 1130517868967493702) (lf 102265051635858) (lf 102265051635858)) (lf 5302214727) (lf 2056429) (lf 7822284272944942678060)) (node (node (lf 1417261) (lf 972858889278324756) (lf 1417261) (lf 1417261)) (lf 66526963769369) (lf 3277119) (lf 9150503894947532996662))) (node (node (node (lf 9887797112474236461060) (lf 1130494775062216712) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8120623129) (lf 135805726941383) (lf 136349643374616)) (node (node (lf 10256632915856673923090) (lf 138000118136864) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1613893) (lf 1085497268139327664) (lf 136351522422836)) (node (node (lf 120956816359564) (lf 5682263782215928414216) (lf 120956816359564) (lf 120956816359564)) (lf 16107839692) (lf 3482023) (lf 9150503889449974857772)) (node (node (lf 1450155) (lf 936853181466918944) (lf 1450155) (lf 1450155)) (lf 5570650139) (lf 3391829) (lf 8855473085556978401338))) (node (node (node (lf 2214731789) (lf 137998104789004) (lf 2214731789) (lf 2214731789)) (lf 9224227823600260169882) (lf 16712081641) (lf 123155503644696)) (node (node (lf 18143619768329) (lf 1130514568285077542) (lf 18143619768329) (lf 18143619768329)) (lf 15436669122) (lf 1859763) (lf 117660629778496)) (node (node (lf 87046200935750735069642768) (lf 7010429357724455305228) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 119311307530437) (lf 3162391) (lf 8855301945472603127860)) (node (node (lf 12953460909) (lf 8781650082664010203198) (lf 12953460909) (lf 12953460909)) (lf 53332690001951) (lf 3309929) (lf 8486511185782886891584))))) (node (node (node (node (node (lf 548869) (lf 117661435084876) (lf 548869) (lf 548869)) (lf 1466419) (lf 1835231) (lf 3375473)) (node (node (lf 3288604689) (lf 1130507969470382092) (lf 3288604689) (lf 3288604689)) (lf 4362575925) (lf 7449894987) (lf 8486466127796380549144)) (node (node (lf 5972893719) (lf 1130500274902138922) (lf 5972893719) (lf 5972893719)) (lf 647243) (lf 958517) (lf 1671244)) (node (node (lf 2885984291) (lf 7969660049559096819724) (lf 2885984291) (lf 2885984291)) (lf 990909030104334484) (lf 3244315) (lf 126455917625396))) (node (node (node (lf 4630585349) (lf 8265105227498765598796) (lf 4630585349) (lf 4630585349)) (lf 93091568025196665124454420) (lf 1859779) (lf 3375485)) (node (node (lf 7748434236364146507923) (lf 1130488178931875862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105565935583414) (lf 1941709) (lf 7527091322972686172188)) (node (node (lf 118757524684936) (lf 1130512370872401982) (lf 118757524684936) (lf 118757524684936)) (lf 114912724033677) (lf 2039929) (lf 8855247897879028072492)) (node (node (lf 161635054706722) (lf 8191327223218675843084) (lf 161635054706722) (lf 161635054706722)) (lf 9076798001593970114710) (lf 3522861) (lf 9150422830154240180278))) (node (node (node (lf 1188963496839159812) (lf 9150666047623862812768) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 855784546461073558) (lf 1892455) (lf 9150287705672744402968)) (node (node (lf 117110136316053) (lf 1130500273828397082) (lf 117110136316053) (lf 117110136316053)) (lf 4765294659) (lf 62129454063665) (lf 123156845821996)) (node (node (lf 15944730714125) (lf 1130522267282505802) (lf 15944730714125) (lf 15944730714125)) (lf 7449862223) (lf 7449862207) (lf 112161729380396)) (node (node (lf 59926672416805) (lf 972859988789952534) (lf 59926672416805) (lf 59926672416805)) (lf 123709622509721) (lf 3178821) (lf 7527136375461634375738))) (node (node (node (lf 112711552966797) (lf 1130512367248523272) (lf 112711552966797) (lf 112711552966797)) (lf 1531963) (lf 8781695141208057757862) (lf 8855247886883911794712)) (node (node (lf 100615582834835) (lf 138002668584992) (lf 100615582834835) (lf 100615582834835)) (lf 13758931077) (lf 811091) (lf 126456051843126)) (node (node (lf 2080595991) (lf 693629111553441800) (lf 2080595991) (lf 2080595991)) (lf 712787) (lf 3293449) (lf 9150548925446248644652)) (node (node (lf 1564843) (lf 7969759141945038684196) (lf 1564843) (lf 1564843)) (lf 15101305045) (lf 3490135) (lf 7822338327135587500096)))) (node (node (node (node (lf 1161964990027153412) (lf 123159530176596) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 12550840499) (lf 53332689952801) (lf 3359091)) (node (node (lf 1543675923) (lf 1130534357749841932) (lf 1543675923) (lf 1543675923)) (lf 4094074909) (lf 1630363545496010794) (lf 116558702215196)) (node (node (lf 5972893717) (lf 1130517867088445482) (lf 5972893717) (lf 5972893717)) (lf 1671371) (lf 8121147479) (lf 1884262)) (node (node (lf 12013838499) (lf 6051225687487578062860) (lf 12013838499) (lf 12013838499)) (lf 48934106488855) (lf 3244321) (lf 8265060178308352278580))) (node (node (node (lf 10000343173) (lf 9150666036628746534988) (lf 10000343173) (lf 10000343173)) (lf 99517749035156) (lf 15638225061) (lf 3473789)) (node (node (lf 83417800140907063963435012) (lf 1130496975025029142) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362592305) (lf 7584211047) (lf 105563585773596)) (node (node (lf 3959660571) (lf 1130525565012131902) (lf 3959660571) (lf 3959660571)) (lf 8707854109071898132620) (lf 16712122600) (lf 8855256905078282829868)) (node (node (lf 15503646887) (lf 7231817312605183361044) (lf 15503646887) (lf 15503646887)) (lf 48934106603545) (lf 3309873) (lf 112162400469046))) (node (node (node (lf 10201669764) (lf 138002266234954) (lf 10201669764) (lf 10201669764)) (lf 1107989974220062870) (lf 61029808365607) (lf 105563317338136)) (node (node (lf 117110136283269) (lf 1130514567479771162) (lf 117110136283269) (lf 117110136283269)) (lf 13624713411) (lf 132507192074449) (lf 100067638165556)) (node (node (lf 121506572230805) (lf 1130534362313244752) (lf 121506572230805) (lf 121506572230805)) (lf 12396644407632502292496) (lf 210014103650366) (lf 131952938975276)) (node (node (lf 95119232770189) (lf 882790193923620890) (lf 95119232770189) (lf 95119232770189)) (lf 136904298930329) (lf 3293511) (lf 9150449853951027707962))) (node (node (node (lf 112161730035853) (lf 1130525561388253192) (lf 112161730035853) (lf 112161730035853)) (lf 11584834534455804051498) (lf 1908841) (lf 7822284261949826400280)) (node (node (lf 117657945956498) (lf 1130512369127571492) (lf 117657945956498) (lf 117657945956498)) (lf 1468220762757849154) (lf 2023651) (lf 1523770)) (node (node (lf 6375596055) (lf 5534689831825006821388) (lf 6375596055) (lf 6375596055)) (lf 14430134467) (lf 3162383) (lf 8855256909476329340980)) (node (node (lf 1958079) (lf 8191327239711350259754) (lf 1958079) (lf 1958079)) (lf 14832803997) (lf 3473755) (lf 8486457142587358347328)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 12282388643) (lf 123710025212113) (lf 3252619)) (node (node (lf 10403094675) (lf 1130494775867523092) (lf 10403094675) (lf 10403094675)) (lf 35738356244511) (lf 893005) (lf 6862963500321660567580)) (node (node (lf 5972893705) (lf 1130507971886301232) (lf 5972893705) (lf 5972893705)) (lf 44535388921925) (lf 7986798647) (lf 131955086458956)) (node (node (lf 1315075282931302404) (lf 738667307118886924) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 122610110881943) (lf 3162407) (lf 9150539922645040398388))) (node (node (node (lf 11074117765) (lf 9150593983432754987092) (lf 11074117765) (lf 11074117765)) (lf 4228309015) (lf 15906709669) (lf 3383707)) (node (node (lf 99516339626131) (lf 1130514567211335702) (lf 99516339626131) (lf 99516339626131)) (lf 4362477601) (lf 909415) (lf 7896161312436369653788)) (node (node (lf 102265051635858) (lf 1130517868833275972) (lf 102265051635858) (lf 102265051635858)) (lf 5436465223) (lf 2056379) (lf 9150422824656682041388)) (node (node (lf 1342104577746755618) (lf 792714901499150356) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 66526963769429) (lf 3359035) (lf 7822338321638029361206))) (node (node (node (lf 1155085) (lf 1130485978969063432) (lf 1155085) (lf 1155085)) (lf 8120623157) (lf 128108608413863) (lf 117657945423896)) (node (node (lf 7822230220957683957892) (lf 1130531060154433562) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 14161600707) (lf 1085498367919587536) (lf 116560312827956)) (node (node (lf 120956816408724) (lf 5682227753418909384712) (lf 120956816408724) (lf 120956816408724)) (lf 132506252353741) (lf 3260675) (lf 8265060173910305767468)) (node (node (lf 1062946280693907596) (lf 855780690384781344) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1117015867454570648) (lf 3211601) (lf 8486457139288823463994))) (node (node (node (lf 647199) (lf 1130484879725854732) (lf 647199) (lf 647199)) (lf 1126004372998078618) (lf 16175145191) (lf 112160387203096)) (node (node (lf 18143619768341) (lf 1130507971215212582) (lf 18143619768341) (lf 18143619768341)) (lf 12027736550504854511682) (lf 2056403) (lf 1572928)) (node (node (lf 53330676293661) (lf 6124985642184786214924) (lf 53330676293661) (lf 53330676293661)) (lf 12544308436063486623812) (lf 3293455) (lf 105565196386356)) (node (node (lf 1369155862660481040) (lf 8781650074967428808752) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 6510338135) (lf 3490145) (lf 8486466149786613104704)))) (node (node (node (node (lf 1089541) (lf 136354475212896) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 123709958062288) (lf 3473785)) (node (node (lf 12013723795) (lf 1130512368053829652) (lf 12013723795) (lf 12013723795)) (lf 4228341815) (lf 7315497005) (lf 8855211860285916020764)) (node (node (lf 119307280490633) (lf 1130517867491098672) (lf 119307280490633) (lf 119307280490633)) (lf 12249124497688531337228) (lf 16712130743) (lf 136355548954736)) (node (node (lf 11611185285) (lf 972854491231813644) (lf 11611185285) (lf 11611185285)) (lf 122609976533143) (lf 3326247) (lf 9150666023434607001652))) (node (node (node (lf 13221798021) (lf 8486511197877514797142) (lf 13221798021) (lf 13221798021)) (lf 105015642841239) (lf 129757943185572) (lf 3506559)) (node (node (lf 99516339658901) (lf 137999044313114) (lf 99516339658901) (lf 99516339658901)) (lf 1581246) (lf 1974385) (lf 105564659515436)) (node (node (lf 12483518610) (lf 1130522267014070342) (lf 12483518610) (lf 12483518610)) (lf 6375989323) (lf 2056413) (lf 8265006130714777223212)) (node (node (lf 26941055131685) (lf 7674755343157132083220) (lf 26941055131685) (lf 26941055131685)) (lf 123709622509781) (lf 3309887) (lf 8265096208204882935862))) (node (node (node (lf 9887797121270329483268) (lf 1130496974085505032) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362510361) (lf 131407143297191) (lf 94568200896536)) (node (node (lf 10256777031044749778962) (lf 138000520839200) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1459208065340948484) (lf 958563) (lf 102266795671606)) (node (node (lf 2214846491) (lf 666607513789169672) (lf 2214846491) (lf 2214846491)) (lf 16107962577) (lf 3178761) (lf 8486457131592242069548)) (node (node (lf 1450151) (lf 972881979022753824) (lf 1450151) (lf 1450151)) (lf 190221820510282) (lf 3424597) (lf 112163071557696))) (node (node (node (lf 3288473613) (lf 1130493675819008012) (lf 3288473613) (lf 3288473613)) (lf 4362575931) (lf 136355549880550) (lf 131951596797976)) (node (node (lf 2214797335) (lf 1130517866820010022) (lf 2214797335) (lf 2214797335)) (lf 15436792007) (lf 1728691) (lf 123158187999296)) (node (node (lf 87046201075363972919820304) (lf 7231790286609372577804) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 117112149942421) (lf 3227927) (lf 112162266251316)) (node (node (lf 16174686381) (lf 8191327260602071187536) (lf 16174686381) (lf 16174686381)) (lf 6510338079) (lf 3359083) (lf 8855446067257749012544))))) (node (node (node (node (node (lf 286739) (lf 131955086458956) (lf 286739) (lf 286739)) (lf 3691421747) (lf 1827030) (lf 3408241)) (node (node (lf 5436088337) (lf 1130512367516958732) (lf 5436088337) (lf 5436088337)) (lf 4362575917) (lf 7449698347) (lf 94568469331996)) (node (node (lf 18143619751945) (lf 1130507971483648042) (lf 18143619751945) (lf 18143619751945)) (lf 614467) (lf 2023543) (lf 1736788)) (node (node (lf 2886000675) (lf 8191020978444014092300) (lf 2886000675) (lf 2886000675)) (lf 990910679573102740) (lf 3293467) (lf 131953475846196))) (node (node (node (lf 4630618117) (lf 8855446073854818779212) (lf 4630618117) (lf 4630618117)) (lf 99517816152213) (lf 1859747) (lf 3391869)) (node (node (lf 1220629) (lf 137998775877654) (lf 1220629) (lf 1220629)) (lf 1581121) (lf 1941677) (lf 7084387479601361141788)) (node (node (lf 118757524668552) (lf 1130514569895690302) (lf 118757524668552) (lf 118757524668552)) (lf 8707854109071898132676) (lf 8121032793) (lf 7527091331768779194412)) (node (node (lf 161635054829607) (lf 675621310113693716) (lf 161635054829607) (lf 161635054829607)) (lf 1777753) (lf 3178801) (lf 105565330604086))) (node (node (node (lf 145136608681988) (lf 9150666050922397696102) (lf 145136608681988) (lf 145136608681988)) (lf 1107989974220161190) (lf 61029942616135) (lf 94568200896536)) (node (node (lf 99516339626117) (lf 1130507970409906202) (lf 99516339626117) (lf 99516339626117)) (lf 5033746499) (lf 13577312605488510992464) (lf 126455380754476)) (node (node (lf 18143888187405) (lf 1130525565817438282) (lf 18143888187405) (lf 18143888187405)) (lf 1712209) (lf 210014640652382) (lf 116559775957036)) (node (node (lf 90673421238057828838834188) (lf 8191327228716233981974) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 136903762043033) (lf 3195205) (lf 7822284280641524072506))) (node (node (node (lf 94568470126724) (lf 1130514566271811592) (lf 94568470126724) (lf 94568470126724)) (lf 34638710399003) (lf 9076843046387410583718) (lf 100065759117336)) (node (node (lf 118209782161559) (lf 138003608223776) (lf 118209782161559) (lf 118209782161559)) (lf 14295801989) (lf 679987) (lf 131953610063926)) (node (node (lf 4228112411) (lf 972852292208558088) (lf 4228112411) (lf 4228112411)) (lf 14430150867) (lf 3178765) (lf 8855446056262632734764)) (node (node (lf 1958059) (lf 7969786163542802956324) (lf 1958059) (lf 1958059)) (lf 15101305037) (lf 3359067) (lf 8265060184905422045248)))) (node (node (node (node (lf 1204357) (lf 131955623329876) (lf 1204357) (lf 1204357)) (lf 12148170915) (lf 53332287299617) (lf 3391859)) (node (node (lf 1812111379) (lf 1130485979774369812) (lf 1812111379) (lf 1812111379)) (lf 4094009373) (lf 1630362445313294378) (lf 117658213859356)) (node (node (lf 2214797321) (lf 1130522265135022122) (lf 2214797321) (lf 2214797321)) (lf 13691871426) (lf 974951) (lf 1966192)) (node (node (lf 15235063971) (lf 6125012663782550487052) (lf 15235063971) (lf 15235063971)) (lf 52232641372183) (lf 3277089) (lf 9150503893848021368884))) (node (node (node (lf 11074084997) (lf 8265105231896812109908) (lf 11074084997) (lf 11074084997)) (lf 12148048020) (lf 15906660549) (lf 3506557)) (node (node (lf 86321931657363) (lf 1130500273559961622) (lf 86321931657363) (lf 86321931657363)) (lf 4362592289) (lf 925807) (lf 7822284264148849655836)) (node (node (lf 3959676955) (lf 1130531062570352702) (lf 3959676955) (lf 3959676955)) (lf 8707854107422429315212) (lf 16712122584) (lf 7084387488397454164012)) (node (node (lf 126456052375714) (lf 7969687075554907602964) (lf 126456052375714) (lf 126456052375714)) (lf 66526963769431) (lf 3326257) (lf 116560447045686))) (node (node (node (lf 1122436) (lf 138003608412254) (lf 1122436) (lf 1122436)) (lf 9076653868811560468630) (lf 65428391780391) (lf 1245208)) (node (node (lf 6641530511650192507012) (lf 1130517866014703642) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 14161584323) (lf 132507192074417) (lf 105565196386356)) (node (node (lf 121506572230797) (lf 1130534362850115672) (lf 121506572230797) (lf 121506572230797)) (lf 12396716465226540220432) (lf 3187075) (lf 136350985551916)) (node (node (lf 97318390243469) (lf 972862187813208090) (lf 97318390243469) (lf 97318390243469)) (lf 1117015867454570708) (lf 3342663) (lf 116560715481146))) (node (node (node (lf 918828892453707908) (lf 1130531058946473992) (lf 918828892453707908) (lf 918828892453707908)) (lf 11584834534455804051482) (lf 66528037642343) (lf 7896071238244798824472)) (node (node (lf 117659959230615) (lf 1130525563267301412) (lf 117659959230615) (lf 117659959230615)) (lf 1468229558850871362) (lf 2023635) (lf 116560715481146)) (node (node (lf 6375858207) (lf 5682263784414951669772) (lf 6375858207) (lf 6375858207)) (lf 14430134419) (lf 3211535) (lf 7084387492795500675124)) (node (node (lf 1450033) (lf 8781650071668893925418) (lf 1450033) (lf 1450033)) (lf 14832738461) (lf 3490139) (lf 8855392024062220468288)))) (node (node (node (node (lf 1597587) (lf 131955757547606) (lf 1597587) (lf 1597587)) (lf 12282388627) (lf 123710025179345) (lf 3375481)) (node (node (lf 12013707411) (lf 1130496974890811412) (lf 12013707411) (lf 12013707411)) (lf 4362592315) (lf 892973) (lf 7084324429206577840156)) (node (node (lf 84122774184073) (lf 1130511270421233712) (lf 84122774184073) (lf 84122774184073)) (lf 44535388921869) (lf 7986667575) (lf 117661971955796)) (node (node (lf 11611185315) (lf 747674506507845644) (lf 11611185315) (lf 11611185315)) (lf 119311441649815) (lf 3227943) (lf 8265105214304626065460))) (node (node (node (lf 13221601413) (lf 8855473099850629562452) (lf 13221601413) (lf 13221601413)) (lf 3691307031) (lf 15637979301) (lf 3408255)) (node (node (lf 117108525670547) (lf 1130517865746268182) (lf 117108525670547) (lf 117108525670547)) (lf 11806208975238779502624) (lf 909391) (lf 8486457122796149047324)) (node (node (lf 10470252690) (lf 1130534361507938372) (lf 10470252690) (lf 10470252690)) (lf 6376005711) (lf 892989) (lf 105564659515436)) (node (node (lf 11611234467) (lf 855765297221861396) (lf 11611234467) (lf 11611234467)) (lf 53332287332377) (lf 3391803) (lf 8265060179407863906358))) (node (node (node (lf 24740152582149) (lf 1130488177992351752) (lf 24740152582149) (lf 24740152582149)) (lf 4362526745) (lf 131407143526599) (lf 123155503644696)) (node (node (lf 1237015) (lf 1130534358689366042) (lf 1237015) (lf 1237015)) (lf 15235342531) (lf 1085498367919587504) (lf 123157382692916)) (node (node (lf 120956816408716) (lf 630578716770140168) (lf 120956816408716) (lf 120956816408716)) (lf 131956429430988) (lf 3318163) (lf 8486421102795223040044)) (node (node (lf 1062944631225090188) (lf 972874282441244704) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1117015867454554264) (lf 3244369) (lf 9150539925943575281722))) (node (node (node (lf 148439304486928) (lf 1130485979237498892) (lf 148439304486928) (lf 148439304486928)) (lf 1126004372998013082) (lf 16712016103) (lf 116558433779736)) (node (node (lf 13745439023113) (lf 1130511269750145062) (lf 13745439023113) (lf 13745439023113)) (lf 127008023044291) (lf 2056371) (lf 112163071557696)) (node (node (lf 53330676293657) (lf 6272559594774731063308) (lf 53330676293657) (lf 53330676293657)) (lf 12544308436063486623764) (lf 3326223) (lf 7527136372163099492404)) (node (node (lf 11216124835161333661712) (lf 8781695110963702595632) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 794719) (lf 3514795) (lf 8855401031261475225664)))) (node (node (node (node (lf 872488965) (lf 136355548954736) (lf 872488965) (lf 872488965)) (lf 3557187605) (lf 123709823844560) (lf 3506553)) (node (node (lf 14161207443) (lf 1130514567077117972) (lf 14161207443) (lf 14161207443)) (lf 11732417495893935570974) (lf 1974509) (lf 6862999529118679597084)) (node (node (lf 84122707067016) (lf 1130522265537675312) (lf 84122707067016) (lf 84122707067016)) (lf 114912724082885) (lf 16577781975) (lf 6862999537914772619308)) (node (node (lf 12148056197) (lf 7969732107153134878732) (lf 12148056197) (lf 12148056197)) (lf 9076798002144061571270) (lf 3162411) (lf 7084387493895012302902))) (node (node (node (lf 7231862348606289805445) (lf 8855446079352376918102) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617327796375) (lf 127558517031076) (lf 3539327)) (node (node (lf 117108525703317) (lf 1130493676758532122) (lf 117108525703317) (lf 117108525703317)) (lf 12953567408) (lf 62129856913457) (lf 1409068)) (node (node (lf 1286173) (lf 1130525565549002822) (lf 1286173) (lf 1286173)) (lf 7449731147) (lf 1941725) (lf 8486367059599694495788)) (node (node (lf 26941055131661) (lf 7969930269934786052116) (lf 26941055131661) (lf 26941055131661)) (lf 136903762043093) (lf 3350935) (lf 8486457137089800208438))) (node (node (node (lf 95118293049477) (lf 1130500272620437512) (lf 95118293049477) (lf 95118293049477)) (lf 8120705077) (lf 135805189808295) (lf 7527046284777389129752)) (node (node (lf 10256777044238889312274) (lf 138001460477984) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 13758931139) (lf 958547) (lf 105565330604086)) (node (node (lf 2214846487) (lf 7969660047360073564168) (lf 2214846487) (lf 2214846487)) (lf 1728595) (lf 3211529) (lf 8855392013067104190508)) (node (node (lf 1564849) (lf 999903577189629984) (lf 1564849) (lf 1564849)) (lf 190221820510234) (lf 3490133) (lf 116561118134336))) (node (node (node (lf 2214731785) (lf 1130494775330652172) (lf 2214731785) (lf 2214731785)) (lf 4094124085) (lf 7449976931) (lf 136349643374616)) (node (node (lf 48930482233367) (lf 1130522264866586662) (lf 48930482233367) (lf 48930482233367)) (lf 126458200121538) (lf 1126035161941164210) (lf 126456722931776)) (node (node (lf 87046201075363972919787536) (lf 7305577262904345001996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 121510599237829) (lf 3277079) (lf 116560312827956)) (node (node (lf 16174817457) (lf 8560262142076933308496) (lf 16174817457) (lf 16174817457)) (lf 778327) (lf 3391851) (lf 9150593972437638709312))))))
set_option maxRecDepth 524288 in
private def p19357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c44704b3b8c0616ea59cc33d00ed2cde48a823b115d2cce0c58b328b9f0e54076458782ce161a2dec5bf0b9d161e14f81310b7a17c42c34ae195c201da59ac035039a062c0d04b338a6a07240dc4b31807206240d0456b8ac215aa597ca53012a056a584c1d903b6075a449ca751612047a2dbc6290b6d041e529809514ea224c4478107114d2cb623b852c965700b40274b29839e2b9a2abc5570bb12c9e29c86190c52189a592c00f0056056c09d4b23952605f2590c291057917a631485e88aeb15d403b4b1f918e29d445845e58bca17dc31e45db8c52176a58ec0bd04552c6e1888926963307e425e84ba962f14441fc854a962b249c19f8930962714d40dc801514a52c460128046961f14d404a814b0275224e07d80f71125189631285388c6718d43198a4e8d8f13cc27581ed021207a436384af08c611d43644b0d9186121c4664a1b9436215a585c1ef05812be61a0833d15f12c2604a8a5291232c244488875028221e2448c14702862242584c893117a051443d4b0791c6057c45a4a6791b605740af88c314ea22b2475c07714ce16822cfc6210b3d21f6475887d11012c160178050953b0d0c19f833906422a244444553921628c448442a780ee15c42a98597030e2b4415384451539016e18683210626007c02d4b038c2a165a580c0f701b523ae0e181bf11d52bfe2c685618c2a158257ec8671462219257dc33f06862be647d8a3111f12bde03b8ab301c5221e1c4838f080e24022dac6350b690c86518830d110e0c8449d487d837a21f257ac02100852bce47d8451127115a62b4805c94d729ac0fa4a11918223342288a3111951836274853914221832578caed0a952bbe2808a4f15db14e4508863295d724ec562894a95d3221c562888a8c5718ac29c4ae7806a019a547ca8f15bd2ac6558859695cb05740a18ae380ee016c570c56d0c42159a56fc02b00cd2a3e29e8a8f155b14f4015802d02b115de19f8343127115662e7855780ee15642bb454f8b2a166c2a785570aba17345564add8ae201da56dc0770ada15c42a785530aba172c556caad008d2b661628ad780ee0bbc2b88ad58c2a172a569c59b0be21732568c18703492b3e48c8acd88a22b2e16382f4959303cc0264a978a6a13dc275824b152d2b1e22882ee958b0e742034ac3867e0d0c560c91b1462246255fca31127d2af64658a3111990006021800101b507de0fb80768b5300bc02745698ad2188c2d44abb956601da557caaf00ed2ae630a857c900312d44004ab7856a238255ac48711c52ace2be8ab18c2a15c2557c5731456036a0fbc57503ee16b62ab85ac955b00141774aab808629a603b8a690ab92aa61c780e2954f12dc03b4a9d8a6a06cc25a86f08d8f12d43634a9785820a92084ca97153a042429d81ef154b07940e942a78a6a01dc5368571054e154c15285970462068a54ec1e9120623a454e8a8694ff29fc2ca4aa182ca036a54eca9d0212073c49181cd1226061c04281bb15412a8e15a81f295430ad411881f3145e068a54fc6210b292a7608481df153714ec54cc1e503a9287e1898a3106460c844a08937129a0cd41628a7312a2101420384090712287a548c6210b9129ce19a816900ee15b42b8854f0aa6174c2e5834d07ea0bb2533c6230add0426474810914ce29ca084c8e901e6042408788a310e22a2e016804a94e707944898a87151609044818187046223a45398a9102f22a5e0ef892282f30ad40d181790b2a18842c54a9582f22a4e03b8a690b152a4654588e90a7a01ec03f888d10e200ac53a8067151f0554546c11700992a2e54384f709d629e2544c02b009d299e09f813914ce235a09cc53502712a1e29a82a503be0b02542c57f0c061662541c0db00862a062bd8a7f8c4215722bcc6230af129f6190830c94f7155c2cd4a7983d2092a2ffc6370c5217fa53bc59b00ee155c2ba4a758a6a29ba539c53502ba057c46b8a6f117529c60c381a294df026c09e4a6d83e629ae03b85a714d318842b64a67827e05040a188a3111a2996019806694c70d0419e8a61928228c44a44a5f94be013a304c4c90ab7156c3044a5f8a7613cc01780310881297628485491417282c2944a5b87ee104252cc0130032068252bc031009d29561ec895094a714d409e4a5181ce092a0a4c12d0291293e284854a949b12442a04a4b817a2926105822a948f1474297418f831e006a522c51b078e14ba521c5130a95290605e820d045528fe1b383c107da02fc1c14a3d841a031411545dd8c361772308c5190a59179e31a85e68a57179c31a861688f311e429545b189d217ac30d86108a2f186c2d840d98a2e0ec406c839094770fac25282e3064d28e631986350c0928de007801705d128d60c6818b04f128ce13a81e504f128c61698310945f165431085a684f314d413c4a2d85f6147c17c4a2b8c0615fa0c7c18d031e13fa514c4d503c2136a513c09906e128961f3832c86a30ccc1a84227802e0b3c16880d5044e13fa511c09301a128861f38330943f0bb41a68a1d8b9218842e94a1b90ce0f644364309859a0c2218fc2cb05f50c2618f83089433067c0cc801a942f0fbc2a04a1587ba284e29c85e7142318d43124a0f892a0c0c2464a0d86060f8a505c617141318d43194a07814604da502c36906d6006a501c3f506ca0f72294c5010a51) (ReplayFast.packedGroup 6 0x244c4868a7d1102055c0f088db057e050c48282b10d5923b6203838906220b0c518890f03c6076c03b85710c2a172c17688ed11f1243e18882c30602154c2ac8a72889f059c0b4844f15c6243c1a18577067e2dec56281e316fe2bec11d8b4511c5243e0b3816900ee15c430a85cb0afa247c0f1890b158e242456288ad080e02441c4839301ba040c487491f95c605a456d81db162205a40b380770ae218542be891f11ff23e456288ab080e02441c4839301ba040c47f491f80ee15c430a857d0ada18842d382910a6a101c1c488ed158a0e4c48f8b83037206ec25781f4970715c430a8597003206040d28b75888a0bea48fcb37123e22bc5b2c10301c123b62b886150b2e15b431085a70aba14d448c8b57037606e400a81810316068c476823104762d1c45980f301d52d5e0f982b111c12c460b380770ae218542cb85cb0ada18842ae82eb162223ec57981a5034e002c001823104760bd402188b505570e241554b1180ee15c430a85cb158d2b6e0b380770ae218542e5890b11e22c444848ac515b622b2588c2c708a223bc17a4ae382d2113c4a483051226078c481816700ee15c430a85cb158e250456288bb15b7101c048823b07122bda563c2c714e70bb4477c389080d113e0f5840702ce113c4778ac50726079c478890f115a24fe08188f784762a0a477c8ef06762e2a227c16700ee15c430a85cb089e23bc203838902ce2b140f388f1047222b2477c1e71211113e203838917160b1c176444d8726107a11cc091038b08ec57b416995c605a40e28a31127e08e4227844d125a2e7447746f188a21bc2477c95111de07a448048ef8686061c2288b54889b113c0b3844c889f01e40418b82889b2544518893f068612d456d42ab81e603ba11ccae302d225440e28a31127e0d0c48881e31202114415581e5125a059c11c42ab82d2244404081db124108e65188adb127d07160b481c500fe239a0e2cae302d225444a381c5125a079411c41c595c605a44a881c503c608e20e2cae302d225440e28239890e24420e2c16912022b8c4a8833f02ce0f6c0ed8921095e01dc2b886150b2e15b431085a7109e14d40fc8a6b055606ec0dc818103162d540d188ef089e113411c81c50c1905a65718ba314e623dc588816900f2020c0f48b6482d329cc5718ba311ee2c44531816900ee15b42b886210c2a159c2e985cb16ea07a448a8b57172e2b1c5b24b7583ba23da588c16903ba2eb40ee854514c601dc2b886150b9615b431085d30ace28c44a08923172e2534563c1bf16ea2e9247bcba315c62eac47b808100f2020c5b281df173123de5718ba314e62eac4988311059a0b0c5188a6302d201dc2b685710c4218542ae85cb158e077c5d38b9b08a22c4447b4ac795c624c45ab8ac711e92eae18882c31462298c0b48bab00ee01e4041854512992eae2a285710c2a172c531894107fe0bb25d3c931124a23e41538918972f0ffc1fb82ed069a0b0c189830e94e72e9c53981e303d2241a539cae3174e24c4531816914e607940ed8b5711ea2454228808115b524c6084893094e72de45d1830d06220c4c1618a73172d171631085c505b92e9e5d18ba703b62eac5d6c08101062e665cc8a7d12392eae5718ba306220b34531816900ee15b4310855d0a8a2ea65888936974f2b8c2a28912974b007c02e4ba387b22b8c531816912922e8c4858ba9124e07a40ef8ba717492ea61ec8ae317412e8e57183d917452e9e03f88e2974b23ec153891a974725240f28545124d2e862a28948973f08cc47d4b9d82ba239a571c53515c61bb25cdc34115ad2e66040807911052e5e1ec81691702154c03c801f06822e265c48076972b01dc2b686210ba60d3a5c9c1570d512e4644481d5171f06fc5b14ae585da01141c480f301d92b8e5718ae503da24b2572c26b03ce2442571cae515c607b45ab4ae395ca0f64096812f06822e3c1a381ed16ca249c03c801f061a0c4c5714b8f87b22b9429e853b171e0c34188831305860b34198805503da29cc5b24b8f83da249a572c26b15ca079c5bc4b8d888a2d52572c26b06820f645c6834703ce242c46d8b81061a01fc00f831315c92e361ec853d0a762e2c186831106260b0c166833100aa29cc0f38b8094e7020c5394b8b83ce242a5c4c571170f15840234b8592a20e3c45d4b83911629f44a5494d911a29f44a64b65925a24a444283d916c92e064888881121a0f6453e890a96a72d4c45c4b7f91760cfc45a4b7d87120be25bdc553067e244a55acab511d12d5e492892d14622d5a5bcc55316ef0f644884b7586260c325b9c0f700892dc607b80dc81f703ec06e4b6f859a0c425b6c54512212c3658688d696d70b0c1638b1a8d53050c3544b69890e248a2bbc57712820cec4a44b678ada01da5b2ca7d124d2d8e158826b0e5d2d860a181bf0d312d7e0c08b5496bb230c5adc18716a92af619e834115792afe55f894696b315144834b5787b2249a5aaca7703492d4e1ec88b496a317c42cd81a4969f121c4564b4d82022a0a59ec33f06862cf2307c6290c1e13a25a5c26b053d29a65348048969310242014b478046010a5a2c0fb00fe2a0a5a1c30500ed2c3e00f802110fe2c3c44a4b41804a011259fc2b103f12a0e00085f10b36068c0038003150500062b285810001298e1a28a6295632ac40d34b3d91c6)) (q (ReplayFast.packedGroup 6 0xc444658017027919a62e281e10a6a19a453a813d002e022c04a81db121e101c1c48941129a121c47d8939116a227c0c3823b01ee247c06f494d94ea242c456816b01b5250645d8913120625040b5823b030e24ec48fc57f0c0616645ba81a8921f076c02d87d1117e253406dc535027a02540458a75067e121c4788897115a03dc11d80db0afe180c2b9807700fe236a45fc05b0fa214d409e8095011629d44a8893b14c615fc3018573142a01da334c1db129d17160f0805b121e101c1c4866906020c341888313002e0b0c1668a531192235c508802506860bd42e285c88cd3243c2038389080a0bac0f084f709d613d445f8a75049e199e1d183c5020e14d4333829d0cd122fe175857700b6235c46088cd129e11441638b3305ea22fc2e6818316a1243e0f0805b123e0c4400b8a53121d247e0f082eb0aee247c0ed893d143a121c2a28946943b14d409e808b14ea016c3e888bb170a240c11d8af7142b01fc474494f80b62c324a6c545157d2516451894380422dca49ecb6d122524ee45d88a31266240a49bc8b5113e008407b8aaa926b05ac45d8b4f116924ce11d8b009257244c22888f0923f016c487c8d711ff151446948f7871e2dc2426c2ed0fb72a442ae47d182d605bc45c8a7511a51bce56189228de306e40dd8a6a8ba701dc2b886150b2e15b431085a714e22e3414c8b188b8f079c483455f82ce057446f455392420e3c457444f890a1204306444d956201da0b4c0770ada18842ae804700062d5202dc05b02d201fc04088df03be23720b4c16903d2113a0b4c44d0abe05a4202840707e6171c22785d30aa6105c3788ac5152d1bc627584f511c2246449e83a302222adc1608a8701ce19322a9c8fd123a24ec2a98a3102ca250c19f82a703ca24322e9c1df089d171e02d844f03da24c2227c05b0abe24945188927060a171a226c05b089a07ac498833903d2171a226c3470abe05a4202840700b614f42e989310672171c0ef844d089d04be09786f2889f0d1c29d84d909e613ac22789188d5301dc55980dc8ba7016c2af81ed124a171c5188333124d171e2af8169080e016c4928ac5072622c44958165020629a22afc169080e0e24202805b0abe171c0f5893103d20d0c3e288df02ba044403b856d0ae2188430a855d0b96011400282ec8b8f0bac02d816909e613ac29a85d3126211ac1a185c70b9618542b8807702ba04bc37888d88ba71aa42af85d30676016c094853d0a7607b40f38929122a249c4838a7d110a07540ab8b6111bd1f1649484171255174e0b484070712174c38dc0770ada15c431086150aba172c1768005008d174e09785350dd9157e3548169080a1024203838900b60cd42af81eb126207a448a84c106a6175c30a85cb096a0bca2afc169080a1024203838900b6174c49884b50abd174e19a81ed03ce241c47a81870ba62dac17645d38b92173431085f10ba6166c1a981a5097a111425d46a983ba016c0b481e112620d0c2e385cb0c2a15c403b815d03be237a2e3c34305d6101c1c485c705860b1c1888af305e5171e1a18a728abf0d0c25782f3143a0d4a227c4c108d60d4625a871a869b121c49842dd8a6a12bc3ed405b80b60b2603f8079010621ec04088dd05920b7453e88e485bb078455a42c983b6236a02dc2c900b60c441668a3112660b0c1868313004a011c095c55f0c46171c16e405b80b605a4164844f04d60d0c19a812b03d60c441668405061a09ac0d882910a7614d40f0834d14fa0d540ea82bf06a21f4439881f10f850d4629e812902ae14d444186a911b90d3647e8935004a011c2ae83218c4216542b4412b861a04a429e8535143e25345c988e880b705a416484050812101c1c48311059a0b0c18683131462113c0b380770ada15c431086150ace174c2e5857d05da24cc012805b11fe077448c834d064206fc02e405b859205a418882cd1462101418683130586101c1c4844f02ce01dc2b686210ba615c430a85cb05da24cc012856f0c4615442b38409030e0034095834d00b50b260b381690592101c202838908120d443e28939158a0e4c45a89450122040c06e857b0c42162c42688e302fe0ac40ee891a909b22d447b88fa8f8b0c141644351880a10240b382eb06760cd42bb8943082e238c4a281e10222246c158804915fe05fa164c44f02ce05a403b85710c2a15f41648351090e24e456288b5080e02441c4839301ba040c4a243518592059c03b85710c2a15f40b4840707121f140f588ff06a208e449c8ac511691f1620383891282120c1c9809101ba040c4a7435182d2101420484070712113c0b380770ae218542cb857d0ada18842e9826b05220fcc29a88ff030e0c0c11c848303c22e3425d84bd06a2154c1aa82bf0f8a0a64538455395d622da241c941158a22ea11cc16704710b26227816700ee15c430a85cb0ade188c135816907e6154c243884d080e0e2417685a10b06002400582c9026206d41478483142923b65798b5a8aa723b42a981eb129123b6227816700ee15c430a85970aa623ec2b4c23314e1154e0b380770ae218542e58ac702d1113e0b381690a6a113c1808a31061a0c441898019059a23b42a981e70372076c0dd890f14c224644998339004a0c842b48b56921f0d0c19a8937129a2ea4012856b00b9154e1808291025214f42a98343066a) (ReplayFast.packedGroup 6 0x2c3427b84eb00b6093c000885d120e242c47888ad122608ec19f854f05d62de420383890472036c46d454f9226212c27984eb0a6a2424235892b0f46113e134826707b6150c22742c9924e0f6449642a78002286a02dc05b03c2297c00088670303121c43840f780022164043886880b7242c0f08913067e000442e88db00b601dc06dc07b1512220202dc913067e15c430a85cb00b62b14203890907120b1c49582f480b7244c5ac8910800300040f4853501ee0604000805b01b6079446140db80b6230407b8a3111960c0406d807500e200042a981091422153c56840f7800207942a88a750002154c08480db14ce121c58340db80020b240f482a70a6a060415380f71462000402d88c11196036c084834308a207945ae42a7800207a400082a703be223a153c2a70002154c25b81088aa707b400042a781ee00042a881e503da154c08480770ada18842ae8669090e0a9c47d4551800207940f6894e81ef077c000c05b0a6a0004463813d002e03dc58d4107920e121c0f5893081ef016c0008b1f01ee057c46f40f78b8a000402d8b1f118e14d409e8095113603dc4478af50aba18842bd856d011601dc06e833d0712101c49640018b8a016c000810703d615440b0891f14ea22f22a8ca3100b614d448785350aa206042b3457789820d3a2b3c05b118a229446b8081068601dc2b886150b960c4416182ed07120e3c20388d28aa3016c53a88c511ae02041a180770ada15c431086150aba172c188801705860b34464802515c9041e0008a3100b6041c03880750fa2101c188891f07120b0c1668a751192232c012884d008d041e2e2800114620c0402d8535020e2b0446588f9010229d409e80951139041e2e280010a6a041c0c0c13d002e0c42083c0db0602016c46b88c5118228441a1808102d1036e518805b03ce0c4400b82cd14a6232446288cb1182230c0128081008e1574310856d0b2a01dc5688335088a112c46784bb099a2352000c00101b6078c4a78a75126a000406d81e3129e14d409e80950116005c2e2888f14ea041c0c08a61127222d444f80f7154e15c430a857d0aa1060600080db03c6253c29a813d012a022c00b85c5111e29d40838b4303c6199c2b886150afa06042438909112e03dc2a8cb7d01b906062b686210aba251206dc107000217140c08a75123e17140008107030214d409e8095111e29d450a80010b8a041c0c080db060a2c4c29a813d012a022c4478a7500ee15b42b886210c2a15742be893b0aa2159c58788ab16e622522b3c0770ae218542cb856d0c42169c2b381bb03ea12b45aa81a70606000c0c1823b00ba22a40e688768aa322bc44c893311e5036e29a813d012a022c00b8a7501b625020c0c05b11ae253c46288cd1196230419f818102d61f4456288a48303020402d853500ee15c430a85970aa2229411d844d034612b40c086f08aa3016c56288fe820f00042e2855103c6253c53a888f126a253c29a813d012a29d417585770b9224dc29a813d011629d433380770ae218542be84070712041c06e45c9929e14d409e8095011629d417585770b9201dc2b886150afa199c4438487170a2dc44514887912e23dc4884667969e22ea2e4c8b5113e251c07b838f0d51154e48d8b691209154600085c50b9229d448f85c50002172427b84eb14ea093c17584f50aa2101c33384048aa300042e285c914ea223c29a813d01160254175857700ee15c430a857d110e00042e285c914ea14d409e808b111e0bac2bb85510aa62c4c0dd8a1d095e29aa2a9cb37115e154c57b45518b92223c17585770aa224f447688be8b930bac2bb805b11ae23042e4845100b6231404085d384661132088c54f034900060f581110b8a174c53a891f0b8a04442e98a75111e14d409e8095011600042038389116622ac44a88fb01ee03742bf88b98c0615cc5a148b38b8a04442e98a75111e14d409e8095002e22cc17d889c9167000420383890b8a04442e98a75111e14d409e809503ce022c22288d115a2061c2cd8b8d0be2160418288b5114308ec07140018b8a04442e98a75111e14d409e809500022c3c4558895120203dc57c8aaa8003171408885d314ea223c29a813d012a079c00b88d1113a0bec4a68187088a2e34568833d0b3622e445085f1047603dc000489d9166250c44e48d1912e250c45645d380b6231446588c10102174c203839d07262294468816b127d174e02d81e71186061c46280810fa2234c55e85d2822307ac0888a75123e17144478535027a02540f38551142b23ec4a6c8b5113e250e11d80f71505247e0b58161114d223e03f808111b91546163833b0a6a04f404a808b14ea01dc2b6856f0ae2188431186150aba15442be85970cd2223c443c8ab112a221c5b8488f8a6a04f404a808b14ea061c0068021111e08ec53846698a6a04f404a8a750cd1044602d88cd03d604422e4c16111790446163833b0b8a016c462808109ee13ac460891f080e04444688395114a093c15f88bd04760ac43d34111880e0e2402d82ed0b9218842ae8049022222f248fc05b1182079c4618187067602043e8807716aa15b42b884450c42185425d85a70b2e12f40fc8299034519a644b89431159171602d853503c217144638931027a005c3348487163519a62e281db120d17160ee805b0a6a17143348a31121f))) (q (q (ReplayFast.packedGroup 6 0x442842238002215a0fbc00110c105f6000886e82f712942a041078952074a06ec085056207ca06dc01705f501de0408b4c805b059c5a58a710b2e18542dc400d801a036c03b802d001901de27b84eb14ea092415d800110c2217c42a82ad00ed036e006807b005b013c016853d0a6a2c9203dc00110ce0784438848703b6217203bc2350dbd00ce0de86bc801b00cc00681e303d62c3202dc2230db500ce00681e30066041c493403380660afc00681e30002016c43388e31512036a02dc00d00660afc02d807b00ee0372098c0e50149037615f81e3120a244c46d82b11512236c425853d0a6a055c098888080f707ac006407784d6013c29e853b0a6a00b40158aad0062224419783030d55016e0f180010a6a217442f885904d6150a019c1dd001b00cc46088cd001a231c4628535117a0584158808500b62c3446b833f00ee15b431085a714da2cfc0dd84ad16be06e202dc8c711820c14042816100f612f402d407b810a058415881f700f6079c461407b8002215c0df8a8910f1016e25d81e7088a2d72026c031009900ce019800d122a249c46f815d010a016c4988b1500ee15b4310858b0b4e0b2415a81f9097a1304494835d08121f14089817e80b7245446f808502ba23d415a83d9125a01ec02d80770676249406e81870b8d0376494817d097a037202dc0850ada18842d381f900b6171a03dc91511be0214133856d0ae2188430a85a70b9601ec0fc40dd810a05740008861080a101c56284090f8a0e24458809101fe03742bd86210b16169c0bd81f5027e050c0dd8adf110905f61a3815d09760d7422287c5080e2b140d283891162166c04880ff0be2160406e405b8ae218542cb805a80f70ccc25e84c5097624bc2228453080e24941c48aca80b712f425d844515a101561ed860c8067003401981670002016c433891b1292238c15880851742251c03d8055080a0a9c2c786030ae62a7403b407b9236238c04288890286101425b84091645016e00682bf006601ec0be826904720ab4474884911b213dc2758535060e2b1412788a704760f6c242848100b61e7a183c8e91092236427984eb0a6a11ac4708451089e1f2a11cc16700020ac404282391206216c57d840515260a9a11cc0850562059c183833f00ee15b4310858b04720a9c202423982ce021419f80770ae218542e58001080e0e2411c8855158a2b344324307810a0ac40b3800110e210142038389054e16342c786150c0615f42b980770676120c04888a0854f10240158ac902fd09a61f98167080a101c204838904d223644748b3d10f601f403b82390ae2229c30a8ac50b962b34470426982ce0ac404282a710fe050c13442a782ce09a40a1888d067e08e403b88770ae22ba430a82c708a2172c17a417d801a00cc0be8a89054d05f615f853d02ae05f41ec88e682fb14d41588a5507b2213c44581318286113c353407b8002217c47988dd0de6248c1ec89211512059c441807b00ee15c430a85cb080e0e2411c88af158a2b3a019c1e7001a13dc27585350066246c485826b048e0aec5cf82ad0f3d036e485891b0a7614d45c84033801a059c00080db10b623cc46c82b1010a0c141ec8077120215b420286210812162c0be817f0282050c079889510fe00cc02640db801a0afc06d8131080a101c2048307062e09ac1a68a89000214d442c854385621f0a1a6c00d01b604c415f831704d6237415785350f850c5e2028409057e14d448288db056202143e18167025a09a2183c38902ce14f429d81d502ae0c1c1358187062e0d3443d81bf00fa06d418288ea869b0d34135853d02ae14d4158808516c61a9c0df887d060a22440178239151a21da1a6c0010a6a21645c78850862f09ac29a88dd1106050c15786a6860f059c482888111b6050c03e82b104d305f445c858e830315cc03b4131801a0afc0b3818104d204c41ec88e70562021418280770ae6180c2dd830684d301541a38b80830314ec29a81d516ee04c41ec88e7171e222a098c3d91241036e098800d030214f406d802b07b209a4480430784662d2a098c00d030214f406d802b026209a62028407083e0f14026413182ce2ddc135818704d215bc31185830b4206d40dd8adf151e04fc098809116a509a6133891d11ca252c0428b3884cf0ccc03b8089010e237206dc00d057e14f427b84eb0a760cb40ab8267080a101c20f8395049e036a133c26904d60f6413342698a7a106c482888111b624444868317056210343f3418182ce000442d886910ba217c044833300ee15cc30185bb02ce000429e8859054e0ac420284071696107c11d839510a9036e29e853b0a6a0cb40ab826904d6036c183823b11fa23640c0887e860f14d445388b7030221da134c90d11b623c444088ad062e050c11d86a484cf14d444588e7129606060a183170d55036e29a83030f410176000818110b900360ed800c80b709a413385430c19015e570805c801b00340f08b0d02ce249c1a68906801b016c0f08b0d01b6154400688fb116a25240c380910476151425a89470352101c2cd83890be21604071400d801a08cc2a7400d84d60c141ec8667090e0c1c048890312a2061c20383890472038c2bf857d0c0618542aa85a30b0a00340da8131003a015c0dd813f00ce22322a8c34d124d153e11a88aa830300040c040db83c2) (ReplayFast.packedGroup 6 0x1e4e23b86108f23143c25985468e031e4c46787908dcf1c0412886e686a312bc1a84949895e12d441b4935926a20441d7880a928f0d8c463452b86c6231c1da852b0af525161b784fe9287097c40e483d87fe20f24a0c089172924fe268843a88ff11fc2a3493d85ca24ee0ce84409273140428187949263159c30c857a8edf123424986668d4324c43b782830d4124de0558175136a0ab44db4935876a0ea440c493384fe0a3414286a692630a2413e869e925f0ed43c4488181122202451c3c1114524b60428aa282930a0c0a448cf895e233a43cc49310f105961f7816492570a64521492988a20442493c4e507c524961098246924714442a34921831206ba48ac2371229247e0d38a7f0085246e27e824a91eb083413a40dd837a0372088c8f5022124560c181a29207061c0d448e980720352453c903114e273a07cc8e912c603e44af410d87ca0e0a082c8e9020a04344ac49138a42108c230446f8e2211bc386491192221dd4130866a9223097c1318662921f13fc168842b003524362848a0b0a8d114e22982fa921700dc033490988a206921bac36306e9241e0c18b54920b105c20048eb91d606d2481c1470282264a480c43b11ff13e41c245a58476169244bc4b30532225a451c523114523f6211843c91f713e427683a288d311f4211844088cb11a4276846491f314242a3416589520194198409182ca024247bc8f712ba254c0a1895a91ef23dc4ab814512c923de0a3814112a923d600580030c3504ae24f843a808b0094095804491e30d841ba48ed820a2582474c10f021604044d345bb8b7618f2473c51d0a592396253819b10ab215411448e3894e110a470c42308cd18560b0861491bf060c0d248db970e175a46cc2cd0615235e0b082af152923560b580e28bdb15f42f648d386ce234629184fe88370fa420d48cf89260fdc46684e509c612242ff8546919b0fdc2498879118d15ee2848528863b0a3c24e80590aaa15ec18e48cb8a460e7a464c211017208b2463c3f707b9230e254806503a9230601b806e917f0f2c29748bd8a06082414e826c8b7f0d242df488f911e104a45dca090a9122e627d8228916f0f941de87c4916b26c40a18972916706cc24545e186c60dda2cac5950bc122c623d8530915b18242aa48ab95da1522136c28104d915ae1fb83de803f007c022856b174919a6334862a9153214c1ba48a7828a2672452c03700d5228e073836707020c7c1d148a1892e12d42b38637112d09b624b81b304d9227e167836705d1227619f8acc81230244354489b839601aa44cc2710269225e28785488c6718cc30b461d8992156c30e4103930a040c4b648958072034a447c5890ad92236050813c911700f400d48898852221e29084fe910b110425284a700dd220e1a1844705dd220626081f890ff0e4c17e487d82be2aec070487b89160a440d8827290f3161431e85ed0afa12bc24484e10a8d21de150821304e521361f7884c90e318dc210860e85670acc435486f9412151a436c3cd0a65219e1b0886690d70ea41fc8b17082621a62c4863c90cf0ea458b83770bba18e2432c3e50a81218e1f283808c5f14743174861895e152242fc2d305f52176253854090b70b040ef82bc90b3127c26d4857806e0c8c16682e890ab13ec22048538b0615b2428c3610bb60dd2246c4930919213e0cd822c909b01940ad484b8a460e92424c20b0f411f9e29182488fb715542be848e8fa313e421e843b007a0b3c17447c586ce0e0a3d1c2e308811e8629180e704911e7e29a8540891b12bc24646f38be61042378c52301ce0f041d046ab884e006a1f0c3f707c11a962f586698bba0dda2e8c4270ba1199e2b986248c6b127c2a0463184020b02317c47b0a5918b659385288c5308341394627801e0682311c03700d118861868311059a288230dc2ef0fb6011a30ac2b1053d184e01280818102011a306c3e902b5182e04d81348c0712a419745d1884a006a22dc5d114e1115e22b845b09fd18061f6854085af0b5c16a84fe8bfb16f417645fb85a20ba22fcc367070117de10582288beb0fbc0bd45f1846e29c22f7c1510a81178e2508a168bbf0b1417645b5807a0ba2136c5b504d9176616582f88ba32b4c17945cb873a0be2268c4d10a8116d62da86248b930b2c17f45c78712111417f45c5858a0bba2e1c32500d50b4616882cf09fd15460218a810aa1170657685468b7f15b42ddc589082116e65818a70849b03b42918246848b0914278824c8b672b4c1774179810a05e2113c03b044d169e29a8a3281f7057c07d45a582be2d12112c50504490de6281837886ef140c1bb43758a060dd22d1c61b0bc5159e31485668b4318542fc459b8c422d9a2cbc5c30b8116562e185b28b1f170c2d245898bee17d22c2c5f70bdd160e2fb85de8aff17dc2c4457d8c1618022bdc60b0ba115ce31a85fc8ae316fc2ec456f8be217ea29cc6310a7115b631785388acf189c29c45558c5a14e2274c61309d1154e1358167053d15460488aa084eb14d413a427b8a6a09ea13bc53504ed09ce29a82728003000457e44798a3211e22a7c2d305f1150e0008870890700044364481800221aa227c00110d10f6e0008866869b000443243178002218a183c00110bd0b26000885c854f000442d426980022162133c00110a9093e00088528473)) (q (ReplayFast.packedGroup 6 0x183c4fe837b0432137428c84bb095e2802217c3ed017e0f2c1c184ef117d0f8e24580d901920b8c50985a3091228fc1f685350a8210bc53f83e289130f7433284888d030d243be46718f121c843ba8501093a0a1c32f46658f120ebc3c046638e460a1c3bb457d8e420a1c3ba40c98192122e10680cb0455032606484df09160fb454e85350c6a03641ee857d0c1f198c1d887808b771a043c3457d81b20fb40648a9d0a6a18d426f83dd09131e1c3be84890f01032606c83ed0afa0d9c51f83850196284c26f85a301920f8e3c186810c1e1992064ca7f07da0d9c1c280c907c515f61f685bb017e19c42be460f84b61db22bec5bb017e0fb4307857c8d03123c36943dd8f2e1e343cc830307b919c627e857c8cbf0c0c1f0460f8c1e04a42d3460f8b760d7c06c8a130196137c30786d90da60c0c466460f8f2e1e343cc860f06060ffc43c460f941a1e322ddc3ed070e0f5406c8a3d0da1168e3c783030f3915f61ea838087770eec1d786788433086400d81330b4d086e33d83b31025086610c821b00351536213819089130d241818488865f0c4419744e185c6236226ec5350432109c27f448f8606233a245c3ed151912261fa86f31405036624480d884ef125424b84930eb1036606c827714260b8c282848b0516123c3a6448b87ee155431283e10afa28242f3830309160b8c40340d981b212261f684910f3d05ee24a84970eb503662448277118e14141f683f714261374142828b02f61d3425788cf06061d6c39c8a9d143e1d4c393851106ca081c2a386370c72183c2d1842101b21d5c32f8519117d05ee1f6817a89bb284c1fb85050aaa18942b6857d1412179c2c484dd07c213a418185bb091712bc2a3854d09c2138c148848b07be06c452145bb905a1e4c41544e588ee14c226ec3ed094a28ec197834708220e9c1c0838709fa052c2d3448987da14d452682771426137c244448d87f20ebc2dd88f889130fb4244828505161234247848905161d641818763139e1cb2247c8cf06061d12246c7390606123a244c3f70a0a189450488f907c212bc1818714886702fc0ad43e387da13e42138425129e0e1213bc4dd091a0b8c1f18a130e5614141f68433095e1554312857d1412179c13b882909120b9c17083bf87da14d41b383bf0f8a02dc355851b0036086427f443385c61cac2828535104e211418185410aaa10cc2be895f0c22210a246c3e314260fb426f84e505161d9c3b48755153a0c0c24644e58e5614141f68671095e1554312857d1412179c13b8829153a122641283ff124509de2578303141e2a4c24481b10522139413b8129141919c6413884506062a74312883f0bce249a330ca1508750f8e509872b0cc20b8c17383e309bb0a2c3a543e38e56141412a82610ce2137434083030ede155431282130afa28242f383e28d030fb43db868110ee0a8405f815b11360ae226ec8270f820c0c4ac8877025206c426e476f86061dbc2aa8625036215f45048a9504e51cae24984970ecd19861f687f3050a0a2c39e825504c21cac54786608fe7284c338825515221b8a338c50504c2097c33887fd147e12bc31287f314120ffc47c4a9d86ce0efc1c04a97941213a2539c1ab14d30be42334a1387da29a2463c4df06191d8e1fb88cf0eb2284c3b5472d84aa1cb2247c8cf0a0a14d43a08541050a12441f0c6250bce15542be83f707c2231c09484e509c6123c57881b114e512363b183dd86ca0ffc43c83dc87c71f04257848d152612240d8829109ca09dc09483e2952b0a44549492786ca249a4dac21313692a361e58a8c952712bc24484e10a91273e29089ce82f714d40bd4a9185420af2437c6250a1e12cc1fc886e89bf129426f4a8f90ee0a8405f81e3070a13bc4924a8d817e0e1a53fc53514fd2a1e0ee84d695070fdc27449b5936a09ca540c28505161d0a215c521085613fa420c3ff07ee210253fc21311a518b6280862c94e70a4413b4a6d893e108c23a843a94d3127c3cf4a678a3e13fa531c521121d298629a82130a3a13fa52fc1ff0575295624b85fe942712542ffc95f0bfe13a2454c509128e0fdc1da852b0b0a17a4236863d0be613562a384d508211a9631e84e9896a143c2a3447f86c622a210fc3630a12140c4a383f70d4a08842c2821f0c7a11fc27442218a06251c1108a1294a70d541864a43825209da519c47b1451287e1098877054214740f18246943b0fe42a34a1b888610f417286aa8f7b09543de4a1589f6169a508c5210495282e1e3851b0a6122c628d88b09153140c45449cf90ee0a844da49b783fe0b024dac1e3124913561a384ab09a9269e3a8875d092a2592037c03500dd267612a87b48e530954394499389e214b24b2c5550afa257a4b0c2550e4d257e21084b50911257624b84950e45256e142828b0e75256610982a104e9255e01a80689197097c37c484b9096232c07383d692ab0b3400d4951884611d421e485390a60de2447c3f9111d253e05b801a924f0ffc1ee47c38f861dc413e87748f870a1413f87c28de717a437947db802e004c069479d8f3a233c3cd45ed8a260a642a444df87de1e7a26ec7db09ba137c24785ed07c51f6e31287db0bce249a4a6c4eb0a8108861b183b5128e08842f5481b876a206a4a5c09b026d16c621085b08443177411083768d4b251c1b183b50d49) (ReplayFast.packedGroup 6 0x12042a0463d87ee18f21dbc3b71021133e24f84cf03fa074a341c4b50ff51806464822d041e006a267c1cb006e0194267849f03ca00342b5835909b117ae25a87a886f70dec36b44cf893e079c0e984cf087a13cc212860105d117962f585e48d03148c1b7821709fd19ce1fb86e28ce30fb4502801b016e0e0a331c6f504bf097c36843e38cb60f8c12f87108cc3039c122465f817a08ba32ec4fd048d196e3f187df076a1f82324c2ad055e275a31ec3ff105d18e61fb83ff0d05189631282ad056a277a312c9f3055e276230ec03b05d2034c10582d08c231c0c37482570cb5181e13182590c91181614c82970f4902661fb87fe812f025c04c84fe8bff097c37a45ed827a054a237c46f0e1d14ae1fb86d686f7250c37e432f8f9214ac3e34105820a0dec36d4105820a0cba2f2c5e50fe117ae2f583ab0bd60ee433745eb8fd60ecc33643ad902219fc1d688188bcf188451245e58ff20eb433945bb8e8e0ee432e45b18e920ecc32e45878a3e118a2c2c0550ad70fa42a0454789e214ba29bc52108c514c6257861d0af510be21786248a3714441c8854689932c2c26444e9879a14ba047c08f0b0d10ae215801a872317941c844df8a3e243a1efc4e707bd13762918a5089ab1284198448f830e23aa244c089098229aa1bac8bb0c09087e05f83cb0705081e10f843a829b219c3b2412986da2862064c5f30c6e0dd2030c36d09fd0156030814d00aa1c2c06481290e0d053626f806100aa207410685350b4e081c24f8541029a08aa103c809091e207a094c3f706c608341da82070bd618e42b58a4f02520a4447a42078bba081a21ac83908ea20ea1e8c2af15e1081e1e8837680c30184103847b09be10d42dd878288f31e2c1818700886b14d410682290456169c21a814d0a8110be2f383de87c3031c0cf822c87a3029c1154219878e14c2103c0610192137c10387830efa25741fb83030bfe18443c24207948202a629685330a360f42030c219040e032410e805500c21c2c145853701520fdc18185ff0c221d72054c28b06060d8c247874d093e251c14585eb0b0a17a42ee863d0be602a43a483a906e902a6145851b148a14c41d38377015219721bac51107f2135210cc21d00aa018433085050192087402a84df040e125431285e71412018438581290c220862103c0c9043a0154030870b0c22137c10381290cc1081e473850507c20dd41458751040e1c9a1f0c5050d561b3c24b82078ad60d8c28982070b621d5a1bac5050911018602a80610e1611ec26f847706ea0a2c36083030ec50dd626f847b08ee09dc50f85050ace18dc1ba85050cbd0dd61ba87ad07ee198a1baca831055018638580550192018429b828b050a256c1fb84df0e720c0c4a388cf0bfe17ac3a0873f0bba11e453683a705b60dd2030c42f0c0e19c438580610a0a137413b85670c6e0f841fb830309d21fa449587b889bb0324340812904ee12262b685850ace18dc10cc3e107ee15ac18184e910410186338842f0e16018406484dd0252122428285670ada18dc2c283f70ad613a44a487bf0bda1fb2030c6710e16015406482130b4e04a424482130b4e04a4030850507ee15b42c2821907be0d7c5304671885e0154308853500aa18d41f7870b019218bc33885050d561b3c24a849707ee0d8c10385130e721d5c438892a8ce314142b3856d0ce218dc2c281290a0a0f842b583f706061f9449587b48c0f184402a442f885e15ce14582850e6d10be02a847b09be11b4385842f0a0a09dc2b386070dce12bc26383490fba15cc3a2442f8192137c02a847708f611b43858505042610bc0948680885f09dc2b685850ad610bc4d383030ea112262448493092e15ac1fb876b0b0a1a922b9c1f1095e1322217c6250ae6159c303842f129220dc3f686cd83e21322340c2130b4d19c623d86619326169a26ec4a50cc20b9426e4663895e144c2a3443f884610fa242c49f12a110be45084b5084221ea110c49f0885015602a878900aa137c36b82210da60c0c4678787093e22a2110c0550d01087e01e81a080ab087c26f80c90cc610bc02a828b0e9e121429b8220890b0a2c4b040558d9a05ec2828625141215b42c2856b0ce214143dd83e10a260fdc1038055090a151a366c6cd04aa1b3e24a84970e4d1b3612a87ad04430c0c110442f885e2072331c6630d561b3414587290ec11b3628286cd0cbe208a366c5050cbe2672355c495092e1d42331c7bd1069087e064821f09be1a0433187828ce30c0c4a3466392721aac54886710cc51aae4ae82130d551a06064877e843f137c10f8a9101921a040bd850504262a0440e86ab8b4e15b42c281290ad51a060bd8505106a1d84411828b0cbd087e548821e8ccb004400c82e88b47108c443421f89be168c12f86fd043e1bda2b5c3630ad5183e24a84970ea9086621384250431087e181821e8b47032446544dd942a129421d843d05be28d410c448b85be11021dbc3b70cfd122624984970ebd0cbe36682590d9d01861f784a500260184172832e876f0edc40e442f84aa1b8a1f1c783125e1dfa1eec911077f1e2433f825d0fc50dee37482510e05041612f82550dbd03e608280f881b324d4406881d0756204a064c48b01920f8c17082e7077e0324171853507da0f8c31a835705ce0b8406c840307ba1e1c1fb8681085e)))) (q (q (q (ReplayFast.packedGroup 6 0x127c4a88a6d007a108c23a82e9059601540a6822b163a0704053864b0cae194c1dd829710ce1952028c029136e03d4082820714da055402882df00aa0f8c1084051936e00a407a8105040e196c24f895114da00f423a8a370fa21344525820b14c60f5c0288480829b13c425c8460820b127c4a88a6d007a108c23a8105034214840d584b908c503d60aa89b7005209e4103832f07c2082407a80bd07ae18441918a4881eb0cbc0bd8029136e09e4103805507c208240aa842107ae184410585f714920f8c0538a8b084a120407a814d0e320a1c281862b0bba0ddc3e984e7052e09b2210c27902aa127c25e42098412292c1db43e1865e26dc0148279040e1fc43a1850300aa1f3424b84210502199a1edc19f099d0cbe26f82630a0200a413c820700aa0f6c52586590c8e0cbc3254207893e15ac27b83e1045608a458e8051016a066411c8207001a294c186895514410c8e545848107c6109416f832287c717dc0cc820b07c20f8a26fc9b70de9134602a821184221afa25ecb1d09ee1502210c8030e861f3425a8421116510260d0818909b90f8e373815a8777147c24f895114da00f423a82e90fa20dee17b8405073d0dce1058888840f077c10383068647127c49f8330854b0d9c26f424d860e081c11c421d893e055406582a5043a0932152c38509f208741c2844106d62862126c2e7099e1b3a10ec2e106d20e120e1c0bb007d053639a87610ed21d0c14b814c83832c741eb40bd817a056a0dfc1bf13d6268c0e089e6837f06fc0de81c3134106fe4cf81bf13c9084637c86eb117a1b7a104c4d10e2105561f783e907da26dc014849f049a087413c820902aa1b8c21682a504220eda152c3ed07d2196c06c853d09a2096e10580f482ab1c4412683ef07d2127c0aa846d0dc5055612683ef07d2127c12d8279043a0fa40aa82630ce6292c1dd82970c9505561f483ef049a08744db857b0c3e1624152815512190a9624f84ab0d0613641a38a5a84b711d4371415587ee05543e4424d936e00a410e81df04f2084412d8a49016a0774126425b8c22181c3d3825b0cd505563078154841326dc10e8279093e254432f85f70c220f6c1044279936e097a10ec3e900a9081e0f286c7037e0b220c5c18b0371063627d818d040d084658e80bd042217b200ac0150c4d08362a08b2f02ad053e1db814f0e150556280893105021d2a0a7c3b50e0d00a64db802882970c4403d408d86220032014c32300520fb404680cb070a02b627e822a811b00a4191849f015a023402f81050296110421284270e51052e109805f07da2cd40cb8279029604ce5028384825303b412540ad80520f7405f802907da0c8c1c2836b027a0552014c49f005214d4056820d0bde08aa07ac2a50de604a2056c0290a6a127c2b5832314da023402f80ad08da04141f1821301ea110404c84ed084a109c0f1892504960a4400d80e50dea0eec1df40f5820a084c1f1837b08da073413982910e22142436b40ad80be127c21d844309f6109421381cd04f204cc00d409984f2053c3cf408d8a6a127c2c24029864629b4544849f097a1cac04c83e90d7608742b584f309ee11041f081990bd606e422782c9005202d40a580bd0446107c20d826901ee0f4c43f85cf07120d34133833501fa0242014c317049e00a424083730f9e06cc3a34029862e093c014844f07d2102409f841b04d203dc0aa887f14ea0d341338335011a03d41a980ad0af2175235dc0990646127c35d844109e615aa35dc49f064602641f4872b006a06842f5801900d60c4419346058a0a24e22f5c35500d5026604c8323093e097c42a8035099d178e07384dd0b7707a43f3429d87ae1202047c26b011d082637585010f4e0a74104826d0d790f6e28082590d761b74372832f850e178a126ca4b04160932152c20b11a1026600c872b0026127c19184250882068421d8a6d151206e404c80d90cb60db4035832f054a292c10585230b760edc27f8263059206cc325432f8cb60f6c268832f0c21134612c872687b703645448a4b0416292429183b7029613fc13182c903ee088c135864a8133006400981a1151201ac04c83db05490eee1318a5d096a196204cc019002611b403581a10c0a026426883bb0e8513462bd861714121c8c4868a4f0db217aa197cb1d09ee285a04cc01908da0fbc20281b91512292c52483d702961204268832706020264197872313f227b413589d08c0b11b4544872d0ce618140fb8a168ce715ec12c86170dca19cc54b472d95120f6e52583d70902285a126c24d048902663a1809914aa200a02ec05d07b51cae19188e504bf1bd412f87108e530fb400d80b702660552393c7af0f620ed43d9472387ee1bf2267ca19041e133a38ac5210e031b6c27f43bb8fe21eac45e87cc84370eec10d46d78a52185c50483f70a95178e14b88a0899f02d411543239512133c01b86d700d60c8c03d85e28de7148c4a246e9917210f2373c0b500351b5e26786d706462292107c20f0422006a367c2e10d9d1b5e267849f0dae0fbc37385c309b11b6e10a86da8dcf1b4c2a046d7899e22922e1c0370b8516ee2dd83b6899f133c270c4e110ad133e26781cf086e019424f86d7093e1b8e1ac84da8db7085c00d46d985320a7437546d78ad6135c369c1ed0019133e03288d9099d1b3e06586008d4b) (ReplayFast.packedGroup 6 0xce52b81ef0b5225cc1048971056a00cc4c583bf03d20ae437a403392e20ad40f7897303da079c15c897703a200ca104c72d05a60b2c4be87350652082438247358e6a25b41ce86328e6b1cb439a80130096035c090473587262412396c2fb0e5a25d422a8a570b5210fa396c2f9073a0992395ca7b120509964b8896d02be0992394c08712e11c9e1a0897f068a0cf44c5898105a6114a367c07f12e118360de892c8ac728ac2b18048867f0d0c1a2833f12fe261c3678980846b08d44bd45d98bb225f2238c1e508e10dc611f84ff05a2027c50283708bbf060c53b81a28b9f08d44b645cd8b5225ca2b8c62705f5071e42f898083530bec165897c800f05ac11d8add15ee2c0c00381a88113130404481e903ca25d44bb81c712e62b4451781f48aa713044a0433393160d0c19f830b12fd03864b684450712061c4c280e112f607b44c5851f07f60e8a070c16b047606a42cc8a2b01c22d94157c0f30096254a0d8c445006200f44a989730206020c5a3855d153e06c44bb81e311be25d20d8c973088a06c4157897503ba25e417ec1d1037a1afa157c18503490a7e1ce898684cb0e2413285a9122a25ca132c599145608dc070424388aa0bea0c0c60d129504d615781610302235c59d813f0aa60a7c4b78265026901ce0168127005a254c03980e701e608c41218983066a0ccc19c897f1302262c2ec85dd12fa111422e8b4112ea157454f81a6848700b44a9807301ce03cc121897f068224144c34243846221d42ec82fd05f225f4222852105ae009411f891f12e900b608d80e710ea00b44bd823d048605e44bf83430ae105e616b82f8805b049c4b880e701ca03cc1188075055e18cc4bf8343131607ac0f381e112ea25dc4bc818702f200b409f813712dd16ce168888a8b5f057c0ae896d12de046c1ca85ea8b43261408d85ce8b1f13042b8c1ed131515be0798539856a05fa289c5df0e4d116e0ee83be87fb020c02341f5837a07d2177c2ad03f10a6e07e8970838f1304044819308a20d0c43985b305de16ac2eb888103ea0d4c143829b092e0ff429c8af10b1e1444289845b038d0bbe228834315aa2c0c177800b1211133e044864888e70c244be4085810a25c2238c97707f7121c185ca31130101de03b896c85e725bc0ae8970858f0b1c44084c101120b1c0fa8287088e0cd418582f30b9a2b542b785d715ba11cc24b835305360ff4577430b8982022416381f5050e0cd4439830b0bae2b741a9849707f6144414d8af08617130422385a108e10b1e19a85ab0b5e2b542b88883099e0b0c163831306162602393ca5712f91c8e42f86fd890e2602310c39d0a8a261a18dc451058a0d0c17a40d18452292401c80d0852f0a5c37743198632259c08089c48633045447643158db61f9a104c209137a0c644c1420986360c544c041bf837e18841048696869f020c46d834e8d230cd4207835280f3039c1e7401f80f2007a32bc03b01a90d3e18a834e82ef02ac32040098d52156400482ec82e7195c348817702e61a22348c6fd02e21a4232bc6570c9a05d43204719850e0a2434c4701879a0f1c201414982ea0522379c36714cd1bc61b083ab06ed1b9e24f88648c43229c31046e5916a26a20a2c995139205144d846e3828a265a36fc4a514351b76252843a8db3129c173893a8acf0a3c2b346d7864a188a015c02b024d1b3e1c9854e8d8f129c0cd88fc8d7b129c21e46bb87d60b8c1c0426d84da006a2a5c73f03661f2a1c8c3670a46039c1d1406b8a220e442a5402b805601aa341c08d059a0032339c3670de119ae45b83e5077a199e01d83808cbf039c091465d894a110a32dc3ed070919660a38141131d192e277865c8c930d0c49446478c8e05140a089988c8f26440a389cc8c1f183c4ba463385f2189e009804e8c4326144d78143137518464d681431371183e4d5814313650efe4be897512fe0d0c0c182c5077d181e07e810f0226258a2f7c139044517b601e82e1003517ae04d80ec8bbb0b4c17f45d5841600e411545b38ab20bbc0058b548b0b039c09245798ad61b6c26e434f86660d3a2bbc20f003602c4115456b88520bdc23344e78416178a26fc0cb149113465028380899312bc28482bd0522218431d855b0991133e0448576897b05b455444b98686060c1df4421894e23fc2204413861a1284529862080ef08dc03b421f87da087a1f1c4a912790f8625287a282f7129c0bd432b8a3a13a2194c32b0a7e0ca21dfc4510b662422021c5990ac6010c00181a4877700ec174410d8792043215bc28703e20ada1dbc3c908310cbe0ba8412864718cc2bd42d983f6076215fc65304c21b5213cc0e905f60e8a136c6db0de50876072824a84231094170843a841319244f882b513b9081e221843d084a0ba205ec1ed057d01462908466805300a424f805104f2066c05e41c18a422814380417b884e065c21e41558076034a0a6c21702790416186800c81eb0db416c40618a460182057c0af026102f60fe81d880a3014410e8029136e0554028866308660efa028c155136e00a407a8a6d020a081c028814d05be0f8c05e8610829b127c4a88a6d007a108c23a8a3705d21f44165814d04562c740e08a8b0c220edc2408a6280a300a44db80f5020a29b40aa805102f60b7c1f180bd0c0d05ee0288263005226dc07a8105040e)) (q (ReplayFast.packedGroup 6 0xcd42cd858b00120e3c4c38389169215ba004c971005a25b400889830e520cd40af800881c700cc4bc801113061ca44b8802d12da057c19c84c101f625fc07189850aae1a42071c01101c6260a07dc011130600cc4bc8971005a25b40af80fd056a08244c3840d026a164406dc5ad110100ce4b8801113061ca4016896d02be07844c583390b52013c029897300260484019897f048625d411b85de806700444c182eb01fe0efa008c163002200b44b6897101fa013c00982f90486036a008c08508da022c4c5802d12da25c407e8033130e0d140af897f009e0e3c00880310ab225f418d82c512ea0bd422281af10f900b601689850236014a016c46d01f6260c045898b005a043c4c381150b5225cc4b8811308161cb44bc81350b2216b430689770a8a07944bd41638e5a25e209ac0850a71043e4b88033072a043a08ac97102c6261c2d78033021f044c4c240fb805a043c4bc8a5703c203ec4c58987073a116c2e640fb87e6043c4bc8115068e00b40f0898b01f60e5c20e870a81f70cdc52b897d022a1ca4016838912fe0b141768ad50bae0d4c25986fc805b002c07880ed026a260c319897f02ce043c4bc8a5712fa1ca401681d10ab203ea0b3c97102c605744c3896f0302100209ac63312fe002c078802d0236261407989710066261c0b1840b071604d44bc8085056a05fc2c68ad50a2504d6236808b131616a44b98a5708b504564b8800b081a103c2d08986821f25c415a81ef05821bd207fc2eb03ba038c4bc40fb866a1712071c97f12e20cd439480e30b5a014c08d896d02be15d2071c971056a2202048c2f312ed0106048810f03de25e415a8231010a01040058291026a0ae43268073023d037e4be80250b1e0d3c0e340db84ca25d2045c1e1131225e40458985010a07b40f381eb12f625dc4ba8233055a29c45818a9f0b5615740f981bd12e616a44a980a1822a0122045c4cd06ba25e40428417130e25c4393816303d625d40f681e712f625dc11985b915b901de03b89528113079c4bb407180161884076404392e2254c0f581ed12ea16944bd400b801625b4021897f00e20d0c1a083351316261c4c1840512e2105c4c281eb03da03fc4ba897b006616944a9407181b603ec4ba804312fe002c4b6807101be262c228800712f6077c0f2897912ee022456889830b3a16f444e831b03f101c606d80fb12ea010c4bf800b12da022c038808512f202840f081db01c6262c4bb858108a21caa06fc0db01f625d4005896d011607b44bd816b0389036e06d8987008625fc005896d07120e344c28167001625b439c800b12da03ec4ba82370016037c4b640fb92e2036c4c381dd12f20214005896d03d225ec0b58add1572022c00788ef0d5203ec15741af846206ba0fcc4731301036e0fc897503d207e44ba80db12f6010c4bf808b001625b417f816d071e2bda0fcc1f912f2010c4bf823513161144021897f001625b404581db03be25dc4bd823b04f612f211ac1f903c225e20fcc00b12da05b4021897f071e022c042897101fa1aa20b3c729120a260a080c1eb1315037e045829b155d036e042809183ba25e2021c043001625b404880df01b6010c005896d08ba11540ee81e3131626244bc897703d212fc042897b02d6059c2ba82930b5a07e206fc043001625b411a81ed06650286005896d03be25ec0ee823b12e9024611b89748087003c021804f12a5010e1858979002e0be41b7838905f6002c4b6808b01be0e4c4c3816d01c628ac0808085088a002c4b68875008625d422c845d0142262c4b783450121037e1858979010a005c17c836f145a002c1d081030ac6002c4b6808b07120e4c08180de8617002c4b6808b002e07740ef81db12ea25ec4bb82f905f60e2422288d504f72a14481416782ce25e413d830583ba25d217fc00b0b9d0bce243898a84f7002c4b6823b02ce25e40b5808b002e09ec56e84b7055707844c5427b95722c0c07185c71205059e185808b001625b40b5809d12ea08ec00b816705fe0e241828af682cf11144818599167618544b8409d83d6026e1fd898a8017005c04d896f013a002c4bf873f130e0c441ec400b8016262c0f5897503da25ec0f389770ad2002c4c581e112f20214179801716060cec56e409d8016262c0f5897503ce25dc0f08979010a07b44bd809b12de027c04e8875088a115c0b3897e8017002c4bc81db12ee005c24387428017026c4b7800b12ea07a44bd81e312ee09ac04e827b03de0ab415c86ea80170214179801708be261c1a2800b12a60aac4bf8b75010a2d6c4bb81e50ba625ea155c08508a2241c2e6400b85e62b7456a857514f6172c4bf845112121134005800304620bd41558aaa8b970bcc0b4c16917121114238c0250351117e00b845f0686172c4bf445f810a0bcc2ba8a7b08e225ec17980170b96117a238c1e512ee061c484847112fd0bce04d82f28e8b1b3c4a9416782ce005c5ad833b86761d0e18889808e7f0e7417f445f92fe11442e9445988b2117c27f43d987b2260239cc15f12e11cd6394823314e22c0c56e816182c225c21dfca57077d1cb602980f30066261c0f0898b03be15144bd46fd8e52295c4b8897d02c62b6225cc48712ed0ca637e898a83a307744ba81e108a2262a019c20912fe16a44b9803312f2295c4be81dd058a07844ba84b91315) (ReplayFast.packedGroup 6 0x9fc34a41f98672154a0faca6f02a507ce1c4821b103a0ec433f41d187ce0d540e241c7843620620e2c32d12160c9a0dec6bb09f20f820dac217026100461b380110782061405982cb0701036e1fb80da83631b5c0ec40d5802e004c06a412d85f623ea06dc12d01b506a636d81a8835f28dc32b41a98a4629e418a407d8a06141436a405780fa015a0d3c35509b506962ca8224816702cc061801a8323126c366418f8a222872038c51f00e1061e54d824c830b0f041c841818a3e15aa0bfc3670cd505be27584f30976119c51886d282db28dc30e416b867212220b4c501126103c607883ac82cf00e40c7416389de246a040c4990101058621188e103d611820acc1ab032105362818668826f04b4217413587d2107a08ac42307c1044e15686088223152451c84ca821f0f0c458410387ca0eda080c47711cd03fe249853081fb12bc25a884681f712742b340f181d60ecc1dc880a81d719dc1d5867881c729e412440e18a8e08a206fc2a104261e82024c0e714b2012436d840881bb002423140db949e18dc2db85e907be09ba050c0a10d2e09f434a40a1850e0a04353409d8a06214a04dc039006a0562048c20b06e610aa005c5d10336002a045c19b0c01022604a8136810b0ed431640818692131a03bc4a30402136a03ac20f045901ce2ea85f680e310a417b8460809300e40178122808f082c26e40438a0222b2020c3e5083d00ce00b8013019d00b6109814c804b13bc27e82488047181c18c401187821f12005c4a70881002627d84ed048d001e138813c800b06242d94003804625d4021800312da05ac4bd81e512ee00942ae8a9f0be1000e0088007130600144bf802312ea00244a9800b01e208c4012855d153e29c40d181a712ee000c22285dd0b9226044be81e70066262a012c011000e260c002897f0012254c01285d8802300144bf800912a600440118975010a00b44bd81e512ee01042228ad1153e1574023839701422612023c00912a6008c4ba8007130600144bf802d12f607944bb8041088a2b4454f855d004a25f4021896d02da261c1cc839303620382020c02d12f6001c4c1800512fe00244a98011063e037a016c043000a25fc0b5816f01b9009601283fc800f00b4002897f0022008c4ba800912a6021400381e712ee010456e8b5b0ac2111430981a88083001c0f68040800f001c4c0898b008601040f284b8808700440118975010a00244a9802d000a05a44bf404182c225ea003c00512fe217c222898b008225ec002897f0a9e00b40088085004625d41c480070c4225b2020c00512fe00244a98011004625d40f2897710be11141848ad112fa2a7c012855d010100b6199802d12da0024021402d800a25fc00489530022008c4ba800b10ea00b407580ed04620e6c1ce8987068a0cf44c5898105a6079c4bb8a71153e15740408613003a25f436d8a63063d00b6002897f0012254c008802312ea021400580f300e603c41ce8987068a262c02481ed03ce15744bd832112ed0016005802d00ea0104002838901da01cc078402d804625d40168983008e00244a98011010a0442023c4510896022c4c54005805a260c008802312ea00244a980850c92262c04581e7089625dc568859d153e16f42ae82f1000a0202020c011004625d40048076805b004401189750012254c267898b0112008c4ba800912a60044267898b005a07b44bd402d804625d40c383350012254c0088085001600b42cd8add0e36157458183890092068c079823b01da25b2016c3350012254c008802312ea0214005816b12da00b40d1859d153e15740408049000a03cc07683890bf900b6011823312e9008e0048953002202140f5898b03c625dc0f4897b005a260c023897f004625cc1638989086e25f401280090082254a023c1e3013a25da020c3fd0aca0ab406d4023804606f40c280470aba15942cf85ad036a07d40f982950962166a016c01103d6262c0168989097e07a44bd80410012254c042830912fa184c2b285ad05dd01060f1897703d60ca2016c1e312ee07ac4c5802d12fe1154391402d805a078c4bb801103de010449082fd12e50106004895303c625dc0f4897b008225c2016c1eb13160d0c0f18011010a00244a9844501222604184897d004a0b1430d401192f20c14008898312f200b44bb81e103be262c4bd83390e6900b60ed8978802325e4008802d03b625dc045809a805b0c1400489530d9e0044038808b131625fc1a1802d001204444a94071930607744ba897f005a0cd400489530e520442019c4ad069d00b60ee8975088a07844c581db08a225dc391897e80230c140088449055500460f0898b08da00244a9801103ba25d423281db12ee1d140ef8ad112f62a7c2ae804901e601c44b6810302d608ec19f844c80230c140f0898b0012254c0ed89770e8a2b4454f855d002225fc1a18110802300244a98471008d0026004844500210026019897f001226240718975089600b44c589710e5a25e40f6897b05620ae437f40e3805a040206ec29f12d900ce016898b03c225e44b881eb03ce07b44ba897712f6061c2b88445034a2c0c2d580dd0b9900b6004898900221114223857112fd004652b80090b5210fc386400981c6262c004897f0c4e114a004c971005a25b407e864f006625e4016896d12e2057c00889830e52))) (q (q (ReplayFast.packedGroup 6 0x14211852108da005452c80a4802b00142368521026211b421f82cb0219001603484230a4a11b4002820b002a1bcc29d82110665005621183d7029e17dc582848104b500162118521003211b4012801514b200141b38035087200f42f68715031205ba01ac46d087614ec29f8166800b1484236813100d20094582852507ae053c2408a59002a108c290846d006a10e401e818d0e2a00141cd8162806b01a40128b050a4a0f5c0a7848100e207cc01a4071842601542d38a070b4500d60128a59084611b421d853f092201a4582852507ae053c2408015112a1b4429085010c56145c01a835f09fa0e6c12580f9027a06ac15f81a10156026c32040358a7e22540c984230e2a168c01a820502b6089415f826102ed0096211846d087a10fc29d802505c21bcc10a814c804b11b42908131084611b4290802503da0cf2012c46d087e108c21e84a505ee0ba401b853b00d214840b68525029e0f5c332853f136a06e401285a3035a161c0f0888d02b60aec0df402587360092034c46d00d214ec046807102c105e61698aee82c314840868a5902f204c2038c42308da01c42c381ed0cc101c60468069084614ec12d8b310b5201c20a6c42305ce0702046c46d087e1484046810d059604c60d688e0811b11b421f8521011a048e1658160821b108c29080a5835a29a2046c06908da10fc29d84230d02023413d86db05490236236843f007600c4038c0e7023d01a623688fd084610ec01e85210a4a01a403881311496068452c81a680e311b40468a5900e207b4424408d807a0ba4045c4050ce501a623688fd084610ec01e85210a4a0b8c16f806901b229a41e781ab00ef048c00d406988da23f4211843b007a0b7c36d80e700d200541b78a4b01620292034c46d084610ec47e803d05be1b6c073852100360624125402f86ba0066017849f0a4a11b400c83e5042206c40a6817b140a0434045806900ee0f72045c2b9011501a60178019029a0d5424f83e503621494014806908da0844046817b140a0ca4086c0b3021902361008541153602320a6c14d08da0d020d8c00f05ce0246048832c834f0624534414d805e0d542928029068e127c236801904220f940a682db0876088404884f9084e005415c8384829b14043458705063a1afa048c46d042210ec27c84f309da059a00cc49f08da28a401780190a4a00a4236814d093e024426b81a712ae079c0ea41a78362110a048c1fd003311b416680190026127c0d3820703421494014802f0122140417884d703ce07b431482bd059d0bc623682cd0032004c24f81a7040e068401785250052024428081df057a076c31482cf81420bc2166c1a7093e11b419d84fb09da0cfc16684d703da091a166c46d034e0cec236849f067e077c00441a7805e11b40a6409194da121401e81a7002e0b7c16782cd14b2230404885a903a300340ef8186834f1214211849f08da0cec0d381d11652104a1a2c2610da10d0624f8a28828726944e8814313c50cfe0f58a86867b06b423140a5814a1c52091c0e50b52120404b812284f3148c13c433b893e04ac2da843c8527255c0ea402f805e127c23682928673295c09343378b520492199c5f7149202e450c432f8a4e1202178c70505e21c32196c46d088610f417385d0852b0dfc2a0422789f6089a017c02f052a0ca632782630de90c86582804d08850a561518a5e844f13b4071402f805e0b7c17286db044e149424f8295079e00a419084310652039450c82370b5214941e781268653013c092432188da10f436f84ed063d00be236849f087613b427d802f0ba20c7e07280e286370fe4197402f844e11b424f865d0a4a0a541e7802f063300e4093429588da084417182950876109c059412d884a04b2113c22705be0b9436d85e2814b04e4052422788da127c21d84fb0bc504c601e84230a4211b4113821114d21b6c0d581c10036281405981390261089e01e84230a4211b433282e9079e036416588e10b521204113827102450c0e29082e90fa20f5c1bd42f1892a0c0c4b2414d89420d5451440ab851a02ac0a640a181420bc4141828f0e5d0c562f5824486170c144e0430996560492020c3c900810c1631c82610a550bfe03d818685fb214431b42f985b623c217ac20b01da024c11542b9819a0ae2028c52114d201441b482cb10c50bce38483ab0e0d0bc614480a085df199c1c1416782ce0e120b7c16f055504ee04a813a857302e400d40dd854606b415c852103be078406e421d842e08720d2c361015606941bb42598dea096437042ed8ae615f20d3c4a1034d036e14180da85a70fdc1ff881283e70b4c0f9877084bb1bd412e86d085d7031452442d384fe0a2c39842c787662012162c28d051e1c82158c2570dc10abe38c86ad051e1cda0bcc20b02f1097612e864e83e70a0413f8720838f07cc0e342ad89422882155c1ab0a6d032e0cd84a70dd102b606580ad0cb50a7e34e828d0e490a6e2d4811e852b129417183eb12010a4e1ac8a288313109c0c4843c828b0514372414787fe1ae20a2c145028e05044c6427d83d2003213dc2e9094a23f2138c0e706e100b60168273027909be162826e80c30184136426f86862b5a132c521049b082c12442438e3a1b2c0f88702822f045c11dc09301d908de4748657088108d628e88be8467078c0f282468413) (ReplayFast.packedGroup 6 0x80429284a702ee188c16c403380ee010c01e8033019e149415e829101b5016617382e102fd01061b3818501ce0bec09682e1034d00f603b80430066022c01e8225011a2c840bc403380860f9400883a700660d6c20f40338186089403b804107ca01b400883a7093e121401982610b62092c02c82390a81010604f84850081010e008822504820894008808d007a0b040f783a700ee025c292806901b2039c09680430312127c07f4069844a023401e801100ee0b0413381ef012e26dc0a48043895e010a015c0bf005601a207fc44114ae09c2034c3ed0865004616081fb0a4a01a40148277058207bc1128097041205a407f801084131494034802906b6106c1f9809704120af213cc1fb058101061ad804084cf039c13383c50611033e29a8213054226d406784ed11a508261488322819f084c150887703c607f204fc3e51146033a034c2c103f6027c11280970a1201a401e862c80f3049c03c811e813f0b0403b81db10ed01a604f8069051a08220acc21502b1033e203810280670d9c3e282ef006609e40674267878a099a13dc02908f909d631a847c84db0e9c1364271874e053c06c81af0cbd09b60a7858501b1099e073812084c3190c1d986b084970b1c33a4241857e0ee43274077844a01dc36840fb8d861c4c07d868e81870f940298a57009e0f240618386824b11f4545817d024906ae0d5815903ca192a11dc2970df108962fb8224845f194c3788654845b02c4060801a84530144051422590b60962111c36306ca1ad2001c6470c22000a0adc2e10571019e033815a841f001409940638a0215b4316857f0b06138c285806283fb0c5413a4149901e0eac40b41338c5a142c286813304c61a12031c3770d6e1fb43ea8149106500fe031803e83a70e9c2fc81c6819b0334268416389e22c7209bc163026d07064ea89e10982276a0dfc2a30579036e37687110d16036c385415f874a04641cf415d82ba057c1118a7504cd0696427819b034906e640f8809069220720d9c0890b4d06c633e8675069219ea0d3c3810a7e1102070c19b01c1069627d86bc821b0a0c08641a185ae006a03fc07f133506361fb83ff107d062e114822b0072288a0c4c81b101d05fe2e886db11a504ce285850d0fe901d6210819d0265002e0cd8075018202c400582df02fd01d60cd84a9045a01d427d848a80eb066c116807509f60f8a02ac36300a905860288a1902c105fe107822882ef11a422140ad815a0b84051416f8df21bc437d4167892e124c3a0416385120a1c34d412d884604b20b0c0510dbd01a6140806882b70d541564051884a01420a6c15d118a057c53a88ae81a3082c06840a387b6028a09ec5db05f104de39d828f0d5d049627f82d106fa0eea091c1ed08d501561b287ea80230154008877305021c92086c36507fe04da04fc09f0d260a0434f40f9824e024c09240e392661a8206ec60f0cb21b8c4e540c787ee20f2052ca57030d028e114822f018e083a04fc28f05061c7a04dc29303a500562118014812f216c00282588043124c010408d858a1a6414586a280ef09543704071851a0692034c28f05161a7a028c2df0db900be0f1802e807b125c24a86c0804b13ec071401986de09e200ac2e30db90046145827f053e015439940058032005400c800500e2004402880690a7600f410585a306d20dac50c802480d3108c290846d11fa084421d832114d206ac0a6808d0d8e01a2028c2eb079201dc253842307ca11b4012805108722cc41c3407788da0844086401187ca0d9c1de88b702fe005435d886308460b8438a88d9001a0044545832e802311b400881ed055501c600c801500e201dc29d846d0d8e108c2fb825b02c101de290807108da23f40cc820b084610ec03b86c70a4a0c8404685a304b60b442d98a2707a6027c07c864e811b14d40c582c90d7e06cc37640778a4201c4105846d0bee06640cf80770a76168c2bb82d5026101de236842308760b6c0388a4b0d8e001404680770e0e1afc34582f309360a3c23f408d8bee0f14041c0e7066d01de00c870e80e3006401e801480d31b44130864e807b11b436880dd0bfd001600c8005002900d611d80e2805f07740e94021892e1b2200ac52508dd0016211852108da0014253817b0d8e1af421d8015004208441718a69029a16a41878403001a120c12083050166047a010c01508da108c00284a708761b1c29080190a4a03641e780350642120401082df0fb60b2c168891311c208fc25580f90cf219d433d867d06921232010c525002a0f3c06c846d000a129c01a83210902108c35e819d0d8e05ec01785210462006c38a8097013e028c20180f9061618e44e889c712d627f401080830aa100d62928015079e0364002846d08461af40ce84a7087605ec2908035059623842d4848104e2049201ac525002a0f3c06c846d0846001435e819d02f6148403b4015800a005423684230d7a0674253821106ce1c5421d82e3061e003429081ed03d2118a00ac00508da108c35e819d094e10ec0bd8525002a0c841eb814f0606120416f826c802b039c002846d08461af40ce85210af2005427b85ba802b11b421180050d7a14840ce84a7087605ec340812300350016002801508da149403485f704360f54582848102c10096211852108da10f421f853b05ce0b8453981c0802b)) (q (ReplayFast.packedGroup 6 0x113c340805902da016a00ac4a7084610ec00a808a80330084008817b003e0f74318800702b204d41eb814f0032006c0288357005611bc4ff40218022007c00384a7000600a423e8423004211a40ce8b05004a0d5c015802d089e0f5c0a7868112d2034c4df810b0c9d00b60088003094e001c00f8029004211a40ce8025010611f421183ed00ea02dc00d82f7061a03d2015c1b1068a06e2012c35d02c9008600f8003002200a423e8423000e10dc026802100820d5c0dc844f0d0201640aa866500b5008625383ef022a0f5c0a786a4803f001c5228128802f0db420283a4800f021412f8101010a097c473800304f61474297801703be004400181290a3a00ac00b81e9043a129c00f8a89023a07540038152803f14740948011000607a410e8025094e00b401781cd003e02643178129010a0f2c1d3807d0e161f0c387870500421c2200fc4f7047a007c42e402f894e2a62016c065030e17d2012c4a7088200942e8811b007900ae0088017094e10dc0ef8aa4803f054408f4017800609ec09480850022000c28e801f010600ac0ce80e50a5e005c015851d005a0914492811903ea1c040e782d30c4a1bd2016c62f094e04fc11881e303d6077446181d5080e00b4186827d10ba05441a882d313a627ec31289c3011e27ba00fc1290022000c16d8437148e18bc253802f0c96087c1d3870b0e1e1c3438387090966030a004c4a900ca0fbc1064003810a000c317825e8007000c0088215032e129c01781b70a99000e0018521010a0024272825e801302140048129078e097a004c0030a420024272808504bd0026004800302020f3a004c129010a08d412f40038252021400884a70092000c29180e70bc6009410b823704be039c1e381208007021412f851d0a5e002400881290092000c25383f10f3d00760f181e904e50026094851d003a004402484a700120094220819d01ca035414d40098006007c4ab801100060074019851d094e110427d80090466077c04d4033894e078c0ee809a803f182c0948119023600440248003094e0fc43808033003e02fa019c4a71122150200ec003002204a402481af067200440948049000628dc28e84a7006614d410985b30bf600bc01b892503ae22640d781bb046200740ce868b01ba05140c181950b262a7c0d140338252021407183a700220124001812505b61c3c249847f0219000e52388e70252147405980110092129c01f83e30882039406a829b010a04a428e8011009200fc1f180e50166000c1098a61140e169a001c11b01aa0e9c3808003049e17bc24182690282007e1fb814680071c2c30580d701aa0b0c253844101e601ac11e8033039e0d7418981bb0e1e000c1fb86b1095e088c28d400391ee000c00f834b00fd00ce10280d5032601541ae8032800723dc022800280ab063431287f70d5a1dec03887ee806712ec071803300aa088c31281750a56070449b823a806712ec019406b81c6147427f835f0156091c148870f01de031c035881481df01f4259850f092622aa055c1e903d607743878033822602ac06386250ef200cc3f640ab80fa02ac07741138d5a0fdc31240ab892621bc055878081df12cc1fb80ef0292130c4fa40e58db6055a01fc0b3084a009421680e50236046401f801a81670b7c08982e502ad01262538049046a11f40968211003602cc0da80e50272089c09082950875016e1eb814f0a460044253804d146e016c240819d086e17ec00d87d105ee060411f83a281d31094074405b86ae01040dc89bf00b627a2015c4a700550566253819d02ee00dc5844157863e006a09ac4a708fa05ec108812d01d303a400d412d894e0674173817680f7295c03d40bf89061502042c2790021020e2538427032e1102024c4f90db22812019c49301550046008885b0cc500460df801104ba0cac388402187ea017a008c0bf04be04d40968005068a193c06f81f3002200a4019808302d2125c35f4011804204b428480bf04be04d41a2864f01be07cc385800502d202141d38049002206f43834135825a1c24385850d000a0ebc294861714122c8458b412d817e1c42041c49f074e053c02480e7090a04b400c8237024100ce0418485006502fe38580bf0c5e1c3a05fc129020206fc28e813500fa0bb435f870d017e126c437846d04321c2205fc6bf0dea1c34368849b0a0a02fa0a4c41110d21e4209ac235025306fc12e400f801e005c074c0e903510496281812481df03bc4a4863d0b810496282847882270b7c17286da81fb12ec07e40938a42024a07ec0fd13ed04363468717021a1bba07fc52f0232082c53c824c813f0ea404f82a9056502fe14280be813b09fc04e40ed825207a4076824881df143c288883081b70dd40c840cf8f2a09fc3eb40c385fa063a05fc50f0966155408988aa813f14441fc83d1111d025e131822e812728440498128812b1b0c362831b0d0d020e1e08082811b082c0c581ad1421022e03283ef109a055c04a815480ef1bdc131865080d31a2413186408033005c00c405f893216fa021c2f501dd010611280110cc500f602f81c280670f04020402b888200bc0044011858207ec00883a7058200cc2928029007a01dc04b827703b6010c1f6802b0436074c29187c505ce0b8405b86db0ce217440ac8124808713240c4403d86b604d2019c2c10066) (q (ReplayFast.packedGroup 6 0xb6c003841907ca00041f4841d068e002400b801d10221acc404874f0a060c7200bc1af024d00360048425084e03e400d4009800e000424f8053001216a421e822109e613ec2768031020617ea004c5a9000211ec0208710800f101c00481ff017a001a004c10f003d001e24f84d70002136420a830d000e11d423d8274800f127c26b847b09e60034014800705fe01b400c81e5013500061aa800900520d541f3849f004e15044a684f509e613dc000801716de0092013c35507ce127c2a085e700022ca426d8355086e2b9c26a402589420712011c85b0043000c37a82b10c9d007e00287108013127c519400189e60f8c00484a70002014435e843b003e2ca41928a8910b20c1c227817d098a1c3a00fc04f06220742000c53d00120c4c0dd801f0042072421b81cd03ca079c30183010b52000418b85ef060e08e42a18343004e157c02b4021803e002427b84f309d613d4253801705be295c2f7802102960762010c5350376138419281cb001a113c183802103da150a010c4ab098205ac26c812e803f13cc1f18009094e007c0eb8885020e138403d401f8a7a13cc2758009094e10dc00f81d50c060cc426981e1146216a42a1834d03ba17bc16481df054e11ac0fb845104d60b7200fc0230012129c0dd801f004a14f421b8327060200840158a890bde0b240fb844f01ee0004153826b066a123a015c1eb0b52150a010cb29004216a418340258a7a10dc1938a31165207b408481e9004a246448e88dd029a245c4798451010e09ba012c1090042008e544815d04d100861898a8903f2113a00fca7d0b5200340f6805c803b066c10381a50076238a00cc1050a81005e220853b09fd005614c86e08023193c1e58706801f000c370400b90b6002c36886f500060944370400b80061b8400182590e1e1bd412b864f0e22002c38583cd09d214cc2838519053211b438680e10966036c35f400b8dea003c386851504ae193c38782990966225c31d863f0ab6165c005846d01961afc0f8849b056e04440ba83490d1608a4382400b81b6020435f800b0e09003e00182590dea1c4412b864f0e1e146429783cb078e1c1c384850308ee1b1c35f849b013d001e24f85a914ae1102002c2590007000c00280070a7a148c10584f30456003c00885f70332005400b808d01460bdc00c8123048d00660d6800e802f056c1de80cc802b000c002800f000e148c105822b0bee00e40088b2d009600540a7829c802b000c002800f000e148c105822b0bee00e429a80110332216c5968017009614f429d84df0172056c0e98091014229b41348203060e090c15a816702d100460d68046801f001400184e70006005c0028a49000e082c291823310b617dc01c804b002218bc0cc853d001e00a4068815b019a0ef40b982688023080c25d82c9060e150c00882b504d1004629a854b09662002003c003000a17dc039819901d2096a002c003000a001c00b8a6d08ea005434181df10b2170c0524007800e216c00180170406001429080111496005459680190a42082c5088247022e29940c340198bee031410185a903d20c1c132824302320bcc2404015800a1484001820b0022001c2d18019018202c40d0801502610066211820b033206aa00ac46d000600142908007002202c4062820b165a030421181a1035a091c235829109561c441798a5c80230014001820b000e06b40494005802a000c0088a4b0416292405a80ed0a3a137c42d80050bca098c07540059496082c52480b501da001428380a709be14a430c85db045e098c0b7401580060044525820b149202d4076851d0052000c0088a4b0416292405a80ed0a3a216c00b80248023000c00b8019000e029c42d8011003e1404002850905e6005429486190bb61bc407d4015826e1aac0b440118006216c00b8011003201bc003819f0332005410580c5057228140ad803509d6008403b801d10c60e9c373847d04221244157820e803b216c0628005160a082c0e383d5005600740fe829100860c8c0118638805715ec30f8589080601a4050813b0266050c24e83f7012a1cf2010c20b018a00d4275885b002e0084373802588fa080c121846f01f900860628b0500de071c1ea80430112100c42080230286191200cc007000600440cf8199002a005c00c801f004202c4116816105be11f40338003000e005c00a8019003e216c2848005014e082c06c85290c32187c2ed85890366028403185e1092e025439d4021800a216c053820b031603c41e98b050af618642ed8097004619b4378866e803f00543884019894a082c06283eb129a00d200bc19b0bed005600180070a3a082c07f8034802317dc00140079492000e00181290656216c12f4003800e0054008801702f6178c27e801f000628fc25380e7044e10ec29186bd033a039416584051095005e00f8011094e006423a802108d200440018007002a108c041819d01ce148c01282f7002d009636d801b00c20dbc05785a91125008600c80070006005400f801114ae097c21b82db08ea111451f852300f2037c13680a70176002444f82e900820bdc0dc815f07e6008441487d9108a20d43cd84990139008630284110be6176c1bc8435019e017c41140198006007c13d4015802200840bd801f07ba18c40038523094e000c1908019084610ec00a83570056) (ReplayFast.packedGroup 3 0x50012001c0018009001602b4000852d02c602a2003c47b0015001600386d080071a2c004885b0dea000c005802101e611ec000800d000a14cc3858709002a21ac008400d90b61bd4004817502e21c2c436864e8013216c00f400590b600140108a0b0e21001e007800b093e000412a82530c9e1c443858a4508f614cc29680110e120e9c27680c9027a04aa000c017000211ec38840018046000c00083cd10b609643884001801a001c009841907ca0024000801904420eec0934019801a002418c400d8a66003400bc85b0009003624f800d0876))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19357 : (runProg 6 (evenMask 217) (s19357,get4 s19357 0) p19357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h87 h94 h100 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4141 u20 20) u36 36) u84 84) u100 100)
  have u5 := (R (R (R (R Z4143 u20 20) u36 36) u84 84) u100 100)
  have u45 := (R (R (R (R (R Z5130 u20 20) u36 36) u84 84) u100 100) u109 109)
  have u53 := (R (R (R (R (R Z5134 u20 20) u36 36) u84 84) u100 100) u117 117)
  have u63 := (R (R (R (R (R Z5137 u20 20) u36 36) u84 84) u100 100) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19357 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1223,Z7847,Z1223,Z1223⟩,(R (R (R Z2449 u79 79) u103 103) u109 109),Z3806⟩,⟨⟨(R u7 Z340 7),Z6056,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u62 Z1509 62),(R u53 Z2722 53),Z4852⟩,⟨⟨(R u28 Z554 28),Z6440,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1871,(R u62 (R u57 Z2966 57) 62),(R (R Z5124 u20 20) u84 84)⟩,⟨⟨Z811,Z6895,Z811,Z811⟩,(R Z2183 u122 122),Z3428,(R (R Z5354 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5712,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u28 Z1300 28),(R u57 (R u53 Z2518 53) 57),Z3866⟩,⟨⟨(R u65 Z430 65),Z6160,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1580,(R u126 Z2812 126),Z4939⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z6524,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,Z1954,(R u121 Z3059 121),(R (R Z5196 u36 36) u100 100)⟩,⟨⟨(R Z911 u84 84),Z6978,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2238,Z3519,Z5420⟩⟩,⟨⟨⟨Z141,Z5800,Z141,Z141⟩,Z1384,(R (R u114 Z2611 114) u122 122),(R (R Z4733 u20 20) u84 84)⟩,⟨⟨Z480,Z6244,Z480,Z480⟩,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z2888,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z653,Z6652,Z653,Z653⟩,(R u7 Z1995 7),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z5244⟩,⟨⟨Z1082,Z7167,Z1082,Z1082⟩,Z2272,Z3619,Z5491⟩⟩,⟨⟨⟨Z291,Z5996,Z291,Z291⟩,(R u28 Z1410 28),Z2660,Z4777⟩,⟨⟨(R Z518 u3 3),(R Z6324 u80 80),(R Z518 u3 3),(R Z518 u3 3)⟩,(R u114 Z1746 114),(R u57 Z2939 57),(R (R (R (R Z5090 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z6749 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u57 Z2086 57),Z3353,Z5275⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z7460 u80 80),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R (R (R u45 Z2319 45) u46 46) u61 61),Z3715,(R (R Z5591 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5661 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 Z1248 57),Z2454,Z3829⟩,⟨⟨(R u7 Z344 7),Z6080,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u62 Z1516 62),(R (R u53 Z2740 53) u61 61),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u28 Z558 28),Z6468,(R u28 Z558 28),(R u28 Z558 28)⟩,(R (R (R Z1919 u69 69) u103 103) u109 109),(R u63 (R u57 Z3019 57) 63),(R (R (R (R Z5129 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u65 Z840 65),Z6899,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2189,Z3456,(R (R Z5361 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5736,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2547 121),Z3875⟩,⟨⟨Z456,Z6180,Z456,Z456⟩,(R u28 Z1607 28),(R u126 Z2818 126),(R (R Z4967 u36 36) u100 100)⟩,⟨⟨Z599,Z6584,Z599,Z599⟩,Z1972,(R Z3092 u64 64),Z5212⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z7054,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,Z2243,Z3546,Z5438⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R Z5894 u80 80),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,(R Z1390 u92 92),Z2620,(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z484,Z6264,Z484,Z484⟩,(R u1 Z1674 1),(R Z2900 u64 64),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R Z675 u46 46),Z6672,(R Z675 u46 46),(R Z675 u46 46)⟩,Z2044,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5249 u36 36) u100 100)⟩,⟨⟨Z1103,(R Z7293 u80 80),Z1103,Z1103⟩,Z2281,Z3642,Z5514⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z6012,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1459,Z2664,(R (R Z4814 u36 36) u100 100)⟩,⟨⟨Z535,(R Z6348 u80 80),Z535,Z535⟩,(R Z1760 u100 100),(R (R u57 Z2948 57) u61 61),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z6874,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2117 121),Z3373,Z5296⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z7557,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R u126 Z2390 126),Z3735,Z5603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5670 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1271 121),(R (R Z2475 u46 46) u64 64),Z3837⟩,⟨⟨(R u1 Z398 1),Z6108,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1553,Z2772,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z564,Z6484,Z564,Z564⟩,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R u63 (R u57 Z3030 57) 63),(R (R (R (R Z5136 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z859,Z6924,Z859,Z859⟩,Z2212,Z3473,Z5375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5756,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1341,(R u114 Z2596 114),Z3879⟩,⟨⟨Z469,Z6200,Z469,Z469⟩,Z1614,(R u53 Z2828 53),(R (R Z4993 u36 36) u100 100)⟩,⟨⟨(R Z620 u5 5),Z6600,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1976,(R (R Z3121 u92 92) u122 122),(R (R Z5223 u36 36) u100 100)⟩,⟨⟨Z1023,(R Z7068 u80 80),Z1023,Z1023⟩,Z2249,Z3566,(R (R Z5447 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z5956,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,(R u28 Z1395 28),Z2632,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨Z488,Z6280,Z488,Z488⟩,(R u65 Z1695 65),Z2916,(R (R (R (R Z5076 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z696,Z6708,Z696,Z696⟩,Z2054,Z3319,Z5258⟩,⟨⟨(R Z1123 u94 94),Z7392,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2290 u100 100),Z3675,(R (R Z5529 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6028,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1487,(R (R (R Z2689 u20 20) u36 36) u50 50),Z4831⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z6404,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R (R Z1789 u3 3) u36 36),(R u121 Z2957 121),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨Z770,(R Z6886 u80 80),Z770,Z770⟩,(R Z2131 u109 109),Z3385,(R (R Z5328 u36 36) u100 100)⟩,⟨⟨Z1197,Z7701,Z1197,Z1197⟩,(R Z2396 u109 109),Z3756,Z5615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5678 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1279 121),(R (R Z2503 u80 80) u128 128),Z3859⟩,⟨⟨(R u65 Z422 65),Z6128,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u63 Z1560 63),(R u62 Z2786 62),(R (R Z4925 u36 36) u100 100)⟩,⟨⟨Z576,Z6508,Z576,Z576⟩,Z1931,(R u121 Z3046 121),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u114 Z899 114),(R Z6938 u80 80),(R u114 Z899 114),(R u114 Z899 114)⟩,Z2226,Z3503,Z5400⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5781,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1352,(R u114 Z2605 114),Z3883⟩,⟨⟨Z476,Z6224,Z476,Z476⟩,(R (R (R Z1653 u80 80) u92 92) u94 94),(R u87 Z2858 87),Z5022⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z6632,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,(R u7 Z1987 7),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z5236⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7074 u80 80),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2258,Z3609,Z5459⟩⟩,⟨⟨⟨Z267,(R Z5972 u80 80),Z267,Z267⟩,(R u28 Z1401 28),Z2655,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨Z503,(R Z6300 u80 80),Z503,Z503⟩,Z1706,(R Z2928 u128 128),(R (R Z5085 u20 20) u84 84)⟩,⟨⟨(R Z703 u94 94),Z6731,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3328,Z5265⟩,⟨⟨(R Z1128 u94 94),(R Z7441 u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u45 Z2310 45),Z3696,Z5570⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6040,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1498 u94 94),Z2697,(R (R Z4840 u36 36) u100 100)⟩,⟨⟨(R u28 Z549 28),Z6424,(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u121 Z2961 121),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨Z779,Z6890,Z779,Z779⟩,(R Z2162 u46 46),Z3413,Z5347⟩,⟨⟨(R (R Z1207 u20 20) u23 23),Z7791,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,(R u63 Z2407 63),Z3795,Z5623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5645,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1234 u72 72) u84 84),(R (R (R Z2450 u79 79) u109 109) u127 127),Z3823⟩,⟨⟨(R u7 Z341 7),Z6060,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u62 Z1510 62),(R u53 Z2723 53),Z4869⟩,⟨⟨Z555,Z6448,Z555,Z555⟩,(R u53 (R u45 Z1879 45) 53),(R u62 (R u57 Z2971 57) 62),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z6896,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2185 u122 122),Z3443,(R (R Z5356 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5715,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u28 Z1302 28),(R u121 (R u114 Z2535 114) 121),Z3868⟩,⟨⟨(R u65 Z431 65),Z6168,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u87 Z1584 87),(R u126 Z2813 126),(R (R Z4940 u36 36) u100 100)⟩,⟨⟨(R Z596 u92 92),Z6532,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1957,(R u121 Z3060 121),Z5197⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z6988,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,Z2239,Z3522,Z5426⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5844,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1386,(R (R u114 Z2612 114) u122 122),(R (R Z4739 u36 36) u100 100)⟩,⟨⟨Z481,Z6248,Z481,Z481⟩,Z1659,Z2894,(R (R Z5064 u20 20) u84 84)⟩,⟨⟨Z654,Z6656,Z654,Z654⟩,(R u7 Z1996 7),(R u63 Z3229 63),Z5245⟩,⟨⟨Z1088,Z7171,Z1088,Z1088⟩,Z2274,Z3620,(R (R Z5509 u36 36) u100 100)⟩⟩,⟨⟨⟨Z292,Z6000,Z292,Z292⟩,(R u28 Z1413 28),Z2661,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R Z519 u3 3),(R Z6328 u80 80),(R Z519 u3 3),(R Z519 u3 3)⟩,(R u114 Z1755 114),(R u57 Z2940 57),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),Z6760,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u57 (R u45 Z2089 45) 57),Z3355,Z5278⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z7483 u80 80),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3719,(R (R Z5596 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5663 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 Z1265 121),Z2461,Z3830⟩,⟨⟨Z387,Z6092,Z387,Z387⟩,(R u62 Z1518 62),(R (R u53 Z2741 53) u61 61),(R (R (R (R Z4909 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u28 Z560 28),Z6472,(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),(R u57 Z3020 57),(R (R (R (R Z5131 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u65 Z843 65),Z6900,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2194,Z3469,Z5363⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5744,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2548 121),Z3876⟩,⟨⟨Z459,Z6184,Z459,Z459⟩,Z1608,Z2825,Z4968⟩,⟨⟨(R u45 Z606 45),Z6588,(R u45 Z606 45),(R u45 Z606 45)⟩,Z1973,(R (R Z3118 u122 122) u128 128),Z5215⟩,⟨⟨Z958,Z7055,Z958,Z958⟩,Z2245,Z3547,Z5441⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z5906,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,(R Z1391 u92 92),Z2623,(R (R Z4754 u20 20) u84 84)⟩,⟨⟨Z485,Z6268,Z485,Z485⟩,(R u65 Z1689 65),(R Z2902 u64 64),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z683,Z6680,Z683,Z683⟩,Z2050,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5251 u36 36) u100 100)⟩,⟨⟨Z1105,(R Z7294 u80 80),Z1105,Z1105⟩,Z2284,Z3645,Z5516⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6016,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1461,Z2665,(R (R Z4826 u36 36) u100 100)⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z6356,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,Z1765,(R u121 Z2954 121),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),Z6878,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2119 121),Z3375,Z5304⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z7639,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R u126 Z2391 126),Z3737,Z5608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5673 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1274 121),(R (R Z2477 u46 46) u64 64),Z3840⟩,⟨⟨(R u65 Z415 65),(R Z6112 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1554,(R u62 (R u53 Z2774 53) 62),Z4921⟩,⟨⟨(R u28 Z565 28),Z6492,(R u28 Z565 28),(R u28 Z565 28)⟩,Z1924,(R u63 (R u57 Z3031 57) 63),(R (R Z5139 u20 20) u84 84)⟩,⟨⟨Z864,Z6928,Z864,Z864⟩,Z2220,Z3488,Z5379⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5769,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u28 Z1346 28),(R u114 Z2598 114),Z3880⟩,⟨⟨Z470,Z6208,Z470,Z470⟩,(R u28 Z1618 28),(R u63 Z2830 63),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨Z631,Z6604,Z631,Z631⟩,(R u7 Z1981 7),(R (R (R Z3123 u92 92) u122 122) u128 128),Z5232⟩,⟨⟨(R u53 Z1032 53),(R Z7069 u80 80),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2252,Z3570,(R (R Z5452 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),Z5960,(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,(R u28 Z1397 28),Z2645,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨Z490,Z6284,Z490,Z490⟩,(R u65 Z1698 65),Z2923,(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6713,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R Z2055 u36 36),Z3322,Z5259⟩,⟨⟨(R Z1124 u94 94),Z7396,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2292 u100 100),Z3689,(R (R Z5530 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6029,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1495 u94 94),(R (R Z2691 u20 20) u36 36),Z4836⟩,⟨⟨Z546,Z6408,Z546,Z546⟩,(R (R Z1790 u3 3) u36 36),(R u121 Z2958 121),(R (R Z5112 u20 20) u84 84)⟩,⟨⟨Z771,Z6887,Z771,Z771⟩,Z2151,Z3386,Z5337⟩,⟨⟨(R (R Z1203 u20 20) u23 23),Z7702,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,Z2401,Z3759,Z5618⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5690 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u121 Z1280 121),(R (R Z2504 u80 80) u128 128),Z3861⟩,⟨⟨(R u65 Z424 65),Z6136,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u63 Z1563 63),(R u62 Z2787 62),Z4927⟩,⟨⟨Z581,Z6512,Z581,Z581⟩,Z1937,(R u121 Z3047 121),(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R u114 Z908 114),(R Z6941 u80 80),(R u114 Z908 114),(R u114 Z908 114)⟩,Z2230,Z3505,Z5401⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5786,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1358,(R (R u114 Z2607 114) u122 122),Z3884⟩,⟨⟨Z477,Z6232,Z477,Z477⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6636,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R u7 Z1990 7),(R u126 Z3197 126),Z5237⟩,⟨⟨Z1076,(R Z7078 u80 80),Z1076,Z1076⟩,Z2261,Z3610,Z5462⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5980,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u28 Z1404 28),Z2656,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R Z514 u3 3),(R Z6304 u80 80),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1712,(R Z2930 u128 128),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6732,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3335,Z5266⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z7456 u80 80),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,(R u45 Z2313 45),Z3708,Z5578⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6044 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1499,(R u114 Z2703 114),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨Z551,Z6428,Z551,Z551⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u121 Z2962 121),(R (R Z5118 u20 20) u84 84)⟩,⟨⟨Z780,Z6892,Z780,Z780⟩,Z2164,Z3422,Z5349⟩,⟨⟨(R u87 Z1210 87),Z7795,(R u87 Z1210 87),(R u87 Z1210 87)⟩,Z2408,Z3799,Z5633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5654 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1235,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z3826⟩,⟨⟨(R u7 Z342 7),Z6068,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u62 Z1513 62),(R u53 Z2731 53),Z4871⟩,⟨⟨(R u28 Z556 28),Z6452,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u53 (R u45 Z1885 45) 53),(R u62 (R u57 Z2972 57) 62),(R (R (R (R Z5127 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u1 Z817 1),Z6897,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2187 u122 122),Z3445,(R (R Z5358 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5718,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1313,(R u121 (R u114 Z2541 114) 121),Z3873⟩,⟨⟨Z436,Z6172,Z436,Z436⟩,(R (R Z1602 u79 79) u127 127),(R u126 (R u114 Z2815 114) 126),Z4955⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z6576,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,Z1963,Z3071,Z5205⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z7031,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,Z2241,Z3534,Z5429⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z5850,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R Z1388 u92 92),Z2613,Z4749⟩,⟨⟨Z482,Z6252,Z482,Z482⟩,(R u1 Z1663 1),Z2897,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z657,Z6660,Z657,Z657⟩,(R u7 Z1997 7),(R u63 Z3231 63),(R (R Z5247 u36 36) u100 100)⟩,⟨⟨Z1089,(R Z7198 u80 80),Z1089,Z1089⟩,Z2275,Z3632,Z5510⟩⟩,⟨⟨⟨Z293,Z6004,Z293,Z293⟩,Z1447,Z2662,Z4796⟩,⟨⟨Z522,(R Z6332 u80 80),Z522,Z522⟩,(R u114 Z1757 114),(R u57 Z2945 57),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z6764 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u57 (R u45 Z2095 45) 57),Z3357,Z5283⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z7508,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R u126 Z2386 126),Z3722,Z5598⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5665 u36 36) u100 100),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u121 Z1268 121),Z2463,Z3833⟩,⟨⟨(R u1 Z389 1),Z6100,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u62 Z1519 62),(R (R u53 Z2743 53) u61 61),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u28 Z562 28),Z6476,(R u28 Z562 28),(R u28 Z562 28)⟩,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R u57 Z3021 57),(R (R (R (R Z5133 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u65 Z845 65),Z6918,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2198,Z3471,Z5366⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5750,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1339 u94 94) u122 122),(R u114 Z2590 114),Z3877⟩,⟨⟨Z461,Z6188,Z461,Z461⟩,(R u28 Z1611 28),(R u53 Z2826 53),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨(R u45 Z609 45),Z6592,(R u45 Z609 45),(R u45 Z609 45)⟩,Z1974,(R (R (R Z3119 u92 92) u122 122) u128 128),Z5219⟩,⟨⟨(R u87 Z961 87),Z7060,(R u87 Z961 87),(R u87 Z961 87)⟩,Z2246,Z3550,(R (R Z5443 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5930,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,(R Z1392 u92 92),Z2626,(R (R Z4755 u20 20) u84 84)⟩,⟨⟨Z486,Z6272,Z486,Z486⟩,(R u65 Z1692 65),Z2910,(R (R Z5073 u20 20) u84 84)⟩,⟨⟨Z685,Z6688,Z685,Z685⟩,(R Z2052 u36 36),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5255 u36 36) u100 100)⟩,⟨⟨Z1108,(R Z7299 u80 80),Z1108,Z1108⟩,Z2287,Z3649,Z5519⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z6020,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R Z1469 u61 61),Z2666,Z4828⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6376,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,(R (R Z1787 u3 3) u36 36),(R u121 Z2955 121),(R (R (R (R Z5103 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u7 Z723 7),Z6884,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2123 121),Z3382,Z5324⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z7682,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R u126 Z2393 126),Z3738,Z5612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5675 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1276 121),Z2482,Z3854⟩,⟨⟨(R u65 Z418 65),Z6120,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1556,(R u62 (R u53 Z2780 53) 62),Z4923⟩,⟨⟨(R u28 Z566 28),Z6500,(R u28 Z566 28),(R u28 Z566 28)⟩,Z1925,(R u57 Z3033 57),(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z6932 u80 80),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z2222,Z3498,Z5380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5772,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 Z1347 28),(R u114 Z2599 114),Z3881⟩,⟨⟨Z472,Z6212,Z472,Z472⟩,(R u28 Z1623 28),(R u63 (R u53 Z2836 53) 63),Z5012⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6612,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u7 Z1984 7),(R u126 (R u121 Z3157 121) 126),Z5233⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z7071 u80 80),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,Z2254,Z3589,Z5454⟩⟩,⟨⟨⟨Z247,Z5964,Z247,Z247⟩,(R u28 Z1398 28),Z2649,(R (R Z4759 u20 20) u84 84)⟩,⟨⟨Z491,Z6288,Z491,Z491⟩,(R u65 Z1700 65),(R Z2925 u128 128),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6715,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z2070,Z3323,Z5261⟩,⟨⟨(R Z1126 u94 94),(R Z7435 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2293 u100 100),Z3690,Z5546⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6032,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1496 u94 94),(R u114 Z2693 114),(R (R Z4838 u36 36) u100 100)⟩,⟨⟨Z547,Z6416,Z547,Z547⟩,(R Z1791 u3 3),(R u121 Z2959 121),(R (R (R (R Z5115 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z774,Z6888,Z774,Z774⟩,(R Z2157 u46 46),Z3388,(R (R Z5340 u36 36) u100 100)⟩,⟨⟨(R (R Z1205 u20 20) u23 23),Z7731,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R u45 Z2402 45),Z3762,Z5620⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5691 u36 36) u100 100),Z35,Z35⟩,Z1288,(R (R Z2505 u80 80) u128 128),Z3862⟩,⟨⟨(R u65 Z427 65),Z6144,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u63 Z1566 63),(R u62 Z2792 62),Z4934⟩,⟨⟨Z587,Z6516,Z587,Z587⟩,(R Z1950 u46 46),(R u121 Z3048 121),(R (R Z5190 u20 20) u84 84)⟩,⟨⟨(R u114 Z909 114),(R Z6942 u80 80),(R u114 Z909 114),(R u114 Z909 114)⟩,Z2233,Z3506,Z5415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5797,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1379,(R (R u114 Z2608 114) u122 122),Z3885⟩,⟨⟨Z478,(R Z6236 u80 80),Z478,Z478⟩,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z2878,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z6640,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,(R u7 Z1992 7),(R u126 Z3198 126),Z5240⟩,⟨⟨Z1077,Z7158,Z1077,Z1077⟩,Z2269,Z3611,Z5466⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5984,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z1406 28),Z2658,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R Z515 u3 3),(R Z6308 u80 80),(R Z515 u3 3),(R Z515 u3 3)⟩,(R (R Z1735 u36 36) u50 50),(R u57 Z2935 57),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z6733 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3351,Z5272⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z7457 u80 80),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3710,(R (R Z5587 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6048,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u62 Z1504 62),(R (R Z2717 u84 84) u100 100),(R (R Z4846 u36 36) u100 100)⟩,⟨⟨(R u28 Z552 28),Z6432,(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R u121 Z2963 121),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨Z782,Z6893,Z782,Z782⟩,Z2171,Z3425,(R (R Z5352 u36 36) u100 100)⟩,⟨⟨(R u87 Z1212 87),Z7843,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R u63 Z2411 63),Z3801,Z5635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5660 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1239 57),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z3827⟩,⟨⟨(R u7 Z343 7),Z6076,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u62 Z1515 62),(R u53 Z2735 53),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z557,Z6460,Z557,Z557⟩,(R u53 (R u45 Z1888 45) 53),Z3018,(R (R (R (R Z5128 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u1 Z823 1),Z6898,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2188 u122 122),Z3447,(R (R Z5360 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5735,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1322,(R u121 (R u114 Z2542 114) 121),Z3874⟩,⟨⟨Z440,(R Z6176 u80 80),Z440,Z440⟩,Z1606,(R u126 (R u114 Z2816 114) 126),Z4966⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z6580,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,Z1971,(R u28 Z3091 28),Z5211⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z7038 u80 80),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,Z2242,Z3545,(R (R Z5431 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z5866,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R Z1389 u92 92),Z2619,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z483,Z6260,Z483,Z483⟩,(R u1 Z1672 1),(R Z2899 u64 64),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z663,Z6664,Z663,Z663⟩,Z2030,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z1101,Z7287,Z1101,Z1101⟩,Z2278,Z3633,Z5511⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6008,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1450,Z2663,(R (R Z4801 u36 36) u100 100)⟩,⟨⟨Z529,(R Z6340 u80 80),Z529,Z529⟩,(R u114 Z1758 114),(R u57 Z2947 57),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z6789 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2112 121),Z3372,Z5295⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z7518,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R u126 Z2388 126),Z3733,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5669 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1270 121),Z2472,Z3835⟩,⟨⟨(R u1 Z392 1),Z6104,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u62 Z1520 62),(R (R u53 Z2744 53) u61 61),(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R u28 Z563 28),Z6480,(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u63 (R u57 Z3029 57) 63),(R (R (R (R Z5135 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u65 Z847 65),Z6919,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2207,Z3472,Z5371⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5754,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u114 Z2592 114),Z3878⟩,⟨⟨Z467,Z6192,Z467,Z467⟩,(R u28 Z1612 28),(R u63 (R u53 Z2827 53) 63),Z4981⟩,⟨⟨(R u45 Z615 45),Z6596,(R u45 Z615 45),(R u45 Z615 45)⟩,Z1975,(R (R (R Z3120 u92 92) u122 122) u128 128),Z5222⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7064,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2248,Z3551,(R (R Z5444 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z5942,(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,Z1393,Z2631,(R (R (R (R Z4756 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z487,Z6276,Z487,Z487⟩,(R u65 Z1694 65),Z2911,(R (R Z5075 u20 20) u84 84)⟩,⟨⟨Z687,Z6700,Z687,Z687⟩,(R Z2053 u36 36),Z3318,(R (R Z5256 u36 36) u100 100)⟩,⟨⟨Z1114,(R Z7303 u80 80),Z1114,Z1114⟩,(R Z2289 u100 100),Z3651,(R (R Z5522 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6024,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1470 u61 61),Z2671,Z4829⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z6392,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,(R (R Z1788 u3 3) u36 36),(R u121 Z2956 121),(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),Z6885,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2125 121),Z3384,Z5327⟩,⟨⟨Z1182,Z7686,Z1182,Z1182⟩,(R u126 Z2394 126),Z3739,Z5614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5677 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1277 121),Z2485,Z3858⟩,⟨⟨(R u65 Z421 65),Z6124,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u63 Z1557 63),(R u62 (R u53 Z2781 53) 62),Z4924⟩,⟨⟨Z574,Z6504,Z574,Z574⟩,Z1928,(R u57 Z3034 57),(R (R Z5148 u20 20) u84 84)⟩,⟨⟨(R u114 Z897 114),(R Z6933 u80 80),(R u114 Z897 114),(R u114 Z897 114)⟩,Z2224,Z3501,Z5383⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5780,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1349 28),(R u114 Z2602 114),Z3882⟩,⟨⟨Z473,Z6216,Z473,Z473⟩,(R Z1630 u64 64),(R u63 (R u53 Z2839 53) 63),Z5016⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z6628,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,(R u7 Z1986 7),(R u62 Z3192 62),(R (R Z5235 u36 36) u100 100)⟩,⟨⟨(R u87 Z1050 87),(R Z7073 u80 80),(R u87 Z1050 87),(R u87 Z1050 87)⟩,Z2255,Z3591,Z5457⟩⟩,⟨⟨⟨Z259,Z5968,Z259,Z259⟩,(R u28 Z1400 28),Z2651,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨Z493,Z6292,Z493,Z493⟩,(R u65 Z1701 65),(R Z2926 u128 128),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z6716 u80 80),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R (R Z2077 u100 100) u103 103),Z3326,Z5263⟩,⟨⟨(R Z1127 u94 94),(R Z7440 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2294 u100 100),Z3691,Z5549⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z6036,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,(R Z1497 u94 94),(R u114 Z2694 114),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨Z548,Z6420,Z548,Z548⟩,Z1805,(R u121 Z2960 121),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨Z777,Z6889,Z777,Z777⟩,(R Z2159 u46 46),Z3390,Z5341⟩,⟨⟨(R Z1206 u23 23),Z7732,(R Z1206 u23 23),(R Z1206 u23 23)⟩,(R u63 (R u45 Z2404 45) 63),Z3763,Z5622⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5705 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u28 Z1291 28),(R (R Z2506 u80 80) u128 128),Z3863⟩,⟨⟨(R u65 Z428 65),Z6148,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1574 u23 23),(R u126 (R u114 Z2809 114) 126),Z4938⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z6520,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,Z1951,(R u121 Z3058 121),Z5194⟩,⟨⟨(R u114 Z910 114),Z6955,(R u114 Z910 114),(R u114 Z910 114)⟩,Z2236,Z3517,Z5418⟩⟩,⟨⟨⟨Z87,Z5799,Z87,Z87⟩,Z1381,(R (R u114 Z2610 114) u122 122),Z3886⟩,⟨⟨Z479,Z6240,Z479,Z479⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),Z2885,(R (R (R (R Z5061 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z652,Z6644,Z652,Z652⟩,(R u7 Z1993 7),(R u126 Z3207 126),Z5242⟩,⟨⟨Z1079,Z7163,Z1079,Z1079⟩,Z2271,Z3613,Z5468⟩⟩,⟨⟨⟨Z290,Z5988,Z290,Z290⟩,(R u28 Z1407 28),Z2659,Z4773⟩,⟨⟨(R Z517 u3 3),(R Z6316 u80 80),(R Z517 u3 3),(R Z517 u3 3)⟩,(R u114 Z1744 114),(R u57 Z2936 57),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),Z6744,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2083,Z3352,Z5274⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z7458 u80 80),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3713,(R (R Z5588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6052,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u62 Z1507 62),(R u53 Z2720 53),(R (R Z4847 u36 36) u100 100)⟩,⟨⟨Z553,Z6436,Z553,Z553⟩,(R (R Z1817 u67 67) u103 103),(R (R u121 Z2964 121) u122 122),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z783,Z6894,Z783,Z783⟩,Z2173,Z3427,(R (R Z5353 u36 36) u100 100)⟩,⟨⟨(R u87 Z1217 87),Z7844,(R u87 Z1217 87),(R u87 Z1217 87)⟩,(R u63 (R u45 Z2413 45) 63),Z3803,Z5636⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19357 ok19357)
