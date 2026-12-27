import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36411 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 8265060165114212745244) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027664488512300269574) (lf 14362165334) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108012517094375590) (lf 5460866824533992112136) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 86321394720901) (lf 123151744958471) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 8412679160297501147176) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1026937270387376212) (lf 5302214727) (lf 5302214727)) (node (lf 17181843632) (lf 7969786150348663422988) (lf 17181843632) (lf 17181843632))) (node (node (lf 945840594210685075) (lf 123152416636939) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 132503030833321) (lf 7896026217641687826484) (lf 132503030833321) (lf 132503030833321)) (node (lf 8191327264458147414166) (lf 1130507969201946632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007261) (lf 765699904562872352) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 1026937269984591896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150619963546) (lf 8265060179407863906358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160269340878) (lf 1130500274231050272) (lf 123160269340878) (lf 123160269340878)) (lf 3211559))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 8412724189696705167388) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564237449) (lf 131956697071716) (lf 14564237449) (lf 14564237449)) (node (lf 7315742795) (lf 792708304429416456) (lf 7315742795) (lf 7315742795))) (node (node (lf 253963) (lf 963864884028997643) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 720657309608706068) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519248530) (lf 1026913080728420376) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 1130507969470382092) (lf 123709622509781) (lf 123709622509781)) (node (lf 3219847) (lf 909823886718533668) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025421) (lf 1117015860944044056) (lf 33537051025421) (lf 33537051025421)) (node (lf 12684992669) (lf 123157785346106) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212121) (lf 138003608223780) (lf 123710025212121) (lf 123710025212121)) (lf 3326257))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 9150359772062875484200) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113813212455107) (lf 1008918473160212556) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693613) (lf 5682263784414951669772) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 1106010) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 918828888023990316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632852) (lf 131948912394330) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 972858889278717972) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 954862082686615576) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65425170161703) (lf 1026919677798596660) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765561280206010400794) (lf 1130514567077117972) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162383) (lf 7231979454286396899370) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615890572) (lf 8412471988117571960860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730115) (lf 1116994970223067194) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 138000118448170) (lf 15504007363) (lf 15504007363)) (lf 3162431))) (node (node (node (lf 9739988966106397196292) (lf 3473789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786647049) (lf 11275026472) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 9150666036628746534988) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181492303) (lf 6272586616372495335436) (lf 7181492303) (lf 7181492303))) (node (node (lf 10805715081) (lf 1080976068271767563) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 94565114265644) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 1117019159479009382) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754200477940) (lf 8191327228716233981974) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48929945329673) (lf 1116994970222805016) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120508441) (lf 1116991671688314932) (lf 8120508441) (lf 8120508441)) (node (lf 14832804045) (lf 137998776467478) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 8191327257303536304202) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 8264961085922410414108) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 126457528238156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 134155788370116) (lf 1130525565012131902) (lf 134155788370116) (lf 134155788370116)) (lf 3457357)))) (node (node (node (node (lf 286727) (lf 3473755) (lf 286727) (lf 286727)) (node (lf 123156108132496) (lf 954848888949997596) (lf 123156108132496) (lf 123156108132496)) (node (lf 98531217821735768159698950) (lf 15301640282) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 5534689829625983565832) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 774704900767711243) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 92366091010088) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 647239) (lf 9150621005030519259220) (lf 647239) (lf 647239)) (node (lf 974931) (lf 855760901994168332) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 131948912394251) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328744) (lf 837768492777685044) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798001593970114710) (lf 137997836943368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1810621) (lf 855771897110446112) (lf 1810621) (lf 1810621))) (node (node (lf 837756402579759250) (lf 1117009263874179096) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094124085) (lf 8486466144289054965814) (lf 4094124085) (lf 4094124085)) (node (lf 1008928926440472734) (lf 1130512368859136032) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1026906484061798428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760544960648) (lf 136354877866086) (lf 118760544960648) (lf 118760544960648)) (node (lf 7181459499) (lf 747672311913824264) (lf 7181459499) (lf 7181459499))) (node (node (lf 647199) (lf 94565113888779) (lf 647199) (lf 647199)) (node (lf 59926672416811) (lf 8855274919476792344620) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 1117010363385987158) (lf 6107619411) (lf 6107619411)) (node (lf 991349) (lf 891794094777729044) (lf 991349) (lf 991349))) (node (node (lf 1237015) (lf 1116985074618007576) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 918833287144243252) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 137998105182220) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178761) (lf 909831583300042788) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 126450951569432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228341791) (lf 131953878499386) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564942040) (lf 1130507971215212582) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 810740299017388072) (lf 1384489) (lf 1384489)) (node (lf 13826097355) (lf 8412724216084984234060) (lf 13826097355) (lf 13826097355)) (node (lf 16175177901) (lf 6272559594774731063308) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 15435874315) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 918828889097732140) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 9150612004428334268512) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 7969687076654419230742) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768341) (lf 1035926877187244056) (lf 18143619768341) (lf 18143619768341)) (node (lf 135252682399910) (lf 1116991671688183860) (lf 135252682399910) (lf 135252682399910)) (node (lf 6241869909) (lf 1130491477466808342) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 8191264189316566958122) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 774704904928591900) (lf 4228128799) (lf 4228128799)) (node (lf 6644392003) (lf 8855464078357723643962) (lf 6644392003) (lf 6644392003)) (node (lf 57731139264549) (lf 1130507971886301232) (lf 57731139264549) (lf 57731139264549)) (lf 3350935))) (node (node (node (lf 11342520453) (lf 3383707) (lf 11342520453) (lf 11342520453)) (node (lf 57727112224777) (lf 11275157544) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 8855401042256591503444) (lf 112713566560397) (lf 112713566560397)) (node (lf 843855) (lf 7969714092754625363980) (lf 843855) (lf 843855))) (node (node (lf 1204243) (lf 1080980466318344203) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 1008900881645305900) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 137999045009434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 892989) (lf 7453232287984164061210) (lf 892989) (lf 892989))) (node (node (lf 5972959257) (lf 737304) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 112162400469046) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 1130496975293464602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 999917871512141912) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 112160655638556) (lf 14966579351) (lf 14966579351)) (node (lf 14295867589) (lf 117661971955796) (lf 14295867589) (lf 14295867589)) (node (lf 57731273482311) (lf 138001997496390) (lf 57731273482311) (lf 57731273482311)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 954848890023739420) (lf 2885984291) (lf 2885984291)) (node (lf 15503843527) (lf 16643981402) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 7010438362724686807048) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918820095555379332) (lf 1035920280117379083) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816082665643) (lf 8855473075661373751336) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 1026938369496268886) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 8191327223218675843084) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 837755296490422296) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961228892078224) (lf 116560312827956) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106603545) (lf 1130485979237498892) (lf 48934106603545) (lf 48934106603545)) (node (lf 778303) (lf 972865487422292000) (lf 778303) (lf 778303))) (node (node (lf 102265185853586) (lf 1035945568885194776) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094074909) (lf 1008906379203444790) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018337) (lf 1130525562998865952) (lf 53332690018337) (lf 53332690018337)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3441003) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 1080949679992946716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50032947060803) (lf 954875277229064268) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194667) (lf 7453277314084833198088) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302673) (lf 12080701492) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651596) (lf 11543461932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 123152416637018) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 7453232284685629177876) (lf 2040053) (lf 2040053))) (node (node (lf 84023517438318590189256710) (lf 918828887084204056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16376045716) (lf 8486457135990288580660) (lf 16376045716) (lf 16376045716)) (node (lf 16711950553) (lf 1130491477332590612) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 999906875724562468) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 1117024657037197336) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 954865382698156090) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214430691488) (lf 137999850012710) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277113))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 837761895707918376) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 9150593979034708475980) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994217999302828) (lf 7305577262904345001996) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288473609) (lf 16107044875) (lf 3288473609) (lf 3288473609)) (node (lf 401455) (lf 8486457131592242069548) (lf 401455) (lf 401455)) (node (lf 9003002018649834406036) (lf 1080987063388291168) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781975) (lf 972859988789985302) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797335) (lf 12214255640) (lf 2214797335) (lf 2214797335)) (node (lf 3691421721) (lf 8855446060660679245876) (lf 3691421721) (lf 3691421721)) (node (lf 6510321741) (lf 1130500273559961622) (lf 6510321741) (lf 6510321741)) (node (lf 3227925) (lf 972874282441506864) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 810733700873879580) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1080966172667363386) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 1130522265537675312) (lf 57731139018789) (lf 57731139018789)) (lf 3211591))) (node (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 7046766601) (lf 7896125290236420390952) (lf 7046766601) (lf 7046766601)) (node (lf 1062962225558880396) (lf 116555346821204) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584161841) (lf 999876089398722572) (lf 7584161841) (lf 7584161841))) (node (node (lf 3422740499) (lf 1035945568885194763) (lf 3422740499) (lf 3422740499)) (node (lf 11216124826914795126824) (lf 8855464070661142249516) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122610110881943) (lf 138001460928574) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056429) (lf 7969903251635556663322) (lf 2056429) (lf 2056429))) (node (node (lf 32437539397651) (lf 868376) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834534455804051498) (lf 123157516910646) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338135) (lf 1130512368456482842) (lf 6510338135) (lf 6510338135)) (lf 3178785)) (node (node (lf 18144022470681) (lf 123155772080156) (lf 18144022470681) (lf 18144022470681)) (node (lf 14295801989) (lf 126458065109076) (lf 14295801989) (lf 14295801989)) (node (lf 7986798663) (lf 999910175803162698) (lf 7986798663) (lf 7986798663)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1026906483659063324) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 131956428636256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 7010483398720960593928) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 139275) (lf 11543830572) (lf 139275) (lf 139275)) (node (lf 95669055742114) (lf 98967589650476) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396716465226540220432) (lf 1117010363385856086) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007267) (lf 7969669061156398088212) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 85769020735512) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769429) (lf 137998104821772) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248952545) (lf 882798990016725028) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537319477275) (lf 1026943867054456856) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685107373) (lf 112162668904506) (lf 12685107373) (lf 12685107373)) (node (lf 53332287299617) (lf 138001460477988) (lf 53332287299617) (lf 53332287299617)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 94569274638376) (lf 100617059377319) (lf 100617059377319)) (node (lf 99739700883462732043010058) (lf 954875278302806092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194661) (lf 972852292208951304) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433735) (lf 13690830859) (lf 1433735) (lf 1433735)) (node (lf 130304007577771) (lf 11543593004) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972369477) (lf 1117018059967332442) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 7969876226739257507860) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 1080958476085461016) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309015) (lf 963869282344288308) (lf 4228309015) (lf 4228309015)) (node (lf 50033349713947) (lf 1130500273425743892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 999917870841004068) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 7527028272577902870556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015575691422) (lf 9150548933142830039098) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 1130500274902138922) (lf 7181492323) (lf 7181492323)) (lf 3440955))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 9150422822457658785832) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 1035940071595622476) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584178223) (lf 8191020978444014092300) (lf 7584178223) (lf 7584178223))) (node (node (lf 5436219409) (lf 1008918475777507404) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 8486466138791496826924) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 9150621013826612281444) (lf 1761367) (lf 1761367)) (node (lf 8121147497) (lf 7969849206241004863510) (lf 8121147497) (lf 8121147497))) (node (node (lf 5972893719) (lf 1116992771199516696) (lf 5972893719) (lf 5972893719)) (node (lf 8120623129) (lf 9150611980239078457396) (lf 8120623129) (lf 8120623129)) (node (lf 6241755165) (lf 1130514567211335702) (lf 6241755165) (lf 6241755165)) (node (lf 3293463) (lf 104460584615998) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 810733701947621404) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1130512370872401982) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663))) (node (node (node (lf 42334217805837) (lf 100064618266648) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768366002312) (lf 8412670153098246389800) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436465227) (lf 1008922871877861460) (lf 5436465227) (lf 5436465227)) (node (lf 17181843692) (lf 7453250294686092181516) (lf 17181843692) (lf 17181843692))) (node (node (lf 14161191059) (lf 131948912263179) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526761) (lf 1080958476085968940) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 1130488177992351752) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105581) (lf 765699900402073632) (lf 2105581) (lf 2105581))) (node (node (lf 50031738707987) (lf 112157300195352) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559979) (lf 131953610063926) (lf 105016045559979) (lf 105016045559979)) (node (lf 6376087583) (lf 137999044902938) (lf 6376087583) (lf 6376087583)) (lf 3293473)) (node (node (lf 10625473221738958618640) (lf 131951865233436) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311429) (lf 14362034262) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 16845176912) (lf 135805189808295) (lf 135805189808295)) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 88521290514576) (lf 8412634117704157593628) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736546106338197510) (lf 131955757547606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135255433986214) (lf 630578717038575624) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 112710479126669) (lf 123151744958475) (lf 112710479126669) (lf 112710479126669)) (node (lf 32438747504683) (lf 963862686348263464) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 8855464092651374805076) (lf 6375989323) (lf 6375989323)) (node (lf 140753663525040) (lf 792710507210866700) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1220629) (lf 1117015860944044043) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 9150404814656219037748) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571222) (lf 1130514566271811592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007229) (lf 792721502327144480) (lf 2007229) (lf 2007229))) (node (node (lf 102815008792731) (lf 1035944469373550616) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126003273486385306) (lf 954863182601158710) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1008928926440472734) (lf 855771897982861344) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227943))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 1008892085552283676) (lf 55528357437477) (lf 55528357437477)) (node (lf 14497136836) (lf 136354743648356) (lf 14497136836) (lf 14497136836)) (node (lf 7315742763) (lf 909801896485879816) (lf 7315742763) (lf 7315742763))) (node (node (lf 385035) (lf 94564040146955) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 8855256905078282829868) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 7969714097152671875092) (lf 2056403) (lf 2056403))) (node (node (lf 954862087049461892) (lf 1035920280117379096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187605) (lf 918833286070501428) (lf 3557187605) (lf 3557187605)) (node (lf 14564384981) (lf 1130511268005314572) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 972874282441244708) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 125351439925272) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 16845176868) (lf 141302345490649) (lf 141302345490649)) (lf 3309875))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 98967321215016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113263389532354) (lf 1026932871938129996) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315497005) (lf 5903624713299868942348) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837191354318982) (lf 737291) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486540) (lf 8265060173910305767468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974708232082422267924) (lf 136347495776346) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974935) (lf 999880487445594132) (lf 974935) (lf 974935))) (node (node (lf 963870385950048390) (lf 963869282075574296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 1035926877187555380) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 137998642053140) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211535) (lf 8191210146121038413866) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 9150341751067296202780) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1008908578226700346) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1130522265135022122) (lf 15504007331) (lf 15504007331)) (lf 3244351))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128485) (lf 123156577386536) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947084) (lf 8265105231896812109908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7181492271) (lf 7453178237092054122508) (lf 7181492271) (lf 7181492271))) (node (node (lf 11879456905) (lf 963886877550231636) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 1080958476085837868) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 9150666050922397696102) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437720) (lf 7969714100451206758426) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5972893717) (lf 13690830872) (lf 5972893717) (lf 5972893717)) (node (lf 1405152774043533336) (lf 9150666023434607001652) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 14832803997) (lf 1130491477735243802) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 972888577166475338) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 102265050841116) (lf 12819095707) (lf 12819095707)) (node (lf 14295802051) (lf 13691076684) (lf 14295802051) (lf 14295802051)) (node (lf 1099008066820260036) (lf 138001460822078) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 123156108116112) (lf 8265096193911231774748) (lf 123156108116112) (lf 123156108116112)) (node (lf 14430036163) (lf 15435874394) (lf 14430036163) (lf 14430036163)) (node (lf 57731273498665) (lf 5903624711100845686792) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552835717) (lf 774711497837576203) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 1080956277062582312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 778319) (lf 1080980466318524500) (lf 778319) (lf 778319)) (node (lf 974899) (lf 909804095912099852) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 136348502524010) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 8412553066105004310580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777753) (lf 666609718516678668) (lf 1777753) (lf 1777753)) (node (lf 9445858999802391134396) (lf 882793493264105504) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 86871888846994) (lf 117653784674328) (lf 86871888846994) (lf 86871888846994)) (node (lf 4094124077) (lf 9150548930943806783542) (lf 4094124077) (lf 4094124077)) (node (lf 122609909481630) (lf 1130514567882424352) (lf 122609909481630) (lf 122609909481630)) (lf 3162411))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8855464061865049227292) (lf 1368103) (lf 1368103)) (node (lf 14497136776) (lf 16107044970) (lf 14497136776) (lf 14497136776)) (node (lf 7181262891) (lf 6494019600652427411464) (lf 7181262891) (lf 7181262891))) (node (node (lf 647215) (lf 1080958476085461003) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 9150666042126304673878) (lf 14430150867) (lf 14430150867)) (node (lf 958565) (lf 909808493555646484) (lf 958565) (lf 958565))) (node (node (lf 47830836387863) (lf 819749693805658136) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025196665124454420) (lf 8855355988668131672116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711885015) (lf 1130525561656688652) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 104460584468516) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736230924) (lf 1117019159478976536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11732412989545260630046) (lf 136351925076026) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1013431976714764448) (lf 1130511269750145062) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178809))) (node (node (node (lf 882786900221427845) (lf 3375481) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26940786663461) (lf 100066832859176) (lf 26940786663461) (lf 26940786663461)) (node (lf 13691871426) (lf 8486511192379956658252) (lf 13691871426) (lf 13691871426)) (node (lf 15906676941) (lf 6493920523659648335884) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 868359) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 8855355984270085161004) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1035951066711900256) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 7010483406417541988374) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 98963160465432) (lf 13745439023113) (lf 13745439023113)) (node (lf 135252682399894) (lf 8412724202890844700724) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241869901) (lf 137998775910422) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 909820590197129258) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 8855211860285916020764) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 9150611983537613340730) (lf 13356277955) (lf 13356277955)) (node (lf 59930162520101) (lf 1130512369932877872) (lf 59930162520101) (lf 59930162520101)) (lf 3547567))) (node (node (node (lf 11342585993) (lf 3408255) (lf 11342585993) (lf 11342585993)) (node (lf 3288670217) (lf 131952670539816) (lf 3288670217) (lf 3288670217)) (node (lf 121509793849485) (lf 9150548947436481200212) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521123394619293742) (lf 765688905285795852) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 1543675923) (lf 117656804606038) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8855446056262632734764) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 16845283364) (lf 119311441748167) (lf 119311441748167)) (node (lf 761917) (lf 7453250302382673575962) (lf 761917) (lf 761917))) (node (node (lf 5972893705) (lf 15033171992) (lf 5972893705) (lf 5972893705)) (node (lf 33539064422427) (lf 116560447045686) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034767) (lf 1130500273828397082) (lf 53332690034767) (lf 53332690034767)) (lf 3440925)) (node (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 15369609413) (lf 14227816532) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 1130525565549002822) (lf 7047274567) (lf 7047274567)) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 8855392004271011168284) (lf 2886000675) (lf 2886000675)) (node (lf 15503909063) (lf 125359358771296) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227497) (lf 7969669054559328321544) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 918828891648401540) (lf 1080956277062172679) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102815948431523) (lf 1080956277062713384) (lf 102815948431523) (lf 102815948431523)) (node (lf 122059683872966) (lf 1035945568885227606) (lf 122059683872966) (lf 122059683872966)) (node (lf 13651122103079349665842) (lf 972854492306014220) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117110136283283) (lf 10469212184) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1130488178260787212) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014640521278) (lf 909818389160312868) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1286173) (lf 1080981565829988376) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 9150611981338590085174) (lf 4094009373) (lf 4094009373)) (node (lf 53332689952801) (lf 137999849668644) (lf 53332689952801) (lf 53332689952801)) (lf 3457325))) (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1116978477548781596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 8265096220299510841420) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742821) (lf 7969786148149640167432) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 12080021515) (lf 1433745) (lf 1433745)) (node (lf 90673421238057828838834188) (lf 123156845821996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 1117015860944044122) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 7453250299084138692628) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546404981246148614) (lf 954857684640038936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 954862084163272756) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 137998641692692) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326217) (lf 972888576092618788) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 6346436651858344083484) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015844192430) (lf 9150539925943575281722) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859683) (lf 1130522264866586662) (lf 1859683) (lf 1859683)) (lf 3309881))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 8486340035802906968104) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140427) (lf 1026932872340865100) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584178279) (lf 7453151215494289850380) (lf 7584178279) (lf 7584178279))) (node (node (lf 5435957257) (lf 16643981319) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 954857686116761644) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1117015860944126048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 7010555464011580047382) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 954863182198259736) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120623157) (lf 9150593965840568942644) (lf 8120623157) (lf 8120623157)) (node (lf 6510321693) (lf 1130507970141470742) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 972874283515314224) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 8264952078723155656732) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 1116994970223198266) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 1130525564072607792) (lf 59930162274341) (lf 59930162274341)) (lf 3227975))) (node (node (node (lf 352267) (lf 3539327) (lf 352267) (lf 352267)) (node (lf 97318121824393) (lf 8265060171711282511912) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472097464460) (lf 1117009263874228308) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7583965233) (lf 76972793561100) (lf 7583965233) (lf 7583965233))) (node (node (lf 3422773267) (lf 117654858416139) (lf 3422773267) (lf 3422773267)) (node (lf 91882494582086001678942224) (lf 9150611975841031946284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 138002266234954) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056413) (lf 972862187813601306) (lf 2056413) (lf 2056413))) (node (node (lf 50029725442067) (lf 16107044888) (lf 50029725442067) (lf 50029725442067)) (node (lf 11584834534455804051482) (lf 125356540198966) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338079) (lf 1130514567479771162) (lf 6510338079) (lf 6510338079)) (lf 3211553)) (node (node (lf 18143888220177) (lf 125354795368476) (lf 18143888220177) (lf 18143888220177)) (node (lf 15369543813) (lf 14227947604) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 1130525565817438282) (lf 6912794663) (lf 6912794663)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 85769021243420) (lf 15235080355) (lf 15235080355)) (node (lf 14564253893) (lf 136354475212896) (lf 14564253893) (lf 14564253893)) (node (lf 13282196226605860044840) (lf 8191075019440519381000) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 253969) (lf 11543085067) (lf 253969) (lf 253969)) (node (lf 102266259734699) (lf 7527082324569524437036) (lf 102266259734699) (lf 102266259734699)) (node (lf 101553901350691461298487312) (lf 8412724221582542372950) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056439) (lf 8191029990041315360788) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283269) (lf 11274616856) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 1130494775330652172) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303889133792) (lf 909820588183601188) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 51129505521691) (lf 1035951066443415576) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685107357) (lf 116560715481146) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738600517712) (lf 138001997414436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 8412490009113151242280) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 8855392030659290234956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 8191327221019652587528) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695879) (lf 14228185172) (lf 1695879) (lf 1695879)) (node (lf 130303739125901) (lf 131952938975276) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 126450951569498) (lf 46734814781461) (lf 46734814781461)) (node (lf 991351) (lf 7969885233938512265236) (lf 991351) (lf 991351))) (node (node (lf 118209782145171) (lf 1116987273641295896) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691307031) (lf 8265105214304626065460) (lf 3691307031) (lf 3691307031)) (node (lf 12765570287955625001034) (lf 1130507970007253012) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260685) (lf 7453277330577507614758) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939732) (lf 7822176177757792567324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 860289795624386718) (lf 1035930175722438714) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504023779) (lf 1130507971483648042) (lf 15504023779) (lf 15504023779)) (lf 3506491))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 112161460944936) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710733) (lf 9150621000632472748108) (lf 59928551710733) (lf 59928551710733)) (node (lf 925799) (lf 666609717644263436) (lf 925799) (lf 925799))) (node (node (lf 9731940489) (lf 1026932871938015243) (lf 9731940489) (lf 9731940489)) (node (lf 385063) (lf 9150548925446248644652) (lf 385063) (lf 385063)) (node (lf 52232775721031) (lf 1080989262411546724) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032793) (lf 8191210135125922136086) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143619751945) (lf 12482723864) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557105689) (lf 1035926877456089140) (lf 3557105689) (lf 3557105689)) (node (lf 15101305045) (lf 137998776270870) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 999906875724660804) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 100066027552796) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 13690945612) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304034852) (lf 1130514569895690302) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195211))) (node (node (node (lf 80999653353768227677749252) (lf 196615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11342758024) (lf 9150539916047970631720) (lf 11342758024) (lf 11342758024)) (node (lf 5436465223) (lf 8855446078252865290324) (lf 5436465223) (lf 5436465223)) (node (lf 140753663525040) (lf 765688907835981836) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10403111059) (lf 1026943867054456843) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 1116987273641803820) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068487) (lf 1130491476527284232) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105565) (lf 909815090625413152) (lf 2105565) (lf 2105565))) (node (node (lf 85231410240267290920763402) (lf 1080976068271767576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 136351656640566) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054863) (lf 137999446999072) (lf 6376054863) (lf 6376054863)) (lf 3326241)) (node (node (lf 87046200935750735069642768) (lf 136349911810076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 123159664394326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135255434215622) (lf 134704670769240) (lf 135255434215622) (lf 135255434215622)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 1008894837821505680) (lf 918820093004709916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736550504384708614) (lf 136353804124246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1108012517094375590) (lf 6272523563778688778248) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552868493) (lf 126452897726488) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827026571307) (lf 9150548923247225389096) (lf 58827026571307) (lf 58827026571307)) (node (lf 647243) (lf 9150611997831264501844) (lf 647243) (lf 647243)) (node (lf 974965) (lf 7231979437793722482700) (lf 974965) (lf 974965))) (node (node (lf 29139004497941) (lf 125351439925259) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030800529) (lf 102266661453876) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076770979996205891734) (lf 137997836746760) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1941725) (lf 855771895499833376) (lf 1941725) (lf 1941725))) (node (node (lf 102814874558611) (lf 116555346771992) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004372998013082) (lf 8265096208204882935862) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160269340830) (lf 1130507970812559392) (lf 123160269340830) (lf 123160269340830)) (lf 3260711))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 9150593952646429409308) (lf 55528894308389) (lf 55528894308389)) (node (lf 118760544960648) (lf 15435907174) (lf 118760544960648) (lf 118760544960648)) (node (lf 59930565173291) (lf 74773770305544) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 647179) (lf 1008900880973791243) (lf 647179) (lf 647179)) (node (lf 33538393350187) (lf 102266124582956) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107603027) (lf 8855473100950141190230) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 8191075026037589147668) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957683957892) (lf 92366090600472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074917) (lf 8265060178308352278580) (lf 4094074917) (lf 4094074917)) (node (lf 136903762043093) (lf 1130512367516958732) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 96764002959396) (lf 3318163) (lf 3318163))) (node (node (lf 33537319477269) (lf 1080989262411497496) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341815) (lf 126456320278586) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179297) (lf 1130496976098770982) (lf 123710025179297) (lf 123710025179297)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707362447494) (lf 810740297943646248) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 113263389532354) (lf 112157300310092) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175177957) (lf 666609713080860684) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 15033171979) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674252) (lf 8412634126500250615852) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726246480931749908) (lf 1026943867457142880) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 8191327227616722354196) (lf 974903) (lf 974903))) (node (node (lf 963870386419851398) (lf 1008905279020367896) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135801968320663) (lf 98963160776756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1130525562193559572) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 855777394668585002) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 94568469331996) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 9150593969139103825978) (lf 5570617411) (lf 5570617411)) (node (lf 1035953273856082082) (lf 1130525563669954602) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277119))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751766537) (lf 125355600674856) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939107644646129676) (lf 8486466160781729382484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 876623) (lf 7969687071156861091852) (lf 876623) (lf 876623))) (node (node (lf 11879587985) (lf 1008922873824018516) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 1116987273641672748) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 1117024657037197418) (lf 65426780905495) (lf 65426780905495)) (node (lf 140754200461528) (lf 909811792090529818) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 2214797321) (lf 14227767320) (lf 2214797321) (lf 2214797321)) (node (lf 1405189058061565992) (lf 102266795671606) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 14832738461) (lf 137999044345882) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 999917870841004112) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 7822257242551085383708) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 131955086458956) (lf 15369543875) (lf 15369543875)) (node (lf 134156258156740) (lf 1130512371275055172) (lf 134156258156740) (lf 134156258156740)) (lf 3178833)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 868442) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 7969660047360073564168) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552966797) (lf 11275395112) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 8412724196293774934056) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1117009263874359380) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 909804097522712588) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 136347495776267) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 837768493851426868) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348821) (lf 1103463281961631756) (lf 53332287348821) (lf 53332287348821)) (node (lf 974943) (lf 7969876233336327274528) (lf 974943) (lf 974943))) (node (node (lf 102265185861787) (lf 1008923970718318616) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094124061) (lf 1008906378532306998) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 137999447359520) (lf 1843297) (lf 1843297)) (lf 3195179))) (node (node (node (lf 873787397950718084) (lf 3342697) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 1035913683316555804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14497120392) (lf 16643981418) (lf 14497120392) (lf 14497120392)) (node (lf 13355929156955920744490) (lf 7453250292487068925960) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81605370723245044590002182) (lf 1116987273641295883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1026943867054456922) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 81369229459476) (lf 958549) (lf 958549))) (node (node (lf 47832447000599) (lf 837764092583575576) (lf 47832447000599) (lf 47832447000599)) (node (lf 16376103093) (lf 9150503893848021368884) (lf 16376103093) (lf 16376103093)) (node (lf 15101272277) (lf 1130485979774369812) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 891820483057057828) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 131948912394264) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 8486421110491804434490) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564941984) (lf 1130512369261789222) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211577))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 2751782949) (lf 102265856147496) (lf 2751782949) (lf 2751782949)) (node (lf 13826089154) (lf 1008918473831350348) (lf 13826089154) (lf 13826089154)) (node (lf 15906676909) (lf 7010429357724455305228) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 868363) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 9150503889449974857772) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 8855473106447699329120) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 8191075027137100775446) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910037) (lf 1080962874132037656) (lf 1677910037) (lf 1677910037)) (node (lf 135252212498582) (lf 8486511179185817124916) (lf 135252212498582) (lf 135252212498582)) (node (lf 6241869853) (lf 1130494776001740822) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 972870984980430890) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 98966515908636) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1035930175990972474) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971973) (lf 1130514568956166192) (lf 59930430971973) (lf 59930430971973)) (lf 3178821))) (node (node (node (lf 756683911430455428) (lf 3441023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7046832169) (lf 136350717116456) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472097464516) (lf 1008922871206723668) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 909804095509135372) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 1008923973335646294) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 9150593961442522431532) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 137999850315814) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711431637323710524) (lf 7969786158045244817434) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1269787) (lf 15301640216) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 117659958689846) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 1130507970409906202) (lf 6510338139) (lf 6510338139)) (lf 3490077)) (node (node (lf 8191210140627843104918) (lf 117658213859356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931077) (lf 123159530176596) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 138002265931850) (lf 7047274535) (lf 7047274535)) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 9150539909450900865052) (lf 3422904355) (lf 3422904355)) (node (lf 127008023044291) (lf 126458870415456) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 8191029983444245594120) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828892453732493) (lf 1080956277062172683) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816082649251) (lf 1116985074618548264) (lf 102816082649251) (lf 102816082649251)) (node (lf 62128917192781) (lf 117654858448982) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 5903633724897170210836) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626117) (lf 1026906483658555416) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 12080332852) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 720652914045222924) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018097) (lf 972868784883023908) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888236565) (lf 1117010363385823256) (lf 18143888236565) (lf 18143888236565)) (node (lf 11658617006051033448476) (lf 1116992771199942710) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 53332555800657) (lf 138000118136868) (lf 53332555800657) (lf 53332555800657)) (lf 3506477))) (node (node (node (lf 4630585349) (lf 3506539) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707747) (lf 9150666010240467468316) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979639883) (lf 8412670172889455689804) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742797) (lf 7969849198544423469064) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307602444) (lf 125355869110316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 963886882651390098) (lf 125351439925338) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007253) (lf 7969786154746709934100) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279848181766) (lf 94564040146968) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405335) (lf 8855392017465150701620) (lf 3691405335) (lf 3691405335)) (node (lf 51133398212635) (lf 1130494775867523092) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 118753162035236) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 6862945485923151052828) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015844192414) (lf 963872580879171642) (lf 105015844192414) (lf 105015844192414)) (node (lf 6913040483) (lf 1130525563401519142) (lf 6913040483) (lf 6913040483)) (lf 3359035))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 837761896781660200) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 8855464088253328293964) (lf 59928820162635) (lf 59928820162635)) (node (lf 925803) (lf 666609716033650700) (lf 925803) (lf 925803))) (node (node (lf 3288604689) (lf 16644104312) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 8855392013067104190508) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 9150666047623862812768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 7231979443291280621590) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910025) (lf 1008906378532012056) (lf 1677910025) (lf 1677910025)) (node (lf 3691323417) (lf 1026919678201331764) (lf 3691323417) (lf 3691323417)) (node (lf 6241820749) (lf 1130511268676403222) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 882809987549134910) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 8412526031313100505116) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 9150666026733141884986) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 138000521297968) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743))) (node (node (node (lf 614411) (lf 92361661284363) (lf 614411) (lf 614411)) (node (lf 96768366002312) (lf 7896161319033439420456) (lf 96768366002312) (lf 96768366002312)) (node (lf 1062970472097415308) (lf 8412724220483030745172) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695761) (lf 7453232280287582666764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 123154362794074) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 1035922479409578028) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441649815) (lf 138003608412254) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056381) (lf 8191327230915257237530) (lf 2056381) (lf 2056381))) (node (node (lf 50031738724379) (lf 16643981336) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455803985946) (lf 126456051843126) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376087639) (lf 137999044706330) (lf 6376087639) (lf 6376087639)) (lf 3244321)) (node (node (lf 53328528777241) (lf 126454307012636) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 131955623329876) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214755541699262988326) (lf 138002266128458) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1080949679992815644) (lf 15235113123) (lf 15235113123)) (node (lf 13356277897) (lf 126459138850916) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860028456) (lf 747672307484622856) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 385041) (lf 918828887084204043) (lf 385041) (lf 385041)) (node (lf 102266125508770) (lf 810742498040643628) (lf 102266125508770) (lf 102266125508770)) (node (lf 12396716473473078771728) (lf 8486511197877514797142) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 7969687075554907602964) (lf 2023651) (lf 2023651))) (node (node (lf 810733704834072708) (lf 954855485616750616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959840787) (lf 12080463924) (lf 3959840787) (lf 3959840787)) (node (lf 66526426865689) (lf 1130496974353940492) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 972870983906312228) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 123152416636952) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 117660227125306) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517664) (lf 138002265882660) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 774711501998358568) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385855918090) (lf 9150539935839179931724) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194605) (lf 972852293282758664) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 14227767307) (lf 1433759) (lf 1433759)) (node (lf 846773498580123788) (lf 136350985551916) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972254741) (lf 1080990361923141722) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 909808493958610964) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782210711) (lf 837768490630152216) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307680295) (lf 9150548929844295155764) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287955625000986) (lf 1130511268542185492) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293453) (lf 7453340380972290916390) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 7895963154052764991516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 102261695660090) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1130512369530224682) (lf 15369789635) (lf 15369789635)) (lf 3522875))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 116559507521576) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140421) (lf 1080976068272013388) (lf 51132727140421) (lf 51132727140421)) (node (lf 925775) (lf 7010438364923710062604) (lf 925775) (lf 925775))) (node (node (lf 10805715085) (lf 112157300195339) (lf 10805715085) (lf 10805715085)) (node (lf 516143) (lf 1026915279752085548) (lf 516143) (lf 516143)) (node (lf 52232775720983) (lf 1117018059967381604) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 855766399552307222) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797333) (lf 954865381221548056) (lf 2214797333) (lf 2214797333)) (node (lf 8120606761) (lf 9150620987438333214772) (lf 8120606761) (lf 8120606761)) (node (lf 15101305037) (lf 1130522263792844822) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 8191327254005001420868) (lf 3162395) (lf 3162395))) (node (node (lf 12819112095) (lf 7527091322972686172188) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 123158993305676) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260036) (lf 138001460625470) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244363))) (node (node (node (lf 81000833945388945089052676) (lf 1105944) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768366002312) (lf 963862685274521640) (lf 96768366002312) (lf 96768366002312)) (node (lf 6376005711) (lf 9150593983432754987092) (lf 6376005711) (lf 6376005711)) (node (lf 16175169712) (lf 8191120057635816423436) (lf 16175169712) (lf 16175169712))) (node (node (lf 14161207443) (lf 1035951068658057312) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849705) (lf 9150666019036560490540) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 1130496974085505032) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105533) (lf 7453232291282698944544) (lf 2105533) (lf 2105533))) (node (node (lf 85232590831888008332066826) (lf 963886874261880856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126004373065261226) (lf 7822338321638029361206) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 123710025162959) (lf 1130494776672829472) (lf 123710025162959) (lf 123710025162959)) (lf 3227941)) (node (node (lf 10625756950164884619280) (lf 7822338307344378200092) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 125358687682646) (lf 1630279) (lf 1630279)) (node (lf 135255434215590) (lf 138003205652568) (lf 135255434215590) (lf 135255434215590)) (lf 3408215))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 123156108132508) (lf 9150503880653881835548) (lf 123156108132508) (lf 123156108132508)) (node (lf 12027736550504854511622) (lf 15033172058) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454243941) (lf 6493884492663606050824) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293049477) (lf 7113736203) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831877675) (lf 1035920280117788712) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1035944469642133588) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 7969849200743446724620) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 1080989262411497483) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 7822257255745224917044) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061472918) (lf 1130522262853320712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1941693) (lf 8191210140623480274976) (lf 1941693) (lf 1941693))) (node (node (lf 102815008776339) (lf 1080980466318344216) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 954863183674900534) (lf 1548349) (lf 1548349)) (node (lf 123160269275294) (lf 1130511269347491872) (lf 123160269275294) (lf 123160269275294)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 8486529180390187106332) (lf 55528894341157) (lf 55528894341157)) (node (lf 13289160840) (lf 131956831289446) (lf 13289160840) (lf 13289160840)) (node (lf 59930564976683) (lf 7453232278088559411208) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 385055) (lf 1026915279751708683) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 837764095804915756) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 9150621006130030886998) (lf 5704933395) (lf 5704933395)) (node (lf 1126035163149254866) (lf 882786895388770324) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 954862087519248516) (lf 1080956277062172696) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074901) (lf 8412634130898297126964) (lf 4094074901) (lf 4094074901)) (node (lf 15101272279) (lf 1130514566540247052) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 882809985133166628) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 1117018059967332376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341807) (lf 12483117114) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490593) (lf 1130500274633703462) (lf 141302345490593) (lf 141302345490593)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3506547) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8412526037910170271784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263389532354) (lf 1117004865827717196) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175177933) (lf 6124985642184786214924) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 15301640203) (lf 1140957193) (lf 1140957193)) (node (lf 1062952877965025420) (lf 8486421102795223040044) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 102762974726248130400518164) (lf 8855464099248444571744) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 972858890352525332) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551422750854) (lf 1026919677798285336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104465886920854) (lf 1080962874132348980) (lf 104465886920854) (lf 104465886920854)) (node (lf 6510321755) (lf 1130488178931875862) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 909820588586516522) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 5570650179) (lf 1026922976736215098) (lf 5570650179) (lf 5570650179)) (node (lf 1876069) (lf 138000118644778) (lf 1876069) (lf 1876069)) (lf 3309887))) (node (node (node (lf 9740061028098951421958) (lf 3359103) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7046766629) (lf 126455112319016) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849541) (lf 963886875604074580) (lf 121509793849541) (lf 121509793849541)) (node (lf 876591) (lf 6272613637970259607564) (lf 876591) (lf 876591))) (node (node (lf 792721505079361672) (lf 116555346771979) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819226795) (lf 8412724198492798189612) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 137998776573974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 972862187813240858) (lf 2056379) (lf 2056379))) (node (node (lf 48930482233353) (lf 14362001432) (lf 48930482233353) (lf 48930482233353)) (node (lf 1405189058061467672) (lf 837769593363054646) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1826911) (lf 1130494776270176282) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 118754235842640) (lf 3326235) (lf 3326235))) (node (node (lf 12819095703) (lf 837755299711893532) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 136353133035596) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1130514570432561222) (lf 1892455) (lf 1892455)) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 8486457122796149047324) (lf 2617548835) (lf 2617548835)) (node (lf 14430101703) (lf 16107044954) (lf 14430101703) (lf 14430101703)) (node (lf 66527500754985) (lf 5903633718300100444168) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 774704907479523460) (lf 1026913080728420363) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884532267569981440010) (lf 1035920280386322472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 9150666041026793046100) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 972854491232206860) (lf 811059) (lf 811059))) (node (node (lf 99516339626131) (lf 774704900767711256) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961229026295952) (lf 112162266251316) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426882133) (lf 1130484879725854732) (lf 66526426882133) (lf 66526426882133)) (node (lf 974911) (lf 8191237162221244547104) (lf 974911) (lf 974911))) (node (node (lf 102265051635858) (lf 1026938369496236056) (lf 102265051635858) (lf 102265051635858)) (node (lf 4094074925) (lf 100062672404534) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 1130522264463933472) (lf 53332690018385) (lf 53332690018385)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3359083) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 8855473069064303984668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 136355548954736) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7010555456314998652936) (lf 1941613) (lf 1941613))) (node (node (lf 1187975) (lf 12080021511) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 117659287601196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916691) (lf 1035951066443415642) (lf 14295916691) (lf 14295916691)) (node (lf 958517) (lf 999880487445233684) (lf 958517) (lf 958517))) (node (node (lf 84022336846697872777953286) (lf 11543085080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134153036538004) (lf 8412670159695316156468) (lf 134153036538004) (lf 134153036538004)) (node (lf 16711885013) (lf 1130488178797658132) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 107757508788260) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 136347495776280) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 918836585679126586) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909216) (lf 1130514568285077542) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227961))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 7896044225443127574568) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 7231790286609372577804) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 16107044871) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 8265096202707324796972) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 9150621011627589025888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 855766396733521942) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768329) (lf 837769590141796376) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220062870) (lf 1008905279691817012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 1130496975025029142) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 7969903263730184568880) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 7822230220953321111580) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8855473085556978401338) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971941) (lf 138000521101360) (lf 59930430971941) (lf 59930430971941)) (lf 3162439))) (node (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 57727649128457) (lf 7822338313941447966760) (lf 57727649128457) (lf 57727649128457)) (node (lf 990904631520952460) (lf 1026937269984641108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584161873) (lf 972854491231846412) (lf 7584161873) (lf 7584161873))) (node (node (lf 1812127763) (lf 1008923970718318603) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 1026915280154820652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 138000521404464) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105595) (lf 7969849208440028119066) (lf 2105595) (lf 2105595))) (node (node (lf 32437673631771) (lf 15435874328) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 12214550582) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034719) (lf 1130511268944838682) (lf 53332690034719) (lf 53332690034719)) (lf 3522845)) (node (node (lf 1318945) (lf 10469720092) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 125358553464916) (lf 15369674949) (lf 15369674949)) (node (lf 57731273252903) (lf 1130522267282505802) (lf 57731273252903) (lf 57731273252903)) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 9150548916650155622428) (lf 6644129827) (lf 6644129827)) (node (lf 127008023109831) (lf 15033253984) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 7969687068957837836296) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828892453707908) (lf 11543085063) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 837765199746654370) (lf 9150666016837537234984) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396644407632502292496) (lf 1080981565830021206) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056437) (lf 7010438369321756573716) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670533) (lf 1035913683047514136) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882073) (lf 1130491476795719692) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018081) (lf 91266444738596) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236557) (lf 123151745499160) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 9150666024534118629430) (lf 12685107381) (lf 12685107381)) (node (lf 53332555735073) (lf 138000520839204) (lf 53332555735073) (lf 53332555735073)) (lf 3522861))) (node (node (node (lf 1409392645) (lf 3539307) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774371) (lf 6862963506918730334248) (lf 127004935774371) (lf 127004935774371)) (node (lf 58829979607107) (lf 8486457149184428113996) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 7969903241739952013320) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302663) (lf 1080963973643681803) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1080989262411497562) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 7969849205141493235732) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279781031942) (lf 1008900880973791256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 9150539922645040398388) (lf 4228309031) (lf 4228309031)) (node (lf 52232909840411) (lf 1130496974890811412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 122052099571748) (lf 3195149) (lf 3195149))) (node (node (lf 6936696433977169445004) (lf 92369446043676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015844126878) (lf 963872581952913466) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181475939) (lf 137999850209318) (lf 7181475939) (lf 7181475939)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 8855274917277769089064) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 9150611993433217990732) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584178255) (lf 7969660049559096819724) (lf 7584178255) (lf 7584178255))) (node (node (lf 5436088337) (lf 954875280248963148) (lf 5436088337) (lf 5436088337)) (node (lf 385067) (lf 9150539918246993887276) (lf 385067) (lf 385067)) (node (lf 9003002018649834291348) (lf 8855473108646722584676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 855766397941694486) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 100062672109592) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120623145) (lf 8855464075059188760628) (lf 8120623145) (lf 8120623145)) (node (lf 6241820701) (lf 1130512368188047382) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 972881979022901310) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 8486313007608072929308) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 116561923440716) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 1130511271360757822) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511))) (node (node (node (lf 1155085) (lf 94560952975371) (lf 1155085) (lf 1155085)) (node (lf 11812544678) (lf 8265096200508301541416) (lf 11812544678) (lf 11812544678)) (node (lf 1695823) (lf 8486511196778003169364) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 7231889365801174908940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 7114276875) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 9150620983040286703660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976631495) (lf 1130485978969063432) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105589) (lf 972862188887408666) (lf 2105589) (lf 2105589))) (node (node (lf 50031738740763) (lf 112156226453528) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584825526706189451290) (lf 12214681654) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087631) (lf 1130525562596212762) (lf 6376087631) (lf 6376087631)) (lf 3277089)) (node (node (lf 53328528777233) (lf 10469851164) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 136353669906516) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 138003608223824) (lf 127008828350631) (lf 127008828350631)) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 124256223805603) (lf 1116978477548650524) (lf 124256223805603) (lf 124256223805603)) (node (lf 14564253833) (lf 15301689444) (lf 14564253833) (lf 14564253833)) (node (lf 7315742819) (lf 765686706262540296) (lf 7315742819) (lf 7315742819))) (node (node (lf 647185) (lf 954857684640038923) (lf 647185) (lf 647185)) (node (lf 102266259726498) (lf 8855247897879028072492) (lf 102266259726498) (lf 102266259726498)) (node (lf 12396716473473078755344) (lf 1008923971389489238) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023635) (lf 7010483405318030360596) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 1008898681950502936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 92484965266054652776169490) (lf 131953475846196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526963769369) (lf 1130500272888872972) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 93465468026916) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 1080987063388209176) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058205) (lf 12482986042) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600452128) (lf 134704670638116) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 8855211866882985787432) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 9150548943038434689100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 5534689831825006821388) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 14362402902) (lf 1695903) (lf 1695903)) (node (lf 1062952877965025450) (lf 7822338316140471222316) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 102762974726248130400632900) (lf 1117019159478976602) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 7969903248337021779988) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 12080021528) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 1008905279020679220) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955624935450) (lf 1130512368053829652) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326221) (lf 792726999885283370) (lf 3326221) (lf 3326221))) (node (node (lf 8117414155484147122316) (lf 8264898035527627112476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 1080966172667232314) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603)) (lf 3195197))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670245) (lf 117659019165736) (lf 3288670245) (lf 3288670245)) (node (lf 59928820162629) (lf 1117004865827848268) (lf 59928820162629) (lf 59928820162629)) (node (lf 876647) (lf 7969669056758351577100) (lf 876647) (lf 876647))) (node (node (lf 11879456909) (lf 1080976068271767559) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1035922479141044268) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 9150666049822886068324) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315284696) (lf 972859988790345750) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1677893641) (lf 102260621656088) (lf 1677893641) (lf 1677893641)) (node (lf 8120606745) (lf 1080962874132480052) (lf 8120606745) (lf 8120606745)) (node (lf 15101304989) (lf 1130525562327777302) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 972888576092667978) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 7822239228152575868956) (lf 14966595743) (lf 14966595743)) (node (lf 11953868503918561476612) (lf 125358016593996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 134156258156770) (lf 1130522266477199422) (lf 134156258156770) (lf 134156258156770)) (lf 3342667))) (node (node (node (lf 81000834017446539126980612) (lf 196619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11812544648) (lf 8265105207707556298792) (lf 11812544648) (lf 11812544648)) (node (lf 663631) (lf 8486529211176512684116) (lf 663631) (lf 663631)) (node (lf 140753663525040) (lf 765688909446594572) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14161240211) (lf 123154362876000) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 100067638165556) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002144061571270) (lf 1130500272620437512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007277) (lf 7453250305681208459296) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897477251082) (lf 1008922871206674456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004373065261210) (lf 918834385582129206) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123710025162911) (lf 1130496975696117792) (lf 123710025162911) (lf 123710025162911)) (lf 3162407)) (node (node (lf 123705863954589) (lf 918820091930968092) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687883331) (lf 126458199326806) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008761233574) (lf 138003608305758) (lf 127008761233574) (lf 127008761233574)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p36411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9c84d848b00e60a9c0658008a13f3efc6f55093912e414480b8d1d214e424a84bc1c3076d1c8644b9051202e0ba437387211a3a4274849cdb9019601bc16882e90dce35fc1d983b70686070c0f581e31a9e371484b8d688e43225c82882e900b21bd437986e700e60b5c84f90a707660edc19983430162070c0f581e3037a42ac153909b0916032c15387211a92424c6a3509b9b2235dc849c19713891c8602782d700e602b43a287230eaa424c097872101de35da849c14d02a234c484d90928e43013c0978135002203bc27187211ae23efc6b950ab9a2e34446958d1301aa013c0a8848b215303bc84150a785d21b9c84e50a5809e03441358155015a1d043a2871d0e461ca43aa90a380be000c09742f585ea02b2850c8570f35427e44b82e90dce347c84c909d83ba0eda84dc04100d9426616b807305d21b9c6c083b3076e03241a181c303d6078c6a88dd31ad6425e0a8848b032e40da84ad0870159424e0278d6319f603bc06881552107420c056509190921d52847cc2b211b197c613508b81aa403a844c6f10dde19ea843c755210b21243a250838e8e42067d8812e85eb1d2417a879f8e4a1e7a83fd07f1aee07546a3507f839a07446af478b800e100a004c2d105de403c3cc8009009e014c38e8d4f1aae1e2c7df828b20fb18ac6ac507b80e201cc6b44d0581b20344682489785d21b9c44b83b6a0f335ac0e68d50a0df06cc80347ab86c604bc82f87aa929b252c32a894ca0bf21543a948978dea1bc4174906d057e016405881c303d6079c0f181dd20be01cc16b9079112e0924837803f00d941e66cb8d4b1aca35ec6d080d5091633fc0a8903699ff064c0ca808f008a34ca44bc2e920da417c16b807303ba078c0f381eb038602c437a86f1057e225c6c08d6b1aa2374c245907719fe00fc047819302a240dc06b8dcea06f013c81b5077809e00cc067814f20eb017c838c0ad20134024394489785d241b482f821103ba070c37a86f1057e0a8c44b80d501b2363244bc2d700e641c43cc871d0e821e2c145889720e71994056507185ae0bba82fc1dd03c6079c0f581c30dce36e46b48d4f1b8a35fc168807101de013c24580d5015a1d14391875520be0eca3b1c8390ec51c8616b8073090a18ac570828b0f1a1c843a180ad01aa358c29b8d90a0df097c1328cfea0db1b9c10c829ea0d7179c20450698dce419e0f183b6a0cb0b9c1db5063859a014437380ad0e8a1c8c1d98783066608b2830c3330765417e1998151025d40ae815877ea0bb1b9c81d505b839a04ba82cc1af2071415e42a877ea0ab0154036505390ae1d7a828c6f50de20b1a801c0b12005413e42a87cea09b11ec02981d1015a1d043a2871d0e461f943e984970ad21002825c0ad0ebe412642b8742a08f0774822c6e720870b8c1db5025a04a1d22820c6e7076d40fe0fc80ad207b40243b8503b85d20eda81cc6e70319401634d805700b20d34802503781de02b43a087430e8a1c7439087230ee21d7c3aa81fb02fa15a4098503581ea04fa819c757206320e43c2502f825e017c816c753205721543944ff99ff20eca814c8691081409e3ac8213204b08b4811c7250f0d40860c88029089a03041db501f9f7e142280ec2e90699406e3c380ad0e4a1d2280cc6e72021405e373901585ce0a6a809c2130459404607d8190a01f0bbc806c0ad20171e64804c8550e81401e022808ea00b1b9c05b80b90775400e05983b6a0032ab42878aae9fff03840364ffd8dce06427fdc4910b153fe634d834c876b1b9c1d9c3b5017a0eca7fbc6b507d215842674ff584361a9a7f9c6b10a5e1b7a7f8c55303ea16727f7c175034d3fb635d87129fd71adc1974fe983d60edc06085889fcf1b3c7e94fe58d621c5436f4fe38b3a1ab425188150fe613027d3c6c50e251e963768fa70f49211642286929fc31dac3f9c8510fe5200e40188690ed13f7e35886cb0dc13f7640588190f753f6e3f78fd990d2200a7ebc80310d2212a7eac0e5060d3f4e35886de9fa31a4c403885110891fee43487fa86ff1b9c1bf4fcf90a21e927e6c027005217127e5c6c90a2a04b4274429785ce0a5a7e4c2e505313f1e2cd8fc5909e214440a45dd8d66177438284ce9f870b9c14c4fc189fa13dc080450787a6141a7dfc48d07a611327dec0f502393eee1798fb98efe21543cc43838dce0e641c14fb78dce0e0a3e0c8550f813ed605a80bf04093ece3ea8fb190721d5a7d7c39706593eb605d802c9f571aac2ed8fa98dda20847d3c85110bd3e96247844c9f4703840ed82029f4303e425a4f9f8aba11ca7cec1df0b053e6e36586e29f3311e424d459f8ada167a7cbc0f5023d082e2ae8474840f082c05882069f2b2af41cc8baa8dcb14c43724f938d621b927c8c0e506193e3e3e78f8d90aa1f92283c48d08891406283869f0a01161635b85e48b03161405f85809f1715941d0870a9f1315943854f878a9610cc31a8f858a763e0e37688031f0321a442c4f7f84320a5a7bec84d103f217440f4f7b8dda1e4c41f88609ef3157438545778aee12142a14f778a9610cc2a04f758a8e14f27b9c86910cd328607f818a98d331a463d850f194131a6289851918d13dc64fc838d1751196625684af0059195e32b865901593dbe10c82e5048d3db62a38569095214ea7b5ca5f0a26298a36ec6a90db9) (ReplayFast.packedGroup 6 0x36dc6a9879b1b0a071c0278dc90dea1bcc3738191031a009c01480f7038241a46dd90c908ee1214880c44d1bb543261658073211541a680c8d53038e013c37387ab053e023406082c90892376c03a848521151e6e6db8dc90dce07640c8818d20b2009c07b81931a4234ec03780cb006e01ec39b88570f3641a414f82c905e642ee3398ddca0d31bd437882c31571401614f8dba9b6f40641ba869b069521ce1da8d6d06ea21cc1da869b04720d22439c31d007a21cc8368ab90dea1bc415f43758dce0dd45d348738dce2e9c1da8d6d0d360d241ba457b80a21b9c809822d217235a21dac31d20d244646b5431d807a1b9c18e8db720ce00f418e86e7076600f418e8db70d361b9c1db81e7069a1b9c6db83b703d635dc0f38d470386411c6b1827320da359467c8d6920f6122c16b9076863b0a0c18e8d6d15720dd4180869b21d608f41a44375874a2dda18ed019063a0c0455c431d8d360d2c14186970d421bbc3788b7718560e9437085df1bc630b43088c1e807b00f4141c6e7174d00f6373831d1b6e419c150831d202e35a4141907b200a36dc1da8375007a1ef43e588731aca0a8c1558d6b1a26411c06f8d632176351c874804f02a2432440787872026359c1398cf9019e00cc83b805f08ee1ca4061885503d61d4c6bb857b026943268238d631a8e054402790e901be1a6c37387590ef2440409a8045011e064c68081fb019e0ecc67c82730699340636185710e250c761ba83b5063a35b21dac3751a020ed2837c4851bb51eae37387aa9a030ccc6808d9920320ccc6808d5305421bd434b86e7065a41bc7fe80bd03b20a6c6c28dbb02a20aac69091271a760ca44a5506f8dea1a5c19683331a0203dc69d8329163934063738db716b7078c1dd43b586ea35b419983b48f570a7414d8027017a3ff23a7c20d053900f601e837587460dd41d286f50d2e1a8434d86ef0de235941968b77069208f43708d790bbe1d3c5aa8b5b0c122d823a7c227183d0dd61d283a3063b406434d834b16ed05260ec9058807b0e2c1b98375063a0c6c18a828305421d3c01e90690f56052468982ab1ac91eae3a681c303ce351c02787aa8e9b36dc82041499b6e1b9c0a4911d1a8d05260a68d2f147e05446b1403d854235b468090191aa644b469080db2192449c0d78d3b1b0a052480c8d5301b643240d78d85038e449c69d804f025e1d4c42a874d225600f46cc474f8dce41bc6b690191aa644bc6c281d90322416407b8d211a76031c0a5874ea25f40646a980cf029e1d3a80cc1e120311d3e894804d0542017c39588570e9e44ac690912d85563662895c6e7224e34ec0868193031a063c058801b011d449e3739126a2531b9c01780311a4234ec893c0f70362063a837c04d00e61b9c6db9069076e070c0f381eb03ba351c6bb8d63019e053c097875710721d1c0568487090611f48778d72a0d341a46dbc2e3216928fe06e906e90cf21a44338fec947b0bac88c8db7147a19548448a3ea24b35a43158d729b6f0bac004825304da36da891c2531b6944860bb85791aed447e07790f2a23b079c1db511b800a018a88cc2eb216943d6243848321e9445e1308d92a22b036c86451138162401a888d1112226343c0ca8d12a227068c0cb8d2ea22334c46b1819d1a2d443e6c581c71ab143a68748d47038a3522840c1c31afe07140e38d692032353a334d0810cd1440609780ef01d634ba334c0510e8e1e1405686690465412614580ad20921e32872d10121ca3472886cdbf1f7e36f2831c21320c5442e17386e7053e08348315109842617cc119510780a2404c11885f31b794416424878299fb353c69b8cfd2207052c0975101855a0a9c6ca50ff8eea43f6424872ca1c7014412a90e2a1f718ac6d750f9829e07e287bc485091243d66d78fbf1b5943ce02780ad210e04da878c4d909c6162c6da47b590d21ed2877cfbf1bd143b606a80d119f543ae612865b211d43a60e381cd1ac5439e3c690a105e543961518d18a1c700c402f50e18dce1a6c0ee834d0775437e6d785f31bcd437680682f2a1b7359c6b985f31f7e35c27c0c6930dda3e0442050d5a1aa1c4a86cc6a921af3fb486ac6ed1f02219a814cde9219e37da40ec5d70d2640a440e50d390ae1e32842d0850f05434602890b6a19f124484b4d039b5e340c85b80d11f7543363a088550e69432e0238092a19300fc04750c78dce19545e64a2f8dce32f45e78175145d1c76017878b00c608bc39480150e3a1f3c20150c5890a12246f34725a18a42dc3c3878b0e4a340c3eb90b2a18b1b9c6b38daf0c560f0c5e68cbb080605dc861c7d90e4f02b4393874a8f171dfc3c3871d0e4a1ca43eb878a8e471c8c860c7450159341668282d10dce41ec6b48dbd1b8233f42448673197a2f3c0bb90bf815a1d043a2871d0e461ca43e9878b8f16018a85ec8490fa542ee0f39040a173083414f50b7842608ba85ac00904ed42ce1e184029ff31b9c7fc50b18786138c20450af8be6100a856c027053d42ae02886e7045a404c1068db9214f0b9c14f509ba0b2360284bc4fd0b15424e2428489112f37347df8dca8e4318ac1e18537087d002637382e9212e424c390889705d21b9c84e8008a133055483a4009a0a2405c17486e707660edc199834303d6078c00490991a3d002637a86f3037a0b5c03982492156)) (q (ReplayFast.packedGroup 6 0x84c80247738ec21d7c42488570eaa1dcc098911d83f643d626c858d0b0143b619c8da8a19300cc132805e9b4700bc0cb807a831f368c0a780cf03860b6c8174149809a0182036c1c3017e02f437381e503b201b486490f521da36d46be91751b4a1eac14f82a1004e00ac0c7844d032636bc03a814f22e605240fc8cf90eee44f441c8d350e76449c03d8d1aa1db43240ec81e5203235e48bc88ef091643b2477c6f30d361bbc351807300ea35fc6df910d1f7e138c28485ad1b82164c47750ed9af207640f181c3009a43b46dd8d7f019e0b7405690c903b235e46bf80cf21ea455a876d0c902aa45fc87a90c903c6070c02690ed000644a409782d5212943b68bf90f52192070c02686e721da063c074812f0eae20e43a39184a1db076402e911d21da078c88e9187032645e487a90c903b2070c02680ad0e821d148c08855109244e43b88755054e04d48c18d80a30f0b541658dc8a23b064c8bc81c3009a44748bf9181230b0b5c0565181a1ea43240ec81c3009a1d043a2885510921dc43aa812f026a03ac8c091838ae207ea8c0cd17224e34c28bfc1d922fb033c8bdc0d31b1944760c9816d007a07640e1804d018e44e41508285015a1d0442a872900be092488e51799af243d486481d903ca078c0e1804d1bc236446e280cf00e60b548bc80ad22af1d043a2885510921dc43aa9156a2f307948bbc4851be63efc6f5847b1bed43d686481e503c643d419c8de0a2db18ac6f950f5a19201b40ec81e3038602fc05e804d0dce45b40a48da91afa053c87a917322ea36943d5829f0542009c015818f089a364c0c98daf00ea45dc42b873700f6346c8a38da7059e098480751778ee607e28bac06d22e643d486481d91afa053c0f18da90292070c026807305aa40228b9c02f0062346c8938d34a2db122c86481d903c601348b687cf10aa1ca48b9803322ea3614067814f00be09a46f15175867243228b9d0c903c60ce46cc51719f7e17ea8b6c3332192078c026916d067241aa8b7c0bf009a36747df844d1b360ef42718400a0d702fc05e80b71bb63efc2268dd900560ef4271906b048d45b66bc90c902da00f40f1862b22d70ce46dd51698bce090a8b1c593093942e605e86e7202608b485c8d4e80db43240ec805d22d201b4876c0cf21da3602036d16900da455612a8d2f849e365a036d15503b2079480c81c3009a458c16c902f00da053c6988d91224e345c03790a30f0e203c69750a3817a1b9c809822d217235fa817c04d2146203c3c3822d002200148175169a2aa07640f281c3017a01343738da322c60b648b591691b22053c851880f0f0e404c11690b91b89428e02687310eb2428a8b5cda322c60b648aa81d9038602f402680cf018e345c89391471a6235fc0a580eb202640cc09751699b461c448b15167a10a08c28b1d15503c607640f281c3009a1b9c8948d851bc2033c0a7805f0e521cb442a88490ea61dd4097813501d215c48b151659b163efc6c45163831e064c0fd4da3849e09746d1516190721f128abc1c3009a1b9c0a7812f03f203a48ab515583c6432419f915522bf09746f1503d815a40f40fe50c9a032078c8648d52a2bb0a84183515ba28e34428acc483090e35647df8d56a2ab07640f180bd009a1b9c19f91291b0a033c0a7805f0e521cac42a88570e821d4c39b915501460b341698dc91b761eac8a3829f05423484013807b22af064c0c7515583c607646c2814f019e07946f081c3009a455469d80eb0262138c6ec8fbf1bb601d424180aca2ab078c0ec8d85019e07946f081c3009a449c690806f015a454e241847d090e43bc6ed51519b920cfc6a8514f8dce0b8c5ad514d83ce0d228a5c05703d213c40a05149889a37323ecc7c90fb1451e37382b70535451686680aca2871d0c056513f815a44fc24b5141815a127489fcf8d0e81052606780c71afa052468d513d81da03ac6b390191a9943fe6dc836d1b9101b60a5806c9b1f43fc0fc4cf799ee363a89dc36d02f544e602680c7227134ce0188d32a27301ec0309137a1fa1ce289ac0ef025d44ce1b68288a263151c25485690a7944be0398288a23b1bd437986e705c20c1c05880df031a3ff407b81c082c305840ab8d2c9b6f0b7c14f4d798dce2612697c749015a11f4241848721de362a3dbc85d0f6d33e602680cf038e07e4097832fa1221dd2036c15b1a9100f601e90191b6e1a6c373834b069a078c81d403d80da35ac01e826d1af101b61978d2f007a092467c80550082038c0364cf9a23a33e2896c84922571f4c201473f8fda1f2439f511d9af209c401e5119a08e35aa197c1030dea1a5c88e832f22311c9e39387eca23b00f41ad8970930b0864172829e929724644a58b33020e276248cc919020a04245084919930a042c48c5119807a1a5c34d86ef12960d843708b60a19340640f2908b8e22357a836c2e1048141a6376884d10ba216a804c0ad19f740240304cf799f635240b38cf699f7055c0a98cfa9b1f35746c7814f1a0d36de5bb803d06aa25c2439c86b100b2174402484f90a2213a3f8c74901591e6e6b690191aa50ed6400881910e10c7642e87f0807b29a4373803d063a0ed443990191b6e37246a9804f0f3636140e39069017a02fc0f28de1219236ec14f906d005636a422682cd1bb601d4241908aa193122c8645069a032) (q (ReplayFast.packedGroup 6 0x30aa851c14f2269427e6f081e91aa5402e3a080ac9b4701340334cf7a30e0b3c6dd4749a0f635a41098ff88caf02b480582f6831f063c0f386570cc30b6c16e8da88caf1d240c781e70cae01b43308db51bc235dc67b8dc506da45dc6d15005a13e37ca6d1ccf71b8a084c0368d7700e2070c05f804d015a1d0c3a2885710921e343e9828f0c5637cc7df844d1bd60ef48574cf780da35dc03881c3017e02f402686e7053e00ac2268da11be6093c0198485206119863a4818f03ce198467b8da3203640148aa90a2a00b079c3889004a147122c0e1804d00e202b43a088550f32079c7fc8711017a1b9c6dd8dc905360a8432d82f29b47063c0f3806d0e2235b267bc661091601b40e1807319ee359c6b5821304aa45ea330c48b0e9201b40e180bf009a368c01e8d67214641ec6b49125015a18ac7df844d0e8a436c3308d70a14701b40e180bd009a451c6898d6500de00bc1279031815a409e3a088550e52018a6d1c18f03b6079c6d187111b09368e24587490386013403880ad19ee1d0442a8735031e079c3888071017a1b9c6dd829b228e0a846d18d20a0371c446d44cf78e9202fc0c781e703b6122c0e1804d00e202b43a188570ebe1e343ed8cf7089a0ef47df874510921f4c80d8d7d215e362280dc18f03b602fc0f3848b0386013403880ad0e86215c3af878d0fb633dc224844f0e8221543f287111bba164c24b4cf780e2122c0e186e70e7a1c446d4900519e2376c29b862b177a0a2c21e843f06d60dbc3868cf68e7b1b9c39e8d849ac318ac5de4749831e076c8be473d9b160db431585371779063e32b818f00da070c05e804d1a8e35346af80710e7a45643a48d4f1a96093c16d8d611ff20344063915b1aa135862f68d609ff3406c1174ce781a6356a3a4c18f1a9a0b4c32b8d5f22b21cf40368d4700e2339c0e180bd009a1b9c3a48d590a6e18ac5de870d0e220dac1b78d5321c2352406780ad0e86215c3af878d0fb60a2c21e843f19ef190c00983c707923e040cd817c8e931cf405f804d1f7e11346ab83bd0be6100c3eb880f0f0e09641174657831e07a46a6865704ba3582330c3bd2259195e0c781e91a9a1cf40368d4700e207ac6a982d903be3524067869b069e070c0268657045e19846a885f31aae3efc6ac8485015a1d043a1885510ae1cd43c68ff91a9e0db4315828e8cc31cf40368d4700e2354c0e183750cc245ea39ec0bd0dce0834109829f1a9d195e026818f03d207ac6a9806d1a8e35340ef8d49019e33dc03882d90d360d3c0e187870efe203c42a87490f321cf48a882f70cae0dd239ec1e9031e077c6a480cf00da351c0388d4d03d6354c16c81c3009a1e1c4078749015a1e0c424878f0e7a3fe46a7821306da19941474ff980da07a46a3807103be352406780bd0dce0a6c8a382a11b46344267bc07105b2070c05f80bd0dce42e43c38783101e21243a487c3015a0eac1b68d4f053e00ac2268b9f9ab211e46ad418f8d3604a40c78ff920620e8c19f834f04b2428c67b9165018e2e7c19f82d9038602f402687111ba634ac0aa9147226a409c6e25165867e096416c81c302aa40ba6c0c4850912459267bc18f1ff240c419f81290d360e8c1a782592146013406887111b022e7e19f825921462e7c67b8b769b0301c416c86e722fe37141b68d8116cd45fe0e180bf017a1b9c14f829b00560a84226900f090a37ca8bac2a10535428e16c806d017a407c2bd8787101e1d24398806d038601346ba80d308fa02b40008062a0633fe412c806d206235b40c78ff9025202f48bc90a322e945ee16d804d01a202b43a0874510aa21243cc878305ee08bc33686530bce43aa7dccfb905ed40c605e8129031e45e48ba8ff900da43846b18259206145e60ef81eb1b09428e19d90a2908721744218692a147401407780710386013416d822d0f0e203c3a48759026e138c6ec8fbf1bb6120c05680d31bb940c67fc818f025202f437390e107660ccc16d804d01de40c46c5848300e2070c8518787101e1d248bd80aca063070c05f80bd0dce3efc2268d890056138c14f81371afe1d5c1699031202545d66f090e11b2136060e1865f04621e1c407874920e533de19f82d90252070c026805d03be360467b91350eae20e43c290a3049e35ea89fc21306da44f615082889b03077c0778071227a36246c681df038602c405e804d01a611ec05690f30e821d1426c8855109216043f287830b1a428c24e824904aa19b41878d80a27b077c03881c3009a3efc2778d8b0b0210d4219858d1b1a034c89f501f9aee077c6b14ff9831e35f40ef8db5017a04a48708da90d360d3c0368d67017e1b9c7fc8da5053e00ac2268daf0a6e2e7e3738b6f074a2e7a7fcc18f1afa077c6da80bd025243846d4806d1ace1a6c37386a306da2e7c29b85751b5e407c5ce418f831e04a47fc50ed8542444a39dc04d049e00cc02f418f8e7643b40c7473ba1da07bc094806d03da053c06781c3017a01346b38da901de44d439d8cf90eaa346c0c98195109234d43e19113227a369416a915786da0eaa876c33b21d944f6150804d228e369c6c982cf04c200cc177805f227343f43ce473b80da359c038814f019e070c05e804d0dce065c0fc91270eee0db441c8da50e760a6c150802f00f5449e07780710ee605ea838d07100cd401605e86e7041a) (ReplayFast.packedGroup 6 0xff40c78d790d361a8c2848d8721170b5c6a78dc509c6199c64a4d8786ea079c0c7873d091201b46bc907b0386013405687410e8a215442487290eaa28fc677916909c63684691c26520ed33be02681652192352a51fc1c3009a1f146a484e319dd0dd60c9873d091201b40c78d7920f6070c0268dbb1b0a0b5c0ca8197015a34ec69087432226215c6cc82a10e3e1e341ba473d891201b40c78d7920f6070c02682dd015a1d0c42b875f0f1a33fc39e81db03be34cc6918d8702f642e400880ed01de0a2469682a1147e352c1558d109b0f063c6bc836d217534ce83d8d33030203bc8454d3386da42e2691c19300da063c6bc907b0912070c02682dd015a33fc39e81df03b61d1442487d30e86215c3c6875f02ea42e46918d331b0e0a841448d3d0422352a6c3c0bf01621bcc378808f012a007c023844d08d934ce38891489a4702dc05e80b10386063c0368d7920f60aa424482dd009a02b467f873d03b6077c85c91530e8a21243e9874310ae1e3405f86f30de234cc6c3917b22b634f415091131a4645642394d3d80da063c6bc907b05120a341088da10c5645ba699c0bd031e0aa46bc80b10dea1bbc3788077058a19e41864cff8912063c03680bf017a02dc880844d21260f346b7473d80da063c6bc907b0912070c02682dd015a1d0442a87710e7a33fc6bf90bf217133fe39e806d031e35e483d84890386013416e80ad0e86215c3c6875f06da33fc0bd4d31889e112239ec06d031e35e483d84890386013416e80ad0e86215c3c6875f055202c405e80b703261cf469891111a660db48a98181002203b41448d3d054235ee023808e9a6735fc0ca8d369a631cf4036818f1af241ec24481c3009a0b74056874310ae1e343af8d3106da060467fc01105120a8467f4d31832601b40c78d7920f612240e1804d05ba02b43a088550fca1ca40588dc11afe065c68e8045012236542278033092e07d4030473d832601b40c78d7920f612240e1804d05ba02b43a188570f1a05d48b2873d000a00cc6998d951a3243b4144473d80da063c6bc907b0912070c02682dd015a1d0442a87290de61bbc39e85ad03d245dc6bd8d491a6246060a580609af706546bd8d2ca2ef1bbc379873d0b5a07a42c6818f1af201b483d82dd0912070c02680ad0e86215c3c6817522ca064c3a088550fca02c46c3917b1af6363468b8091089e125a6bdc06d031e35e483d84890386013416e80ad0e822154394814f00c11cf60c78d7900da41ec16e848903860134056874310ae1e340ba8745109245940b981930eaa1cf40f4858109b235ec8bb8d491a6245fe0a58130a2ef06548b48d2c9af701b40c78d7920f6070c8bd91691a2e35fc8bb8d7aa2f7353c6888d4b22ef444c89ec211227945a6026814f026145960cb8d7f1af6084415582888e7b01b40ba8193074607b439e8195032e45943888d44a2cb1bd434b80f51b0e0cb408e515b817e02c422480911a4e14dc6954d87831e35e416e8489055201b483d81c3016202f405b8049008a34748a98d228e7b063c6bc82dd07461224154806d20f6070c05f80b1017a02dc6bf8d9122a61cf46c39159879a11328aac24900c533fe036818f1af241ec24481c3009a0b74056874310ae1d7c3a088550e520aa405880bd060e09240318003005e00cc0bd8d7b19fe34628a9c04d015a1d1442487d30e86215c3c6874110aa1ca401a83bf0806018c2f38249048608348ae8288a293357c6a28d2b01de06740bd512d842e0854893c6431f0144060c78d7900da43e6892803ca1c318ac21f50bf831e35e40e181e921f2353a85dc1df21731c446e250938e8a21243e9874110aa1ca41de802b009a00d40318403211309248b4501f829e449a677c15502611f168bc8de103ba3642154c18f05521f140048dc88f8b0aa4849818f1af20aa46dc82d500da35ac1b68cef20f6070c02686e7015a1d0c42b875f0f1a1f6c3e28dcb1f7e373421b862b177a0a3c146843b0e1e14d429c8011042e0854321817b1bab0e4c7c0443785aa0db40098015030210dc14747c580da063c6bc907b055236e416a81c3009a02b43a288490fa602fc6ea85eb08060ef41e1914885eb013485f42a985ea01b40c78d7920f6070c026800919ee1f148bc8d851ada33c46dd8de103b636046a980ad01de1d0c32e88570c5614dc3af878d0fb606040be843d087e0dbc1b585590e1a00541e483c705520a2a3e2c18f1af2002467b82f500da41ec0e1804d0dce360405687c50e8a358c6bf884906da2e9c3e9862b211136062428d808f8b077c0ed82f5031e00246bc8cf700da41ec0e1804d015a1d1c41c87c50e22407c6e28d5f06da0ce41d550899b0202fc02687110cbe42e40ef8d8b1f7e11348448d88a17302fc0268df31f7e11346f59089877a100a6c0cd81091612240ef9004a0d73efc6f942a985523e0232ec1c322a602b43a288490fa6376c8358fbf0666376427190f286eb063c6bc8dbb00da41ec05f804d0066084400b828b077a18ac88042f5a112063c00482f506ea35e467b806d031e35e483d81c3009a1974135900e86eb42ec176818f0caa29a41ba823d21d50bd60c79089001235e403686e705ea303c5d48c2b050e35a46dd871102f205d41d28dc503d2353c67cc14f19f10bd60c78d792112002467b806d0386013483d82f50cca)))) (q (q (ReplayFast.packedGroup 6 0x5c40f5908b00da35e483d81c3009a361c81b80ac855333bc0f5817902e21b9c15487c520c23efc84fd06f06da19945de5061a18a365623f90ee8f8b0aa40c7817119de07ac84581e902f201b46bc907b0386013405687410e86215442b87290ebe1e343ed87c51f7e348c077818106da36146ed814f21924382691cd531ab210dc87047c59bb20db43e242a9831e05c467781eb211607a46bc8d87055133be0c78d7919de422c16b8d7f03ce353c0a781c3009a1b9c6ca803304ca017c39488550ea64182677c18f02e233fc0bc806d1af241ec0e1804d015a427c0f390bf1f7e42ec036818f1af241ec0e1804d015a1d0c42b87db0e822154394817919de35246c5815521da4382677cfbf00da063c6bc907b03860134056874310ae1f6c3a088550e5205e4677814f21da43846918d9ca1db0134864c00700c142fe0b8806d031e35e483d81c31b12355c6918d9aa17701b40c78d7920f6070c6bf8d4f1a46365284fc74310ae1f6c3c6875f20f6070c84f817f02fa004c80f836d1bb23efc8708ddaa13f02c40c9901f213e37646c28fbf032a065c6ed8d3b1a4218ac022843d089e024284fc6e706da1f145de8fbf21271c448b6501fa17236ea6ebc74b015905e60b8806d031e35e483d81c3009a05e40ed81dd03be1cf4845872119fe0db4056874310ae1d7c3c687db03da3efc51f8dd701de05ea6ebccf51b031c446f94cf58a9a0db431585370a7210dc146828f087633d43878393225928fe6af85371ab107b63888dea82f305c40c781c303da07ac0f48a3f211605e484987731f7e41bc1b68b9f1b02013480f477383d207ac0b8806d031e35e483d81c3009a36246ab8dd701de053c3b950939af2361a845c2d71af20b746dd4179947e07b40f481eb02e201b40c78d7920f6070c02680ad0e86215c3af878d1bae3efc81b817902f60044077907d051d05e60f68a3f206e1d1442487550e8221543b881eb0ace070c0bc836d213e361281bc74110aa1dc40c78d79217e35fa6ebcd571b7a3764077913a947f07b40f48a3f1b02063c6bc81711b0e02ac0ba819300da41ec0268195032e11fc24290ef1ab23504693814f22263674150803304220a243c788490e5a01826c3c485221928fe0f681eb031e35e451f8d3d85ba432251fc1ed03d607a40ba819302e201b40c78d7920f6070c058804d015a1d043a1874510aa215c42487710ebe1e343ed875505521f147df8a3f22f2362c21b862b08760a3422780790542025468b4a3f82e605d40c981e900da063c6bc907b038606540cb8a3f029e45a426c85810b1a07f251fd17b1a591f160c98d89032a065c69f8d25222644f46cd42a980da063c6bc907b03860134056874510921d546bf8d4f029e45ac89a41ed82e201b40c78d7920f6070c02686e70e4233fc15481ed05ae02b43a288490eaa1f146af90931b211f163e2818f1af205c4390806d05520b5c67f907b038614dc69e8fbf1b1628fc6ac4d3d82e201b40c78d7920f6070c6c48d57147f053c81b47c580da063c6bc907b02e233fc0e1804d0e420b5c056874310ae1e340c98175147e05d40c9806d031e35e483d817119fe070c026872105520b5c056874510921d543e9874310ae1e3429b87c51f7e362c6ac8195032e35046939113054234f23e2c173038636246ab857522d10aa60c7817119fe35e4390806d20f6070c02681e70e7a0db416a80ad0f8a1d0c42b875f0f1a05ec001801105120a84036818f1af241ec0e1804d015a1d0442a8729055202c405e9155060d33fe2458deb090a41aa3e2c193031e35e40b8872103ce1cf416a836d00da41ec0e1804d015a1d0c42b878d0f8a28fe6f58d911f7e06540cb8df31a8a34ac315911305420a323e2c7110e7b37646f08fbf0a6e376a390d10d0a6e37120b8c06d031e35e483d81c3009a12240b88d6919fe46121bac62b1bb505c63e281710dce0dd45de83fd0d421a6c32f85fb17750dd63e281710e421cf40e1804d06ea28fc0f59179203e354a51fc7c50e421224036818f1af241ec0e1804d147e02b416b90bb1aab03bc6a74a3f86ea1f1451f80ef1aa90dd63e28721091205cc1ba81eb2176361a3e2c7210e7a0ff40c78d790d361a8c0f781dd03be1f146dd8dd71aa614242718ddb0c5614dc64a417182e21c8439e848900da063c6bc907b03860134888911d015a43b41fe869b0d461424845511d8e4201b40c78d7920f6070c02687410e86215442b87290ebe05f400180ef1a920594030511182e21c8439e848900da063c6bc907b038601340bc8a3f015a42ec876c1eb21930b5c6dd50bb831e35e40e180bf009a0b5c6bf8d4f1b8a138c29b91691b7e1d5c2268839077a1f542004a3f8e7a070c3a0874510aa21243b88755147e159c0f59179213f427c0a7911d22d128fe3a288490eaa1c8439e806d0386013437381ed147e3554849c14f20c3418489a4d558e4212240c780bf017a02dc6af85371ab2113484983cd1aa91c8639e848900da063c6bc907b0386013409481e7213e36ec16b80ad0e86215c3ed8dd70e42376a6ebc06d031e35e483d84890386013439e8dbb05ae02b405f80bd016e19762269093079a375a0b8c73d07fa01b40c78d7920f6013434d86a302ea05c485d81ef03b607740ef87c51aa614246dd84e305ae3254315865ca1770dd40f5837503ce) (ReplayFast.packedGroup 6 0x1d0442a873500e201346ce8d19078600bc0b9c17300f5294e16e8071039e0134056874510921f4c0368dbf1b4a36446de90cf0922294c6a74d918be636846e04a538b1603bc19f84d921e528fe19f902e945f0b3c16c8da6945b13bc2d8843181ca030a0c7c0ef067e43ca0bcc6a10d361b9c0bc84311f7e37ac51f8a2d14aa37840c781c502ee36448238dd3001242d48918db50c0a17cc529418f85ae1224038806d009a1b9c056874510921d540c78db505d200241dd904706660d0c6c890a31abd063e16b848900e20134109818f0be628bc7fc4a55945a01c40e7836d14a933d637786f10dce19cc33f865f17a129567df8deb09120b5c02680ad0e8221543a288490fa61d0c42b878d0fca37dc52a8d870bd637fa52ac2d7077a0054225828f089e195424c4a3f82f210c47df8deb091201c46e28a3f0cae37840e78170947f05e46e280d120c20b7c6e94a2f84aa374a218c179086228b60698df68e7b18142f98bcc8e430b7c8a3443182f237cc242807102da01b402686e70862378432b8dc505ae18ac3908db505d200241dd904706660d0c6c8816520fe42a451f472182f2195c6e282d700e205b4373818f1ba642d412a9063224229520c7c07100da013437382e3208e0eec6c88333038a063a32bc06d0dce4192218c179090a01c402681cf05ba02b43a188570ebe1e343ed84311af23714315836d19ea0a3c008817a886305e42428071039e013416e80ad0e86215c3c68db508623714315836d04260a3a218c1791b6a121403881cf009a0b7405684311ba6095432b86711bfd195e16e865688631d0c42b871f0e82215439a817900e2013437382df228e0a6c14f8d2b05420834017817fa09a01ec218817382e6005a0bcca2f0e2205e406780d31bba42ec004417982fe05e4517871105ae122c0e88071009a02b43a0874510aa21243f287d3145a002439e87211bb928b6245807103a205fc0bc8a2f0e220b5c02680ad0e8a21243aa87d30e8221543f2806d0dce0b845168ddd077642ec199834302ca44d46ad4dab8bd637e26b0c03300c528be51787111ac203440698ddd05c6373a6b0c17902fe28bc38880c1089a0f341de82c91f7e122c0e88071009a02b43a0874510aa212439487d3215e0b8c8598d610be6369c6d5803504d6018a857c04d0e7a42bc6d44a2f8e2228bc85fc0cf01a2034c6ee8dcf2177411c6c650b39bb236b48128dca945f122c03881d102fe1c4416b804d015a1d1442487830fa61d0442a87e502f23efc5178a2d9f7e01b43738721145928be5178de8a13f01b43739089876e36a281bc333077528be16b806d009a1b9c6d88ddd042617cc1dd8333046528b61db8dd88e470f3406f84748e4301342ba856d0802125c1de844f089505fe03686e70e2205fc6bc903b1b7505fe388848b03a201c40bf872105920b9c16f873d1b5237242f980d104aa0bd2390c17f02f201b437390610e420edc33047218dce0a7c015844b089e0a6c150869b1f7e1a84302848b03a201c402686ef0de202b43a088550e6a1f948269037228e023433f856d0e4228bc24d8db10be637a2390c6550cb6431c0ba8a2c82ff1c440bc8fbf09160744038804d1b4a36ec16d817f20c21c8c844417f9b4a0b6c390817901821124226844f077a05fa844c78305b601b437383bb06660964883417f82fe37026e3c5eb1b8d418606880c701a637046e791471a514136017807ea06f346c6928d19204f17cc12782f4a03f17b46fa41798a6e122c0e880711bda034c0bc901f1b7e1c446ed82e905c636bc6e6902584aa418a80fc2e70e22376a0bcc5371bda034c24581d100e201b402686e702f236fc16b80ad0e8a21243aa8783203e1c446ed83bb00120ccc1a19047147e428c6c5501f85ae01b43738daf0e22376c1dd8333203d05e60268d791b5e0b6c0bc501f809a09648094da188f201348594d87809a100a0b8c04d1af236d416c81711b41358602684870e46358268fc0d1018e347a6b0c04d22553556056874110aa1f9424c4d2784aa3fe267fc3b71b7533be20084d90281339e026820d002a0014109840300c642246d74bb5832602d40ca81971a82401c69343758dce0aa61db8dda831f084c12c9025015905fe03880d3209905e66ce8171815a093c019902680db01b40b880d31aea05c406986e702f207740ef817f21de0aa40c783751bc21f166f9836d1ac10dd60c782a902e2034c0bf90ef02f2077437387c5177a1c441ba47c582f207740b880d3031e0db46ee418f831e05c40698d791b810aa60bf817101a643bc6f6817f02f2077c0c78d790e42077439e836d0dce18ac5d3417f8d4605e40ef869b03b60ff428481dd02e2034c0c78d7919ce37040bf86e71bba37dc1b684e3176905fe0bc8171017e077c1fe80d3018e01746fb8d290a6e37b42248469084d05e68be817180da05c40bc8d711f7e44020bcc17100da063c6bc907b038601340bc82a903b607740ef908b19fe02b43a188570ebe1e343ed87c502fa05fc6aa47c58f8a3efc80f8d2301de06041c6836d06de33c46f08ddb0c56438421e8015078e0f242ac870d224e0a2a3e2cd571b7a3764077877386da0602154c17900da063c6bc907b038601343738cef03d607a484582a90ee63efc3e2817f0ebe215c3a1909f015905fe0be817f01de0db46a947c5831e)) (q (ReplayFast.packedGroup 6 0x1b402686e70e4a0aa46ed83bb208e0d0c19990e91ab2055485442a9855205e41ba84910dde1bc4373862b175e2f3432d867917a12ebe350869b0bf50aa60bc848f0182027c03686e7055211dc038817906ea0b5c0268177015a1d1442487d30e8221543f283c31b42100426c85810b1a196c24e472582f20dd416b848f092211dc038816d009a0174350869b0c0a2ebc5da8daf21be09643924bb582f21a6c24886a10c0a027c060806d0dce18ac5e685f321112ebe04f817906ea0b5c2478477018201c4036804d0dce05dc056874510921f4c3c1909f042617cc6d08233206e376a1bac09f06ea2ebc6bc80091b752ebe0bc86ef0de20dd433f848f092211dc060816d0d421a6c37386050e1e0a6c150817f02ee2d9c5d6c5f319ea369a5b3c6e7218e2f3a0bfc73d00e201340bf8dcd1b5e095433990dc8e7b0b4416d8da68e1f013402e8db91b4a09542f98d0486eb030404f806d0dce0dd46bc8cfe86eb027c0bc848f092211dc060807100da0134350869b0c0a1cf41ba8b670e1e1c846dd8da5208e0b6c6c8908121851c3e04f8d210e1e411c0e28d1696cf1bcc378807708ae11cc3738baf0cbe2eb239ec09f02f211dc060807100da05dc0ba873d042e1c3c39090411b751c3e0bc848f08ee34743878d1a8e7b05e424784771b7e36bc387c2db02e5085e01783c308ae01f439c87371092215c3e987e71b8d027e0bc806d042e031406880c701a6373c10a836d013e0a0c29c90ef0746159c34d86e71bda40a41858db1069e0cfc3158b66850712446f4409f82f2085c06780c701a634a40688dcf042a0db4062806d00ba0ff404f85870a720a0c2248d8d08d21694212453980b20b84061409f82f2123c04f42839bda18ac14142159a521c846e0409f842e034c06380d1013e01346f68dcf1a520f0c3908dc1042a215c3e88dab080508563af878d0fb60852141c3fd0d421a6c373873d1b61085e10b82831b2a12241414437889a0f3401284490de20b8406180df04150a0e10b8179091e113403685870892113c1de858b09b2346416a8071039e0134056874110aa1f943a288490fa637fc2c6849721dd085e10b828308fe37b2141cd19042e0db421a8282842f346416a81cf02f201c4036804d015a1d0c3a2885710921d7c3c687db0eaa085c10a8de7219e12446ac858b01de1364277813102ae37ba185d0291ab5063e0e78071031d0a362c68496842f346416a8071039e0134056874510921f4c3a188570fb61e343af836d02f2159c036821519e6085c2c584d908021e343af8071002600541e2817b051e0a242a683930c463e1210bcd1905aa01c40e7804d015a1d0c42b875f0f1a1f6c10a8cf319da01643a288490fa61d0442a87e50e520db40bc8567018237b4673828f05120a8410b8dcd19ea0a94339840309320f147c3421780e2073c02680ad0e8a21243e9874310ae1d7c3a088550fca1ca410b8d870bd637d210bc0b5018201c402680070026018c0bd824903262ed41858d8b0cda428c7da421586da0b540e780710a7214d421b862b08760a3c14686430022084410b82150e1e05ec1c98ceb1f0133b61fe8d1905aa01c40e7804d015a1d0c42b87db0f1a1d7c6768daf21be084c12c8ff899db1a6c1fe86a10c0a0db416a81cf00e21b9c29c8535086e18ac21d828f179a0a3432180110426085c10a85f102f633b46ea50a38b1a12726e3c04d080243d424b4d19839e05e40388d191b8e12246ca5061a26e01fa6e3c06d091e162c26c844d077a00940158fbf074601343738dc71af20a7c33082df015a1d1442487d31bfe41846d64dff809a10026e3c06d091e161c2c6844d077a1124227842f221a364c3e788550fca125c6e04d199a3211fc2428dec9a330b740e7817900e201b402680ad0e8a21243e987551a3235e46df8d611b7a433c2488d4f0b1603bc26c84ef0262055c6e14d9380da01346c94d619af237046e38da09a330b740e7817914a605cc68c8179039e0b74038804d015a1d1442487551ac236ce036804d1b5a433c2488d4d0b1603bc26c84ef0262055c6d94d6185ba0134056874510921d543a088550f320e8c03686e71bfe02e4060858b09b2418486784ef1ba209546b0907f853a0a841774d618e8a21243c1874110aa1ca4026820d045a0cfc6b08d4a9ba301348a88dd11aa2055c09a50618e8a21243c1874110aa1e6416e806d009a1b9c6e5825520c20a8414e8027041a08b4199833f027e355a830c2dd05dd37fe03686f50de61bbc37886e705360a7c1508023058e37fc248858b0b0e030c27780dd0b6137fe3a088550f320b746e5825505dd346616e8071039e0134056874510921e0c3e9806d0dce0ff40bf8daf21be373412a822f0462083400a8333067e0a7c2048d59017213640a2417f80e20134056817f1a32369a6c9c58b09b2100268cc74110aa1ca40268d9300660984031417f87860134056874510921f4c03686e70be6368420484d90b16030414f8dcf041a349a0b9c071009a02b40bc806d0dce0b7c390829b053e0a84011820d02e628b40bf8de6945b1bcc37784910b1628b42c3473581ca16c20bfc74310ae1c7c3a088550e6a01c40268d9b1a4a00cc0bf417380e20134056874310ae1c7c3a088550e6a34640198df91b5e346c1e181729bf301342f9824f1ff134663a188570e3e) (q (ReplayFast.packedGroup 6 0x37640e88fbf1bb6198405687410e86215442b87290fb62a445d64a8f88fa11e4802417d82e219840f6817d0e950aa616f843082fb01c40e7804d015a1d0c42b875f0e82215439481cf013e01c402682a9151e0db40c0800302f92a3e7df874310ae1f6c04f80710e222a3a5e7c04d015a1d0442a872900c600147fc4bb58606030a5d6d0e1087236ec22b87211a412a46026800722be018a547cdf31b8a10e439084571a551d2e3888db487ff011c04842a98e822154394804d000e05f612c806282f30b6405a8071089e114422b8de51a4a1c840238dbd227e024a0b9c04d000e018c1278d9a82e3027c038804d0d421a6c1fe847b02e2198430281731bc236a40e885f3015a32ec3a087450caa215442487e50fa612742b8817682e705c4330847b013e01c40b6806d009a1a6c0e780ad0e861d1442b88490ebe1f4c0bb84d902f203940be844d004a00a406182df02e634ca0bec74510921f4c3a188570fb60ff423d809f00e205f46c390df0be610e4102d0e108ae36943908d1a82fb0f0c6c04179809a11ec1fe874510921f4c0bb874310ae1f6c3af874110aa1f9439481cf0d361a8430281790892113422783bd0932196c6c341798dde1bcc2d6847b07fa027c03881791b0e437c2f9843f1b6a35f4329916282f3027c038804d000e004c1e183ff00c205f46c581f5195d05de1fe8a91080105c623d83fd013e01c402686a10d3605c46f08da903a2198430285f3015a32ec3a087450caa215442487e50fa612742b8840682e311ec1fe807100da01340e78661092602b40bc84d902ee01c40e7804d015a1d0c42b875f0182027c0b686e71a6605c414f84e31a9608346fc8d4c82f31d1442487d30e86215c3af874110aa1f9439481cf016a11ec04f807100da01342008407077a001c009844b00c205f42278193092e16340fa85f3040a35f20bbc0bb0d360d240a241738692051a04fc09f217e01b4373817320761d2a0b9c177055205e42b38bad02e601c40368db11b9e37a418582551f7e07346f6848520c6442c6e04173975a05e40368173151d2eb6154809f1bb22eb47df906e8e97027c6ee8177813e05dc23f8bb500123724168874a976b027c0b9817900da162c2c382a902ee11fc6bc84d900e21bcc37786e705c22ed41dd904706660d0c39a85b109de36f46ab82d7223d2ed60bb847f21161d2a52bc5270a0905de154817900da05cc2c3858d0b16136437786f10dce11fc5d68a8f0cfe1cf485a8375219e2ed43398bcf039a05dc6a6825514ad2f3e339847f00e201348a04bcd8fca12725dac07102da369c83c8d5101de0cec87943758dde1bc433f86a10d3636b46e5860504aa19cc1ba4bad8cc21d2a547c5870b161bcc34d86ef0dce0b8c82383bb0b6213c41a6474b855205e403681730b16136404f8071009a1c966ec90cf09de354c6ef80ef039a055c221c0ad210e04c2154c09f0552110c39280091bb91c9622182a902e605e4038804d091214d439e87d310921d1405681770d360ff435086050dde1bc46d8867f0be62d9a221c2a902f201b40b985870b1a162c26c809f00e2013423d84431af200246dd8dc905ae19cc24e87e90fda21243e487d30e96101c056817719e9110e23d82a902f201b40b985870b1a162c26c8071009a1cf43928177015a2ebc22147258d360ff43508605175a1c9239ac16d0dce07148748d8506860eea154c17302f201b42c5858705521bcc37785390a4e1cd22f8c5e70be10aa60b9809f02f201c4026848905522a3c29a87d310921d1405681c5152642ec6c24a93a08e377229ac48907fa01b42c584d9009a14d4548c3bd0786113486f8406951f0b6c6d845358912364a154c09f02e612240bc806d0b0e16342c584d900e2013415484430a6a17cc5478da905ae411c05681c51af914d6026817302f201b42c584d90b0e163404f83fd0552110c244869b0d42181403885350e492a3e1fe86e721be17cc2268da5005636da392c489218e17c62038f8f0939110e24483fd0e821d1442a88490fca1f4c24b8401080e113c1de844321bd0aa604f83fd02e6122434d86a10c0a05e403685870b1a162c26c8071009a0f0c20087cf0fa6215442487e50e8a1274154853582ee02b416482db213d0aa6336865b16cd05ce04f81790d421a6c37786f109220aa46ec828302e6372c33f8009216a19cc6d6860504aa0dd6548865f152505ce03680c10dce027c0bc8491055237641dd833308ee01c402690471b1207140b281731af20d0c6de85351aad05ce0bc84910552027c6ec90471b12071437380c100da0eec199848f08ee01c40268dad05b609640b980ad210a441a154c09f02f21244350869b0dde1bc41548ddd06ea373c33f8009216a36c430285f304aa2a3c32a8a9086eb01b406086e7013e0aa46ee83bb066611dc038804d208e36340e2816506ea35e41a18dc11ab614d616b90a886eb0aa40bc809f1bba411c6c681c5091e11dc038804d1b620b6c2f9825902e63fe41098dc08553027c0bc848f08ee159c038804d0dde1bc4373837505ae0aa433f87250012376c6788dc90a6a18ac3398bd102ee0dac05687410e8a215442487e50fa612646d084550be243525d7c74510921f4c3a088550fca01341e18da1080217cc26c8da70b0219cc85142a9813e05e41ba82d7091e11dc060807102da) (ReplayFast.packedGroup 6 0x1bc433f843702de01b421e836d051110f6339849d0e2216342c38dc4878b018437786f10cfe05bc1fe809f00e20134350869b0cc218141e280ad039e10c46e443c587fa1a6c35086050dde1bc433f806d0e8a21243e9817709b2162c1e284318ce605fa1e2cdc906d71c446e9416f80c2027c37786f102de35e4004867f086e0dac0e784391b76123c339836f9bb618ac660436b813e01840b78d7900121bbc378867f086e34f4038804d015a1d043a1874510aa215c42487290fca1d7c3c687d308620a241b6836f06d633c43398cc1093a126431486230cbe15446c384070d860f147c04289813e01c402686e703022efc001801100c60bb414444378dce43fc5de8655177d10c637786f10cfe36ec6dc867319821c4432f8dc51b42123c6df41719ba6138c6a8416f87fa018404f86a10d361bbc378867f0c0a1cf40b881cf02fe19cc0b78dc882ff330432f8cbc82df01346d38d9702de17cc127878a82e3018439e86ef0de219fc060809f00e201b402686e7015a05c43a288490f0605fc1dd90b5066644246d382838ce609ac545417f80c21cf40b8828100e2013405683fd0d361a8430286ef0de219fc04f817f08620a0c6da8da9091e0db45d790df16cd10c61fe869b0d4218143738da721fe2a3a0bfc0610e7a05fc80d828380e209542f98bce82ff1c446e4417180c20304373816d05060a6c14f82a100560ff4038804d015a1d0442a87e502e210c40bf84928863112c22783c98ce61262141c3fd0d361a8430286ef0de219fc38741719b4e409c6cb416f80da030437383bb0666369c6cb824f21550186036817100c211dc23f848b090a37dc6f684370b0d01860b882e100da01840b781cf15261cd20b7c17105c201b437383b702de01840b88d79013e01c40268283211602b43a288490eaa3774388865c85070a0c6ee82a98e2211520b7c17105c205bc37382a882df01840b88d7900e201340b78d3d015a3774388845282df01840b88d7900e201340b78d3d015a37743a188570fb601840b88d79013e01c4548843d091e0f1c6f6416f80c21c446ee406182e20b8402c806d00c205bc0e784310e69085e2c58a570b0d05be0b7806102e20b8402c807100da01341e4908b015a1d144248755042e19746f08a2d1bb119761708d7900b2027c03686e708aa162c2c384370a6a0db45de862b145a379a29ac4d9009a36f427e84ef1a9e370c0778157026111563738deb1b8a3efc3e2421780e201340b883c9211602b43a188570fb635e404f86e70e2233c46dd8dd91f7e085c6ed43c980c205c46bc809f00e201b402683c91a7a02b43a188570fb6114c6dd8de1078e161c21b8dda88a71d1442487d30e86215c3ed875f02e235e404f807100da013421e858b0b0e136421b84010e4a004c3b9443d813e01c46e28a55078e37ca1e4c06102e20b846bc8059013e01c40268d3d015a1d0c42b87db0e2236ec1e3865d1bb501860b882e100da1b9c1db8060865f0cbc0fe43c7878643820b7c17100da0b84820406180c205bc0e78439092237620b7c06102e235e469e809f00e2013437380ad0e86215c3ed816f19e236ec6ec8fbf0922376c6f082178c562eb45de843d078e0f241b7836b0e1a114c22a8f8082df05c46bc8061013e1bbc37886e70e2205bc1b68bbd0caa19e45df416f9b8a12446de406182e20b846bc809f00e201b402686e70a6a073c39a84391b76123c6ed83c30c562eb45de87dd02de212410b8a1b0e5a34840d98d3b0062057c030453582e235e469e809f00e2013405685350e86215c3ed8b8f1bc2123c6ed83c317592e3e0b88d791a7a01c402680ad0e86215c3c6875f0e8221543948535016a0b8404f8a9106da0604001801100c60a24124915c952335e46e2848f0e4b1d1442487d31af235846df453580e21c4429a85eb1bc514d617a82651b3110e60e781d11bc10c2e37382e3055301b41db417180da41140b84205a2ce02b20f6c2d3202505c60b88ddd02e2027c036869b040a07b42448de91f7e433c1a78b9f21ee0cfc3328b8e83db122c244848520d607b2102c1cf02e201c4026820505521984056874510921f4c3aa85351b6608140b882a9039e01c4026806d0cc202b43a288490fa614d42c584d90ace063c18542a9813e1a8434d8491050636c430285f3181508160b881738e2237da0b8c47f02e636a40b8809f00e201b402682050b16161c26c858d0cc21c94350869b07fa05dc2f986050f9e32ec42a86551799081604f80710922123c6ec8ddb0be60f0c6d08bad0fa205e642b87da82e711fc0e78171013e01c4036804d0de61bbc0bc858b0b0e136433080ad0e861d1442b88490ebe1e343ed87d30eaa05dc0b98db300b63efc86784ef031e348c2d882a914a505f616f80c282e701b42c584d900e2073c02680ad0e8a21243e981770e86215c3ed874110aa1f9439485870b1a36b424b844f02e611246f34173813e01c40b9845721c234943908dbc82ef01340bb4179839e05c404f8071009a12442478661015a1d043a1874510aa215c42487e50fb61f4c0bc8dad1b5e0f0c1028dc682f301c40e7804d015a1d0c42b87db0f1a1d0442a87290922123c04f817d1bce05e40b98438951f17cc5dd417d80e2073c02680ad0e8a21243e985f305ea36841278d9c82e3027c038804d02e22a3c0be8de11b52))))) (q (q (q (ReplayFast.packedGroup 6 0x1134227802b00520ef41e68ffd1ade359c86d8035091210243e787d10fae215442b880f0f9a1c7c3c383e107be36dc004803d0c6616dc674804d20f635a410990b72212005c12e824f06820cf4253881c8863085403681770b1613642c383fd0cc21a6c35184312032295a218c3fd218a00240268d671ae617cc1e184091aca1f5c107824f101e1e1c1174177842a00240368177089a00a47fe843682ef0854004803d00da05dc218837505be424c85c417787fa4314004809f0cc2085401e806d009a1b9c0698669203206441ba80e901ee0b7c85c85f100e602b43a288490fa605dc271907c8cd3034c1fe90c50012359c6b985f300c10dd637a86f30dce0dd232ec00921f110c60048d74842b085421884398182002401e806d0dce123c6ba8ded032218ac013829f1b8110c60b98215818202ec004806d0d421a6c3738439042a027c33482dd0cba40640c88027086245c420884928cd3002421c8215013e19843344215818202ec004803d00da28b424782150c56379a334c0d308ee0304036804d0dce197480c8191004e03a407b829f02fe10bc7df910d1b5a355c69f8073067e052c841417f88ee002401e804d02fe01cc056874510921d543158daf1ab218a46a0417f88ee0304026805d02fe36946a78075067e02b48438cfc8cbb034c23b80c1001200f402686e71ae23efc8928d730e420a6c03a8d651a260a84056803308ae433403f46239ab2350403980310296402221cc69b0872406422a80bb0dce01b40c880270d420ff406085fb0861115637380c100da0644013829f01ee03a480c8009007a188c24784550caf074c6ac85358c56353a22ac2dd001200f429a84550be643ea314c33f220514d60698477018201340308daf02fe356429a8d408c47406437380c100da0644013829f01ee03a406987110be3002404f82dd009a37146da8d5f1a8a14d60398213067e052c33444558be6369221cc009007a10e46bc84548873002416e80d308ee00f46b385f3087211568928453891e10da21cc009009a1c846b28d13049e1c7221bc7111aed10c634d834b048d0dd681c8191004203dc1ba80c2878f002403680cf018e034c6c68d2920b235d21e2c4e322fe350a1bac0df01ca0702154c4010507413c394416f801201b43738d6d02de36ea10ac00900da1b9c6b8816f1b7905fe004806d0dce35cc6df816fa15a064204fc1d303ae357c80c8d7680c3013403a90c31b41002600480d101a6373c030800901a6033c85d40618012034c06380d1013e1bd434b869b0dde1b9c6e78ddd042a0db419686e116122f041af895e801300240b78489090a37a47df8dec8013018404f817f0506002485a873d055209ac026805d0d421a6c3738a511512197c143862b0caa2a1c6818fbf0c090aa6141816f0cae3702144c4d90b150a0e0b7828300e201340bf8061051235e467b80ad0e8221543cc809f19ee09ac606865505ed0a260b7828302fe01c40268661015a1d043a2885510921e643c182890552377404f816f0cc21b9c1b68bbd21de43ec0268255078a42da154c16f1bba0a240b7828300e2013433080ad0e8a21243aa82a91b661d2a154c16f050601c40268661015a1d0442a879902fe09541548375078b196c17b42a98512027c886842f14a60aa21bac0ad0e8221543cc86e71ff2083483f428982de018404f828886df0a7415090dc85131a6c35083fd0c0a1bbc3788db10cfe17cc1448cbc8507073c6ee417f82de01846e7416f88fe018404f86ef0de219fc0bf90b5050605bc030817f001242d41ba873d00e205b4036804d1b4e0dbc05681d120f2433c6e9436f80da0134373874510921e0c1b78db905ce0a7c1dd8d97041a0ccc127822c86df3efc6e6809f0c5634bc544417f80c21bbc378867f02de027c038806d009a1b9c1e2843702fe35e469e836f039e02b43a288490eaa19cc3888bbf08aa0db429a858a82ff10dc1e280610dde1bc433f809f00da0f1c21881cf039a05fc21c44318cc20f1403086ef0de219fc0b7809f00e2013437384531b520dbc339843104aa179c86e8ff905421d3a229c66100e20134056874510921d543a088550f320f140b786730e220bdc12a8db31b6910de1e280610dde1bc433f816f013e10dc6bc845306df37646dd86731f7e0dba229cd7900c21bbc378867f02de027c22984910551114e3738dbd0ce60db45df4437878a018437786f10cfe027c1e384910872027c03086ef0de219fc1e283c71f7e19840608071009a1b9c21b8da91bb619cc12a8cc121ba18ac150829b1b7510de04f80610dde1bc433f83c709220304373843705360a843a58071087b013412a900e886f05bc04f82a8878f1a8434d860508610f1603086ef0de219fc0b7809f00e201346e48dcb086e073c16e8d79015a369c3a288490eaa0f141b5806d0b1613f426c84ef1ba10f16030849106d505fe84b8d5282df018404f86a10d361bbc37883fd0cfe05bc0048605086205fc6d385f30513195465d416f80c21bbc378867f02de027c036804d078a35e421b82890872162c2c38673086213642c685f085130f146bc8d3d013e018437786f10cfe10dc0b78071009a02b43a0874310aa215c3f287db051236ec33983c7093234c46ed4289878a35e469e8071009a02b43a188570f1a1d7c3a088550fca1ca404f80610dde) (ReplayFast.packedGroup 6 0x115c830409f813e0024332803c813f01f40b782e7013e01cc03a8dbe813f002401e809f00fa05840b782e702fe0134056874110aa1ca410a862b204a36ba0b7c6e700da0edc03e4161813e00246b58d731ace121412a80091ae601d403e910b0cb9027e185807d801201b402686e702ee027c6b68dc90f3640640c885f1004e00a407480f700fa376c7df844d089637640608477091e113c0b7829f1a7a378403981d5055202b203ec009013e00f403e8da91af218ac6dd414b809a02b402687410e8a215442487290eaa017c218812e80fb01d4004809f0f3635b4373806d032203dc69d814b2072064c0bb85f122523724871872b10ae1cdc0b081c71b0a377482c8d2108ae01f20b0c177013e3724004879b1ada1b9c036819101ee34ec0a585f121c61ca442a87530e820b3403a80e9009a02b40988477090613642c58de0813f05dc004806d009a05847df817100b235e41f08173013602a404f848f0b161134224866909b20ef422790191ad635c42008d750f9e3e341e441739f7e10bc004806d0dce05cc6b881910052113424783de82e701b402686e7042e05cc0c885f1005203a407b844d089611dc247844f06d60aa4056807300de353c6e28d1d20b223ba154c04d0e821d1442a88490fca1d541e48d5b078a37da0b9c00900da01346b58d4720f6034424480ad0e8a21243e98173089a0ef420084d909c6162c6bb4217801201b402690191ad641ec0688489015a1d1442487d302e6113401483bd19dd05ce004845282e305847df8177001201b40268171013602a404f848f0b16113433484d9077a0f3480c8d6f1ad635c46b3803504aa0aa4031417182ee28bc0b08fbf085e002403686e702e2225c6b88dad01a240640c8825501ee1a5a0b8c17702c201b43738171032200a42268455091e05ca0b8ca2f085e00240268d6b1ace436c24480d104aa2f3c3c5800d045d0586004803d02c235e432e90190cae05846bc865d0dce01b40c880f702ee17c480c8009007a0b7402681711ab235046df8031029601cc839804d19f505c60b08d790cba1b9c036819101ee05dc2f8901905ba013403a8171090a02b20b8c009007a35e429a804d0e822154394862b067a34da0b0c17102ee002403686f30dde1bc43738661042e40640c880f70682074c0e4809f1aa2355c6ac8d490922162c82c84ef0cfe356c2398d111aba19cc22b816112f50d060bb81710cc2085c373806d032203dc2f8901906821c3444b43418cc205dc0b88217068212143d580750dce01b40c880f701d217c480c804d015a1d043a2885510921ca43aa836f06ea45cc6a68d350296445c02f437580ea10f21b7c04d1aa234e43148da6842f0024036865d1ad635cc6b88d6700ea121410b81d3013e433c6a3421784aa0344004803d009a1b9c05687410e8a215442487290f321e0c10b8d47067e08141168653041a0dba10bc25501a200243738217004e0a7415082f30ce635d210bc06d00b6013409f8333223608b20b8c177001200f40b88d790cba40642f886570cba1b9c036819101ee406416e83fd218a013410b86231b7d085e16e804d00ea02b43a088550e52002401e90190dce01b40c880f70c560dd20bfcdcd0c5636e20b8c3fd02ee002433083a9203205c404f866908aa10e20b8c1770cc20ea4373806d032203dc07480270d3640642f883fd0d4605fc10b866102ee0ea480c85f10dce01b40c8802701d203dc0bf83fd218a013438780ad0e8a21243aa84a702ee19841d490190e1e1b9c036819101d217c41fe90c5086e05c43d5843d854210f2387c6a30d360ff428486a10c0a01d46ac8df321be138c47841719b9a45446a8817100ea43ca21bc3a9203217c4373806d0322009c07480f702fe0ff4862804d086e42e46e680730426437c693417f8dce030414f817e87530ff434d86a10c0a431400486ef0de235cc6b385f30e1e19fc1d48b668e1f17cc03a80091ad60954068804d066e081234bcd570d2e34fa386cdaf1ab2350412a8697867e052c8174669801201b434d86a303a6072404f8d490b16161c2d285048be301b406780d12136347a21bc3c3090201d451786e700da064407b80e92032013405687410e861d1442a885710921ca438f87550f06085421b84a79a9a34d4878917e886f1b9c036819101ee03a480c804d0426005c0188d391a5a095419f9012842b1b9c036819101ee40646dc8d371a9e08546d2443184920ccc12043e1a30e33dc6dc4375878e013469b8d4f067b00c48c042158296438a0bbc009007a01b402686e702ee35b43cd8191225200a407b8d3b0296085403982d70c56376c2268477091e0f1c6f081d5201108560bb816f05be36ea0bbc06d0de61bc410a81771af20b841ba865d08921134391853882ef0854004806d0dce05dc19e8fbf089a35c40148190867b05dc3308215001200f4036804d0dce0cf480c819106ea03a407b82df07c2162c26c84310c5636bc6ac8d4104260cfc0a581330eae20e43c2901f046510c680c8dbf1a9e074c1a043e185be002404f834107bf1c4480243418dce01b40c880f701d24064004803d009a01d4242862b1b4a34dc6a7814b067e04bc3ab88390e8e02b406780c71afe416468e433d801201b46b8865d00b60b7c516843682ef198410a800900da013437381770b161364218842f0892)) (q (ReplayFast.packedGroup 6 0x10c2516c5bf0b7a00b24bdc70f0c51257e28c84bf07b211d217dc2fb176923c61cc870a90a3152442848ef840207fc0614897821606a2448c73d056521a629685a890cb18a418a87b506ed218e83486dc90c30c541bb485980ea01bc42c485f80ea01cc42b485d82323faa42dc84f1061216624a846290af16dc31648558232133a428c4a50a812126173837b16b5211e02887d7217a408c860800d045d211603a84850e89210606e80c2907f1c1c384846c8417112422683cd041520f61e1883b880620e61418062906712440ec84f7194208042c1482f85a20b74717476d809e138c3b68fb3026d20b616783aa905700d4068826f00c520a616788278fe205fc1d548238abe0702410c2830291207601f8090903303ec0dc48178cde17ac33545af867204ba2d5c5af0df616aa1bac1c906e9203e0e9833f025d186e36d861a8f570a8c10887aa90171744746480189fa05023ffc7d908011fde1cf832c8fdb40ac11747e384b207b23f0c6470cf11f7e34e84188f4b1e9419547dd80ae079c06147db83d204fa3e9c01b20a91d261db839b1f6d0a2e1b681cf02f508a6108828b0e9208a23e7c3e908d91f3629184ab1fed1f2e1df8400828f03d40a34747845e1ce600a8402821b0b342f686710cd501ee03d810d0e8e1ce23e4c33b0bbd1f1e3a28dd70e521f64031800708011f1616685ed0ce23eec11747c389c604da3dfc3cb042d1ef626c87b38bce085a3d8c5ef05830efc20142bd85821c1c15e47af87d6114a3d5c2cb21ce0a2a0dac1b5011d1ea67d485d88f4711ec3a2479b86660ee21e8c3d1079e1a9a3cbc05f205a177a3c7c7151f251d263a4878e8f27038402090548f1b1b541a443678db60d9a3c5d0fd00c5052e02c814a80cf01bc033478780a23fe2102c0510409018624080608f07014c3c5477f838e41da3bec07322651dde23e91628ee70b3c17b418f85b2063a3b7c05322111db624190b08ebf071c8b4475d88f6361a3abc06f20991b9635886e480c70134031405f809a017a032c04d00c9176635585d882f701c40bd422d80a208b2145c073051506060388180880b014c202440380a6100a03dc06f00f510ee03a843a8803014c200440980a61022203c053080d08ce0288232845f0144117423180a208c209bc04f026d04c602781308267013c0994135809e04d2097c04f025d0cae357832a89871ab426144c78d5a131a262c6ad0989130635684c0851f01cc147443f80ea10fa25fc6ad097d176e35585da8bab1aac2ea45d78d56175a1a0c6b106811d5642888448ea721443ff475190a2208232bc85d0cad1d3e42488288e9721243d7474990921df23a3c8490ea11d1642a900a8e871f2c3de47418f961ea239ec7cb0f2d1cee3e5876e8e6f206440b47359032202a396c81910011cae40c87f68e4b20643f1472390321db2390c83f10651c7e41f87e08e3b20fc41145e390d2178a387c869105d1c3643488268ddb1f2441e46e38f9220b2370c7c90fd90c7e407831e8dbf203c41d469b901e20aa34bc80f0f651a4e41c87b08cd320e43bb439590ae0e5200bc857002d198643286ec8cbb218c376465790b61bb2314c8590dd9188e43086ec8be3217c37645e5908e1a4a2f1c8410d250e563df8394863f1e8c18f40178e3e005a1bac0cf009a0dd22f0c36d039e0b541d541ed80a207b22efc0ef009e416a2bdc0db007e415229ac05920d9135e02a8ffe89ab1b2c7f944d38d623e6a268c6b30bbd0cc635b833084830164120424780b2091a121c0590485091602c8244899f1ad4268413f80ae04fa0a2c0570289051e02b81468287015c0a1414180ae0502253c6b30bc9115635985e088a71acc2f1443d8d6a135a21cc6b509a510de35a84ce88631ad426a432d8d6e0cb220cc6b10dc10f8635886e2870b1b9c1c243818dce0e021bec6e706f90f7e3658fe4878f1adc7d743c580b23dba004c0091a0d0ea60048d0886eb363c02f436f80ae40d21b5c83f0f2506e602b81db027d06de0dc8709036d0d0629586cd0dbd0cf632583eb08d90c2e850878c85531694103421780b6106210ac1df0b1505fe40787c682e70b6402881cf22ae05cc8094177867640ba0b9c78310921f0a0b8c7c90fbd05be42a875c82c300a41fd40ad81c6415204fc35f12b501fe209850480fb1d1c056406d89523e1a033d14500fd00f607180c280131b9c036807d207601f403686e7007a408403e800900da1b9c03390651ad1019e03380091ad6359c12a803d1f7e35c4217809f0152026c053804d21b61e2c85b403d80fa01b437381610322009c853816100da4064033807d001200f40bf816f20b241448728a3c82df027c004803d210218ac887416180fa01b437390650cb9019e04f809b00cd027e03e83c7013e01b482e409f813e01b43738161032200a422680c102dd058604f80671f7e01f4004804d0d421a6c6b38d711ad6095416690b50c0a12242f987491122442a033c07d001201b4026869b0dce0b8c82383bb06660d3480c8d671ac609640b280670e5221543bf82db0af5027e03e806d0dce40ec03e869b013e058480c85f1069a453a0b0c0d1019e01f400491191ac5027e03e806d0d361b9c04f82c90776058480c834c82c301f405180091ae6359c16682d31ad635a48238721202e358c6b28d13054235d40b280330e76) (q (ReplayFast.packedGroup 6 0x89c1c78f7b056521de35786f90c5e2274454885f0b6e20c441a87210ea21fcc39a8877115a184480c4877a036227c1a088a110ee407e0848d70a03701c403a8db10942150445150198c460c942eb50178a4610da809c39706f9402e1708244836b03740da50098e8a003c2005005829e21f27ffd02d02913ff60ad803106e920ee1cb837e8f0720ec3c1468184261a027fdc389127d3b8e1c689ec93ff15244ff4d6b87b634fa4ffc5570aaa27fa6b1cd6b1ddd06560ca8d631dc53fe66ef8e13029a38327f9c55b099d38260b18e089fdf1b4c2dd85fa9fcb13dc7fd4fe38b3212727e4c20f05b208b240ec0db10393e5e0208f969f77033423f80669f5f15347f74f9b8d4e0f447c7c5c300593e3610c8fc89f130b6419b82049edf0e741964f5d81ca080c1048307061e376e2af83a10e32376a795c057068a3fd435383d700593c3e7878bed0a1e306a787c50d0a262fda786c2cf01b23a5633b91409d1738340aa8e989ceb144428a851718f938be31f85d491c738bc472851311c538be28c850f11d9383e1898f809b9317cc6e44e0b8a92129425f4d73841e35ca6ffc06f00ea39d20d1c4b50d4d06560d181951cc937e60ea8df789c604c26fac2cd00f937ce22986a5086137be2f78257059a03544238409001e00546e84ded80b60164393c6d10c01126e393849a8033008400c839d074204726f5c2130f0d379e16990d09bb719243854dd98072019a6b9c24b1ba1352e0a981c703f9339e2a48d72947f1f5485e8fb12182002c09848bf8b76134245dc6a50d3a141245ac6b71bb121f616c8a3e8c07180c34e85fe8d93193c67345db839a352a261c2270c82176a057cde70a5621f46ed81551bb602dc057887d0412379c285805b00aa22d46f5815b0a5e109c45d83d9117e1b242518d95098537ae05d80b700ae1624766483b802a001441d4ddb816e02ec02b80551bb6162470a4ddb90fa22d409688be916b376c45a4d8f8c82363a6f4c4a3097d379e02d80550855379602d8057095614126f1c1511c113786707814d1c15377e0b2815f02aa3a526eec233206604da6edc05900ae1b3c1a64d1f8742347a6ecc39f1f11375682a801d0481374e39787d521da1002416c1c910593746166878682ef05540bb47838f0608ba6e7c29f053237361cc837e9b97083c6e4c2db045d1e2e3c587e89b8f02fc05a82089b8b0f342224dc3839240fa6e0c39b1f1136fe29b81809b7b013c0ea87f09b7703740d7808e9b7312c44c0c3d70d4d1a0616982328cfb19f437c8680928f074c09b48ef91de36b248ac947130224540848a0c930304140858980928f251c4ea8107165d36d635e86dc9b6712ac36a86a69b6314bc7fb4daf8b6e17526d6c55f0b5936ae0ee8d329b531aec36e44bb8d1a12ec2ec4d118a9e34426d3c7070e0a06f40dd8045012536962dd84529b3b1b5427f4d9b805a19642678111040536662a3856d0a750b0e1d0864f011a0b0a6cbc3e507e600b20b0c01b02c1011e02380968fdb1fb40314d958fde364e3fd84e89b23153c356831b074a35726c7c2230bb52ef61ec8bbc9a6f34dc2ce4d8d8a623f4a294c52919d9362e2f28d898e5612fa6c3c6450e1536162b284729b030bac15847a78e3a1e9a6bfc103037d01fe368807e9afb156c2908bae9af33a241558f2a9aef198439d81a89aeb16dc2eb4d73894a13026b8c4a30a2213026b7c6230e3a175241ec481107935761c58d5c9adb12942b68f869ad73adc0ce8e869ad315b429e4d67894a294e52985f09acb33bc25f48638d52218a6b1c19d1cd1358617282190485357e816812e9abb18dc14386290f6a0dc26adc21d0d4d356637e86f70dde355e353821d1f6d354e409859c9aa301cc16587f09a9f16942c44d4d8be6101a6a5c0ef088535266a4858f0b323c3a6a4cf5d0b263c326a3c0e503ba030a6a2c0e503be030a6a1c0291a62196408f486790ce212a6a0c40b005921562af85210956215269fc5b70bb12086410840082af395c0ab8e3e90e721cc29e4d3d81ba395241cc47b1072101a69dc47f090a3a2a3d5c62b0f5534e62198e6282f70734077817a9a6f1cdc32e4d3581a611e42214d3385ce030a075c0eb01de3902221c04f088534c62e08d2f8da61a9a696c2cb05de0c2c8974d2b88a6192c32680969a5312242f584029a4f19cc17b4d25838e425409a4d23873e3faa690c2e707610a5e1bd829686230e8c140837c86130c4405983089a3f159404681c09a3b1bac2868fe29a37128c28684c09a23128c6884d198dd614342b88d011a2f1674689c73710e134462868d0109821fcc4364d098c2a1b72683c55b086d341636781278e2a1062090c12700360482681c3a31a0133fe1f4843c99fb10dc352845299f70b9c1dc4cf78d3e3f4a67ac7150e1533ce322868299e33f4c34e84d099df1cac32e4ced8d9a3f4a675c56d0a8e1672674c31d103e175434684be99cf023423a4cbd8daa142265dc6d506952f36255843897831c643854bbf8e3216c25dec7f3097d2eee3118bb58e4218b25d7c4ab099d2eb63878790973f159c7f64b8f8a5a10da5b3c3f508a52d6e1d1837e96131c8c32e4a93863a15c4548c8130b3517761f785dc951f1c1c545c6fd0cf12a262b6853e950f214452bc4a514ab201c529c7f3098129461f58474947b0f642ea4a2f822e) (ReplayFast.packedGroup 6 0x227e672863919b9227632a8b1e9117142c445858f0b32352425e8ea49117222c7ad85911e150dde316868f0b6e0ddc585489b963a18cc58c488f8a32143459e485b9642216c30a8a4290b72c8458e8b191b5216dc42d862c911712f476185911d4122264448b550c622d5a444c6390c662d7a1bac16506e9221e0698dd282ef09640bb487781b2349a41cc0d310711db60ea876c902f122440b47c584ae1f12030c0d300c1217e3198d6a90b30e347d7483783a236fa405c6b51b651e562448d4c8f230b8c6a3477d83be353a2d7c1d30b5d1dde2a38a888ee71c64341476f8c8e1a0a3abc2d50ef91b9606b87768d9303543b945ff85ae1dba2cfc5470b3d14a62ad8b8e88c707940c5445d8aca1b22194c1db02810aee3198d3e849f153c68d40c7818e1d5a125c7170dc907ee38b852881330794650408185ca3dfa037c6470896025432486471166020404c81fb00de01cc1e68e7708ba39ea04cc6450c8e19b444e88da812b19243238095016a1e5204ac6470891020642c88b310ee113c357862f049e17fc040809904960254037807510ee18bc32689071cda217c41a872510161192125c081013201bc03a88b31cda1914324889a813322cc42c824f0bfe21dc22786af0c5e1e4404c809484430f3421840998c8a22cc42c824f0f22020443b844f0e0a1be40378073013207ec735806f00e639ec0388e611cfa0ca472481ad1cce16b42c988a5044e23ea0fdc44901820a64015844a813322cc42c8791111207ec459808110b2093c3c88645044201bc0398e7d10ee113c73d824b003e111c04c8e05008239ac1948e48849702040378073116601c47308e6b0652392407b811c81330264000824b00c508860378073044239aa125c099014a01bc03987330dc212743bb858d1f6a399a0fdc8b310b2093c3c88f8d0bfe21dc227824b0182111c1e981fa84973e3443b844f053200ac223848d03f718bc03a80730c06232445085b90c59056e2f98782810322cc42c824f0bfe21dc22786af0c5e221c15d8081012b22ac328838f11e5020604a87050df203742d680db01be02cc2ff82bb10ee113c317807500de01cc322815b010207ec7a48f471dfe164c452883711f507ee05985ff1f1a0a6c462824a82b70264000807500e6025c00e82991e923c6c7168f471dfe08843c58776812b17fc15d8877089e1c14317807100ea432c0498045012a1944470880911f2150442884a1086223a204ac877089e024c02290cb0e0a18bc03880750c8a02541c788a710be228c41a87350a8221442508431113d02562278093008a00fc04a81930d5e026400080a100e201d4037807311163d247758f1b1c5a3acc0d782211dfe056c02f872f0cd207ec2c984629117113c0498045007e007404a8f8d05320b9c16f888b0442223a445c19300e201d47728f211c463aac7898f29035e09547fe8efa857721dc317807500de01cc32686490576241c78d885f106a1c9423285d11e95221e459885910ee113c44380b501b6111c1e683d3084d221e43b844f0f221e568658093003e00fc223848d084d08861128221114d1e4632488d08bff21dc382862f00ea01bc0398909115219141c78905044e0acc3c887951fb21c9423283d907b6239c29f89010bfe10dc25588bc8a7f1c1437c8868849f2164459862f00e201d403780730ace231c127890911521914482822705661e447ec853f11ed17fe2978886849f22cc42c8567118e25ec127807300ea3c6c0378e790d5e21dc46e844f1116025c02285fe911701d403980711dd601bc73c81b10bff0ca4759424f92f622cc42c890d0c8a1abc2b388c711ba01d40378f8d0bfe02cc14c829b003a092c18280df1d1a37fc7368251049d092e322807500de092c44d8e6c8497191443b844f0c5e01c403a80db012e092c0d8837b111517fe45986af10b2159c46388dd12f62434456867d00e201bc03a8e6303ca3e346ff82df1d1a0a642f68023043a23240be84910bfd226e461889a915b3e343228877089e18bc0388075012a024c00e803f008a0a6417382df1116092e7748ee50496223e13c824e9117064c03a806f00e606bc5d6824b04f2223c44588ad049f223c113888a8497092c71182551e41092e125824f1c612eb67898f3d1d623cec77e8e2704c23ff24bdc8b310ee113c2478448921b1abc43b8567118e2374227862f0ca223ce31188e180ea01bc039871f0e42119431683d90b66115246ec62f0c9a1924483897b10bd231e1c788a90c5e01c403a88c711561914453885f106a1cd429f88a2918f18bc03880750c9a1924483885f106a1cd429f88f89153242432488a890b3216445948c5871e226a42cc8591199230e11388c6917b01d44798f6d11ed22261c8838f1111224611382b2910f24341af888690b318bc43b889110b2193444d485990ee18bc03a806f00e6237431688350e4a1cd442c84651186231c46283db0e0a1be42d4852d1179230e03880750ace14fc46148dd8b6e231a45ccfd90a812286357897a91231abc1c7807500de01cc7bd82b10ce6118e311871f08c521de43b864b117121de463862f00de01cc43b88a1113a191c48488ab106f217c113838f112220da44ec8a10c5e01bc039889d044e0e3c46e88ad85662eb442f48a18c92193c4704877914221dc32788b891431abc317806f00e6)))) (q (q (ReplayFast.packedGroup 6 0x22a428c8a57196d2676357899d191631e46468c71142232041c886390c2218a45448fd90a16144c6cc8c6706a612846ce8b86933b1abc50d8cd3198a288c66886390c220e44544851d1339286e5188b4f143628cc5248a28969f1abc1c8810b169e2d4428c8d671ad632d25a8ce3119852d3e31c889f14aa32d2518ccc11462339452acc9d094a146452a4b4791122d3c59a8b4716962d4c5a88b570a3a25125a3c655168d2d5e2db86110c5a20c44278da8968f2d1c5ab8b55976a32725a7cb6116aa2d7c5a28b4f1666292635d85190c22353a461c6af115227ca451cdb90899110618188a3017602fc2208a491186327e1f584a692fb16ec66b48c38e2e1bec14982911f7e0a0421788c308ea01dc045802d193e22743578e6712fa195450e8c20993f2c745f989050d5e30ac7358cc5144632c431c84a50c5222947ec816d0a7637342ba83b911b6327a735c9050d5e303464e87350cba18e460f4e63961206aa461c717085e0f64461889d0d5e399c4be8655143a28ac65b810b1cd5230e58e8bf3120a1abc1ec88c3198a288c6588e6319a1230e1ec89051cda30343578c9d094a201c39a87f30cba131408588c29cdb33045188e6b993a12947ed84c494931ac418183990dce10bc385855d08ce129c5244a5794ae3272733c6af198d398e31c810b094a33bc2624a49850204845244e319f06327265ec5b917752cd632a8b34943b1abc31985b7115218b41c88835197a2872451c8a31c613986366852b09fd228e37d844d079a11d40428fbf089a0f5c14883d5079a00a400f82b719ae009406186b10dce228c13b83c51e561b3c1d7834a9c631134014801f024a0f341eb83030d620e643738281085e1c2c2ae84531491335e36585fa9493081c20c86cb1c62292466b83910caa27e2718c4190d9643aa66bc6af1152195432f8cd69a570e444fc4a319462042c6454a499a561ab45244a138caa284a380c6550cbe3332181c3030e02389e37d8678950f305c6168bf3150e30326a7c6dd094a398a65ec735193b12946cc4a87894a366428c8fd71b51273e01688f389661a9a380c441017e02ec38088bd8e3219e2380c67d056e11d418086e7073233d41488fbf050210bc4e7870111e60fac45e4909894a327442848bd8d5e398468d88bd1b9a03ec484850b1e1e14642808c04917b0e8c1dc88db117924260b68a8691e70c04373839919ea2422380c2b708ea0c04373839919ea0a4414083eb1a5623cc1dc88db0e0123ce1ec8d2b194237340b688f299432d145a78b61094a14646cc8c9d9fb612fa4e7c2b708ea0a4c650490d8aea327246ec0f50699236e259813b197922f63578d1b121a0e4445e86af0722042c4548d4e90b7042c08489128e03216c58b430386061c02445c88b19a50c0e22683cd06020c0c00f8fbf114741542134701889a0f341eb84530e01222e2b68cc28e030e642268701004a0b1c042888b085e11340128029003e049438083991c4e0b1c2358291010a030c4e782811b9a0ebc71888a30d5e236c1898b7311ba276a718c2811c61398e7eb8d9891b71abc68d88db1cc323a445e48db8d5e236c4f789fb13e6129435d85b71fa2366246dc6af072222a446d4e31966e2c74524cb15139a2c6458b88f30ada22a40cc819f1d49273e711888b9b56373242dc88f1136216c58c476f81b23552380c44d00520f341eb86e7050210bc0b6818b03b21dbc15b83010416114c6ff87010d5e114c1408a49111623a44e7488b949200a400f81250502346c4458a87950e2432524c029003e04945f989f7182e307c6068a690ada042c1128eae8e0300a400f8125079a0f5c1ea842f08ea1c0435386b911e62ccc5a28b4f14922d545b0885111163f5c6844dff8e2a19e23b7c76f1bfd38b63198c12950f1abc1c8810b11522a1c6044e278e2a1a0a6ffc44d079a37fa67ac6b119e937fe23a86fb0d0534ae47488e691e7226c6ff8b108edf1134014818b03b205b400f83cd07ae0a04217807708d634ac3b78e2311e6389c37483911a3627bc4f98bb50eed389e35788a91007304c4f98bef10063022711c7190b5923ce48289f7182e2fcc60688038eee200c44b476f85021dbc38a8b37163a23cc37488e91bff2c5458c8851176b16dc5da880891df0b9c4774dd3871221826dfc65517e936ce39588531b5135de29885a899bf22a432a8cde9ad718445444d4f9a222ff26a6cbf3182e27dc0858d111801352632a8b569a8f2c5c4e68b131a22069468c4d3f8d5e241a432c6af190221945d84b378d521ab459b4d2787f211d2663cd25115219546634d1b9a3634961c889f09a37304c35788a899430fb40164bad809e34925c7c50b07c12a2632b884d1b510dde33086230e861c841bb49cf915229e41ae8c8492fb23a44bdc8a90caa320a486c9fb06ba26da484cc2d06ba29a2483c8a90caa3082482c39113ed240642686dc91f707d44b648f9960a0e344e648f78d5a23ce58e88a9163123a6588839113d5239e5978b3311c31aac45448dd872222a246dcc2311a30d4c5b948c3918618e451448c786a62e1a462c51312f9219631c8864918718c43198a2a917b2fcc4548bee915b2cbc4e78b0716661aac31985b7071a2eea454c633115122ae1c48864915316dc5dd48a787120e444f148a58d5a0e440858d76914730b4450c35316ed) (ReplayFast.packedGroup 6 0x36d26cbc23d0c0123a66ce88e89ad718d43198bde9acf0d745314b278c6a18cc59348e991d2353e1dc837c9a9b131c6a4c3d9094d351e18082be9a7f197c58d4d319c5e3df46d44cef8e56131a66fc3010cf9331e0148cc59b2e129a40ec27f103a0b1a461cbdf183e1abc31a8bbb0cba1a3439584c10216230a65ec635197933061808682996f33bc2634cb58da217ea648c6e71a6129462b88d369007108c021842a88d7389c2358a5108d2129a235c0850732200c23582c4966b062c7db4803810a0e644018e2319220e0c59a820291d323a41be4c9183b207741c04c8382da3eda640cd0117f1226e1d7837c9007200c1cc8085113623a60f18fb691370e641be4803873202147db86e7073233d40428fbf02da062c014844d06fa03041d183b911b6200c4748b1117e6226c6368c7518fa318c319857521b1226e3578beb17de2fdc2b6863321ad200e356889b1006349460b8c0717f6304c2ba86c31901200e217808511363534401839113f6227c4f748038d5a0b1403b88030c661974452873510a227ba44dc89b162d320631990d491371ab458a8b13113615b43618d4721a931fe0f1818a984b16dc3198bd19f52175a59ac0b1166923c637388f097930fa422e4bc7811602ec2b0839905262d540468bb7176211725e1c35f12d52ede32c8437099e0f345dac11100592ec61e684cd005a06140df4b878b66114a5afc3f5094d2d561498b5f0ac21ad437383990e160adc5aa871a96bf14b45af4b638d8615d486a4b5f8176022c32c8561086e16ac1e6844d16af02d405f820296ab0a4c05d808b0cb236c2110c02d023a088247dc8fb13e5022e2b083f7011611d25a7c0bf07710ade2b083e908ea0adc33e4b478b3a3f1436e4b45981a3db46004905920a2c7259ac18b016a28be014844c944f15c46484a1d831602fc22648a78ac20fdc51742918ac20fa408e8430810b02142b283a1011a0a444538a1d0322289c0df4b0b87122e6a515c3891751289e09182c7003a36da50ec02700520a7c483c0c10899229e05e80bf14390fe61ae8a608523021414883f889630d7c4b243f987f212c4453865511f30d7c4b9485786a62dba374cb0d18110fe62588dbf09621ba41fc88318caa30ba374c4b1114e1abc140842f10ca20c432a890718421ba442b44b1914e12c4437c35f12e10fe62b283a10dce0a4c04680bb10de0fe205dc025017512c66068bf30dce0e842b28fbf085e12c460b8c2d10df1ac438b870a896312942b68c9d100e20143f9881311f230ac616865b184a1b2c2868c011cc21a942fd43e7896200b2148c085114e0a4c1488281085e0f9c5138a2b16162cd45f782810c6616dc31688350e421cd44378b45117a2fb25a2c56d0eee3fb40b683a31b9d2cd62178831161a2cce1af896c96170e842b286e719ea2fdc373842f10622c2c586c63310ad2c2e1d0856519ea308a515ca2b14af0d7c4b44a2b874215943738cf51821289e0428c0d17e622f4046842f12bf257c1bb8c1692bf0e842b286e719ea30b247cc59d098207bc0818d1e915b19545b148a7915a229a1fcc3f908b9229e45386e9050210bc47c8b1d14362c54418862d0b6e3522418c4a5011a0e842b2842f106220d43f9873510a205b40df8103098a0f6422e4919824606fa47cc8a70dd20a0458e8b11117a0e842b286e719ea02342178b1511ee0ddc58b48f796b22d545a948e7847a180a1f3c56507421b9c359870b011a1c6422e83e707f202ee05d844c914f22b445343f98aca0f9c1fc844d005a02d405f8185041206f2456c3eb08b9229e140842f11ee239a1bbc4a50aca327440387f312bd0216042837710c3229c47c4377810a0a0421783771232218443288ad0d5e22a432a8c831456295c5e448658caa303a430c08506ee30344fb89191f7e0a0421788ad144e05d443087bb0e6a21444328c8a944f1abc5e88bb1178e129408586390be218a43f98fd90982131464e853b0a160f645e18575176e10942808fa30b55246635789851f7e0a0421788ad123222a4513865f0c0631fa513c8ad123210bc14086af115230244c28fbf1616197c3018a26961710bc14086af1152295c5d14919850210bc6068b0b176228440ba88610f761c8c39a877718f2157471181ef1232069a585cc0d050227dc2178ba714af05d44288fdd10c12926395882486ef02141bb88ad915a0a7c060844d13b30f5c1e68452915b08742684377850210bc456889b06ed2756369834886ef1ab43148fd913b222a41bb8b0b168205d44ea49d9961a2d144ec817510a1287614f802b0899286e59a8b32913f129428c8c9d143a201a181c99d164102161818085088336fc5f9408594360c0c22080851462292432a89f9113e30342528a57109a0c74260810b13ed295e612860d1b69292661589f9211928c661786551859286e1818a13913a2c724fcc3eb1b4925ee7b68fdb049d021622083031f7e0a0421780850caa25ea4cec39113f525ee58f89f9072234fa042c97b18562c745f98905010a307c48286af0c721844544889f8a3a25c2042c6af0aba227c6618a33094a042c2f886290fe63f6426084c50a76142c1ec85751952140423a85ab03b60214101497b968e1abc4ce8a1b12f60e445094a1b8d5e331c32a8a1a943b1fcc19384c09437286c50e8a2a94371abc1c8810b19be)) (q (ReplayFast.packedGroup 6 0x191c224844b018200ac14c86ff07aa02fc092c1251a7d11961c782271e5a3cbc78c8fab05ae34a440b86df0fad070604286470896112432480c100560a6400f8029017e02d404a87070e0a07021bbc3191561070659a820902460702092cc911a9d02166ff88bd010a0494235867908ca276422588e9085e27dc60685cf06ee3b92477c5bf08a50dde60b86bb094a1ab42178c9d14aa0ddc403832308d22e1c3aa45cf91d235246504465885e23a460f8c0d163a305c23285cd8c822ae2232c6ad08ca2bec1c78b5088d70214474846b010a23a460f85cf0b9923a62a4854f1961173e2178085024a27dc046895f18191736217844b079a303460b8b1d0ada2a1c2e68465185917362e685cf1e6122a6081832a810b37fc042489f8dce3702105c38f156106d605d844d0416007c06e81b51b76023c7db88ef06fd021645e80848f9715242aa8bda810b021445f87ca911f15242a78c068f971f2c3e8c65f18511f2e2178d3f0f96197c60a47cb8bca1c7a3a4c65d1f021cac19184c088d702ec235471f8cbe302a235c46b0e3d19962528d6488d71994235471f889600ac663466587321c7a30fc3db19d1179625285490d761ab464e8a5508ca1cd4191861f0bc90fe611e89d487bb32742b688090e6a1c844388b0d06223fb2142c38f1681021604281250d5a10bc14283dd0a920fe455e8c1b071e2d0a1fcc4a50a921ab435d83f90c6616dc2328ab3071e2b7425dc3231f0111962a486ad193a227c7c143f98a921ab46098ab5193a227c31b8f8287bb1ab45588c11180e30241c78637044e1aec2a785b715ba17c43a8832309763e02142c3dd162a2a6458c8b21116622bc58b8c9d0ada146452a88090e6a2014390887110262c343328fed0b3a166c142815d01ae370a18cc38f1e1d0b0e3a4837e810b0c64232808518360e642a787ca810b0fe40428549180d02161fc846b010a0b0c1808d6687f310bc2a7846b010a0234161837706020fe2232c3991f7e10bc22583cd08ca306c6118c11193a201c40487510e422c341408be71b72217a232c6e907321f4460384a5182611945ee47d18d5a14643e8889f193a1cd46b5865c8fa330242db8bdb07b634c430a867d0602298218cc39906320f743e5c46b0e3f021404682c487bb15242a78b3e86330e647df842f0892112c59380c107aa0f3437483dd16b22cb45a48b53094a23dc18c82810a1623a444746e98a9215542a78c4087bb0e641ee8b4b164a2cfc25284659d420c621eec519163216dc1ee84a506322c3a1eecb2307b634c430a867d0602291218cc63307b612fc3fa871f0e421194586807705020b12092c1251bfe10bc33c8719163a30b460b810b0aae295460643179fb2327200bc6ad0c82089c2f88ead1d523a9c7578fcf0fe611f402983dd06561a4418c83170982005c26d87d10f95067e1408c82824b155c0c9819f08d604941c886ad085e1ba44548dff0cf222fc38c8abd0c6e18a47ec865f199e327465f48a98dd2155c0c9819f08d6049445e842f0cf20e442ab86ad0dfa1c545a68633115218a41408fd91f6e05b44288c10969b1ab46648af319722d0e31b8e309683089c61246e98aae04940858391033e064c2358add0dd219e445f86fb15ce18dc6a6850b1dfd2b9e32f8ab695bb1ab431985f11f9e1fcc73e891586be24ba374c42f0dd219e244dcfb71136062a461c63715691ba61c8810b0aae1ab437e8719118618dc3148fd90dd20a047db870f82da214460446e98aae1ab41c886290e1e042c0c98d1b14aa1ba2461cadd14aa2b9a0cfc449089603040158029033e0a6405f81930341067e22580290056112405f8125032602ec1cc8b350502067c33c842f0e321c5466283910aae23840c986ad18ae32e46b68d1a833f10bc1c88557032611242258029017e0e6459a828111c20f341eb819f0e3219fc180845306ba29920cfc42f08a60e442ab828111c2064c46185191a3504962ab81930d5a10bc48a8633024a11ac73b86291fb22c5464e86790e322c5a092c193085e112422580b5017e00a400f83cd012204940cf828103432a3c59a419f8aae2c344708835162a1cd44288b0f033e06841ed8e4e922b155c0c986ad085e3ca42358e771e5617c431487f31fb2245433c88bf0e32197c5a18c9d169924562ab81931682129464e8b4b0aba1c642d4850b122a1302795c63715313ca62258029005602ec6628b189e430a045864f1b8d361f5a789c691065533be67788249e1f15543924f0b8da60d326a6c6ad0cba1cac6a64eff87d611d488a842c9dfb02f41014d658d5a3592759c6ad1d66197277dcb531a022cf2775c38f13893ba62a789f09233037c33e408381062462772c71518593b0e1ad892e9d671cac80f4b5d8cbe2d72758c30505fa030a755cf8d06913a8628584228e4b0f6c31a86ad0cba17c445487250ea21194155885e914b190c03c88a493030f544c04af78cbe2bda746c6cf083139f63568227184a0cac34886db0981399e3198e669cf718dc31a8a9a9cf31c547ef4e7787262a62736c38f155939ae3a8885e98a7314c320863f1591314e577864318a5399e31b86351589398633080790e7606aa505cbed0aa627aa500ca011cc227f42a88a0a9cc3154c2ac8c32940315542a785571401389e4ff8bd70ab227aa6dcc225057e0c045364db78c12) (q (ReplayFast.packedGroup 6 0x6c47db418b802e191c092842f031618cc0d08399178e267459286af0c523f646088c1b0ada36643bb868902da0e0486a41a1964a10bc0e088e10502274425684af089a02fc0d049d1885e2c940e088e1050227445a04a1d8052007c08e49d1885e2c940e088e105021abc31985f10ea23efc4e883d90576089c1128af711ce29024e8c5610c8e10c444d86fd08ea19fc40bc04501be023a0c5c0170c8e062c5e383830732158464184311136191c0458817089a00a408e48a78aea15b465142918c8e2d7c00b418b802e04945ac8c22824b062c148844b07aa00ac7df80170d6a049432f8b1b192219f430183010a6904960c5829108960f5400f80290056112405f80c10176005c35a8299114e0e6c09248a7817e2e0a148c0170522009c015844d017e229c1cc829317922cd2453c291002e062c32389d107d21ad444f839b0056113405f80c10ac23efc23a865f143a1a7c35288a716352d367c6837c943b0e6c21881b106fe35641dc86d31635229e30284691f1a353a234c6a50d3e3102148c0170ac2191c05d846901160a440468bb108e90a4600b80bb0c8e11a404586590ac20e645e38c830862226c40b844d00520a4244dc89b01ee3eda234c0170c8e02ec4e883f70cb211a21fbc56107ed11a62b080bb114e28742348bb0943b0e6c2b0864708ea10c40d889d287ef02241fb847493a73edc7e1837e93a3005c0c581b5085e2d6418c89d11632238414089d3169a12b450e844d01822d3a5a6c0171683331c1e6844d151e205a4e9c42f002e062c18c81b513a22d6458c88e1050234242578a8f113527464e889d30a9a2cfa4e8c5470aa62742161c35306be25420c5cc8108960f341ea802b089202fc06080170d6a1b9c0c5855b0e32388c5a08431035a0e6c385864905320b0a0c5cc8108960f5400f80290056112405f80c116aa02ec00b8d490c66062c2b18bb71a8e2d341c7891506ba0d7c66f891a831700a435a818b0cbe27d464883b9151e0dfa6a4cc81089627545994d479a622f742a58c069a63151c2a88bda9a371a446cc4c81802e0fa42b08fbf0c8e0d7c32f847512de180c213867d04e615ea63fcf7d0db90e0e2578a1d18fe0e0a624c691164d06d62b086470d6a1c6444f81b493b330242a38c12920f27bc2a389f091df276448388ee988308fc3024bb187362ec45db4b558d5210bc0c9839116aa18cc2db8c810892112c05f8c41005231241cc8b3505022eea624cc491903064c00b86b50c8e15846408719036b23c40da4c81802e2d542db863307221aa42178b8717761974140873519020e6433e830106ba298c530856d0eee436465cc16d07030e8c1c04c81872210bc3548b870c66195c435865d0e6a17c43a885b717760a042b081931f7e32e46408d0987d2331e2b08647198e11d2640c42f094212ac50e8d9907463202663c431008a24640474cb98c8e2acc11382bb07b232c250ec4ad095e28741c24cb1884e445423a4b55832602ec00b8b550892112c6588cb9168302fc2ad8b409973064c05f802907322cd41408c4100560e44354842f1972304c6048bdf1ad615b45dd868d1f0d32e63248cc4988302fc0c985450a9a15642a98b41188132c65aa8c498326112c015844901820a641ea801f005202fc05d801717072cd4384822096ab064c00b864717062d546244ca18aea326a641c3990c8e11a41624c498c8e0e646a38c4386ba0d7c48d4b878a9a154c6034b83802e064c0da8b83085e2d6446183910d52197439a87cd1812304c7b68bfc836b158432387191c4606d405f8b409707005c0c9854d18122d662b0864706ee0fd44ec86fd08ea113406080b5017e23bc047801b16692c9e7e7875106562c9c2ec4b25964a306a5a9c5bf09a12d463228da4938f18cc31b89c6918718cc4614b4d8d5217c4427850b1b6e148c0a086bb1a120d4c1af895112de246c5a5c23d1e152d0e1ac8afe968302d41018e22964f0f640818430964b154c4fd4a07964a281c2a88a24964b15642a98c50950f197c6674a03950e15442a98a0296472b745ee855913e12b762a8855313d12a1e6248559144129567f68a4582da2d6a4eac64513b11ac63238dfe802f1ac43238dff002d25de3228dfe8d6311240608017017e112c1ea83d70d620ee4015895f053237fc383837c92bf1c5432486788d631ac437386cf0d4d23be477829891ef2e0c2a38b8491d31184738470f8c8a22fa00bc0170e1e12c45fb48259f8e36a240bc0c1017e353a3e5c301058d1c3e00b8b108dff190432b46df9b1220922e7c4a508d7128c64c43778c8a19e219ac227044a28e218cce77139907061c88eea812b155c7744085866a13a2037c5490aaa310a00bc0850df2191c224870503821924060844b00560a6400f8645005202fc04a87070c5e10bc00b8b1d166a16a42858c1f0d5a30340918549037e05b4484885107b61cd4564838f0cb9005e04286470f9611ac042862f0df21c143838649012a191c0e084490b52142c060844b00560a6400f83cd077a00a405f806f1f7e10bc2e786ad166a048c0df816d06ee0e3c18c865d002e1cd4084885112ed0dde1bb890907b62aaa1bbc3771581173e23580850c5e1c143838649012a191432384490182112c0158299003e00a405f86ad085e2ad41c7865d0e6a2cd4091870f037d11ae04287070c92) (ReplayFast.packedGroup 6 0x178c2868bc70cba1cd4574816d0c4210cc64e4621987e197c5698c5a8bc735643748bc70cba1cd41cd8c511ada3e1c0b68a8715a6229a22fc323094a356437486af178e197439586650982040c61686af178e197439a84a507b22f9c7bb816d16510c8e6ac8bf684172c9c22f820b180e188442b8d590dd21b9c6068323094235a438f43239706146460686af0cba1cac6b284c107b21abc5c186290d760c8c2f185b308a6191443246219ab22faa22fcb270f1a31345688d590dd2117a2f2c5bb08a9117e28c84a50736179465e862f0ada36e40b68ae9100e20143f98813097e117c2cd45e597c6366431085e49b33146465ec4a50d5e1974332872b0e6a32d61ec84c102062ca40b68ae896530e6c5944c67882632d2568c3f715a12b4e6cc84130da218047c68fb6918f1b4c4634ad19ab21ba43578ac30cba1cd460b84a507362f742198f7702da3edc1408cbd1b6e1c3c60a48c7882618023c6ce311b82356455f878d118e10cc357839b0702195432f838f15aa1c3c568478d9c6237046ac8abf0dd20e6c3c684330d5e0e6c73683808f1b1abc569838f0d7615b432e90d50e6a0e8c1bf837d02da3e34898878d18cd38c66ac8bd69b83356463c86550cbe31ec3878c768dd31ba46e04abf957e190c31a8ad2957f30e431b8abe965336644e98453003a1c140df4a9d9cf62ca454e4dff894a3dd26b6cc511ada32cc7bb8cd2837f06ec0df80dd012537ce2528f769b8337042a8854718613706619854b18d936ee3448d649b7336642684d698d6616ec6974c4d871e0fdc5148aab156210cc2f24b83970618d431b8ac095d312946b44ac395d218d431b8ac295d331343218ae89b6f275460b4cd98b7e16f466c4d2794822c82044c5650c9602246934727882e1c9a593c3eb164d36662df89d29b13153c2a48cb29aff048c6844d6d9966129463e4d6b86ba2972484c5491211311e01384b5188d0a56011821f052a030a6b3c54718e502e605c8cd8802f005c2364d5987de0a62580c6c10d7e2c026a7c6f908a52ce62b8856d16710a662b18bc90531346e0a884e8966b10cc1c042999a36045c08884550b7e16f42dd8b351f5a085c02a8426817302e414c4d498cb62c6a69acb170a3e144c4a14d1b8ac610c435284549a130e6c638837f1a0707740dd4b298c862ca266dc805163a2c3c7bb8b1499b30e6c0168185830a274a663cae522622b6a64fc0751a69324636086bf16d9320e3148fd9226215045ec843318013206289851f12cd31c60dd81bf01ba082262ec2c316f60d444ba4b4d96e20d444b5434f969a0d3a623c6b30dce16fc3534c418956158c80b4bc98956405a148c2910c6a18dc3188aca978f2f1c31a863715992f1e57d864318bd2a8e31b863115452ede369823d0b7617f25dacb5f176318d431b8aaa97072b843218c4496bf2ae43218be296b315c45fc4ae7871e2b9a5aac3810866197c5f04b4f8c8a33d25a2c16d06fd2d0629783e0966b158c35285bf0b7a2ed42184b278c96129a586c64b1be514962558525086d2be61f78b5095ef07ac1bf49f98c9627e2577c6b30c96227a559c3a313a10e062a386291fb2188c390856d0eee36640b6868d0d1218b486a82810701289e3258b6693ab195460c49d18d9e2bda474c6af0be2188c7e7836b06560acc03b8d7e87ab0f54226489b820607bc0dd46b18d9a0f822a1cc2b0c7a2ae2232c54f0a8e31c2224c6e71f350f361138faa85230a4462e864315f10ade0fa8d3685270f3422542918c7618f456442218ea6201a0dac1b50c7a18e457741b599b6190457c41258d7a218a045c0170d6a02ec045855b0e3206d44e88e23089600ac014801f07aa0f341108431073606b44e9408b8116049458e408b824a022c32482931bfe30b2045c08b0896049400b89d50526112422583d5182e00ac0608299016a007c04983cd077a3efc1488dff0e0a150a148c29118a6330c57d8cdd18be089c232856d11d23cda149c12510dd0a462a885471889022e0928b1d024a1ac461680170522191c0458a27052604941cc8561056e320c218889b1141289e1488bc9002d0a461488125002e289c514c38f1571289e2178a27182e2acc3e68a289567173460f4a298d5e18a47ec8b44944f305c2a38c0c87073dcc681429381760e0c149865893a3192447848ef86f60d22470c645094d22e65148641139120d6373880a8a8714bc21b4469871e2ada1fbc38f1565067e2b68a26824b005c09287150a5e3e4a0c5c2e10cf5049600b86b50dce02ec092855b0e32388c0da844b005600a400f83d5079a0884218839b035a1c2c32489d2824b04940c5844b079a007c22480b51f7e067c3e841a18342152c2a38c50834332cc2a88c46833f109c33e860304e641520c5c1251642005c0c58bc903160e6c00b86af0c8e049405d842f1482068425084ad0956113406080bf07ee1964477819f07720dfc1be816d05022c3441a87351822229c2a1419f8c6612841cd8fbf085e11a44e888b9033e238257bc39b133b3aac1be48ef824a23bc3878c2291df04943238c9f11dd22e631488b91339068652086af0ac210bc0d08c230c6616dc57b85f10c523f646088c1b1a362c9c1138abc95ef30442a38c1a94830e3c55e49d1933a151c543499d8cbe32fa477c65f19b106861cd85610c8e0fd4477843108ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22601184b501120f1c1c182b30d5623041cd832312f62cd45434323896a008c04483c707060acc191838f10ae2aea191c857163d0ace46082b28623151c3148fd90cae21ac6808a4522610ace355839b12160acc55d8ab915321c5459a865f156e135419142b38ada151c355839b03260c4459a86570cc218a458e88cd1802232c3fe881310d61cf47ec8227095234047b6852507460b74242828113a20abc1598b770196115c7e58dc30b3d0c461c78b1d162616dc2198f6d10121cd439088710c5a0c44680490b8ada151c3558aab17b2242c5874383878e022401184b511821aac6988b1517b6303c6068ab1071e089c311871d0cbe217c605838317d51c962198724950f215c615497b90ae2f92396c6c30ada1ff4396880510e244c44bd871292130e6c19643838e2a1352044c023096a0e0c044483b8ada151c1be8fb7074605b486a86891ee914968988cb91a010226460839b1a622424292883b0ada1b3433686ab0caa2c74044838f0cae204c5c7859a8a4b1aac4608bdb181a2c54558838f044e188c38e82bb10be0d041ec8beb0df61492484cd3111ae242441d86ab0caa2c74600890b871e1b0c2548c83148a43521c1c4b513160e0a41dc65515710e0e69888d7121219543368c0112e2022448585150b3605b44088383107512d625a898b8d9a2a1a0dac1b50c6218dc3198af0896b12d40b686e707361594476898b11ae242448586551801262e46b8c03181e25cc2549131100e1cd43a988711f9634045598b78921712a489888070e6a1d4c4388d01074619544e88b771f9625c2484c655181923a611388e891ff15b42b8898a91af15b45ac44b58aca12d41e38db111ad23b63238cf4896b1594684839b13a600ac01384b5099223b247ec38f156923d63738d5713a523b634f83e091d73ea46d748e58d9e0f82471c54f0a8e31ba46cc39b10b9235e1cd8ad313a5088611084e891ab39ac2f847f588660f6c70589090fea05b43908f211f6d0a1635582849183399c629489b8d56309244cc4a317f10e065fe838116e51ebe0dd81bd008a048a232c4a31b2902260448c2a841718c431b8aba81770d844b240b994b60d844b140af86ae2542044c49517c5008e04486d70416008c2b283eb0c9602ec057402380460e6c04486d70416356437480af0c8a2e0c6dc88e511b223d447f816d094a37cc32f880711fa226c2dd8ded11c502be0118c1700462752012c51d12d5008e04486d70416008c2b283eb0c9602ec0118aef01121b5c38d402381121b5c1058d59004630341cd8b4f17e5008e6ac839b01121b5c105871f015e19145c18db9004600940b680b920260e8c460856d169e3fb446b886b086620143bb40af90ca356404486d704160e6c5a78dbe811302bc60b8b27015e0224105890b170602bc0448cc30ada35646468c5f08ca339424a89af0a3622645484089981a1ebc0448b1c8f5f35645f987af0a3625c2057c0af180e02bc6088089162a219438a8b83068223aa18bc2ed14c102be18b8c1b01122c5c4ea871517060d04057857511d90c5e5938316817711b405d8b82862f0c5c1058655185e23545c143178ada02246ac80af16aa2c4418b850d0caa2c7c38a834116250c5e18b83d90cbe195458d8b51163d2d565aa8dbf17070e6c38f8cd916bf19142684b558f5e142c28d8ad10e2a19146784ad18caa25ca3d7c56d0a8e2264409859d03de2b440b68ae9100e1fcc3d74ad1873636e45688da701622ca23d7c4a50f5d2d3e2b684a50a9e146444d880710da2ba47f6897b82da0e8c41d489b8fe6178a44cc4a5063a201465a84be8f5f0e6c2f1c5e309811e367ec853c8e3f04547f545e382063faa044c32101110f7e40387f31c150e062b48fca86470e3c7368a2915622aac2198341155e24bc084897a81131e341058d5906460e3c7368a29156202245558433193a195432f880715762adc3f983df16a2142c1ec8e0a81132264325808919b21eba191c78d0416356444d83230e3e1b2c4fc86e910ca1abc148865d0e6a0e6c5af838102da10cc2f1865518751c7e191889b0f1a2c9c357829107362d5438f432384161c547ef86e70736082c5a7856511361e346ac8bb10dce2d3c2a286af0cba0c8c39a816d0d5e1c7c5afc38115d210cc5eb489b8f1a082c6ac8b5f186627e414886af08ca197439a86cb17e62e0c0b68c0d0bc71abc2f887f3073612942b685e30df21c147e9850b0982226c69b45e38bc6129a619d0eb16bf35641cd86e7169e159423286af16be1974191873502da2e0e2328bf315d23032594cfb719f60dfa475c0af0ae223aa569c01d004e35fa3c6c78d182e0e6c32a8ad295a31b3c4e98db900562b446234ad386463062568c6f906812b0e2aa8c4e8f1b05b4357820b1ab20fdc3c68ac30dd2197439a8c1715a20fdc60386af0cba1cd42528f7717b92b466368c331eee19542548c7b10ae318a543c52b07c1215e38a83408f1b082c1cd86e70c96159467a8db68bc70f645c78664888f123c223420b84162c5410585e3164118862dd8c668bc7082c6ac8b17163a2c4428c85e2862f382c58787ef08660c5a2f1c39b1ab22c9c1058b110dd222743228db902da2ba440387f31c160f645a88d3e864719146dc420b964e082c6088a410645117e209842a86473564374832308be30b425286af0736) (ReplayFast.packedGroup 6 0x1e360118909096312c4588474991422c72220c023036a242422086ab163e2fd43c68c2b15760e3c2a484a50d7616dc3a444418046242430881b50d561e3422085490caa2c745148a888f1b219460646c596f20d644b9421d894a2262011c0230d8a087461644bf8a4e2efa10ec023043a1b143c6839b097e30423c6c0230d8a2fda10ec0230d8a30b45fb8831002e191c38c859f0dce22d43c68d2712f6157c25285490d5618a410e86648f1b2b945a48227002e149c6cf46f78b5616c42be86f90dee228c7cf46c583f6005a011c0230d8a0e6c5fb8c1117ce1fd461646c58496005a011c0230d891c9e3c686288d8b30b400b88310ccf1c643f041af8d861b145c5402380461b9c1cd80170abe23b439386670a92322c32d81af190d199e2a4883a835f1b2c31640238e4e06bc00b802317e506be00b87271076008e33386cf094a1c5c2af839b1aee008c2b381df1652162c0b681af091e14f42378bbd100d20ee373839b002e157c4768dbe80471c5c01147cf816a162a3b2c6cf0c591c9e373839b002e157c47686670d96303c60686531815199e00b862d8e2e363225fc7f517cd10d625284a918d5020e61686531851008e29885b0802f005c011808318250a562ba82948867266428b8c9a8107020c00b8023183d0e0e289862c8107005c01184bf0706005c0118083076b2ccc58c408391b210d41c1801700460e6c21983b511861b543548ab5163230241c786bb0ada020c86a4435802e008c21a84bf8a8e302221ac02311860e0c354801700460e6c21a88d9097d18b628f898e897f0e0c00b802311861aa41cd8433086b2c6447e8bfd1812235c14a443387362fbc1eecb4f18110ed64688b188707008c00b88cc844315245c640178706088400b8bc28707005c316437d8da21a9c18fc5c11f1d0c4632387ce852b12a432e8b630e6a0e8c5a2853c8503170c11b86008443005c4848b16841b1c84631851712fd02162ba808481130ed427440778d2214f200bc017050201dc044820d044215b42a3839b157228a4320829484430e6c3558a290b9a15b42a390d90cba30041d18735168a44c2106c017050201dc044820d0c66151c2b6839b04420a5686c8c5d07460a52106c39b0c661aac1068221871e2452106c35f0622259a042c84d109620147b98a550a79005e03b80170a3e0f1c49f4017878e2c74042801709561ad41408077078e0e6c2b680f30daa23d40b6820d01063fb2106c86b100a1ddc21987cd161d03ce5a1893e802f0a0403b83c70ada19542a3839b162222bc4598b1f07ba1fd421a8b0f0aca005c409886b0b3616747f681c901ae199c6aa40179622129418e8805002e12fa042c28100ee0f1c04283330b6e151c355839b16721aec58984a901e60e8c1be837f1f1a05b41108129068d03ce25485470736064c1b483831a0205b4435886d13a6210c3a9820d01e613a418f876502f502162db828100ee0f1c355839b16022ce457f8547162612a40428d0107460dfc0b6833904410216435886d10861d4c042472594ae2c52140c28114ae01da35ccd9310950a061e38b1480ef01dc14084ab1196151c35a808912f60f1c1cd86ab0d721b5447a87251482197439a883b1f1a23ba392cb611a4e2cd43e68b2c8d7302241e3868b98ba2c82140c8cb0a8e01dc2b1808912f60f1c355839b164229042f886291fb215b441d82810d1605b46638f75044e12843468c488d171aac32b886b07360dfc1d18b630e262b6c34588e88c0b18cc396453b8a462eba1a7c141180a0e0c1d1834e86471b4c11e85c1081a180214ac6d5133908767ec801787b2191c00b846d0ace10bc29d40838746267203bc0230112308c0448c1b01122af40448c2d0112215c2a783c70106022442b897b078e349c355854f0c523f6403b816d15d2304203bc08910ae0f1c0c2839b12f63edc4e98f8d00ed020e6938c110e4a2f9a03bc6ab0a9e349c1cd8fb70502195c435837f0746340410e801d0cbe15940418077075e0a54302856d21aa1ae434588e91df60c8c5ae4605997e1c9c64c4323882e181203bc39b1f6e0a041bf86ab0a9e349c330873d165230440ee856d037a0c8c03b889116052746323847492f719043198afa92172dcc46ac35912d923360448c228e7f1cfc24b48cb8112304244fcb7710e70d644b8487186aa25d242fc0d90ce60b4486e485781122fda404c6ab11a90c16182867c8e5b1b747be8d748e431474287898c8bc70c742f1462d8112306a2cfc647113d14963a984e8896b0c3406f80e503790e06524885e8443088429e40898112008c60983810112305a1c0c98b07010fde1aa8a6287071b0c254857510e61c4a1c0c6330d5602241c08383096a27441d18d4707ed12d604486ab0c660e041c185b71a8e12d20c2c39b004e061226ac6cf16810fde6038bfb162e1b0c2ba83f721a912d66038bfb162e2dc436184a907ee383a1c0c39b10ba0e0c1cd808907022fb21c1c6e707361594476808913a90e065fd83810a2225aa1c0cc070fea2f72191c65710d62d6c7d342b39a2e1c4a044c02301120acc60f865510ae3082159c023096a0224460839b0b020acc60f8bdf181210cc0cf8b351be2197c283844b07ae335c60e42b38112008c47e8b190046022460482b317fa30844b684a90e5a1c547468380856702240118655183d)) (q (ReplayFast.packedGroup 6 0x18942e54ad381ea050a567c47909311f7e19687070dfa1f7c2684ac98ab61c644344279883a09e2563c5bb0c030cb438384d0882b170420a860095631aac431868717a124ce55889370a3224ca559cad715da146c49d4ab18a3e14745674a918cb210da543c709099d295e1e2827694ab0e3432b4a499fba14f21e4c0d90791291602690308fc70cec3f14a4181c216c251fc2e50185100624083c30801118e07d84628f8707543e14a2981a2018a505c72f0291172e2e58228933b05d48984999862a0e241b948779f5238ba38fc2d110ed0c462b0831086330e7c38f4095812a282a0e0c1c10631265e32684a6931f18cc6d7498d8c9a2d4a48ac3971fd50ca607a8328805700ac6a14887809e420a414c1c9105111c60278a3e88df11c4382846e9043053c4438fb10ebe004c00188208bb701c42ed44498892005a37fc6ab0dfd24262cd8d130e2523fe2a585f091e71afc28b86dc91df1534252810709823f8442c48ed91da339431d8c5e91db18c431a8c6090cf219c6d448e98ada3e9a45dc13b11750bf617e867c8d171a7c08040db81b6024a079c68b18ba03ca332c5490cc9236626888cd8d3a0d2a465c1eb076d229e02481228b3f229c2cf8cb2916b16fc5af42bb88d60aea456c0af1157292c451c359123502be1b080ae87bf0f7c64e42af850e0aba224c6e70736112214dc2df053522860f08140860f400c171830682bf3a2c0af814d1c2522760f080fb027d2266098800b0e8922461a6834910e3079c0a047cf81621f3a432c6af166d2176174824288d7310c49f8361148510d621a846b18e51f763ee834c8ca31944525485796260d7452f484b9ad62c423b3c34d0e5b03f4353471789a216f42df8feb0def043c016466d873e2172328c3a51499169e5d583a516f5167e2b88c988a7f2ddc32f8b7489ff34fc58e40cd835a0332265c6d511e512d62b18659005a044426744498abe2f021e6c08d1b090d3e35788aa858723fc4cb857513190aee5908a6d06b625d214acb7b10e229b2100cb9b074a2daa0ffcc110ada306a0dfc0f90d4d06be35d81ae83672c542ba8b12835b06b428781ad0a3a259a0d8c38f079906b65f4851712c9061625285490e4d05ee6a48b1e819b2fdc602851112e901b628287db09fd008e46581ad00461ad400b81b30e32167c46086e70abe0e6c385806d10ae1aac15d817b036207fc29f858b092203346d4884d103e108c1ec8daf0986234460681bf1591033600b86b50e32167c0d881ff0dce157c1cd870b0a7e162c2488185028208043558609085619f4401905504e60d34785869f099e03341138ac715ea2b6456f8ae705290aee15d81ad80461ad400b81b30e32167c0368857116a03cc0bd81b1058636a4426884b1ee60d3c0b681ad1fe6128466d434f802e1c642af839b06fe0e8c5cf85a885871824161417b8d6a005c2af839b1afa12ac0bd42c38d6a005c38c86e70abe0e6c38581b103fe14fc2c584910cfa03042158f5d04e6180c58d41b3858601b40d981b5069e06cc437806c869f0d7c396892e858701b40d9861111f10aee161806c837f152c54441b390ae2c7442b889c83070b0c079406d80461ad400b81831196157c1cd806d1afa12ac450817b8daa226447a406d80461ad400b81830e32167c0c288c10736232c42b86ab036207fc0a087171a4e228c03688650d1603347f981bf02da2332066c0170cda16341cd819306d206cc0d689d31dce39bc768802b02f6112c3b38f351e661b8406684571f3106c600b87190abe16c20c1c8cb10ae008c35a80170abe0e6c3738717114206140c18d7d09561b544058117086e23d46f283d1089217140d681b11ab61bdc22582bb19ca196c67042bb912222b4113865515f9060e42b87171a4e06d4355839b0996228c01184cb0e2e215c69381b511961aac00b855f073622b44328183087a0f6415d871d0c4630442a58be683070e6c42b8717036a132c4508023115a2194328818511961ad400b8117096a169c0b68183069e1b4c3e845a78abe0e6c1bf81bd075e024c3e785aa896b1b9c00b855f07361c2c0c2819306d2169c0d981ad06520dfc7db8ee71da23ce479a8e6f075a3e3403881cd02f6013c23e80cd096a3c543b18df51e45132e01188cb002e157c67f88e9002e157c01188a1119623640d888ed09963fda46cc18507360dfc7db83af1f1a050446c44cb899611d2476c55f0df216c2474c0170abe008c4508185119607fc0a08cff073606b47db8f8d11b30d3434f8ff69143215c3458717802e1c5c4658fe7002e008c38b855f119622842d881ad19ee3fca468ca291639233634f834e80db2cf45a48575167a2d240368b2c90cb349c43248cb804622d62968016877302cc05883b89147330c654829518bd21963558865044e2b6c57282958a960a52450c01707362ca457b81ff1b5922660d68bbe837f005c2af839b13a600740df48919e3a18ac7994865959a089c596485791b2008a1a7cbe71822152c1a7478d894a128c64b472d844e1aec39644418a9215545bf402380462fcc484844111822c7455c8be3181a0e3c1ed85550cc9110643284408047008c484878d0feb245454c478d804611043c689090736005c42b87f510ca21b6587835f12c52196333801690af18cc58a838f044e199c5ed8555101120ee20985270851) (q (ReplayFast.packedGroup 6 0x396c72382510492135c63f8e5a84a3391c72d80e120aa3914021825117f231fc37144d79c8a2fe437140d99cb6036472884d71ca9036602a80e103ba0ba40618e550cde124472c84771a7e392c13680d91a621b6c2c7849d0fd21d3c30e841d17f134fe0ee82e91a1e34341398f5c9a63107c72b4d2d81b23952694c58b1cb134860e9804f067e314c86090f3220a00441194c53801600346ee425384a6391a3b7c6730edd2cde0e381c90b1338fc1a18e4c85a7106c72b417781c6380401980e51c86395406280b3038e053c0bb8e470b1211e423d82d31ca63944121824715b2092419984d900be40b4629458981ca390c0718e01029e071c039804d018a2cdc39482d70e8913de85185888773393419983b885a7343c686847908f611f47298e511cb213dc56c4177838e0b4c0bb4d17829e04fc71f4d138bd6396a684ce5707c205ac36d892899ff13f472c4cbf88fe39525dfc37b03d6348244cc0e31c96226448fc26d1cb522660708e431caa038c725806b083e396c72b867702a61664493891f0e321a0c3828bbe8fcb1fa43f29091113100f602a803c90470ccc1a18cbf1c7d118e23188230736404267dc07305aa430267acb291c8933860b58ce099e3107c7288e5509ae396a674c1c3038e071471f8e4109e203ec0a04ce1a296395a66bc3431c8d331e2f78e5a907b00cc41e4b519c8a0af451dc01d20a90af610d82191c92038c72582bd0546107472d845517f2098c51d47d781a6018a30dccc70805135e2338e570842393c1df866f0c363912233c46709ad186e1338cd689af0ff47504467808633841e18e530a1611ec1fe83c90bd6392c36d861b080e136426f84db1c7e39640ed8afb09ae050423388e504e603f4267860316a1186e33785eb01c21f5c34d861b04924152670c5eb1a5219bc3eb869b0c36336e1338e4499b3036433b849c99af17ac5fc8d29198f3c6c30c4cc181160f5624783d4997f05442ef4cbd80e637aa65cc2571cb5094e1298cb90f3a1c7a65cc5f3091242f48828403002a372265ac0d905b609540ad4cb381aa072c3e246ed88f63952335ccb51c92379c3c486ed196619aa65ac49103d60154699837b01c2390c0e390111c7d043604d85ed04ae379c3c486ed021a32ce315879b9f7e394a086c6710bda095c166810d091639640f58cb3042639241738fb90f3608c2659c6710bda095c1668fb9045d1f162f68cb300e601c40068e491c821f141bd82e722e932ce6b98e448fdb000400687ec994f01d423c8bce993b368c7004c9b9cb60f261e4826d0e3d0f262f5867301b211ec3ce87a1217a1b846948407079212741de83c30ae2113c72984471cb1326672582d10ce6092406c8e5b192e1f5c3988d29000e018a64bc79f05ed320e12d8e5a98ff19bc72a4c6d80d210b2587c963161e0d7c5f34c5d98ba31b454c4bbd8c920c045de4c71982614645f74c6d98ba0e2c58244f396e60e945d144eb89e613ac3534add95420e9455244f789ee13ec7fa48a5925e258c49f896b1226259456e88a498cf09fc1224c618fee047c19845f58b6a17d2559cbf713f6042c590493392662aca62fc6d50a0531761c783891549316e2b2846c88b33fec4ad445188a23af422c8e5488a311842288e528f17034c3c58ace98a7053c09a4c51838e137c09a47e788f63f8a21dc451159e18ac0bcc7e702f210ea567c451159d01967d8872f00c9313e245877e941f283c78b82711c39283e13282671c51275e48b8a0f0212275a626c91b14c607d44db4b2d94860cd45324af79bbe2bdc6f0446788ce2cb2325c3eb0c953126251850f0981311e1f785e4832f129408384c0832b06540cb4c438a5a2efa61fc3ef179130ce1ec8bc8984b193c7c54c07847a09f25ebcbd7180e380c1518e06980f0a9c1558e2097f71bf420c4bf99c8a17447274bdda17a100a5ecc7b513312f5e7028e1f055a38aa5e0c6fd0e0e3302586c69d0c01192e325845287eb15841fa8b0c970f18d42ac8656941b31fc4c74907942a153c51242c58aa6153c50640df970e241a048c2c501be02425dec39d057d2ec61c985530cad2ebe3828678973f0f6c4c746998b26072c0fe46958d321a542098d96971f40b40994283850601925c6c639171716d46b748eb8c6623aa5c1cc770a3e260a4cdc5190a3a266a5bfc5190a3a267a577c0d915dd2dee35a8349069a079c3b3880b02810abe1c582ae96c733a44804b61808a025a5afc64d117d2d7632684d081131b0c04487129523128c3618d010ae2143404440db8ac62a4201fc03f01b52d6e6be855b0a42012421b4b598ac610c25aacf1102ba3b1a5a8cca7135614446444b4f8bde2b5a20ac6d1050210540164b49974a0e945ba415b8912056a5a2c56108792d0e35685570cad2d0630888ea832f395c74e81971d452ca60198b28967b09bc6d14b378066052259ac1bf02392cb62478dc485df44e41774b2984c2017a581c52d1fe52c0618d837295f707a40a24af782ba07bc6ef8de295df0b44806871e95d308441518d2c95cf071c197812e95cb0b2c17b4adf884216c20dcc1b90036135a56dc21905ca09020ddcc7103b606ea450c0fb1141048e020812295b312341e982168dc717b46e587890dc6186256bc84708061e1e00780150f0d18964b381f513d9166e245847f0b3517d630485f48b97) (ReplayFast.packedGroup 6 0x137416d844285b3066c70080bf0dc5004672a832f04a2066c70080a30616390c05f8e51001e391c02881c305b201f433480111c7e07a472c859303fa107c34b8e568023003c72380511caa0cbc05181c305b2430488280bf1ca20cfc1198011083e221c0f0c1531cad028e72a832f017e39440078e4700e2028c72081e103c6079471f8e4d1cb2348426e8d3083370c2c7218e55065e003c723819b00e200040058e4103c2078c71f8e4d029e3ffc407419b9caa0cbc128800f1c8e070c72d825d179e0b6472681e703c6066c71f8e411b461ca482f87c8865f034c06b806484a3003c72381db8bda396a09ac44f0a0d02fe72a800f1c8e11ec05f8e3f03ce076c7268e4305b2035c09a82459c02331c3c181dd84ba396a0c7c2590f0504d672a847b017e38fc0f08e4100e2070c0078e4700a2076c72180d703ce393416c90c1217a07a472c81dd1cae136c3ca40bf9caa11ec0078e4700a2070c05f8e57026a390c06b818f09c639640f581e51c9a390407582d9067e01c48608887217a053c70081dd8842396c3d88e4e831f395409a8e4301ae11ec0c78e4d03c639040ee81510bb5077600781d985b6391a0c7ce55026a390c23d80d7001e391c16c8cc71a4104d672a847b001e391c12881d903be07747008e411cb2393406984e3031d02fe72a847b001e391c26f80bf1c8609440ec81dd1c02390472680d3031d02fe72a81c301ae16640a9832f02a6003c7238c51017e04d20cdc1dd03ce390c0a78e3e8333356c14f410d801e391c0e181e903d6077c71f810d1c9904d619f8e4c821b401472140659c860364700400f801e019471f81e703d2043205fc1c303ce078c0f58e3f01d637dc72c401385a202fa007c1b9016202f400781e103d2076c72081b71cb2390c0098e010e2204f482a801d04860cc448d85e7016241540218e4f02d2395c20f8e551ca2396c2f2847b0b260efc5fc8a8d0c362a044e08a470a5a19d40cc819b1d6629e2009c00f03b6390c0b281b91235003e12280131ca2186400740139cb61c4419980d91c8638fc0dc81c316a2165c72580d505a219c40a88013026a0bdc3cf8758801f1c4419980d91c8638fc0e184890e96165c72580d505a2004c007474b816228ea38fc1551c01186671f80d902a2390a122c619048a38fa30cce430617077472681df01dd09167008cbf0bd2053c0dc8245019e070c185805f0016357a185c619009a06e40e180cf048a1e5c83a8e4105ba078c72640138026395c1858e548027107c72884e31cb207ac72680131c891c4605880bd1ba91a661368e4a8d2f076c0b48e428c33059472181db013b055471f4065849201940ee809d1c8501961248e4d05ba019406c82731c86396c72581510ce2035419c82f70f3a42442ef8e410e22186205bc72920be16ba032ce0102aa380472680b71c8601942f4c0331c8901960ec80eb049201942d7409d83c607ac7208e5900e217a4700809d0d2e39122f4c48b04e6396c72582d10ce2035464b8dbc813b027472d4245866602c405e824115b609147248e4500e60b5c23886970bd23802238c3391c99003e2388bad00e6003c72484090bce358205bc0b71cb518660f28e58816f380406780b71c820794086ce4d01df1c4472c40b79c9a027465f80b6817f19c417b40b781de01c40e18339110d027605f80b1017a02dc700809d05ae0b747248e4d043236ac0f381e303d6390c71f8e4101d639640a78e45006609a402f87970e521cc4199905f0d36091c3af8df90bce13747288e5708362fe463f861881a3016c0618d3305d20b8c7248e471c9601cc10985ed01a204346e8457385b6097423b8491091a396472a8e5301a6329c2b9849c850717ac14184068d2f07740f58e43189e39622f4c237147517262478e588b2f038c13982e10486415472d80430bca010c5fc8e451c7e0364721827302a2099c49044e588f600cc3eb87330dc21ca482780d30cde17ac24e88391b42394c24785711cb1138606981650d310c2e23f80d70b320c2c3bd86e1093a135e3378e5a8617035c2cc8d4a83f309cc078cc9b1c95004e72a801304ce396a009c05301b2390c0e3815108f6035c1858e4706720e8c00980f10eb242440bf86970eea33ec1b181fd03f23924192859704320b94233816d1b9d11be1e1840288cf06a43b487b51ba60b741d540f181b2390c0e38053025e002c16e807c8027036472180d708f605440e38d0b1f6219a43498135025e177c0fe81f906c61394270801301e2165c1c881a90ed61cec3aa86611cb617a42e486750c350c2e19c820f049a0b641168785220a3ec4860800b025d0bc619c8e3e81b3396c6788e5708ce03640dcccdb1cb503661288d0f1a1a1c7c0ed80d91c9609cc1708f5c81b3396c128871f09ae036472682eb0ce20c2c17881b88617396c33882cf05d6393c23b8491091a396472a867d1ca611bc22881d700ea237c3b742f184a2391406c8e4d059e076c0708055018628fc11c8e4910320a8c1088e4105e20c2c3ab41b98e3e094472d8cf10372395c1a286db07c2395433e866f152d1c7e12880d91c9a396c71f8d431cb233c42488e570e3e0ce43a7471f84a203840ef85391c961d2c3ce871f1ca9350e12880d91a7f1c44726474f82b20d9a371c41f1ca1094612884d78842395c72d841d08cf39542338e5084a3)))) (q (q (ReplayFast.packedGroup 6 0x76603e82f0826f424488281370f7a1a020e8c491091a396429b8e5281f720ac72d407d80fa074472582e305be0b847268e491c8e07643c080fb0bce0cdc34040fb83b21e0403e81d11c960b8472382e31c9a0b7c72480fb1ca20cdc2ff40fb80fa074472580fb05c639340608029042e3f0407741d981f6390403e81d11c960b8c72682df1c920db41708e4704260304032802921a60a3c315844c83a303ec720807d03a2391c1748e4d05ca39241b6891f1a5a2ba472241d19972074403e80fb1c8201c403281d91cb2122c0ed8d2d197a39241738f891c99076665f80511a5a074407d8e4100e201943f8879f03b239341228e0101b2390c36486711cb509160e880fb1c8201c4032807d018200a41228e510be63e22122c4fd042e179c5e741d99a5a1f1472d41d180fa030405980fb1c820194010809b015207140e78e431c9a03643c882e91c02392c723825502e2056c7284171801e03460688e5a80fb05c403e8a2f1ca5035606c815b1c0101f62428021001e05c406180c503b2393406a8e4700a203ec720807100ca03a412b8e5100fa04ec7e083bb1cb20da40e8904b106d01f612b8e51090a0914010800f02e2030c06281d91c9a035472380fb1c8201940748029042e179c03e8d2884af035472385f3048a008400781710186031406a8e4701f63904032848115ae071472180d90f06380203ec05100e20744102807d06661d8c1dd8369106d09160b880d51c8e095c72d417181aa391c64180d51c8e10041228e4908ee014407d8e4100e2019414f8e510922123472c8e5303a214dc422862b1bae1ca40b883be853f03547238401048a3924109847701f639040328dc90be61e2465e87d903a210fc72c83c3091e394a122c47701aa391c07d8e4100ca0a7c0e881c51cb2390c24880d9048a394214fc477016a076472680d51c8e014407d8e4100e201943f890c1204642f41e0848d091e39442f9843f002a37241248cb91c96009c14f83791fd6022c187443f88ee100a1e0c0fb1c8201c4032847701aa391c028807d0ec6430485e80e9004e394c14f8369106e39642488e510be611ba1dfc477087e0f0c1e08e511c9e107420d8e011cb60efc12e8da2889b11347294257801e095c12e8e4b007a38021a2c6ed1ca1076620081d884671ce411941d981f639040e783a301aa391c02880650052009c6e78e4904260db40ec828f0c56394c7d280ee83b301c403290d3197e450a06ac0fb1c8201c403280d506660d0c72681cf03b239440298467130a122472484010fe205fc2f042f580ca0ae672a81f9891209240fc8e011a260bd20ecc0d50686393407e8d0f1a1a0d14353813b005217dc10b849101dd035607e80271a1e343412380d51ca204362fb85f90d4d03560138247048203ec720806507fa0ae406a8e01080204340e88e59091e394c72a81d9193110061978e54821b035470084890492179c03882f481ab122402983fd049201c406c810d1c86392c72d81c501aa1fc4009c79f00250ae60138241057238040fc8e548573008400780c3018a009c1238489048209242f380fb1c8201c403282f50042003c06181d1038a39647218d3d1a8a32620ecce51048e09042f38249021a391441e8e0082df0dec720406583b20b240748021004e003c16e82d705a239347248e4b130a3e341bd83691c823914032824104920bfc1398e5b018638040198e5509ca1f5c7288729092212340b780a79cb220dc729406583b20b5c724898505ba39341bd8e4106d203a40078333068638fc08080a71ca23f947df8e591ca620dc3b090910bbe208c0aa8064814f00a40ec82d71c92261416e8e4d06f60d0c08084b31c7e0de41688e4b1fd60b240538e53089a33047d280b5061e396472a823d09ae344c2718ca4814f076416b8e49130a0b74726837b068604042598e3f066639041688e4b1f1a0ae41bc80a701d2343c68684971cb2160420084df1cae168c2d0870a8803100409b44978a6e138c3b68663192910067d9840088cf03ec1a183859b9a3e341c243bf82d6395a0bcc47f1ca611440cd862b078205e21dcc5ed05b6097411787890dc215ca1bac04f00a2335c71f43639c86071c2d783b9025d0c9639786930cd21ca43e081d3029e0dd41b181fd0aa60c94233400383a6013c197814f00060c2c39490fd20be04bc00582d886170cbc0a4400383a6013c1978001000604bc84882d988fe0b74860425184aa28a20f4ce511a2639441df847b080642f43f484d70dc9063e7278e51077e11ec029832f001e123c0c78e43084e0154071803d0a7205f41718e471c9239342f981c917ba33ea0c7ce5108f60cbc00780d901ca380429c8e470be60b6c0c74135865e04d472886730fcd070e66c8e5a826b16641978e5b0cee04d424f419b865e394c2288479092d059e1978e471ca2083c6e487890dc2036472184d70fcd033e0678167029104361398602817f396c2728e44814711fc0514011801e0b2416880108147071c027832f0b3219bc3f2849c802300f4725400f9caa0cbc0078e47002211f472c80a31c02077408640a3817e3944698800f1c8e3954008847d1cb207ac72681e91c7e0cfc0ef8e4303ca03ac197859902a62b9a008ce55065e003c72381c304a20c2c721819b1c02028c0088e4d03ce078c0f58e3f01d639640a882d91cae) (ReplayFast.packedGroup 6 0xccc09f407d82d6368a032c021001e050427e80ee80c30da40c88e408043026c72886ed0802008404d8e5100fa38fc00d809d1c963954032824900c2390c41080ad1c01018603280611c8e03640ee8e0080cb026c72880611c8e17cc200802100fa38fc03280d1038e0354721409d813639440308e470be61004010807d1c7e019465c80d1038e390c06c8e01196a3952010c4010136394403e8e3f00c2391c0328021038e390c06c8e0104b2056a010c07d1c7e0184723833b09b202fc0308e470136394403e8e3f009e01942f98021218242f488282328043027472c8021001e01d4729848f014502fe04e8e59001e03042c54061813a396403082e51c9201cc03282e11c9634b403e8e3f05d239340e980c101d2003c05f8e43051204c205fc06100fa38fc060809d1cb2026c72880bf09b2137c3be8e56817f0364700806105c2392c696807d1c7e0ba472681d305ca392403980b3013a396403280e9001e110c053c0a702ad01860308e55013a3964200809b1ca201f471f80e9004e03ec70088211c8602fc2f384070faa1f647d8873301e209041998155026503c603e8e3f049205546d140bf81f6380404d8e510042009c1218249193202fc6a240619caa027472c84010136394403e8e3f00ca009c26c84df1cae03c409580fb1c02053c72185a50336394c03a806103f2179c12140f19caa03c470080fb8136394403e80271cb6165c1e48e4a81e3026c728807d1c7e137c72b84d91caa027472c840100ca03a4013814b01f6071c72180f1016a027472c85a5001e0822078c09b1ca200846a280f08337123c7ce414b813a3964014800f00ea00047298149091e11143998583089e1b8414640fb809e221c6eb814b06661f6400382470bce1d7204ec09b1ca201f471f802709c603ec7238d3f05d2066c1998241049202746968e4b04e6391472d8e0100660554141409d813a390469f819b0666009c07d8e4705d221247248073048201f471f81d501360bd4728419b81f6391c69f807d1c7e075404d8e5109c60274720806501d210048798073030339241bd898481f703ec04d8e510be601f471f81d509c60194074840118a643ca098c1510885034642387870811028e3e780c2813b100403e8e3f013a391c19d809b1ca2122403e8e3f039a0194038804f1bae1f643f89023013a391c2f98232813b1004068807d1c7e027417282e905c239247268e4b0672028a04ec07100fa38fc0e68065013a026c72880270572090a068c09b0689029e2d282088147026c728807d1c7e01c40e680e900ca43cc26f8e5709c63964027914320a60a2c1b6819310520aa4721409d80fa026c0b6868b0bf61a94080409b813602740ec8e4c813b01f471f804f01463434687809d0262391c09a8e41039a019403884012286414c068823b0bf217dc04d833301d200a400d8021004e003c1d88369139e06040e88fbf0b16029a09ac0ff021903ee03e833b1c7d034604d807d1c7e034407d8e010146026c199807d1c7e013c013853515b6090472d8e4b1c920ba43388d2d04de39340e98d510f3e2b9207dc09b00fa38fc07d8470826301f471f833b013503ee03e8e3f01b2390c0e380a3013a008400784111132395472d80c3065e0b8c1748e4b0f8a391a051ce5508f21e6a04ece55005203ec10b84b301360ccc03e8e3f00ca00846878d0d013a396427784fb014638040ab81310152071c0e981cd1c86393472087911c961a9c5df85b31c92380472b832f1a16396c2168b3d0cee09bc1ec87310e661e7c34d86e105e6127424c8643054a0a8c2ca85f10ea21b6c2ec861c826300a407d8217013a3964277807d014638040ab84d91c7e01940748c9f0f35028e01480fb042e027472c84ef1cae136403e8e3f00ca03640f08e430146396a04ec32f005203ec10b84b309b201f471f804f00ca03a42b381d508fa027470080d9083e07847218e5b1cae140c2d584430fca1b942c886cd11921834481409d805203ec10b84d900fa38fc03280e9013a04c41228442813b01f404e40fb81360ccc03e8e3f004e030412380d18676391a04dc07d1c7e013c03280e9013611dc248848d1cb2394c72a81d500ea0cbc6eb90f30dc2137472b841b1c9e396c3378ace813701f404d8fb10e5e034470081351c9604dc0ab841b01f6393a09bcd2d19e904d665f813681a3026c3ad86e101b2107420f8e431caa393c72b8599033604d4725847f026d001612a8251000a08b204dc07d1c7e003c12b8e4d04ba026c05481d5038e04dc72c8e431c96036470082131c8e095414782311a7a0342147c07d1c7e03a426c84ef02ae04ca118c1371c960194014800f042e179c11887890ce61b8427b421381360ba4109425d80fa38fc074812f03c21c7a12bc07d1c7e0194074802903a6251c09784d9042e179c0f08e0102ae106c7278e551cb611fc01a832f026e08147258e470cee09bc522867d112a08f445b420584ba1fb410241e181b2107c0f08e42826f01f471f804f00ca03a4014825705c20b8c16f8e471c9a39240e98073026e1004860425780fa38fc03280e90042003c061803d018a03947008e43029e071c0978887048b3ec40008a0a8427008400780c300fa38fc0748029004e343c68681d5038e073472c8e431c8203644198e01021a090c10b824909b213bc0ab8b8f1b45)) (q (ReplayFast.packedGroup 6 0x33c86080d10bce1fb2068c0611c8e076c46440cf8022380402880611c8e095472a90fd006a393c0328e510836026a01ac0350fad03060e38e428153331c06840659caa0144129806180c201441728e49059234b40088e011c8a00cc13082a305de018a030ce5500b20144175800f1cb6030c03080ef07923942030ce5b00c2104472840618792014201ec2cb007901467258e5b0022380402885e719b603042f6805180a20044700806100ae38fc0aa888480c3014402c80571e16014402c80111c02391c02b8e3f02aa0cec43c40518022380413880111c02003c03080a91c8e180c16d8051018610041718e4d00ca38fc0e9833f197e0812054c061001e14e42088e5101523912030c0111c020184060ce47019e39140548e5101aa395205fcff5048502a60088e0109ca3952030c0111c02003c16d805102fa030c724840105c6379c72690570e52018472884890f0501860088e011b46018c01a80651c9e106c0ab405185b60044700847708021e0c7288e550cde0ee41078e44802733fc71f40119c8a396c00885eb1ca217b472385e70026014405982bd0485014672d80130022179c2f58e511caa19bc23f832f0bda391c6b08e4905ae0364721800f083a107c7278e570b3212740bc87eb091a1e7c29c8e4b04c600f615182f2802339540088e57007a394472d83c91c9619bc19780d91c86108472780fb03d242f472c87e9031e0142008c061119200f47288e5b0cde0cbc244805301b2390c3f387e90dc242f420184070786136426d84df1ca6396471f8131091e00446eb4061807a394472d83c91c96038c337832f09120364721800f0c0614e40308e4f0842395c3f387e9217a100c20383c309b617247294061807a39443018e5b001e0f2472580e30a7219bc19780d91c8603ec0f490bd1cb21fa42478051959e394a01ec03d082200f472d8e550cde036472184911cb2164c0288ccd083e16aa028c03d1caa036472184911cb2164c60a8e230e322eba01ece5b007a1a6401e800f01c614e46418e46807b003c01e8e4700a2392c071853880a3004c01e8e4716a2036472180511c9a072472a847f1cb619c417580131caa19f444a889315dd014672d867105d6004c06c8e4305d2090472a867d166e0dd423f889515dd00f672d80d91c86014472c803d1c9a02a4725867100c21b22054c0511cb2036472181cb0916004402a800f01c605f47248401197900f62458e5b01b2390c0078cb31c960b8c01e40519cb6004406c8e4300a202a40e481c51c9a390463f866a80a3396c00880511c9619c409b80618f3a44146e58e4480a3004402a800f01c605f401e8e4905c6393419b8de70f0a4584010800f00a1004e200801280a305cc03083aa8027004c72582731c8e0b6c72d800f0026392c05f803d08ee09cc72380511c8a092406c8e430bda372c88280c12182072c72c8ce9092239540b38e568183396c72385ed00ea2324729848d0c0502fe0098e4b04e6391c1248e5b01b2390c16482e305be393472485ed039232fc65e401380263952052c0c10311004e12480d91c86029471f81c702a2004c64d8e508027396c69680d91c8602fc0fe80130ef102fe06c8e430b3234c2052c0d91c8602947238e5b0cee0924010800f017e04fc59b83431c9a0b3c364812b0f423944370847b19b1029672d8677049203647218021001e0b340528e3f017e04cc72881370f421b8437288011cb104de69682f682670b3423d85ef19b21fa485e91050e8d02961668d2d0492396c06c8e43038e0294728847b169d02960998249014a036472181c71cb634b423f82cd00a23a52052c0d91c86071c16680511a5a396c03a80a5001a394c1e9848d083e395c0a98cd90fd21f9488284d90f6608ba099c0d91c86071c72d800f0b1a164c2cc8e591cae04cc03a80a51ca6123c2c184d909de37bc728413381b2390c2cc8e57038e0b340288e5b0cee34b4124841f05ee39443d187988263390c00781cb038a3964720848f08c6160a095ce43065e0084007814109ea13f472b8e590b5605a423e8883110240f205fc0d91c8600842c98599017d03ee23d82c081df392c33b8d2d091a19f472980ef0432391472482630f5503be2468e5300ea124472c867708ee091c121824901d2233c57740e983aa075c2c440d581aa396423e832f1c8a00cc067848d1ca6396c134866f00c61e2c3998e4f0dc212742c782d281ab124406780d51cae124402c804d001e392c074821709fa38fc0ab813721fa03bc06180f180ba396a077c32f05d20b947268e4903a601cc16c40e9865e0ef41e583d31c9e394c23c80e9049235847248673087503a61e58e4f006a0f4c729878b0cee396a06ac491083613bc7278ad9006a394c72d80cf1c9609bc33b878a819f003c051853881830da441640a381ca390c0b28e45006603947218e55018a0084051900b078a0924724805f02ee1ccc26b8e3f0dc21b943ed8e588147396c72a80e51c860ccc72280c5004209a46d1872f0cd21a4c0518e3f06ce138405fce57015b452c72c40a3818a39141348da30e52417c0728e43066600cc0bb85df1c9239041928d610432393417f829680bb392c137809d0e5e1a4c02e80b302d6319c1998366813b391401980c5019e018c721826101ca392a04dc255059a34b4010800f21fa44146d1800502ae) (q (ReplayFast.packedGroup 6 0x2b632387191ef102a632487ca814f2d4c66240a5894e1c1c7f540a387b638ba050c41311cd0276344855714a5026e1e39002810b155c0838a5280fb2bf457684951599019673a80650a3a147c631407593362e0a001c0031d0639cc1518e7e80cb39d46518e750a3631aa031cc930ae232ba030c06113422624286899480c30184390897e80c31464462405f80be3b340aa8e1a80bf05940a88e1480bb02f4121405b9a2a398a01ec3d9141900d61f48b44806712a40424021850e0c6c1d2838b06e1005648385570aa631f2009cd891ace31f2008c6fb0df211b2007c6ad0309003632783cc80171a741a4400782be05640b58e08800b25441d2895a8007000c79f82ab1e49000e15682a71e3d00060028e3f001611c40dc80051c7e004470080031c86053c0008013018a00840078e4500660b5c02f8e490e52417c00380eb06c5002e000800b05ae3922005c00b1c9a06e40028e3f002238040018e43029e004c0628021001e001c72085e90f2d002e16e8000800f0dec0c840038002004c07282d11c95000665f81b9000a38fc0088e0102aa001471f80070182001c00a87310f3e001471f81cd1c82000c01a8e470002003472580131a7a39140c08013018a19cc01e40078006000400380128003001471f8013018a02cc0088e01001e01cc03880a10002002c7248e4100be0dec394905f206e04ba01ac0051c7e320c722820f006a1ca482b833b045900d672280111c0200cc641805a802b004c0628011193900360028e3f0026039472181c7000f03140088e01009a41c2001c0051c7e004c06280111c0239340e980071c960394721814f0006391c0ee887c8007001471f80111c02004c0038e4b01ca390c0a780031c9a03147228033001a1dfc02f800b016d00360088e011c8a00cc00980051c7e0394721814f1caa074c062804d04922b6c7248cfb21fa0c2a003c0111c02001c1308e44800f004470085e9000a38fc72681d3002238040268013018a42647228e4d002238040028e3f02aa0044700800b000a38fc0e98013018a0ce401a40039c9a001c7238003001a393c03a8e530026391400580010666001471f81d3018a004470080151c96039c01a815700ba1ca482f894709b2106c72887c31cb216940cd405d80223804130805b802603140314035825e40b45944015800a38fc00980111c0203940518e43047a053c1328874801b000c00580010666001471f81d3002603140088e01001a392c0728e43029e357c0a4400d800601c4720800b0666001471f81d3002600447008021001e003469e8e43029e04bc67c8759032605fc052400d8666001471f80111c02003482f8155025d00360088e010e5209ac01a40039caa001471f81d3002238041998003214a392a001c013002238040028e3f066603940018e42800f00141158346800b004c0088e01000a0394721816500ba391c16d805d1c8e005482b805b0666001c12481ed1c92004c002806101aa1b5403280e51c8603140088e01009a08b40068745069207140b7400780ba391c0088e0104b2001a032ce5501aa11ec23e8cff1ca1001e02e8e4700b60ccc00a9057002600140728e431caa03140088e01009a001c43a81ed21fa392403080651c9a072416c406581aa004c00280e51c860dec48a81b7057607ec626406180ba391c00a905700b60ccc0098e451f92400c726405d80223804009800500b6028c11e8e4504ca246a02dc00f004204fa00ac013000a039472180d5018a00447008021001e343c6868729002a391c05186d100b6395c2768ff500ba14d468b806080bb004c0028e5501ca390c06a805b1cae13c472c8593002a391c3b880c5002238040b28b3703f9016e00980111c021ca404e40158e5200447008259000f004c00280e51c8603140088e0102ca368a002c0d5000a394427e8e5909ea395c0088e011c96016c723809b0fd2395423e858f03850016725805b1c8e0b340088e0104aa035426c80050e52413c82b8cc7045e005420240058042003c09f80111c02392c02d8e4704aa035426c8013018a0ccc0028e5909e201f2002c2cd0022380412a8013090e01740e58e431a7a1f5c00280070ffe1e2202ec013018a02a202dce4b01aa136400980c5002238040268021001e04fc1a18e4d059e09ac0328e5100b61ca467a8ce102ca3964721848701d234f43e380010fad016e0328e5100223804725800f004204fc13583431c9a0b3c06a84d900260314026904f1cb6016c02e8e572296396424380e92011016e0078021027e035436a84d9002238042f3823d00b602b468440658022380406a80131a1e343427a84f91cae043407840618492368a02dc487209e101a028c5130a322fa2009c021001e019472880cf0026124472c81d51c7e050406780651ca2004c2488e5903aa034471f4013819e0044700800f002638fc0ea81c71cb2390c05380651ca2004470080611c8e033c0098e3f03a63934007805b1a663924028872920ae1f8a009c01301ab0084007814080a30044700805100c2391c12a8d2d1b4501f603e8e568027004c7268cbf00ca39440088e0100a20184723825502e1034672a8cbf00ca39440308e4700a2004470084f509fa395c72c858f01361fa40e14013819e019472881d303ae004a067ccbf00a2018472382cd0022380412a8d2d009a) (ReplayFast.packedGroup 6 0x31e1ce83a11399019e00083a1073a031c06e80e500ce2732072c163128a14644a0406780ce05741ce80c7127d019e06e839d018e094c03340e1894e22fc26883d913ea16cc35e81c4818f0e8442d80c701bb1c24081853a818f0e84062c10d12c902ae37e87070d0501de64586351875019e1cc83a1073a278c582810512b5015e4f8851913d5013e1db82e30cfd00ee31886351655000602b8001007635f40e483a1073a1c0c37a804e80af0e740fd80f2809f132c08e4001809e0e741d081fb0002015c4fd854d1821015e1af821900a715344b44001800200ec384839d074235f461f80fa800300ec000850b04a216cc02783a103f60f646be82a10b76014c000850b0d3a37946be81c90956015a029c6af070e014c6178c2b18421b6c475405383b21abc08183870c72188c38e85d50c223e544fd8c1112ea05a4068404f870e1bd4381839d07420004285803b03f609441ec8b15139a2c842a686a900ce014c2dd804f163a222458c8b41163d014e37a8703073a0e8401d81fb00ce22c458d805300e3196c58f40679afa072408e84cb01e5014e6be81c907420e747de869d0002142c2558052809f0e7437a870307420004285803b116235f40e484ab0da2013c02bc31f01ea014e281857f0afa083a027c6d11afa072459a403b8002142c118800107420e741cc86fd0542159c01d896917d61474026c341182100ee01d8b1112ca07ec1af8bf68077142c37e82330dfa0e1c01d895b0a3a0d047ca403b894a152435681750a7a201c4068fcf0fe61cec3a181fb009a1aec28e8077001e24fc1d383150216069c6e9832b0eaa131401d835d0b950136559897502d22162017c55702ea12945248b0080331b5480e8cba80030e841ce83990e121bf41508527000207246be811d0032287401380f501ee0134764804f04a207242d485b11de615fc2be80b31b3621041db8d45018a03847328eef1dda385c16781d3005e093402b8ef0809b0e84150839d0a4e00046be801904ae02cc37e87090392047407a85a90afa15fc4208399076e019c0138a1d1b3603846a2807104a21634029804d00af1f346e24053818a10bc033807100a63a3c72f8e931d023a1c69d804f1e19014e02980ab105e015c22b873f018d015e7ab82cf1ea101367a78e371ebe3d8c137804d0385014e033805708f2014a033c1cf039a3b62029cedf1c720734242805280af01c40298e391c2638cc71e8457009e19dc24d405380e20134017824d1ea23d9c137900e8003090429383a1073a1c2437e8121048a15fc2be80dd09fa07e475d85b100a60e641d0818d1d3a015c15080b304063e8c42083b71d8203140728e0d1ac6000423d8eb5005e073c167824d00ce095475f41f987320e841ce825703de07e212bc7090dfa16c206ec399074209142bf85270e121bf406e9003040b080c2d840dd87320e84122857f031a15f41ce81210482149c38486fd054216c40f78203018a038406e80e51ac6095c0fcc1f904a604141024253962a24fc4778b1083f3094c0fc893c84af3a7474c8eb51d82383400081cf009e0b3c017824d1d7e3eec12ac44f08c2371475c424d88ae0932129c105020e2c1a128c4ab1a0d093623c8066848b149c11842418a4e0e841ce86fd046733b410c41f387462f620f8c21910ca0e1c1198c1117ee2acc7ca88d312ea15240ba84a5032e23bc52987ef0ff207c40f98fd90f6a1cec3a085410a7a26640d3813109060e9c22d8dd884670864432838706be25a443d896512b615240ba84a50216130452987ef0ff23f643da873b0e82150429e8577133221640d381310af20e9c22d80390192019a118c7090dfa16a2107c6fd0e0e083a117c6ad0d5e2c42116cc390c6230ea10cc9cd12260d7c4fd4217842618e40ee421394d62c7c1ad8972841f0bec33d4205821625920fece2d182d07e60fc89e5021224420fcc10b020a25720f6cc210c6630aa0f4c1e9134a18cc4d641e98c7218c44d141918322305a0f0c6fd0681077658c896d06b629920edc3b5184507665998c2283ab12a42ba84e682b718fc0ad41578722055a0cbc549032d074631b82ae83971af42fa40238b8e008a0d3c557034d07262558b5a838f0e7c38b41c58d5a362a0e1c47f10bd06e631f8808836f1aa454441a78722225a0cdc11702220c7a0c9c55d067906464b881f513ed063e2a883db0a322d8a0c4c42f18b506162b8890883030534766417f87b238ba0bec6b31b0d05e635e86090c82218a0bbc42d0f7e10aa0b9c62f0cf105c611f821e82df1ab452941678d721b720afc54d02ea1c9a0adc5550c3d0216356808482af042c2ab81a682a7175c3d381308107020c671865f19c9053e3688504829718cc2e6414983960724433413f872601e42ac8f7b056904de3848fea80e701cc82441338a0a03d40364131862a0e24195412f8aa60ada05fc34b069a0ba405f412b8636210a067c6af0a9e146c08480cf0d5e153c08487a4819f1a4452940c1819e0302086c105021227aa07dca1d0b8a3f3400e811c81e3317c6ce813b1a8101de7f6886b0f6e201403b837281df27141c589e281d7123c8ac40e98d5a32da073c01d004e047a059c0b31df903664eb80d9020e042c4a440d99306041459840d581f20f9a068c38d16122162067c25b141d03065078259049a389205bc3d70895))))) (q (q (q (ReplayFast.packedGroup 6 0xb4e3208bb085a3182413986a912de147c1688bff0ae20d7c58d8f6f0cda2adc4fa80ef0c8204ba168c96f0a3e148c3e684ab17c20d7c58d8f6f0cda2adc10389f500f207d415ace69056a025a167c60904e601d430482730d5225bc5d28bf10a9e0b3c4fa835f16363dbc6918ab7020619041c58a53094a302a167c60904e603ec60542cd84e60b3460e860f14c903be077838d07262a92166c6090c2a299a165c2c11d890b266508cac85830b0c1af80a2857b3efc21342b9951e3faa15bc9bf0c2a288215ac3f1085a010421c42af94ea144c53b42a9875a0ebc06142a7951e0cb2015c01f005509ce0828a8f065a09ca152c14101ea3faa151c6a50b82133c146c11b0519066e2b186a50336133a14fc34904220e1214bcb8711fe2822139c27308d5045608a8d2284e70284139418d86020632139c105047a0a5c13982fd0e321b4c1fc829f180e08c412a81eb175e388a14fc06b0fb90a5e208860284e70a5c0828273051f08f436983c7069a0a3c1a44273847a2c4c69a827316290a5e14b835f12cd0a5e5e1823d0a260d7c1398968851f079c17e83b6851309ac35086a508261a5445d8803049909ce3698288820b09cc3048611184e09cc08282730c2223e458f8283878e0a0a0eac6bf0ff617ac0ea413f8c8604fa146c11300590a2e2518084851315d42548349069a0e8c094808884e709cc1e383b484e7308430b8a6504e60a0e11e86d306920d340f3904304ed09ce610860d183909be3b3889084d708f44634269858a155c51042658aae05ba131c705086d098607b811e80cf0e341d288e90ada05d4033886a84a31484128425d87161bfa02dc07900b5096e2648cf684b312ac126425785f20bfc06141bb914206ea0f1c235005904760f18d0280ab015408e419b80aa066a12ac0551d61035602a80d484a7015418f424d80aa0df2078c05501e1091602a8a2c81b7015406d424180aa1052053c055014d071e02a81c68467015425a402b80aa00aa118c0550f21030e02a80c2805b0154016422980aa1962056c6b7015908966ed8022842322841a5418f8aaa0f6c0c786870d121b7c717415b82b6240208ac055022a1bda107c0f5028107fe396814083f7128c0b741f9894604aa0fbc51d020e027a0f9c4a309d1077e1d0808d0c9e0b1a0c7c63f031d03062ab81de80b318fc2da887680ab016402a827b018222320f8c55b10d107862a68a5483bf143c6f440ad872e02b20ecc55b1885074e1f7852f1fa61be437d8cfc839f1a7434f852f0bb907362ab81071891028e59c80a3167d070e6078c190ad2300a0d3c61314d9067635586ad190906363248772820b1b5c308810480cb14b42ad843c80c30194030415789522faa0a9c54d17d504d65b98c2306ae2992098c9b713b60d5c4fd411d881a04d4016410d8a1e146453f4105984230bc30a8a6a81db16c40ef85a881c330bc06ec97306be2c7a065c70119a1031e04090150691028e2ba8b3a8087010c1fd407b8ce23d4201bc03701960a9c076819d00f5027e2aa83db19de028a039c4731af611b2026c04d18ae190c579404d8c8218fc566403992f62bcc31b8cdc801f190431f8aaa800300e400086fd001e0d0460d400f801e1bf401c804c80af0c0406e400f807207840078bf70e1230fc01c81e11846003c5fb80570c7e027a02bc1e1007201cc617800f17ee1c2402b8c290a76040c070860b018d038602b8039185216d41508f9501c2054c11280c7978229b2039c039001e07845fb805718521c241d0800101be0384357838700e6308c3038c33171901ce3848039001e078461f8bf6801f1bf4007850b19da146c01c8974801f038401c800107420e74150800f03c23e540ba89fa801f037c37e8341094a12dc35783871f2a27ec4698ab3018e339c00789991ba61fbc3fc82d51fb21cec3a0853d10a2055c098856b0ade189c0fb821100e503ee0fa80fa81c3078407040fb8a3623ba072c6ab11d503861ce80391641037637e8cf280af00e41ce81e100ae2c82033c7b7100a0dcc3488f7480af000401c83a103c22c9402b839d0e0e0e1c15086af1f2a304460d817500ce2acc5fb84a503fe37fc40387351f9e1fcc09884c5117e19742e98c22818f1ee43dd87f30e461cd467381570b2237fa007c4a502ea003c529859101a1019e01c81e105423e5402b8c1102ea000460d83a1164a1c1c06380671859031e1508f950d5e0e1c1a7865d0e6a1ddc3158c2c813f1f345f340678c6618d46118be70b762d9a02bc6fd073a0e8401c89fb1d1a276c4e68351122500e601c80010742027c06386d7073a1c241c3805701e61f345e4853b07e20d7c06f86d70d5208645998969023a2c3c0ba80f50c7e32ec0f9862880af0394063835f12ca031c1d086d7073a0e64150851903e100e600083a101be039403387090e0e0e1c61f803917d614642538b27181a0f645ed863501d100e638480c7187e00041d080df01ca027c18a8067070e0a8402b81750071015e1d0870713d6015c25280e080730d7c01c87b90fe603744b2403986be0d742e383150d520dcc6e982d512ca129428c80dd14a61fe43f9873b100e21443a081a90c4e04c401c822881cb031c0008bc2813f0e6404f80c7818e0e740008067073203945828b17162a147c0fa88590e76206c67540e5873a24fa06ec51919cd) (ReplayFast.packedGroup 6 0x2dac5bb810703a217440744243973600845f9423f973200845f1414b82960b5a059c0b31fa908b64e388b8841b27742a889e083cb0fa41888475222a0af2060c0c116fa15644ef40c18aae15544ee40b58182155c05a41bf858a09a463a40d387d2034c1884195977a0c0452b41938d7e1b045c4418786b225ba02bc64900ad05de47a889d0a06053c0f284170b0d05b635a8258822b001c0c1410d956a307c1438ba282172aec1c58ba8820b155c08540ff872628e207ec38d071626ca04ac1bf023d01de1c48a4c807700ec58e403f845a18ec03b400980d209ea003c105000e002408683ef014a2edc0bb810500120fbc0528114806308a421b4009821a001c08280090c1a00c401f8ac717e100fe5db8b308063002430680fd020a14740188f6f078e1fdc56380ef01fe2c9c0ca4031821a002430680311635002601f8bf5007e03f408280070012147408a8f6f078e0cc43fb832d0c022c347b887070dfa1c242c283d90092047c07a88cd069a026c11c830d213a09fc56f878d012a2c9c1488d64822b00fc0868b1e81fb00fc01880fd130e18344c140fd8062043400480fd0c1a252417189a913223dbc1e383310fee18c42518103122e03bc132410d86be0454018860d12dd03f601f897281b330ac31a8be48063001c5db8104801305b40c3800900620e1c19680fc801304140038009030e18345f84031820a001c004803102da061c30681930a3a149c06c810d1636065619887f7065a040c4ff87071a99064e32a89a8830f0414003803f0012423a0bbc60d163505b608a8105000e00240b640ff8c6218f457a4031820a001c0048b270062183403a80ff021a05dc07e832d06620e1c3838103094e0f640748655190d05de0828007001200c40b6c60d06be25ba086c6310c76316207fc2d11896155463b4031820a2c9c01f86a901fe00c40868f6f065a0cc414883870e0e040c32e84a70e560f642638bf4822b00fc47c410d807e0414003800911f205ea07fc0ff18f6154461d40ff8a9e2b0a07ec655163900c65bf8c7b0a3e261a004c5bb04d5001e082800700120fbc29680be801300fc07e8009006103f623581050da603f437887071ad2083435985e51fd60f447d040fd917e041206cc3eb0326034e7df8422818329bc2ac89ba816b15544dc4007807e001c00480b4817f115425386a504c502d601f8007006300c453540a588aa029404bc5bd0b7e0a3202ac69d0d421a9435980bf01ea050405e81e705d100c63068a668013185c3078c26800f001c6238104800f041404b8007083a3fba003c6d7020a00fc1068533016a16ec36986b3001209bc0828b5f0da604142dd86b3012e0fcc1f2823f007e083436b8533016a002401681bf000e348c4fc82e501fd001e082803f041a1b5c299842b0da616ec359809707e60f9411f80b5001234bc01680fd037e01541998031000e253205acc690c2e043415740978bca0412018c581000e0b2c1618ef51dc238ec7b2803101a60d743cb403f820a191445e803e81272a7431a886e8117149c22f403f820a05dc15c8cdf020a19145a980a70052022c08a8093020a191405380290dae2c9c2c0844b05b614cc030801b05822c3c7b08f6508ae3a4401f80b48127022c0828b27002e1914053813b1976006c00c909d059a400c0498a8f06ee1bec0de408b8572041459386450116015e253830100ae0b9c163408b8db60414322808b15160cb2045c08b020a19140538b270036025c0e081210dae14cc1038a0104322c3c0ca816d11c20f6406c8b110182190c54c40c18d5217c43f980e90182041c4a140d986be2292045c2a7020a191415c80a7003600a409d81210dae2c9c16d84b302020b340c3808b03821b5404b8a010d521b645878cbb069a0e8c06c8451048621ac3898567060a19f446d840f0a71036606c865f12950b3665d801920cd05de1f788e0816b024c05a81768573041416d846b0c8a129c1f984d10c8a0ae41664243863a195c2638abe8317062c12142e98b7e090c00542e792320ffa16dc70f020903fe10385bb0da61acc0048d69037e03f407f8ff9032a244a106c4131fdd0146028820c8117111c04542d986c226da15cc24501ea0ae2166c69d069a0d2c5a9885c84e73f340df410585b609cc16c810484e70b6c13981050cda18240eac96f06be2c6a082c2db03aa0b34082855b04ab1c640ec852d01da2d5c12a42db84e60b6c60e865f183d0b96023803f08590b8e1718c650a2e260a16dc27305b618244b7835f0fee2c6a12ac2550cf90b8e28e850f13210b6e304827317e227d41398609020a0754166818d156e0e4c32085570cce25bc5f0851d020e0f6c07442d5956a0e2c5d142d18a9e154461b42cf95b232c2085c391021605ba15ac51f0a2626420eac2cf18260b5416882cf12da0ad45fe81d505b32ccc3368b1883ab15c428f89f31fe220440ea8c08856b0ad42b1853b02320ed215ac7cd17be148c255896d0a3e081c4f9835f03ea2c647b78ab500f20ad216ac2cf18260b541678bef16662c641cb83dc85ab0b3c63882cf18260b3c354896d17462fbc1af854f16323dbc55a838b05aa348c0818c09094a294c16bc8c3183d0b565d18bef12da27cc07d8c0885a30b3c1398c1c84670f8c11942cf859e09cc304896f06be0f1c58d42cf8c1209cc60a82d1059d)) (q (ReplayFast.packedGroup 6 0x67204ec685013906e62aa81b8841b0e3c55041ff806a060a0fec1910c6623ec0fe41f9808a11d20f2c1e507260e2c4f341e5954e0e344e44035806a0e1c19641d992260e4c497414f93b60e4c550414b92260e344ad4133982e2fcc1278c00821f00d41c380211ede0f1c077814b021e04cc0a7410f8da608f47f58349069a043c438414f81de1bac64886dd109a0c740a782d50b7611541ec866d03b20e2c5cd8de9173907665568de9155d053e64886dd109a02cc07786eb070e16dc33681d907162e6c0a78b9c83b31aa45568aaf03f22a920a7c4a30bc5052e55c838b174d04d655c839313ed04ce36b81330cda0332099c133071a3b8c28b89128267256c28b8b9c815b25ac2a7896481330be413b406f87a2010e02483fa806b3dbc5638043051e00d2021c0350d6e026409981350dce02b402188c102961b9c0d6806f044a389a021c099006a04cc0214135826600d404c80430cce23040a58c91004206b436e884d0f6e04d4106414b804206b40f241358486155409a40438e32104c29384230fc2010a09bc6b7095635f40e48113049904ce04c803504aa04ca09ac23f155504ce33680d38ab61c6429681d90b522d5c10a409981a602640998017026904ce04c80d304c6088204cc6d701a604cc1cb814b002e142c04c80608267052c36b8c71126619040ff40d381a619b406f40d3878e04cc01a80210d52052c28582c101a6188c116871d16ee263c1ec81370236044c0a78253046e087c14d8276826704cc0a5c14b02ef00840db413389561b4401a86b70a16034c099839702ed034e28580d3118104ce28580210d52188c116871d16ee2dcc4c783d9026500d6141803484b303d41984035806a1b120a0cc790aa62842075cfbf01d6142201bc5470aa6286201ac0210dae00d412c80a10da608f41a4834d03ce0c8445082a502821bf43848397073e006c07a9003018e410c101808f180e239c20f82791e9a3bdc7638e9316aa00dc7a942798a1616c4030425984b219545bb42598caa21ca110c8f70a9e0882012c02512c9055e0ab8be8845b1aa431487b506b208b20ffc6a90cae2134010826304b236a20f2cc9110c500d633683c7006a079429480650d3e1a9425784ad02360a8c01641e583ca170c11b8279043d07961f883e3051a08a458140358d6e00d4369823d03ca0d241a6852303ce0a943a681ff02821c2435281130862106c4734035804200d40da81611922037c43142d184a60b1a01ac50b03ca00d2151c2370bf90796369823d06920d340f3874d16f6170c05082a50e120a8a01ac1b5006a170c16340358a1600d41ec8137029f053c1464137826e10f2099c4130da212ac0998bcc806b142c01a81e502c20b020f2c6a905a207945a08b910a3e255a168c6a906b22c8c5a08970806b3fdc01a84ad051903f607e89b5072628da167ca43071e28e203dc66f00f50b361c48ba4859711a458d42c7846e09dc13d821f05be01ac18642c5802e317213cc29b04f2180a15ec8fd163104565158b1e8043045400382bd004218345ba8ac7000e008430882bd16e509562ad825485830e0c21941198ac6046215ec021057a184446a40258a32009215ec115004218345638186814b0fbc05240218042001c5bc8359004225ca0b0c4ab0a46095436884130e1204cc7f5406d895215d40af404382c2022c29386d1082601b4021425984b2146428f89528573153461842b7856e28442aa8a04856f155c2ac8c3885632c6c1c889f4854f0c041534021822a3dbc010424188260902157c19f059101b61e7806c81530e8404380a8854f192440e4281964e015a13ecc6704f909be03c81751a7101be0378c350a9631ba135c8e31825064e35e8192838f0c640e3425992aa14745c2406380c615b44864119823214ea010c25902620082134cbf10a3a25ba12cc25900420fbc05281148043008400382690c12242a134c007030e2dd2132c6470f9a15841f482cf062103fe07f89b684b309640108007078e099432f874884cb2dd41a98b1a84b3098c01080070a7d095636884130a4612ac099853a845b09944a8420d88822daa0a7c40d084504c632288bc804300843fb811481672d941c58aa0804300842a280b3029e09540108545029e04c459141e5841a154c2ac8b80829f0084003813581820d64489855712c903064ed855716d502ce010854501822be4098813503b202cc33e41359406185409a85530aa226e209aca030c2a0adc2ac8a728263191c0f240c18042001c09889f9018104c601080070dae04c409a85570c2a2972060c0c106ae02d2010c70f004102161ac89da804304540a78085045a045400386a913ee27144ed86290f6a00841e389e2810b04540a78115078e0212121c2431559021604280070d5209641ac86a9029618a43da826484b3052c311836b16ca2ddc55082870cce2da403c8d810cf9053e1e380ee81331b44209828113a622740a780990a01021633e8115078e03bc0038115078e0bac354814b010a18a431187b506d609641ac826592e224bc010895a84b3052c5b98aa116ca2ddc2db828717760ac4217807906222da2042c007078e1b6c354814b04b20214131c35912ca25ac4b8892f1b22256a042cb6516d625445bb8aa11aba1a4404242598d52001c1e3814b0c460dac17586db09e62b74002835916ca) (q (ReplayFast.packedGroup 6 0xa32002c32d151e0012017c707117900160028201005d001619686fd0e120e7c002802f00c60e741cb824b002e169c1d9827b04fe08ec7c885ad0116019c57d816480c701ac210807e805f0014196839d073e1bf401783411fbe3e4c21080630dfa3e4c2978fdf073e039c095402f84f201f4196839f002e0e5c1ce80c9013e005c32a802e813f0e5c0ac407d800a0cb41cb83b3073a0e7c1c383e907de05840cf80170b4e281c12381e1185d018e10380bd028a2bdc10e4005865a0e743838585036a0e5c03e86fd1f2614bc285839f0496081c7ef834107661c241c383310206039c569829d021e445423a8a01013e091c32b886b00c60012076c0ed02ba054474b40ed9d3e0534765407d80fa09e203fc0ed040901f6198832d072e005c1ce87070b0a06d403e839f0e120e1c085814700d23e5c08f80f900fe0a0c033407f8a4e01fa0a3c0170b4e0ecc41d827b04fe08ec1128f91028e0594033410b8a5a042a03ec27906620cb43838585073a0e7c1cb8709070e005c0da807d0216067400a865710d605ac0348f97047e047c07c807f00c209f2085c11b02260b44018407d865a0e5c00b85a7073a1c1c2c281b507660e7c38483870216067400a828f0cae21ac0b591151f2e081c11f80e708ea08dc14e8be700fa066c1ed81e482d7005c2d38427082606ba085c32d072e005c2d3839d0e0e16141d9839f0e12148c08d8113040e2b4c12982c7053a05ac88a84750216090c12a823682d705ac14b827e8063046c01842a3930200b214bc81708e9080e2e284ea8403005c125808283cb3d0479382ab1d09032e065870103c904ae210810e8217080c7a282a31af224c204fc19f09e608045a482970b6a07ec04f86070215027e0fd809f02550a8e7448f5908c23d52147cbcb17262bcc642828f19910a5e5b683a51739066e63e8c8f092a30f2048c091057d054e0cd8c730a9a285208cc11902a5043e13f810f04f506be2cf81af0e250a3e6c88cdc8507033413ec27d0caa32a4519828b191909f66558c8f051628d213cc0170105019e4d7865513610016002806704f2253a033c0050766081c2c082c300ce3c1c7a18287032109e61618fa6848f081c12340638b02018a139c39313f5098e0fa8c1a847f005c00a823e84ab19bc617424d820e027205ec0bd044a09f2123c6ab0442360a0b5c3b3040e005c12185a702c9056600b85a682ab056476c81551c6905660ac816b1c21090e00b8a07047f25844ac831b002e001449d8961134e26bc3558d5c846f3b5c0a88f0480c7080c0318edb02a23c1a0b2c23702ca054470842379d96055470c422d8d562f42112c0bd01620c3210ec973041b196c4b742039dba054478441ff8b9e05ba07dc93913962aa456a8aeb01f62b8a0f0c65503c2334c2b88ca883cb196c665406380c6070a0f0c1af21a907364d58c890a36333a0cfc19f0c7a18ec31c8ac4833f067c578864318a9067e31f86411595018e0e680630c0e067a0e6c0630c0e0b220e3c1c300be264c4c38d11133d032657e8ce517aa33545cb8d91191d019e495890f125a24dc0338934805f2e540f2888b005d01562dd805480db032481e402f946632345e9802f198500a61c6806c803f00a400f811e80f701ec7a986731ecd066e2ab8549143d055e3758157057227f20cac55b1a0e1c64564842301da3f920a5c14b17b615344f4415382a627aa0c1c3e9044905f60cd8834813b027443141798d7e144c4314025804a147c28e8bec80ef01dc521415b841a2bfa0a0c1410a9e155c51141198aae04620abc635052d052e2ac854b13dd04966958b1e823315244f74097843a055a00bc89f012e254404b80170a3a2dac00b851f0a2e025c5b68b7104aa14fa062c6370c6a24c204bc35906ae0d4c48d893f006a197c4b74017812e254404b801706c2292a04bc017012d030642d80c48167045c0888244812f0d5c4514085866a2cb41118a98802f052c5bb814b0042005c04280b3154604640c18035029e04945ba80970d7a030443140b3802e02cc0428667029600840c18035024b1aa44ed814f16d22dd45c3884d1b6904660a58085002e060c01a8aa116e6276c0a78b7502f215345b740b3802e052c0108085030600d45508b7113b6053c5ba86370aa60492042c1950165005e05980170abe060c1cf808500421c6408c817d0a4e37f208cc14b010a060c00b871910aa2dac01a8b750d7a2dcc010815b0fc22da200bc0170167052c0c1803516f2194c5ba40178306005c32281c6802f052c0ca8017016604640c1803515422dc45b58b7516e6153c0bc4195830600d40ca411983060464042414b829621ca0c9c273023d061e38c83050a4e12fc07682028297060c01a865f030d04ae555838b173102160428b77010a21ca087c2e1048d0216648814b00421b74426831d1922060c087812b16d625445b681cd0fee0212095c6a9030e0d642dc896512ce128c09583c712b5052e0ff819300421b74426814b030602945bb81830cda02143548b730c660f1c5b281e116dd089629486fd107e0f540f8414b83fe064c01086dd109e2134354818306b2061c4b885b90296029446a414b8cda244c40f8633131e0f641e3814b12b617c40958553094214a44b54085810a244a04bca27012e0fd2110c8fb1825085616281c0831f14640c7419d8d52) (ReplayFast.packedGroup 6 0x435986450892317409886e9004a05da005c6d709622c3c005855501790066468865f05950006000801900221b5c10c8b0f0ab20aec0108031008e015c5da400b8dae2c3c017863b11f10006008800b008e00047138021035a00c605981b680170044049805700020084018806a8003024c0008017007619344cb83f30016024201dc0210022005c04986d7014a00ec285846b000219340538b5d103a04ec45d82ff11b2103c154404781b218ec3188be28077389c06281b70076011c47c40c5920a0ac43298124817b1aa432b884d1b761b72052c057057501ae052806a8167241432f82b08127004404984b10166147405a88f90cb609a205acb1d0cbe2522059c01100420704049829109621b5c10c8557036d024e00881c100421b5c0988a01161e009435d809310c501ae713806a814b212c287885680d7212c42b8db31bd1013e35280b316b1011e01d835f0c6218ec4bc400b930a2d744c690a7001500be0178a9f0c862caa018c3d911c100be31d863d15350066285806a80233dbc3fb8ac7078e004447080d1008d00460178047014a1b5c1f980110a16034432288b500620cc400c811e806322f4030401187d60f6407780a500421aec6d4884d063a00c40088abf1c162b0431a8ae0808f0f1c00280a50042011c47080c5009e147452e404f924a248c3298926808f00bc00280a500420fcc1f580470d7602d428580bd0662039c08f826100320a4c02740bd817a2afa05ac6bb01de001405a80c910c5031607780051b5221340628a5d01a72d0c4db40d186c22b444b840c9800a031205ec51d017901be0378a6c818b28e431b8a68817f1afc0b340bd818a2492057ca5d14ca246c52d81f7136d023e4978517155d01fe44d8c2c80f722b414a406f80de30ba017c0af005d01d6111889a80df0bb455e4059834e30ba028c3db00b1013e01080fd0062400402785170a1e2472027ca7d137a2a0c538826f149d00be00288aa80232afc32186371c163112007c425148201fa002c0050662004400786d1047a0d24785813d0e9a04ec064801d823605b2008c00f000a1b4c11e8f0b04b22242007c00f00221b341f0800f0a5600463fb8005005e004400786cf0fbe1adc74686ef02b1004600786cf003a1adc089811b112208d474683e10dde1334008402f801e00140278fea801f0f1c3fb801d00a2191c05e800f00de001436a801d0d6e0cc419686f50e1202fa007c0d1020602f40288f6f01de003c196806f033a00e4017801500c217c431487f31fb201d404781ff00f5034600e80511fd61bf43f040bd9ede02f402840bf832601240fc40bd84ca0072047ca15142e093c512407b98d631cc4ce8c7c80eb2ecc5dc824f17890046151801080e71534068406f964e00763fb801c80d70fbc05f401d800a0074033ce8d0dfa0cb2031c55b021d0076198800f1ede2f1c5b08103065a0144017801c80b7197c6164051801e020a027c6fd1d1900f635587a8806b2f9c0dc8bf6803b081c503809f157a27ec5f3808b00b5003e7b7800f164e003c1968707003a1612018c6a910c61b7415b89ff109a213c0ab401d801e005c19880490fee2d8419687090dfa1c1c1e380070dae0074073811f053a03d4586834b069a400c11c8679061a09fc0018063084224cc03d80fa803b0fbc007c035078e00c400780f90fee00f4018800f000a001c36a86470d6e0c1400e804f0d6e01d200ec01d07da01a40358427075201ba027c0730daa023c23a833101ce035408f80f501d500f6018800f01f206b4018800f0c8e22f40078031000a001c36b853300d61aec18287f7040e00f40fe8f10807b03bc04781b70a8a05040df803d13a1003e00280510cda003c2558031118203bc08580d30a1602f436a80c7000e04340a385451792019c19682350e0e1bf41a68349027a013a0a3c6a90c461c740a3410d840e08840868f00828f1b5400386b7065a12ac37a87090d4e2f24095c5b31479042e2ad818681a719b400382070a463c4411081910d7606dc50685451865003e01880510cda034c00280510256142c336810b058203bc003832d0e12051c34f843707b2003a0a3c005065a1bd40288331022604ac448850b000a08d4198832d0e12051a095c00500a219b407780071182052c0db40758de61c240c98fea80df102c10140519182001400380310d6e0cc419687f7070e1bd438480510daa0324037822b032601043548187140206dc314850b00ea31c4386842907fa072a028c005065a1c1c1c387f71182001c01888bd0d760144095415981ce064c00f801b0b8a068a095ca0110c503e6336826481931fdc1a6914d0255003e354800f02962e2a05eca871fd500c600283c7006208d407c82768063032428580bd06620cb438480670061051e089811b0d6e00b41e88030817b00d405e412b86920cc41e39043025502f605e80c881f3089414d90430016087a05ec2690cb602f200cc01b01f204ec0788cbb0032232a095c34d1f2e09d2064c3c7000a032433680ef000e06d409581b701be060c196412b81de001c0a581b5036d043e0f887cf00fd03263fb8035036a0f1c00280ef0232001c3548657109a36d42f887f30191042e15a8c148193302c5f8896f032e27d205ec9730a3a2fd204fc2731579022e4ba826313f501f63298c2c80d70fb4636406787c6)))) (q (q (ReplayFast.packedGroup 6 0x14010801f00320d8451c80ff0c82008c52e8557008d008e049800f000a008400c836101fe007c0118007004a09441ec8a61005229a2012c093001e001400c83611472190401080ff003e1aec0038a5f0a2e218c2a68a608033003c0028021003e008c2c68093000e1aac497887f10f6246c0ec864104460094019832d12ca0e5c2ab895b036e3eac11684bd09721a3c00c8968806709441ec80531f550096049892f0c82001400f86bb0dae009406680b4804b0764019850b004900ce49786410d76001c0298862805315340724025865a1bf40314023801e001404980070042007c011884d1b5200941b0851f14c50096497896b123607644b8855300e9008e355802306c228e41698a6280471aac49782d312d500863fb800f8126001c01181c1004a00a400784b10fea19040db851d004224fa014c6d7043215642ab8b0f0f9a12c2012c6d70046086404981c1004a001c3fa8641005200cc25880cd00d224fc0178b128067024c3fa86410382001c35580330be23f3c3a8805700f100ce04987f50c820704003806b16261afc43140298dae008c10c854d0e49008e04980070d561fd43208033096200a4011851d127e0e3c11385f1045a3eac7e7868f097a0caa011c02901261fd43208007036e008c62e40338066024c3fa8025000e1b5c290825107b21c943e68b0f0a96019405c8c5d02fa13fa032c641036100ce04987f5000e1b5c014803309620334035893f162623cc251884d063a35c40a681b3017d00ce01480930fea190401286d70576001c35580330a1601941ec83f1011a009c36981d517160e3c03cc93f0a2e2c4a019c0930fea001c035893f162623cc426825d160a0e6c0198724805300a425885490e4900a601286d7057601941f48b0f0a961c92012c093000e1b5c03c80af0052070410c85530fea190400784b1004a01a4126893e80430a14010402980f2024c0038333005212c4012854f0fea190403c80bd0e4900a604987f5015e02ec0608029071e02e2060c7250176024c3fa864100f2001c19980bc80d719041c7806a817b1aec6d481b70ada214c1c5838f10ce20945a38737116622bc2cd82dd01ae052441340bb815e01e436b85510f9a2c3a05cc00718820f640728020815f024c00380af1b5221343fa80b9042a1bfa05cc0790a8e1c92039c88f00e502d60028093000e1b7442680b9023202d205cca5d01fe034a05ac0b50d56088c1e38aa514aa2712042c5c7010902d630281351561024e7b78092801f1f3400740b38a4e0a22049c0930dae0aec05080b28127024c36b82bb031a037432a80208127001c03c80af01661b5c15d823d0172037431c80930a6612c46fd8dfd031e2c3c05a871b184902d603c84b10a9e02bc36b8533040e086409080b51e223b1c0d2817881731b5c15d830104ed024e36b82bb0166012c00780af000e024a025c3230da6009c11e83a10ac6012c0168f0b022206ea05ac2070c4a3c42059c6d70576337c04340af990201e204cc2390131024e35a864f0dae1c6c2b088f110c2024a04ec14d03e5024e3558da9011e037c834408f8b8e18e40f6408781ba196c0ea406981820e4404e404b810e01a41f881170095009e01382351121023611980da80cb14a4032869f0d461a9425784ad022e078c5bd406d811a0e842b28d1f00da06f2039cbeb0a8e2fb2036c0f7114d006632e87350cc21d0c39d8175003201cc1b985770352075c1d3806c802f0fa42968194801f00040078017000a01c6532836112d9005e00083b5001f003c1c3832d002d0146589839113d9005e00781c1070e1b5c48282bb054e1954092400f801e005c00280b8802f21b4007c00f1646003c31f8017000e0144002832d0dea1c240db863f0d5217c43a8850b000e00940478f6b06c201c44b5408f8956202c21b85b302fd01e65e18b1680a318fc00b8007036e003c014835f12d60144038c17912cd014600b86d705760284021c1d50cbe0082014c93f0a3e2c5a007c093000a003c2ac801f85b2244a007c017000e18fc049832d0dea003c35485f10ea2007c330873b036e142c1ce83c7000a023c02183611b1e088c4b3895b12260f6409f8029062e06546074043936e246c03c8070803f0944095880a801f389c31f8017000e06dc0498331065a1c2437e80050002007c021800f00a102961ed84c4801f142c36b80cd0826003a028c017000e000435482690b6a014405d80ae8127052c00b8007012618fc0db850b004203941ec8655032a0372049c0170c7e389c00386a90be21d442588b9f004101c60b48163035501ae1138ab080af089c261822d07b21a3c4548064808f14740db403b8b8605c2018c1cf03a500be288828a80330e340af400b8d860612000c001002e004436b8bb705750006005800100320a62010c86f163900661f7800b8032002c00884b103aa238428e807111f2194c4b840198016004436b84b1161e238402389970022075435e80210aaa0064431400b802e004436b800b0c9a00bc28582bb07e6029c5ae898d0d4a06b409d88bb01e232ec207841d03d6095c13f402f80160f6400880210dae12c458781d50aaa1af401780470dba02f4426831d098e382c1938b14805f004436b8cdf0575002e005802f002212c428e81d5016a196c47c400b805e00441ec80210032002a017c011176a) (q (ReplayFast.packedGroup 6 0x6c014802b976e021a014c01b003f000c1da401b8052007400f870f0035009e1f780268053007c00e8c2f0cb62edc6144027809e289a012c4a50cca3e141ec8188803f00740018c22803b1b3c001801f03ba106437c88bf0006007c0ee898b0d9e08541f0850b03a63414109801d0c7a0094014401f9316341401384d50d9e0f84285801f042a00ac01280ca805b1bf437d81bb0272083a012c073004900ae1058542804b05ec357802512e62fd402b8c02804b1abc32e872b041a195401240279a0a000c15e81b5004e262c0018bfd07f20abc4ec86c3074643543578b18804f000c6828c210cb6307200fc6cf08321be445f401d805a28e200bc21106fd005635686af1435002602a8452800f1ab43578b2e8007016c3fb805b1ede001c004802700b6005400e8017003e0cb455e87090e0e0e1c1988003008a01245368475185a088c01a4003803a1b4c02d8015002e007c1968397018e000a00fc1370dea0cb200bc05b0fee016c7b7801d0056001c013800900b6027c2e38039003e2af411186d3065a0e5c06387090e0e0cc40818003008a01245fb8c2d02a610d423a801717cd007e494801f1385000e02d833100120cb41cb86f5000e009c55e86d30d6e318404a80f5119a026c1839055200e29b45eb8271000500ae02d832d003a1b4c02d86f5072e031c35b8331007600ac146401f950a00bc53d401580b63dbc00a401d804e001c00d4015800e00240138abd003e016402d86ab0b8e0cb41e383310fee0e1c37a80630daa0134040803d003a00e400a86610e7a0174032826d175607446164065840e313452c8a95050e3be202ec26714d900f6004805b004e0164003832d0fee018c36a804d0e121bd437e8707070e0cc401e80e7031501361e3832d06920c1c055403d8012007c01385c7000e202c3e68bc90b66281c02683d914da099c01e401f80b61fdc0138007013e007c02d8009065a0cc437a805d003a00545368abd044601fa02ec05b0662040c0138007013e0024032801514da2af43208223045a1a342da805c80cb009c003805b065a1bd404f801f0012171c40585b3007229b455e8223164a08b200fc02700b6001c00f8027000e018e04f86ab157a19044ba8c1b180a022c592851514a1016602d87f7004e0024003805900b63dbc031401d82260072031c009000e009c184806f040e022c781405d839a05bc644401f8cda0184299801e80b7009c00482ba80a3153c25186c30ae2016a006c45d001a0f6421783de804f1b3c31680511ede009a028c051001200a2028c6cf07c201442a780090a5e2974588835b015901460138f6f09aa1b3c00485c7024e00a410b805116221aac1f0898b0a162c4c25186c30ae224fc02b805b80b605740a88d95049d016e251859d1a3a20540a6852480af29440ae81fa80a301441ad80090d9e049c10980538caa25c2028c00900521b3c09385c7042e29744c58a5f123604247598d1100ee0e8c14f404792de0d6c58d4027804e1354367812700ce011a025c7f700420cc2023c00900520c241098047005a184c1768f24808f0b3c51c891b1486297432080ce805b3b0c54c402994c62c5c1ad896a804f1b3c004808500472fec196402181ce004e009885d11ba2242009c34b069201741074009800a001c00980211a0a349c0c68007002600846828c2d0fa234140044021800e00845184009847a3c2c011813b00120902011c00507f20e8c11e8f0b0252306c6938303180a012c5488bf68043092c0028013004204941c38c2b0cbe309c11e8e8d1e160fe437d81e70059008600980290042008c01383f907460da415080050492001c199893f06ca2c5c3d6839503ea13544c58b111a322c4a013c00502f5008e0098387004e08f47468f0b07f21bec0f380231a4a00b64c5820f0375008e1fc83a3047a3c2c0948e8d0df6134c2858387000a13544c5802311ae025c0448050804f009c1d1802d0067196c60a402d864e13544c5865b17e234445ff40278d9e262c14f4021800a116408a8861070e00cc1d19003008e196c0168e8d0df613544c5802100463fa408e80a30412009a023c00507120c9c5d084d51316003c6888b9c8067001408a83f902f6196c166402d800a2c6a014c013000a0852010c23d000a0084091827a804f009c0ae8180804f3a6c0a88ea4803f16042cf8f688027004c4c580130496004c68280050b8e1354472850b00e6009c0f4801e804f1aac047865d0e56009c4ea86550cae1ff460181c3181e1b0c2548d1b14a1009e58e802597e604240994023914200140dd802106521eba00fc6ab12ca25c44b3893f0b6e1b0c00f4013800e30b400987d0802f0e040524013802602cc0038023180a005c5fb8013185a3044002857509461aac7c38667161d008e0038a30802f004c0038017185a008c00387d0804707246be823d0042090200bc007000a301400986ab185a20c4608857509523e1c00b8b0e8037016c6144013800e004c614800700b5004e05086d3047a006c1a483a3000e004c61686330d56009200dc007003630b431986d3047a1aac3148f7306920e8c01140258c523dcc011cc051a02306a00dc3230da6009c2a2801b045200b4010843107d2068200dc23d0da6006c448402181ea2d2a00fc4a3097607ea00cc4a30d8e0712007cb0b1621001e0498007001e) (ReplayFast.packedGroup 5 0x262c5b6401b8012005c00980010a2a15c4361859d1026205418e875300622dac04e8d7080230024018801d002e004c0008b6916d6276c356810703ea004400d8b5c8023276c0a7801115410076325801b800216ec29f40178a8e00045b7401580022dca009c00112a1003e1258009801e0022008c6431cc1003e002800e800f1aac003400b8016003e000807a801707bc000816902ba003c82a804101da002c75b400f82a200042bd81ef0162038c0078421001608dc7678e5d1da63b54156825f08c214c46268a3903be296a007c00102a205a40ae8ed906de3ada005c52b028a050c05887d2801300040794003949604b452f4001801200043108002800300040018f6f00121b54002832d00161c1c37e88b503160132005c00100060044041898b0011000e0048001000a000c4c5800e801300040058ac70011002e001800100121b4c0028023001d002600087f7002600040058009000a2c340104009865a1c1c00283ef0011004e19880008017000400280030016003e0388c228017001435b86cf00960cc4009811311220cb410d86fd0dea096c35340018002002c68282ba8017006c005864d00020aec367800f1b4a0f8420d897c801f0004109865b0051002e000800303b9000600d80010602002c00a80a9001e2d744cb824504fe108420e88ba802b006c0008281001f000468280148003003c000801f001f006c005801716be262c00740178006308c4c5800b8016337c00d4001964e0002005c01b0016092c00b8b5f164e0004007c00f00fa038200bc00b0496005600181da801f0754614400b8036002c5af800f002a00040414015964e002a007c01b001619345af801707421b3c7468997164e1bec5ae83e10132029c26a841b084200b413f88cd0dd2160400a80b705fe0e8c24980c3055208c408e8103038e00cc007896711ae017a007cd110d8615c401f800f21a9002e00181db002e006c00184d511ca304c610826b0a1600ac00581ef092a2f7c036845c8017000c36b8c1317fa00bc610801d0015005e00d8037006a19340008997014e0f641f78a010242005c18188ed00c22fdc55980e8802f2d7434e86a10d4a02644cb83f30c9a1acc74688e50dfa1084048827b0332005c233837b020100de593803580060ed46098bfd044200dc015802f8a16145447289a68057000c5fe86c3182615c461082b3003b0e8c32d83f91839006e00e8003076a006c098801d00060ed436b802b0575007600e801b0eca0aea014c04714cd007600e80290c8a22f400d4029803a2edc00d87650105007600d80030496308a00dc01b003a0aea00dc01b005200bc3878042805f))) (q (ReplayFast.packedGroup 4 0xbe00e8972805b1064004401b92ce007c00d801c8057007c3284029805200744b44029800a007c5304023804600744b24023800a297400fc001004600441aa8053003d009e26985bb12fa3f7c20d8d4e8047002400883551cf225bc32f8970803b0024013878f0a5e004c00883510012009c09386cd1626163400e8715045e2c4403981730045009e00883511425007e4b9835516f10076285801106a2002435880130a2a2c4c1aa801b800a297a00bc52f0011005624a8013801e00045a68013001e2c5a009c00f12d60014008800f07ed0046007800116e2004c000801700220054355801b003e2a8428a86c30ae219040118b6b003a19b44ed814f025d00760008aa10c8214543558aff02b6089c37f8d370cc21ff40a8815d0e823c4c274401b803e00244af801b0012134c00985150d56005c0008b790c72008c2978b6a803700045bc865b16e9004600b80130002004400d80270fee2dac57f851b00422db42b886c3203e00ac18e81511aa5006e00e80110002006c35686af16d619b457f401d80022da200dc009002e004c000801b02a205a4014801d00022bfc00485710d8600ac0188b6a8057119480f40298002004c00d81690022005c7b7866d15422dac321802116da008e02880568043262c004401b8036007e0048001003b) (q (ReplayFast.packedGroup 3 0x2c01686f90006142c49f801b004625cc4b68571094618e40828913004a0e3c497800d005100960128028802b003c00f801700e6008400980030a16000400a801d0046006c4b6896307b62a4c6f4401f8066007c017c00100570074106802e804f00744b64015803a00bc00a8962801325dc004401f8f1e0022005c6cb001100160138008800739e40044001800200244c58003078e0eca001c037003e001448d801f000a000c015800f000a00d40058ecb0f26348c10340358056003c00f815502ca371c3be8edb006a00a2015c001000a0f1c015403795a60cc201ac0050aea15b453f403389a60022018c7150011) (ReplayFast.packedGroup 2 0x6001400080090055000e0108001003a003c00380030022000449f801f0a160c4c017800b12de16d401880730036008c00c83db0cf2191c4b1400b8002009a003c017003d000e000801d002a000400f8017000e003c03980210026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36411 : (runProg 6 (evenMask 217) (s36411,get4 s36411 0) p36411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h55 h63 h64 h69 h76 h82 h89 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36411 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,Z5005,Z799,Z799⟩,⟨(R Z1787 u36 36),(R (R (R Z5621 u32 32) u96 96) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2663 u116 116),Z6713,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z284,(R Z4021 u76 76),Z284,Z284⟩,⟨Z1023,Z5159,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5775 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u119 119),Z6988,(R (R (R Z2929 u104 104) u116 116) u119 119),(R (R (R Z2929 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4659 u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1221,Z5318,Z1221,Z1221⟩,⟨Z2237,Z5996,Z2237,Z2237⟩,⟨(R u126 Z3205 126),(R Z7432 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,(R Z4862 u76 76),Z625,Z625⟩,⟨Z1497,Z5457,Z1497,Z1497⟩,⟨(R (R Z2448 u109 109) u127 127),Z6308,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z5036,Z875,Z875⟩,⟨(R u100 Z1859 100),(R (R Z5640 u32 32) u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u55 Z2722 55),(R Z6795 u82 82),(R u55 Z2722 55),(R u55 Z2722 55)⟩⟩,⟨⟨(R u7 Z308 7),Z4219,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,(R (R Z5209 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2083,Z5799,Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R Z7077 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4762 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1288,(R (R Z5350 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2269,Z6068,Z2269,Z2269⟩,⟨Z3320,(R Z7516 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z660,(R Z4887 u76 76),Z660,Z660⟩,⟨(R u126 Z1546 126),(R (R Z5514 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2481,(R Z6392 u82 82),Z2481,Z2481⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z964,Z5071,Z964,Z964⟩,⟨Z1898,(R Z5725 u109 109),Z1898,Z1898⟩,⟨(R u62 Z2790 62),Z6885,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u82 82),(R Z5260 u109 109),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z2159,(R (R Z5832 u109 109) u117 117),Z2159,Z2159⟩,⟨(R u57 Z3022 57),(R Z7163 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4789 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1359,(R Z5391 u109 109),Z1359,Z1359⟩,⟨(R Z2320 u61 61),Z6148,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3382,Z7652,Z3382,Z3382⟩⟩,⟨⟨Z704,Z4915,Z704,Z704⟩,⟨(R u1 Z1666 1),(R Z5564 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6476 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3606⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3877,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z982,(R (R (R Z5119 u32 32) u96 96) u109 109),Z982,Z982⟩,⟨Z1937,Z5750,Z1937,Z1937⟩,⟨(R u55 Z2837 55),Z6920,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨(R u71 Z365 71),Z4543,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R (R Z5288 u109 109) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R Z5864 u117 117),Z2204,Z2204⟩,⟨(R (R Z3119 u92 92) u116 116),Z7287,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z561,(R Z4824 u76 76),Z561,Z561⟩,⟨(R u28 Z1414 28),(R Z5413 u117 117),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u126 Z2391 126),(R Z6228 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7837,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),Z4959,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),(R (R Z5603 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2610 u82 82) u116 116),Z6592,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z5013 u109 109),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1791,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1791,Z1791⟩,⟨Z2668,Z6731,Z2668,Z2668⟩⟩,⟨⟨Z291,Z4055,Z291,Z291⟩,⟨Z1044,(R (R Z5168 u109 109) u117 117),Z1044,Z1044⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5781,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u57 Z2940 57),(R Z7007 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,(R Z4711 u117 117),Z456,Z456⟩,⟨(R Z1230 u96 96),(R Z5332 u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2241,(R Z6024 u116 116),Z2241,Z2241⟩,⟨(R u126 Z3209 126),(R Z7459 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4866 u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u62 Z1507 62),Z5476,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2452 u127 127),Z6324,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,(R Z5043 u117 117),Z887,Z887⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5645 u32 32) u96 96),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u55 Z2732 55),(R Z6816 u116 116),(R u55 Z2732 55),(R u55 Z2732 55)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4239 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1080,Z5232,Z1080,Z1080⟩,⟨(R u57 Z2095 57),(R Z5812 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7088 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z493,(R Z4766 u76 76),Z493,Z493⟩,⟨(R u28 Z1302 28),(R Z5369 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2274,(R Z6084 u104 104),Z2274,Z2274⟩,⟨Z3351,(R Z7533 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z677,(R (R Z4894 u76 76) u117 117),Z677,Z677⟩,⟨(R u63 Z1569 63),(R (R Z5518 u32 32) u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2501 u104 104),Z6416,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,(R Z5084 u117 117),Z970,Z970⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z5732,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2813 126),Z6889,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4451 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5264 u117 117),Z1129,Z1129⟩,⟨Z2166,Z5841,Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z7184,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z547,(R Z4794 u76 76),Z547,Z547⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5395 u109 109),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u62 Z2354 62),Z6176,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z7675,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),(R Z4933 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1678 1),Z5574,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2564,Z6500,Z2564,Z2564⟩,Z3613⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3881,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z986,(R (R (R Z5123 u32 32) u96 96) u117 117),Z986,Z986⟩,⟨Z1957,Z5758,Z1957,Z1957⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6942,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨Z387,Z4579,Z387,Z387⟩,⟨(R u71 Z1172 71),(R Z5294 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,Z5890,Z2212,Z2212⟩,⟨(R u62 Z3192 62),Z7326,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u28 Z565 28),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1447,(R (R Z5432 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2402,Z6248,Z2402,Z2402⟩,⟨Z3451,(R Z7849 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4980 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1749 100),(R (R Z5608 u32 32) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2616,(R Z6636 u104 104),Z2616,Z2616⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z5017 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1797 100),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2677,Z6755,Z2677,Z2677⟩⟩,⟨⟨(R Z295 u69 69),Z4171,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1051,Z5184,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z5790 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z7031,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,(R Z4737 u76 76),Z473,Z473⟩,⟨(R Z1234 u96 96),(R (R Z5342 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2246,Z6036,Z2246,Z2246⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z7484 u116 116),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z4871 u76 76),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u62 Z1519 62),(R Z5490 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2461,Z6340,Z2461,Z2461⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,(R Z5051 u117 117),Z942,Z942⟩,⟨Z1876,(R Z5709 u109 109),Z1876,Z1876⟩,⟨(R u62 Z2774 62),Z6833,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4262 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1100,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1100,Z1100⟩,⟨(R u121 Z2123 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7101,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z515,(R Z4773 u76 76),Z515,Z515⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z5377,(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨(R u100 Z2285 100),Z6112,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3357,(R Z7543 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z683,(R Z4901 u76 76),Z683,Z683⟩,⟨(R Z1600 u96 96),(R Z5547 u117 117),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2506 u104 104),(R Z6432 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,(R Z5107 u109 109),Z974,Z974⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨(R Z2821 u117 117),Z6894,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4459 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),Z5272,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2185,(R Z5847 u117 117),Z2185,Z2185⟩,⟨(R u121 Z3058 121),(R Z7211 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z552 28),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1397 28),Z5400,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2362 62),Z6192,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3415,(R Z7723 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R Z4944 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5581 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6520,Z2576,Z2576⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z990 28),Z5139,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1973 u104 104),(R (R Z5764 u109 109) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u55 Z2885 55),(R Z6956 u82 82),(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u1 Z401 1),Z4603,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1204 u32 32),Z5300,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2222,Z5918,Z2222,Z2222⟩,⟨(R u126 Z3197 126),Z7384,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z605,(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),Z605,Z605⟩,⟨(R Z1469 u61 61),(R (R Z5436 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2407 63),Z6268,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3469⟩,⟨⟨Z759,(R (R Z4984 u32 32) u96 96),Z759,Z759⟩,⟨(R u100 Z1753 100),(R (R Z5612 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u55 Z2630 55),Z6661,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5030 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R Z5635 u32 32) u96 96),Z1817,Z1817⟩,⟨(R Z2689 u36 36),Z6784,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4202 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5195 u32 32) u96 96),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2053 u36 36),(R Z5794 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2951 121),Z7049,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z485,(R (R Z4747 u76 76) u117 117),Z485,Z485⟩,⟨(R u57 Z1245 57),(R (R Z5346 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2254,(R Z6048 u82 82),Z2254,Z2254⟩,⟨(R u126 Z3304 126),(R Z7504 u82 82),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z655,(R Z4883 u76 76),Z655,Z655⟩,⟨(R u126 Z1535 126),(R (R Z5510 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2472,(R Z6368 u82 82),Z2472,Z2472⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,(R (R Z5060 u32 32) u96 96),Z948,Z948⟩,⟨Z1893,(R Z5713 u117 117),Z1893,Z1893⟩,⟨(R u62 Z2783 62),(R Z6874 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4427 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1106,(R (R (R Z5243 u32 32) u96 96) u117 117),Z1106,Z1106⟩,⟨Z2138,(R Z5826 u109 109),Z2138,Z2138⟩,⟨Z3018,Z7148,Z3018,Z3018⟩⟩,⟨⟨Z531,(R Z4781 u76 76),Z531,Z531⟩,⟨(R u28 Z1347 28),(R Z5382 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2313,Z6128,Z2313,Z2313⟩,⟨Z3375,(R Z7561 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z700,Z4910,Z700,Z700⟩,⟨(R (R Z1604 u96 96) u127 127),Z5557,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2518 57),Z6452,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z978 28),Z5113,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1931,(R Z5743 u117 117),Z1931,Z1931⟩,⟨(R u55 Z2829 55),Z6898,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u7 Z344 7),Z4526,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5280,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨(R u28 Z3080 28),Z7261,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4811 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1404 28),Z5406,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2368 62),Z6212,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3428,(R (R Z7789 u104 104) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),(R Z4948 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R (R Z5599 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2585,Z6576,Z2585,Z2585⟩,Z3651⟩⟩,⟨⟨⟨Z267,(R Z3990 u76 76),Z267,Z267⟩,⟨(R (R Z1019 u82 82) u116 116),Z5151,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,⟨(R u7 Z1981 7),(R Z5770 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u119 119),Z6976,(R (R (R Z2925 u104 104) u116 116) u119 119),(R (R (R Z2925 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4639 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1209,(R Z5307 u117 117),Z1209,Z1209⟩,⟨Z2230,Z5968,Z2230,Z2230⟩,⟨(R u126 Z3201 126),(R Z7399 u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z618,(R (R Z4855 u76 76) u117 117),Z618,Z618⟩,⟨Z1475,(R (R Z5440 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u63 Z2417 63),(R Z6288 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3473⟩,⟨⟨(R Z779 u32 32),(R (R Z4988 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1757,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1757,Z1757⟩,⟨Z2659,(R (R Z6684 u104 104) u116 116),Z2659,Z2659⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z5006,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1788 u36 36),(R (R Z5622 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z6717 u82 82),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨Z288,(R Z4023 u76 76),Z288,Z288⟩,⟨Z1025,(R Z5161 u117 117),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z5776,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6990 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z440,Z4667,Z440,Z440⟩,⟨Z1224,Z5325,Z1224,Z1224⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨(R u126 Z3206 126),(R Z7442 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z628,(R Z4863 u76 76),Z628,Z628⟩,⟨(R Z1498 u89 89),(R Z5465 u109 109),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2449 u109 109),Z6313,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,(R Z5038 u117 117),Z877,Z877⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5641 u32 32) u96 96),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u55 Z2723 55),(R Z6800 u82 82),(R u55 Z2723 55),(R u55 Z2723 55)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4223 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,Z5219,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z7078,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4763 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1291 28),(R Z5365 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2270 100),Z6072,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3322,(R Z7518 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z663,(R (R Z4890 u76 76) u117 117),Z663,Z663⟩,⟨Z1553,(R (R Z5515 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2486,(R (R Z6396 u82 82) u116 116),Z2486,Z2486⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z966,(R (R Z5075 u32 32) u96 96),Z966,Z966⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5726 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u62 Z2792 62),Z6886,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1126,Z5261,Z1126,Z1126⟩,⟨Z2160,(R (R Z5833 u109 109) u117 117),Z2160,Z2160⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7164 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4790 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1384,(R Z5392 u109 109),Z1384,Z1384⟩,⟨(R Z2321 u61 61),(R Z6152 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3384,Z7657,Z3384,Z3384⟩⟩,⟨⟨Z705,Z4919,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5568 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6480,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3878,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z983,(R (R Z5120 u32 32) u96 96),Z983,Z983⟩,⟨Z1948,Z5754,Z1948,Z1948⟩,⟨(R u55 Z2838 55),Z6926,(R u55 Z2838 55),(R u55 Z2838 55)⟩⟩,⟨⟨(R u71 Z366 71),Z4554,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5289 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z5866,Z2207,Z2207⟩,⟨(R (R Z3121 u92 92) u116 116),Z7303,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u28 Z562 28),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R u28 Z1415 28) u32 32),Z5415,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u126 Z2393 126),Z6236,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,(R Z7838 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4966 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1740 100),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2611 u82 82),(R Z6596 u116 116),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5014,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1793 100),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2670,Z6733,Z2670,Z2670⟩⟩,⟨⟨Z292,Z4123,Z292,Z292⟩,⟨Z1046,(R Z5169 u109 109),Z1046,Z1046⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5783 u117 117),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u57 Z2941 57),(R Z7022 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,(R Z4714 u117 117),Z459,Z459⟩,⟨Z1231,Z5334,Z1231,Z1231⟩,⟨Z2242,Z6029,Z2242,Z2242⟩,⟨(R u126 Z3210 126),(R Z7463 u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z4868 u76 76) u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u62 Z1509 62),Z5479,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6328,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5044,Z917,Z917⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R Z5647 u32 32) u96 96) u117 117),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u55 Z2735 55),Z6818,(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨(R u7 Z316 7),Z4243,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R (R Z5236 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z5814,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7089 u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z500,(R Z4769 u76 76),Z500,Z500⟩,⟨Z1313,Z5370,Z1313,Z1313⟩,⟨(R u100 Z2276 100),Z6092,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3352,(R (R Z7537 u82 82) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z678,(R Z4896 u76 76),Z678,Z678⟩,⟨(R Z1574 u32 32),(R (R Z5519 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2502 u104 104),Z6420,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3581⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3858,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z971,(R (R Z5089 u32 32) u96 96),Z971,Z971⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5733,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2815 126),Z6890,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5265,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z5843 u117 117),Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z7193,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z548,(R (R Z4795 u76 76) u117 117),Z548,Z548⟩,⟨(R (R Z1390 u89 89) u92 92),Z5397,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u62 Z2356 62),(R Z6180 u82 82),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,(R Z7676 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4934,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5575,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2567,Z6508,Z2567,Z2567⟩,Z3620⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3882,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z987 28),(R (R Z5124 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1959,Z5759,Z1959,Z1959⟩,⟨(R u55 Z2848 55),(R Z6947 u82 82),(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4590 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5295,Z1182,Z1182⟩,⟨Z2217,(R Z5898 u82 82),Z2217,Z2217⟩,⟨(R u62 Z3193 62),Z7337,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1455,(R (R Z5433 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2403,Z6252,Z2403,Z2403⟩,Z3454⟩,⟨⟨(R u71 Z751 71),(R (R Z4981 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1750 100),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u55 Z2619 55),Z6644,(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z5018,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1799 100),(R (R Z5632 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2679,Z6760,Z2679,Z2679⟩⟩,⟨⟨(R Z296 u69 69),Z4177,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1054,(R Z5187 u117 117),Z1054,Z1054⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z5791 u109 109),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7032 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z476,(R (R (R Z4738 u32 32) u76 76) u96 96),Z476,Z476⟩,⟨(R u57 Z1239 57),(R (R Z5343 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6040,Z2248,Z2248⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7495 u82 82),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,(R Z4873 u76 76),Z652,Z652⟩,⟨(R u62 Z1520 62),Z5497,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2463,(R Z6352 u82 82),Z2463,Z2463⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z5052 u117 117),Z943,Z943⟩,⟨Z1879,Z5710,Z1879,Z1879⟩,⟨(R u62 Z2777 62),Z6835,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4263 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1101,(R (R Z5240 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u121 Z2125 121),(R Z5821 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7112,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z517,(R Z4774 u76 76),Z517,Z517⟩,⟨Z1341,(R Z5378 u117 117),Z1341,Z1341⟩,⟨(R Z2291 u76 76),(R Z6116 u82 82),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3359,(R Z7553 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z689,Z4904,Z689,Z689⟩,⟨(R (R Z1601 u96 96) u127 127),Z5549,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2507,Z6436,Z2507,Z2507⟩,Z3586⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),Z5110,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1926,(R Z5739 u117 117),Z1926,Z1926⟩,⟨(R u55 Z2826 55),Z6895,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4461 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5273 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,(R Z5848 u117 117),Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z7239,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,(R Z4803 u76 76),Z553,Z553⟩,⟨(R u28 Z1398 28),Z5401,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2364 62),Z6200,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3422,(R Z7728 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),Z4945,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5582 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,Z6524,Z2579,Z2579⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1002,Z5141,Z1002,Z1002⟩,⟨(R Z1974 u104 104),(R Z5766 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u55 Z2888 55),(R (R Z6957 u82 82) u116 116),(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4607 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1205,Z5301,Z1205,Z1205⟩,⟨Z2223,Z5930,Z2223,Z2223⟩,⟨(R u126 Z3198 126),(R Z7388 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z606,(R (R (R Z4835 u32 32) u76 76) u96 96),Z606,Z606⟩,⟨(R Z1470 u61 61),(R (R Z5437 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2411 63),Z6272,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3470⟩,⟨⟨Z769,(R (R Z4985 u32 32) u96 96),Z769,Z769⟩,⟨(R u100 Z1754 100),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u55 Z2632 55),Z6664,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z5032 u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1846 100),(R (R Z5636 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2691 u36 36),Z6790,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4203 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5197,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2054,Z5796,Z2054,Z2054⟩,⟨(R u121 Z2954 121),Z7050,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z486,(R (R (R Z4755 u32 32) u76 76) u96 96),Z486,Z486⟩,⟨(R u57 Z1248 57),(R (R Z5347 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,Z6052,Z2255,Z2255⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7506 u82 82),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z656,(R Z4884 u76 76),Z656,Z656⟩,⟨(R u126 Z1536 126),(R (R Z5511 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2475 u64 64),(R Z6376 u82 82),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z950,Z5067,Z950,Z950⟩,⟨Z1894,Z5714,Z1894,Z1894⟩,⟨(R u62 Z2786 62),Z6878,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4430 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1112,(R (R Z5244 u32 32) u96 96),Z1112,Z1112⟩,⟨Z2145,(R (R Z5828 u109 109) u117 117),Z2145,Z2145⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7154,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z535,(R Z4782 u76 76),Z535,Z535⟩,⟨(R u28 Z1349 28),Z5383,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2316 u61 61),Z6136,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3376,Z7582,Z3376,Z3376⟩⟩,⟨⟨Z701,Z4911,Z701,Z701⟩,⟨(R Z1605 u127 127),(R Z5561 u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2535 121),Z6460,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z979 28),(R (R Z5116 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1934,Z5745,Z1934,Z1934⟩,⟨(R u63 (R u55 Z2830 55) 63),(R Z6899 u116 116),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4531,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5283,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2194,(R Z5857 u117 117),Z2194,Z2194⟩,⟨(R u28 Z3091 28),Z7262,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z557,(R (R (R Z4813 u32 32) u76 76) u96 96),Z557,Z557⟩,⟨(R u28 Z1408 28),(R Z5408 u117 117),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u126 Z2386 126),(R Z6216 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,(R Z7809 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4953 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1729,Z1729⟩,⟨Z2586,Z6580,Z2586,Z2586⟩,Z3663⟩⟩,⟨⟨⟨Z268,(R (R (R Z3997 u32 32) u76 76) u96 96),Z268,Z268⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z5155,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z5771,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2926 u116 116) u119 119),(R Z6977 u104 104),(R (R Z2926 u116 116) u119 119),(R (R Z2926 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z424 65),Z4651,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5308 u117 117),Z1212,Z1212⟩,⟨Z2232,Z5972,Z2232,Z2232⟩,⟨(R u126 Z3202 126),(R Z7405 u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z620,(R Z4856 u76 76),Z620,Z620⟩,⟨Z1487,(R (R Z5441 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u63 Z2418 63),(R Z6296 u82 82),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3475⟩,⟨⟨Z780,(R (R Z4989 u32 32) u96 96),Z780,Z780⟩,⟨Z1763,(R (R Z5618 u32 32) u96 96),Z1763,Z1763⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z6694 u116 116),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R Z5008 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1789 u36 36),(R (R Z5623 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2665 u119 119),Z6719,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z289,(R Z4030 u76 76),Z289,Z289⟩,⟨Z1027,Z5163,Z1027,Z1027⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5777,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u57 Z2933 57),Z7001,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z452,(R Z4679 u117 117),Z452,Z452⟩,⟨Z1227,(R (R Z5327 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2239,(R Z6012 u104 104),Z2239,Z2239⟩,⟨(R u126 Z3207 126),(R Z7456 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z631,(R (R Z4864 u76 76) u117 117),Z631,Z631⟩,⟨(R Z1499 u89 89),Z5466,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6316,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z879,Z5040,Z879,Z879⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2726,(R (R Z6804 u82 82) u116 116),Z2726,Z2726⟩⟩,⟨⟨(R u7 Z310 7),Z4227,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1078,(R (R Z5222 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u57 Z2089 57),Z5808,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z7079,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z491,(R (R Z4764 u76 76) u117 117),Z491,Z491⟩,⟨(R u28 Z1299 28),Z5366,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2271,Z6076,Z2271,Z2271⟩,⟨Z3326,(R (R Z7520 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z664,(R Z4891 u76 76),Z664,Z664⟩,⟨(R u63 Z1566 63),(R (R Z5516 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2487,Z6404,Z2487,Z2487⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z968,(R Z5080 u109 109),Z968,Z968⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z5728 u109 109) u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 Z2809 126),(R Z6887 u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,(R (R Z4443 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1127 u82 82),Z5262,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2161,(R Z5839 u117 117),Z2161,Z2161⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7167,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4792 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1387,(R (R Z5393 u109 109) u117 117),Z1387,Z1387⟩,⟨Z2348,Z6160,Z2348,Z2348⟩,⟨Z3385,(R Z7658 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4924 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5570,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2556 u117 117),Z6484,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3610⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3879,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u28 Z984 28),(R (R Z5121 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1949,Z5756,Z1949,Z1949⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6928,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4562,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5290 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2209,(R Z5869 u117 117),Z2209,Z2209⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7314 u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u28 Z563 28),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5418 u32 32) u96 96),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u126 Z2394 126),(R Z6240 u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,(R Z7843 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),Z4969,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1741 100),(R (R Z5605 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2612 u82 82) u116 116),Z6604,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,Z5015,Z811,Z811⟩,⟨(R u100 Z1794 100),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2671,Z6744,Z2671,Z2671⟩⟩,⟨⟨Z293,(R (R Z4138 u32 32) u96 96),Z293,Z293⟩,⟨Z1047,Z5172,Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R Z5784 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z7025 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z461,(R Z4715 u117 117),Z461,Z461⟩,⟨(R Z1232 u96 96),(R Z5336 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2243,Z6030,Z2243,Z2243⟩,⟨(R u63 (R u55 Z3228 55) 63),Z7464,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z4869 u76 76),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u62 Z1510 62),(R Z5481 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2454,(R Z6332 u104 104),Z2454,Z2454⟩,Z3519⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3800,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z938,(R Z5047 u117 117),Z938,Z938⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R Z5648 u32 32) u96 96) u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2744 u61 61),Z6823,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4247,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R (R Z5237 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u121 Z2117 121),(R Z5817 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7090 u82 82) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z503,(R Z4770 u76 76),Z503,Z503⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z5371,(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨(R u100 Z2279 100),Z6104,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3353,(R Z7539 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z679,(R (R Z4898 u76 76) u117 117),Z679,Z679⟩,⟨Z1590,Z5537,Z1590,Z1590⟩,⟨(R Z2504 u104 104),Z6424,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5102 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5734 u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6892,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5266,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z5844,Z2177,Z2177⟩,⟨(R u121 Z3047 121),Z7199,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4796 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1391 u89 89) u92 92),Z5398,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u62 Z2358 62),Z6184,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3412,(R Z7683 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4939 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5577 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2572,Z6512,Z2572,Z2572⟩,Z3632⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3883,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z988 28),(R (R Z5125 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1971 u104 104),(R Z5761 u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2878,(R Z6953 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),Z4594,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,Z5296,Z1195,Z1195⟩,⟨Z2219,Z5902,Z2219,Z2219⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7349,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,(R (R (R Z4832 u32 32) u76 76) u96 96),Z599,Z599⟩,⟨Z1461,(R (R Z5434 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u63 Z2404 63),Z6260,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3456⟩,⟨⟨Z754,(R (R Z4982 u32 32) u96 96),Z754,Z754⟩,⟨(R u100 Z1751 100),(R (R Z5610 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u55 Z2620 55),(R Z6656 u104 104),(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),Z5019,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1805,(R (R Z5633 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2681,Z6761,Z2681,Z2681⟩⟩,⟨⟨(R Z297 u69 69),Z4179,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1060,(R Z5188 u117 117),Z1060,Z1060⟩,⟨Z2044,(R (R Z5792 u109 109) u117 117),Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z7038,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z483,(R Z4745 u76 76),Z483,Z483⟩,⟨(R u57 Z1242 57),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,Z6041,Z2249,Z2249⟩,⟨(R u126 Z3301 126),(R Z7497 u82 82),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z653,(R Z4874 u76 76),Z653,Z653⟩,⟨(R Z1521 u32 32),(R Z5504 u117 117),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2465,(R Z6356 u82 82),Z2465,Z2465⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z945,Z5054,Z945,Z945⟩,⟨Z1885,Z5711,Z1885,Z1885⟩,⟨(R u62 Z2780 62),Z6852,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4318 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1102,(R (R Z5241 u32 32) u96 96),Z1102,Z1102⟩,⟨(R Z2131 u109 109),(R (R Z5824 u109 109) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7124,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z518,(R (R Z4776 u76 76) u109 109),Z518,Z518⟩,⟨(R u28 Z1344 28),Z5379,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2304,Z6120,Z2304,Z2304⟩,⟨Z3372,(R (R Z7557 u82 82) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z692,Z4907,Z692,Z692⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5551 u109 109),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6440,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R Z5111 u117 117),Z976,Z976⟩,⟨Z1927,Z5740,Z1927,Z1927⟩,⟨(R u63 (R u55 Z2827 55) 63),(R Z6896 u104 104),(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4462 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5274,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z5850,Z2187,Z2187⟩,⟨(R u121 Z3060 121),Z7257,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4806 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1402 28),(R Z5404 u117 117),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2365 62),Z6204,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R Z7774 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z4946,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5584,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,(R Z6528 u116 116),Z2581,Z2581⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3979 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1017 u82 82) u92 92),Z5148,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R Z1976 u104 104),Z5768,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2890,Z6965,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z415 65),(R Z4622 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u32 32),(R Z5303 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2224,Z5942,Z2224,Z2224⟩,⟨(R u126 Z3199 126),Z7392,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z609,(R (R (R Z4836 u32 32) u76 76) u96 96),Z609,Z609⟩,⟨(R Z1471 u61 61),(R (R Z5438 u32 32) u96 96),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2413 63),(R Z6276 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3471⟩,⟨⟨Z771,(R (R Z4986 u32 32) u96 96),Z771,Z771⟩,⟨Z1755,(R (R Z5614 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2637,(R Z6668 u116 116),Z2637,Z2637⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5033 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1848 100),(R (R Z5638 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2692 u36 36),(R Z6793 u82 82),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z305 7),Z4211,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5204 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2055 u36 36),Z5797,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2955 121),Z7064,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4758 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1254 57),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2258,Z6056,Z2258,Z2258⟩,⟨Z3318,(R Z7508 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z657,(R (R Z4885 u76 76) u117 117),Z657,Z657⟩,⟨(R u126 Z1544 126),(R (R Z5512 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2477 u64 64),(R Z6380 u82 82),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z952,(R Z5069 u117 117),Z952,Z952⟩,⟨Z1895,Z5715,Z1895,Z1895⟩,⟨(R u62 Z2787 62),(R Z6879 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4431 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u82 82),(R (R Z5245 u32 32) u96 96),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z2151,(R Z5829 u109 109),Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R Z7158 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z538,(R Z4785 u76 76),Z538,Z538⟩,⟨Z1352,Z5388,Z1352,Z1352⟩,⟨(R Z2318 u61 61),Z6140,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3378,Z7599,Z3378,Z3378⟩⟩,⟨⟨Z702,Z4912,Z702,Z702⟩,⟨Z1659,(R (R Z5562 u109 109) u117 117),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6468,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3596⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z980,(R (R Z5117 u32 32) u96 96),Z980,Z980⟩,⟨Z1935,(R Z5747 u117 117),Z1935,Z1935⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6908,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4539 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5286 u109 109),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2196,(R Z5858 u117 117),Z2196,Z2196⟩,⟨(R Z3092 u64 64),(R Z7263 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4816 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1409 28),Z5410,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2388 126),Z6220,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z7812,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z739 71),Z4955,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R (R Z5601 u32 32) u96 96),Z1732,Z1732⟩,⟨(R Z2607 u116 116),(R Z6584 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3665⟩⟩,⟨⟨⟨Z269,(R (R (R Z3998 u32 32) u76 76) u96 96),Z269,Z269⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5157 u109 109),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z5772,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2927 u104 104) u116 116) u119 119),Z6979,(R (R (R Z2927 u104 104) u116 116) u119 119),(R (R (R Z2927 u104 104) u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z428 65),Z4654,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1215,Z5310,Z1215,Z1215⟩,⟨Z2233,Z5984,Z2233,Z2233⟩,⟨(R u126 Z3203 126),Z7417,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z621,(R Z4859 u76 76),Z621,Z621⟩,⟨(R Z1495 u89 89),Z5454,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2432,Z6300,Z2432,Z2432⟩,Z3491⟩,⟨⟨(R Z783 u32 32),Z5002,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,(R (R Z5619 u32 32) u96 96),Z1765,Z1765⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z6696 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z5010,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1790 u36 36),(R (R (R Z5625 u32 32) u96 96) u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2667,Z6720,Z2667,Z2667⟩⟩,⟨⟨Z290,(R (R Z4035 u76 76) u117 117),Z290,Z290⟩,⟨Z1032,(R Z5167 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5779 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z7005,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,Z4683,Z453,Z453⟩,⟨(R Z1229 u96 96),Z5330,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2240,Z6016,Z2240,Z2240⟩,⟨(R u126 Z3208 126),Z7458,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z637,(R Z4865 u76 76),Z637,Z637⟩,⟨Z1500,(R Z5469 u117 117),Z1500,Z1500⟩,⟨(R (R Z2451 u109 109) u127 127),Z6320,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5042,Z882,Z882⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5644 u32 32) u96 96),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2729,Z6812,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z314 7),Z4231,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R Z5231 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2093 57),Z5809,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R Z2964 u89 89) 121),(R Z7087 u82 82),(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4765 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1300 28),Z5367,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2273 100),Z6080,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3328,(R Z7531 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z675,(R Z4892 u76 76),Z675,Z675⟩,⟨(R u63 Z1568 63),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2490,Z6408,Z2490,Z2490⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z5082,Z969,Z969⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5730 u109 109),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 Z2812 126),Z6888,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4447 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u82 82),Z5263,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z2162,Z5840,Z2162,Z2162⟩,⟨(R u57 Z3032 57),(R Z7168 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z545,(R Z4793 u76 76),Z545,Z545⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5394 u109 109),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u62 Z2351 62),Z6172,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R Z7673 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1677 1),(R Z5573 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2560,(R Z6488 u116 116),Z2560,Z2560⟩,Z3611⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3880,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z985 28),(R (R Z5122 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1955,(R Z5757 u117 117),Z1955,Z1955⟩,⟨(R u63 (R u55 Z2840 55) 63),Z6934,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4575 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1169 71),Z5292,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,Z5886,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7316 u82 82),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z564,(R (R (R Z4829 u32 32) u76 76) u96 96),Z564,Z564⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5427 u117 117),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2401,Z6244,Z2401,Z2401⟩,⟨Z3449,(R (R Z7844 u104 104) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z748 71),(R Z4975 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R (R Z5606 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2613,Z6632,Z2613,Z2613⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z5016,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1796 100),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2675,Z6749,Z2675,Z2675⟩⟩,⟨⟨(R Z294 u69 69),Z4167,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1049,(R Z5183 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5786,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z7027 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z472,(R Z4734 u76 76),Z472,Z472⟩,⟨(R Z1233 u96 96),(R (R Z5341 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2245,Z6032,Z2245,Z2245⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7465,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z4870 u76 76),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u62 Z1518 62),(R (R Z5484 u109 109) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2459,Z6336,Z2459,Z2459⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,Z5048,Z940,Z940⟩,⟨Z1871,(R (R Z5650 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2772,Z6830,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4261 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1098,(R (R Z5238 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u121 Z2119 121),(R Z5818 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7092 u82 82),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z514,(R (R (R Z4771 u32 32) u76 76) u96 96),Z514,Z514⟩,⟨(R (R Z1337 u89 89) u92 92),Z5376,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨(R u100 Z2282 100),Z6108,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3355,(R (R Z7541 u82 82) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z680,(R (R Z4899 u76 76) u117 117),Z680,Z680⟩,⟨Z1591,(R Z5538 u117 117),Z1591,Z1591⟩,⟨(R Z2505 u104 104),Z6428,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z5106,Z973,Z973⟩,⟨Z1924,Z5735,Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6893,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4457 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5270,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z5845,Z2183,Z2183⟩,⟨(R u121 Z3048 121),(R Z7206 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z551,(R Z4799 u76 76),Z551,Z551⟩,⟨(R Z1393 u89 89),(R Z5399 u117 117),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2360 62),Z6188,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,Z7719,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4942,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5578,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2573,(R Z6516 u104 104),Z2573,Z2573⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z989,Z5138,Z989,Z989⟩,⟨(R Z1972 u104 104),(R Z5762 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u55 Z2884 55),(R Z6955 u82 82),(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨(R u1 Z398 1),Z4595,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R Z5299 u117 117),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,Z5910,Z2220,Z2220⟩,⟨(R u126 Z3195 126),Z7366,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z602,(R (R (R Z4833 u32 32) u76 76) u96 96),Z602,Z602⟩,⟨Z1464,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1464,Z1464⟩,⟨Z2405,Z6264,Z2405,Z2405⟩,Z3458⟩,⟨⟨Z758,(R (R (R Z4983 u32 32) u96 96) u109 109),Z758,Z758⟩,⟨(R u100 Z1752 100),(R (R Z5611 u32 32) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2623,Z6660,Z2623,Z2623⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z830 1),Z5027,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1808,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1808,Z1808⟩,⟨Z2684,Z6775,Z2684,Z2684⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4201 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1070 u69 69),Z5190,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2052 u36 36),(R Z5793 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2950 121),Z7044,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z484,(R Z4746 u76 76),Z484,Z484⟩,⟨(R u57 Z1244 57),(R (R Z5345 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2252,Z6044,Z2252,Z2252⟩,⟨(R u126 Z3302 126),(R (R Z7499 u82 82) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z654,(R (R Z4876 u76 76) u109 109),Z654,Z654⟩,⟨(R u126 Z1533 126),Z5506,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2469,(R Z6360 u82 82),Z2469,Z2469⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z947,Z5059,Z947,Z947⟩,⟨Z1888,Z5712,Z1888,Z1888⟩,⟨(R u62 Z2781 62),Z6870,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4359,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R (R Z5242 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2136,(R Z5825 u109 109),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7141,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z519,(R Z4777 u76 76),Z519,Z519⟩,⟨(R u28 Z1346 28),Z5380,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2310,Z6124,Z2310,Z2310⟩,⟨Z3373,(R (R Z7558 u82 82) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z699,(R (R Z4908 u32 32) u96 96),Z699,Z699⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5555 u117 117),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6444 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z5112,Z977,Z977⟩,⟨Z1928,Z5741,Z1928,Z1928⟩,⟨(R u55 Z2828 55),Z6897,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨(R u7 Z343 7),Z4514,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),Z5275,(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2188,Z5854,Z2188,Z2188⟩,⟨Z3071,(R Z7260 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z555,(R (R Z4809 u76 76) u117 117),Z555,Z555⟩,⟨(R u28 Z1403 28),Z5405,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2367 62),Z6208,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3427,(R Z7787 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z4947,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R (R Z5598 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z6572,Z2582,Z2582⟩,Z3649⟩⟩,⟨⟨⟨Z247,(R Z3983 u76 76),Z247,Z247⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z5150,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨Z1977,Z5769,Z1977,Z1977⟩,⟨Z2897,Z6974,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4635 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),Z5305,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2226,Z5964,Z2226,Z2226⟩,⟨(R u126 Z3200 126),(R Z7393 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z615,(R (R Z4851 u76 76) u109 109),Z615,Z615⟩,⟨(R Z1472 u61 61),(R (R (R Z5439 u32 32) u96 96) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2415 63),Z6284,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3472⟩,⟨⟨Z773,(R (R (R Z4987 u32 32) u96 96) u117 117),Z773,Z773⟩,⟨Z1756,(R (R Z5615 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2655,(R Z6680 u104 104),Z2655,Z2655⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z859 u82 82) u89 89),(R Z5034 u109 109),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨(R u100 Z1853 100),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u55 Z2720 55),(R Z6794 u82 82),(R u55 Z2720 55),(R u55 Z2720 55)⟩⟩,⟨⟨(R u7 Z306 7),Z4215,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5205,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2056 u36 36),(R Z5798 u117 117),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2956 121),Z7073,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4761 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1256,(R (R Z5349 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2261,Z6060,Z2261,Z2261⟩,⟨Z3319,(R (R Z7510 u82 82) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z658,(R Z4886 u76 76),Z658,Z658⟩,⟨(R u126 Z1545 126),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2478 u64 64),(R Z6386 u82 82),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,Z5070,Z958,Z958⟩,⟨Z1897,Z5723,Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z6884,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4434 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u82 82),Z5258,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2157,(R Z5830 u109 109),Z2157,Z2157⟩,⟨(R u57 Z3021 57),Z7159,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4786 u32 32) u76 76) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,(R Z5390 u109 109),Z1358,Z1358⟩,⟨(R Z2319 u61 61),Z6144,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3380,(R Z7641 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z703,Z4914,Z703,Z703⟩,⟨(R u1 Z1663 1),(R Z5563 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3599⟩⟩,⟨⟨⟨Z162,Z3876,Z162,Z162⟩,⟨(R u28 Z981 28),(R (R Z5118 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1936,(R Z5748 u117 117),Z1936,Z1936⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6913,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4541,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5287 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z5860,Z2198,Z2198⟩,⟨(R Z3118 u116 116),(R Z7283 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4818 u76 76) u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1410 28),(R Z5412 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2390 126),Z6224,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z7833 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),Z4956,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u36 36),(R (R Z5602 u32 32) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2608 u82 82) u116 116),Z6588,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,Z3670⟩⟩,⟨⟨⟨Z270,(R (R (R Z3999 u32 32) u76 76) u96 96),Z270,Z270⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z5158,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5774,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R (R Z2928 u104 104) u119 119),(R Z6980 u116 116),(R (R Z2928 u104 104) u119 119),(R (R Z2928 u104 104) u119 119)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4658 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1220,(R (R Z5314 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2236,Z5988,Z2236,Z2236⟩,⟨(R u126 Z3204 126),Z7428,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z623,(R Z4861 u76 76),Z623,Z623⟩,⟨(R Z1496 u89 89),(R Z5456 u109 109),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2434,Z6304,Z2434,Z2434⟩,Z3498⟩,⟨⟨Z788,(R Z5004 u109 109),Z788,Z788⟩,⟨Z1779,(R (R Z5620 u32 32) u96 96),Z1779,Z1779⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z6704 u116 116),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36411 ok36411)
