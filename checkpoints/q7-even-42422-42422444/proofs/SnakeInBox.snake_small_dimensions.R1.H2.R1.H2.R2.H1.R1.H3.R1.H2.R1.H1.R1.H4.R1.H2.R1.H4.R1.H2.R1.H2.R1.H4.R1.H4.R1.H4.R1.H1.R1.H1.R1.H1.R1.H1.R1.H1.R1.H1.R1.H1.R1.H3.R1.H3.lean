import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26291 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 123151745351720) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314784459) (lf 1026937269984608340) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411765419) (lf 7969930271034297679894) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 80999653353768227677749252) (lf 9328721974) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 954857684774584364) (lf 11611234445) (lf 11611234445)) (node (lf 14295916691) (lf 6493929530858903093260) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 8781559994178788212768) (lf 16712130791) (lf 16712130791))) (node (node (lf 3557007381) (lf 954848888546983964) (lf 3557007381) (lf 3557007381)) (node (lf 1531963) (lf 15033172020) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 6125039689778361270292) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 909828291610361904) (lf 3227927) (lf 3227927))) (node (node (lf 10805813397) (lf 8486421093999130017820) (lf 10805813397) (lf 10805813397)) (node (lf 15235326147) (lf 112162668904506) (lf 15235326147) (lf 15235326147)) (node (lf 59930162520133) (lf 6125039690877872898070) (lf 59930162520133) (lf 59930162520133)) (lf 3227973))) (node (node (node (lf 1204359) (lf 85771235541020) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109426215) (lf 14630469672) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 112713566560397) (lf 128658162139236) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538449985582) (lf 828755800259641370) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302673) (lf 116557561364552) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 139649520484396) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 7231844329804901122060) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 882806693040783396) (lf 1007707) (lf 1007707))) (node (node (lf 86871553228934) (lf 8633850931400998748188) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581213) (lf 1116998268757737526) (lf 1581213) (lf 1581213)) (node (lf 105784551419033653416149022) (lf 7674584206371291693076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227941) (lf 972881985465417790) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 125354795368476) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 1026926274868215872) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 7453223278585886048278) (lf 61029942616135) (lf 61029942616135)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 105562176487464) (lf 2483134469) (lf 2483134469)) (node (lf 7046832169) (lf 1144008871808237612) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 909809596355919894) (lf 7449731143) (lf 7449731143)) (node (lf 1007735) (lf 7453232291282698944544) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 981901276328181844) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 981886979388424244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401673) (lf 972878683977744396) (lf 5973401673) (lf 5973401673)) (node (lf 140204243271870) (lf 855785095410728998) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 50031738740763) (lf 837755296490635292) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117039) (lf 123151745466422) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 936849887495585812) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 1044957171689521246) (lf 3211569) (lf 3211569))) (node (node (lf 106113677910173) (lf 11543085096) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027664488512367419458) (lf 1008918473160097864) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 135805189808295) (lf 7453250300183650320406) (lf 135805189808295) (lf 135805189808295)) (lf 3514795))) (node (node (node (lf 598033) (lf 981879286095626284) (lf 598033) (lf 598033)) (node (lf 6862972516324592599178) (lf 9371783753541599313964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396576851988690042896) (lf 6272559594774731063308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 999900283084193824) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 1144034161448697946) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 981896874993221684) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 7010438369321756573716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 8560226090190170095654) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 7822284264148849655836) (lf 1286173) (lf 1286173)) (node (lf 12953575585) (lf 16643981366) (lf 12953575585) (lf 12953575585)) (node (lf 1859683) (lf 8781559987581718446100) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 8560226107782356140102) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 136347495350312) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 1053968763756265544) (lf 5973286983) (lf 5973286983)) (node (lf 57731139051561) (lf 8191210135125922136086) (lf 57731139051561) (lf 57731139051561)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 139646433034280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 136353669906516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207784521898) (lf 8560262110191096102934) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7526974222789667537028) (lf 125353654517814) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611185293) (lf 116559775957036) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 7674521151578461880332) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164312) (lf 8560289137286418513952) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108525670547) (lf 1026906483658653724) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104749883086422042) (lf 15435874356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241755165) (lf 7010483405318030360596) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 7453340386469849055280) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 8043735265026314502172) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 12482953274) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 7010483406417541988374) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743))) (node (node (node (lf 1335435) (lf 85771235803164) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1117018059967332392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968260748) (lf 136355146301546) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411994799) (lf 909828290133966874) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433739) (lf 125353386082376) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 112155286749236) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 8560027917512914272268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 893021) (lf 1044936279626416164) (lf 893021) (lf 893021))) (node (node (lf 2214780949) (lf 837755296490618908) (lf 2214780949) (lf 2214780949)) (node (lf 35738356244535) (lf 126450682888246) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862875) (lf 7674593213570546450452) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 891820490707484740) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 94561490010152) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 1144019866924679232) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798886) (lf 6494001593950499291158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 116557292929064) (lf 11074117765) (lf 11074117765)) (node (lf 32438613270563) (lf 918828887084285996) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966989007) (lf 101165808181280) (lf 14966989007) (lf 14966989007)) (node (lf 1007715) (lf 8560036935707285307424) (lf 1007715) (lf 1007715))) (node (node (lf 663569) (lf 14228217940) (lf 663569) (lf 663569)) (node (lf 106114751766673) (lf 105557948629044) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 7969885229540465754124) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 936849888703545382) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 1008892084880850972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 136347495612470) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944728738600517664) (lf 7305766418486741418004) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375413) (lf 7969903271426765963326) (lf 3375413) (lf 3375413))) (node (node (lf 123708011454621) (lf 102258474123304) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007486173379) (lf 123151745466440) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076843046387410583718) (lf 7674638250666331865110) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506533))) (node (node (node (lf 106507) (lf 11543863340) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 918828887084433452) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 7231790286609372577804) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 7305793446681575456800) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 1144026463994478644) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584816600607743361050) (lf 7674521155976508391444) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 1044936280029069354) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069845) (lf 9371810766343270563868) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526449) (lf 7527136375461634375738) (lf 12953526449) (lf 12953526449)) (node (lf 6913024035) (lf 8191327227616722354196) (lf 6913024035) (lf 6913024035)) (lf 3211583)) (node (node (lf 11476983971) (lf 918836583665713192) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 16643981384) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 7969876227838769135638) (lf 136904835916005) (lf 136904835916005)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 13690830888) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 15301640278) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742765) (lf 828750302701420570) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 139647037456438) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 119858310889516) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400518164) (lf 828747003226963980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775456441) (lf 7674593222366639472676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558232961156) (lf 774704901304713244) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 102259413696566) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 7674566191972782178324) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 7674755358550294872112) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 9150539909450900865052) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 8634103149472806371386) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 7674566193072293806102) (lf 128108474425509) (lf 128108474425509)) (lf 3195211))) (node (node (node (lf 1597603) (lf 1053928084040663068) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 16643981352) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 720652914447876108) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452463) (lf 1044936278955327514) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 1138760) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 123151745204276) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 7453250294686092181516) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529118) (lf 8560226089090658467876) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 729111) (lf 954848888547082268) (lf 729111) (lf 729111)) (node (lf 69823350956087) (lf 139646433034294) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612367) (lf 828759098391920660) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457321) (lf 972886383511928902) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 94562832187432) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 119859653066816) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 7453232285785140805654) (lf 135805726957799) (lf 135805726957799)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 126453166161960) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 1008900880973873196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 108864000188486) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 7453277327278972731424) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 123154631229526) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 112155286896692) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120967257) (lf 7969930265536739541004) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619))) (node (node (lf 120409073885339) (lf 1144000075715231772) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019871287591070) (lf 15033172022) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025179297) (lf 7453376399873705295892) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506485) (lf 8191246189211708604484) (lf 3506485) (lf 3506485))) (node (node (lf 1008911880453079196) (lf 426024) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457663250566) (lf 1008926169741606984) (lf 126457663250566) (lf 126457663250566)) (node (lf 66527500755045) (lf 891813891356016662) (lf 66527500755045) (lf 66527500755045)) (lf 3359083))) (node (node (node (lf 1155211) (lf 9328721972) (lf 1155211) (lf 1155211)) (node (lf 59926403964965) (lf 1053936877918814252) (lf 59926403964965) (lf 59926403964965)) (node (lf 123159329751184) (lf 7969660049559096819724) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147479) (lf 7453376406470775062560) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 16644137080) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 14227767348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244826) (lf 6125012668180596998164) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326221) (lf 7674755355251759988778) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875768844) (lf 1026906483658915868) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 869299194036617376) (lf 918836583665827898) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789603) (lf 6272586621870053474326) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 1351717) (lf 1053944574500093992) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8486457149184428113996) (lf 1663051) (lf 1663051)) (node (lf 16644907238) (lf 7674737329858134196246) (lf 16644907238) (lf 16644907238)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 9060286475) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 1144030862041055272) (lf 56628540137507) (lf 56628540137507)) (node (lf 59928820162573) (lf 125358956118106) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 7453205266386399789082) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 102263910219834) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 9150611975841031946284) (lf 4228243499) (lf 4228243499)) (node (lf 118761551708356) (lf 7453178237092054122508) (lf 118761551708356) (lf 118761551708356)) (node (lf 136905708339384) (lf 7305703376888051138596) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3691241495) (lf 7822194192156302082076) (lf 3691241495) (lf 3691241495)) (node (lf 1581243) (lf 105557948629046) (lf 1581243) (lf 1581243)) (node (lf 52232909938767) (lf 6272631656766815633428) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440925) (lf 7969930285327948841008) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 8486484144393913319452) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 9372062984415078187066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044961022799544484) (lf 8781370837496880168982) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211601))) (node (node (node (lf 172037) (lf 9060139048) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 94562832252972) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 720658412006014998) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712696787118) (lf 8191264180520473935898) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7600842271574581133446) (lf 981896878281670732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 864793387331960884) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348809) (lf 882806691430170636) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310388927) (lf 7305703377987562766374) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1261056276323024916) (lf 1035913683047710748) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 96114251527134608856825886) (lf 13690830902) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621479582) (lf 855785094202769428) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260715) (lf 999913478834339920) (lf 3260715) (lf 3260715))) (node (node (lf 6509830173) (lf 1008900880973791272) (lf 6509830173) (lf 6509830173)) (node (lf 56630151028807) (lf 136352327729216) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288167) (lf 8560036930209727168534) (lf 135805324288167) (lf 135805324288167)) (lf 3342687))) (node (node (node (lf 139269) (lf 136348502523944) (lf 139269) (lf 139269)) (node (lf 129204227498147) (lf 1144008871808253996) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 5682263784414951669772) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 891813892027105312) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 139647305891926) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 589876) (lf 3691421747) (lf 3691421747)) (node (lf 16644776148) (lf 6124994653782087483412) (lf 16644776148) (lf 16644776148)) (node (lf 3449251) (lf 7674755353052736733222) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 102265050841116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 1144039658134208566) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 8560181044298291658772) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424567) (lf 8560226106682844512324) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 105557411676200) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 15033172040) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 999900282413105174) (lf 66527500754985) (lf 66527500754985)) (lf 3244399))) (node (node (node (lf 1155085) (lf 123154631229492) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 8043699245025388494892) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 5682272791614206427148) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 8560181050895361425440) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 837755296490520604) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 139646433148980) (lf 16644571321) (lf 16644571321)) (node (lf 6241869909) (lf 7231817312605183361044) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 8781559999676346351658) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 7822338307344378200092) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 12482838586) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 7453178242589612261398) (lf 15772442787) (lf 15772442787)) (lf 3506497)) (node (node (lf 55528894308389) (lf 1144019866924613672) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 8412724216084984234060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609034) (lf 7674755344256643710998) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 128649974579240) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314800843) (lf 14227783764) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 8191291199919214952470) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000833945388945089052676) (lf 116557561364534) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686309) (lf 8043735273822407524396) (lf 11879686309) (lf 11879686309)) (node (lf 14698569923) (lf 7231799293808627335180) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 7969930276531855818784) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704491029) (lf 85767678656540) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 15301640244) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 6272613642368306118676) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 936849889374634032) (lf 3277079) (lf 3277079))) (node (node (lf 10805813389) (lf 112160655638556) (lf 10805813389) (lf 10805813389)) (node (lf 13624729795) (lf 9371864826031473524794) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520101) (lf 6272613643467817746454) (lf 59930162520101) (lf 59930162520101)) (lf 3162439))) (node (node (node (lf 1335431) (lf 837755301926486044) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109418018) (lf 1144034160575987752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912724033677) (lf 136354743648356) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538181550126) (lf 7453250302382673575962) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 9060401224) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 102258474139700) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 7305631306099873546252) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 891813892295540772) (lf 1007675) (lf 1007675))) (node (node (lf 86871553228934) (lf 94568469331996) (lf 86871553228934) (lf 86871553228934)) (node (lf 1417373) (lf 112155286896694) (lf 1417373) (lf 1417373)) (node (lf 105785658228184424664121374) (lf 828753600833699860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 999903583229689918) (lf 3309861) (lf 3309861))) (node (node (lf 12819112095) (lf 126454307012636) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 1053947873035092032) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 7674584207470803320854) (lf 61029942616103) (lf 61029942616103)) (lf 3424597))) (node (node (node (lf 4630618117) (lf 9060286504) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 837764092583657516) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449862223) (lf 972859991139221526) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 7674593220167616217120) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1008922874092453972) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 1008908577555300404) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120901719) (lf 1044936278015803404) (lf 8120901719) (lf 8120901719)) (node (lf 140204243140798) (lf 882806693175001126) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85231410240267290920763402) (lf 864776894657511452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 125351037157430) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018385) (lf 972878684514615316) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 1071984267011932264) (lf 3244337) (lf 3244337))) (node (node (lf 123705863954589) (lf 1116987273641295912) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106405347394) (lf 13690830920) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9076870068535266394310) (lf 7231916392896497319958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391845))) (node (node (node (lf 598057) (lf 1035922481624170540) (lf 598057) (lf 598057)) (node (lf 8633859947400709554314) (lf 864785691287486508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396644407632502292496) (lf 6493920523659648335884) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 135255098540210) (lf 1044936279357980704) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1812111379) (lf 1026943869671735392) (lf 1812111379) (lf 1812111379)) (node (lf 102266595197074) (lf 1008918473160097844) (lf 102266595197074) (lf 102266595197074)) (node (lf 50033349713947) (lf 7231799298206673846292) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 7453277332776530870314) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 8412580074508629049372) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 17046683702) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 7969930269934786052116) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 8191327255104513048646) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 139646432886824) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 15435874376) (lf 7047028807) (lf 7047028807)) (node (lf 66527500509225) (lf 7305793441184017317910) (lf 66527500509225) (lf 66527500509225)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 954875276826345512) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 139652204838996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071985919098699946) (lf 8560289131788860375062) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046280383705464964) (lf 128652189450294) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 9371900847131911159852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400632900) (lf 7969669056758351577100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583272) (lf 828753601907441700) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85771907383428) (lf 10469310492) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819325099) (lf 15704342580) (lf 12819325099) (lf 12819325099)) (node (lf 1826911) (lf 7231844334202947633172) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 7453376415266868084784) (lf 3522841) (lf 3522841))) (node (node (lf 2214846491) (lf 8412670146501176623132) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 119859250413626) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 7231844335302459260950) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511))) (node (node (node (lf 1597579) (lf 981870490002604060) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 1144039658134208552) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713499443340) (lf 666609718516678668) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485263) (lf 936849887898239002) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695883) (lf 126452897726536) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 116553870131252) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 828753600296828940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711434936395595868) (lf 7674737337554715590692) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 188437) (lf 864776894657495068) (lf 188437) (lf 188437)) (node (lf 69823350956091) (lf 128649974579254) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195679) (lf 6494019607249497178132) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 909834889216999492) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 94561624227880) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 7822338327135587500096) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777123) (lf 828753600967917590) (lf 131407277777123) (lf 131407277777123)) (lf 3408215))) (node (node (node (lf 13221601413) (lf 9060401192) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 954857684640120876) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 972865488697360416) (lf 16040730831) (lf 16040730831)) (node (lf 1007699) (lf 828755800662294560) (lf 1007699) (lf 1007699))) (node (node (lf 3288604689) (lf 1144030862913814612) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 981890277923356724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901717) (lf 7674755338759085572108) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 972878685722574886) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 1026906483658768412) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019871287689390) (lf 14630469686) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 12986944728738332016672) (lf 7453340371076686266388) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391797) (lf 8191264200311683235902) (lf 3391797) (lf 3391797))) (node (node (lf 123708011454609) (lf 4832264232) (lf 123708011454609) (lf 123708011454609)) (node (lf 113263053914246) (lf 128649974693960) (lf 113263053914246) (lf 113263053914246)) (node (lf 9076870068535266164902) (lf 7969786155846221561878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539301))) (node (node (node (lf 221195) (lf 1144008872681259052) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 954857684640268332) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751244) (lf 7305577262904345001996) (lf 123159329751244) (lf 123159329751244)) (node (lf 958517) (lf 7674728328156437577760) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 15435874315) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 116554004594740) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 7969669061156398088212) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7453340383171314171946) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 918820090991411228) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526433) (lf 7822284280641524072506) (lf 12953526433) (lf 12953526433)) (node (lf 15504023779) (lf 8560262109091584475156) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 12013854883) (lf 954865381221548072) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 17046683720) (lf 5973352521) (lf 5973352521)) (node (lf 136355080093924) (lf 8191237156723686408214) (lf 136355080093924) (lf 136355080093924)) (lf 3375481)))) (node (node (node (node (lf 9518817198302440800260) (lf 3506559) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 30239321546787) (lf 1117004865827602472) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 16643981398) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 7010483408616565243930) (lf 7315693645) (lf 7315693645))) (node (node (lf 647185) (lf 102263910105146) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 123156845821996) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 7010456379322219577356) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775325369) (lf 7969741127546529169444) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 774704901438930972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 918836583665713206) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 7969714097152671875092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 7969903263730184568880) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 9371900838335818137628) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 125356808634426) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 7969714098252183502870) (lf 128108474179749) (lf 128108474179749)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 10470121500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 17046683688) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 675621316220600340) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983758) (lf 7453340374375221149722) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1433759) (lf 136348770959432) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 125351036895284) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 7674611223571009454092) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544902529086) (lf 828755801064947750) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 270357) (lf 981870486713958428) (lf 270357) (lf 270357)) (node (lf 69823350956063) (lf 954875276826345526) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612319) (lf 7305703368091958116372) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162411) (lf 1044943977549987910) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627843104918) (lf 918828887084204072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47833655337027) (lf 8412724209487914467392) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777095) (lf 7674593214670058078230) (lf 131407277777095) (lf 131407277777095)) (lf 3391835))) (node (node (node (lf 1237127) (lf 128652189450280) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1026915279751790636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 118759604838488) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 7969786161343779700768) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 128652189450326) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 5771952180) (lf 105564995960976) (lf 105564995960976)) (node (lf 8120901705) (lf 5682272796012252938260) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 7453340380972290916390) (lf 3293443) (lf 3293443))) (node (node (lf 120409073901723) (lf 7084387479601361141788) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019321196232862) (lf 1144037459110920246) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025113761) (lf 7674737328758622568468) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522869) (lf 8560181070686570725444) (lf 3522869) (lf 3522869))) (node (node (lf 8265006124671624773776) (lf 136347495333928) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035941177349128326) (lf 14630469704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 909828289865531414) (lf 57731273498697) (lf 57731273498697)) (lf 3391851))) (node (node (node (lf 1269899) (lf 116557561364532) (lf 1269899) (lf 1269899)) (node (lf 59926403964941) (lf 11543314476) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159329734800) (lf 8191020978444014092300) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121147447) (lf 7674737335355692335136) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 774704900767809564) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1117009263874179124) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489179290) (lf 6272586620770541846548) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162383) (lf 7969903260431649685546) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397525) (lf 1053928081825792028) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 102260353335354) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 828747003898052630) (lf 15772475619) (lf 15772475619)) (lf 3375425)) (node (node (lf 55528894275619) (lf 12482723880) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 9371900864724097204300) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644907236) (lf 7969885235038023893014) (lf 16644907236) (lf 16644907236)) (lf 3473785)))) (node (node (node (node (lf 1335429) (lf 85771235426332) (lf 1335429) (lf 1335429)) (node (lf 10846928735012546469922) (lf 125351037157416) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 100344827939107644646129676) (lf 126458467762266) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438324327) (lf 828752501724708890) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9961593105864873607178) (lf 12483387450) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449468971) (lf 9371972904725949218860) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708308) (lf 6272613637970259607564) (lf 118761551708308) (lf 118761551708308)) (node (lf 136905708208312) (lf 7453277329477995986980) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5838725143) (lf 8043555121041219354652) (lf 5838725143) (lf 5838725143)) (node (lf 1532077) (lf 918839882200645686) (lf 1532077) (lf 1532077)) (node (lf 69825364451415) (lf 6493992585651732906004) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 8781623053369664536624) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 119857237147676) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 918839882200711232) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909249589412) (lf 6272631657866327261206) (lf 125909249589412) (lf 125909249589412)) (lf 3244369))) (node (node (node (lf 303109) (lf 3624206347) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 918828887084269612) (lf 7046766631) (lf 7046766631)) (node (lf 6375989323) (lf 738672810515529750) (lf 6375989323) (lf 6375989323)) (node (lf 1144045712428351662) (lf 7453223284083444187168) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187857) (lf 1026932874555457612) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 102259413696564) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526963769431) (lf 891813890684928012) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310257855) (lf 7453277330577507614758) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 10469408796) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 1117004865827602486) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918371161129118) (lf 882806691967041556) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309867) (lf 1044949475108126800) (lf 3309867) (lf 3309867))) (node (node (lf 35736342732817) (lf 1026915279751708712) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687899719) (lf 139650862661696) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 6494019608349008805910) (lf 128108608413863) (lf 128108608413863)) (lf 3408225))) (node (node (node (lf 335877) (lf 94567328546860) (lf 335877) (lf 335877)) (node (lf 129205167038635) (lf 7084387488397454164012) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523156041) (lf 5903624713299868942348) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 909828290536620064) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1008926172627337306) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 136347495497780) (lf 3959857203) (lf 3959857203)) (node (lf 16644833497) (lf 6272568606372032331796) (lf 16644833497) (lf 16644833497)) (node (lf 3514795) (lf 7969903258232626429990) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263818) (lf 9371783744745506291740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028256) (lf 15435874358) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709958062240) (lf 7674755343157132083220) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522871) (lf 8560262135479863541828) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 119852807667752) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1117015860944044104) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273269289) (lf 1044936278686892054) (lf 57731273269289) (lf 57731273269289)) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 128652189450292) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 8412634126500250615852) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 5903633720499123699724) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7674755349754201849888) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 864776894657396764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2031801) (lf 1008926169741606964) (lf 2031801) (lf 2031801)) (node (lf 6241869901) (lf 7305604288900155785236) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 855785096081817648) (lf 3293455) (lf 3293455))) (node (node (lf 10537361557) (lf 918820091662532636) (lf 10537361557) (lf 10537361557)) (node (lf 13356277955) (lf 1116994970222919738) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7674539171474529533974) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 55528894341157) (lf 112155286896680) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 8634103159368411021388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 7969903249436533407766) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 589864) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 1144030862041071700) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139978) (lf 8560226081394077073430) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000834017446539126980612) (lf 9328836662) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8265096202707324796972) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 7305586270103599759372) (lf 14698569875) (lf 14698569875)) (node (lf 139654621749478) (lf 8560226086891635212320) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5704687637) (lf 981870486713860124) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751532957909034) (lf 1117018059967332404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 6493974571253223391252) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 972878686393663536) (lf 3293463) (lf 3293463))) (node (node (lf 10537312397) (lf 9150503880653881835548) (lf 10537312397) (lf 10537312397)) (node (lf 14161600707) (lf 116560715481146) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971973) (lf 6493974572352735019030) (lf 59930430971973) (lf 59930430971973)) (lf 3211591))) (node (node (node (lf 1597575) (lf 85771235688476) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 15033172008) (lf 127005338427555) (lf 127005338427555)) (node (lf 114362968260804) (lf 139653278580836) (lf 114362968260804) (lf 114362968260804)) (node (lf 110621361574202983892762670) (lf 7453277323980437848090) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695889) (lf 9328836680) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 105557411676212) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 7453205258689818394636) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007725) (lf 909828290805055524) (lf 1007725) (lf 1007725))) (node (node (lf 10134634630) (lf 9371720694350722990108) (lf 10134634630) (lf 10134634630)) (node (lf 105565599924380) (lf 5771952182) (lf 105565599924380) (lf 105565599924380)) (node (lf 105785658223678075989245982) (lf 7305658332095684329492) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162407) (lf 1044939579503476798) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 9371981903129110954012) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 12885491776) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 7969732112650693017622) (lf 57731273252903) (lf 57731273252903)) (lf 3490133))) (node (node (node (lf 2483200005) (lf 9328721960) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 864785690750533676) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 765696606900404250) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 7969741125347505913888) (lf 974931) (lf 974931))) (node (node (lf 270353) (lf 1026937272601968724) (lf 270353) (lf 270353)) (node (lf 11215908654132547092496) (lf 12482723892) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 66526963769429) (lf 7453340366678639755276) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203706269886) (lf 891813892429758502) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 85232590831888008332066826) (lf 918820090991263772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866543) (lf 126450683002934) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 999900282278887444) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 7969885257028256448574) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454623) (lf 1144008871808172072) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736550504854519879) (lf 1026937269984591944) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9076870068535266394278) (lf 7305703369191469744150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424613))) (node (node (node (lf 1188989886728896516) (lf 1053936880133685292) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 8633913991695816810634) (lf 105564659515436) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396644407632502259728) (lf 828743704692031500) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991349) (lf 1071957877122252832) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 1053965467436007520) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703204) (lf 1026932871938015284) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357961290) (lf 7305586274501646270484) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 855785095679164458) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 8633941003393546321948) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 1144050653250650166) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 8191291198819703324692) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 8560262136579375169606) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 864793387331960872) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 15704342600) (lf 5436416069) (lf 5436416069)) (node (lf 13282128667113555558440) (lf 7453367393773962166294) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 1008918473160097832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 15033172054) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 6125039693076896153626) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980976582794) (lf 1105974) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 11543429164) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 6125012663782550487052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 7305658340891777351716) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954848892909928580) (lf 1116978477548240924) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325083) (lf 16643981364) (lf 12819325083) (lf 12819325083)) (node (lf 53332690034775) (lf 7305631310497920057364) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 7674737344151785357360) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 8486457122796149047324) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 9371927876426256826426) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 7305631311597431685142) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342663))) (node (node (node (lf 1335443) (lf 1008892087766876188) (lf 1335443) (lf 1335443)) (node (lf 126455515504774) (lf 15435874344) (lf 126455515504774) (lf 126455515504774)) (node (lf 114362968211596) (lf 666609718919331852) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485231) (lf 972878684917268506) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302663) (lf 128649974579211) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 5771804724) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 7453232280287582666764) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089087) (lf 7969885242734605287460) (lf 2089087) (lf 2089087))) (node (node (lf 270359) (lf 85766739230748) (lf 270359) (lf 270359)) (node (lf 35738356211759) (lf 589878) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862863) (lf 828755799856988180) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 936856486981271620) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 837764092583575592) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 9371900858127027437632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643271) (lf 7231871356900223533078) (lf 128108608643271) (lf 128108608643271)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 9328836648) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 94563771793452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 101166479269930) (lf 13893198023) (lf 13893198023)) (node (lf 1007667) (lf 7453250305681208459296) (lf 1007667) (lf 1007667))) (node (node (lf 5436088337) (lf 119856096297046) (lf 5436088337) (lf 5436088337)) (node (lf 105564995961004) (lf 12885426228) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769417) (lf 7969903243938975268876) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 999900283486847014) (lf 3219847) (lf 3219847))) (node (node (lf 102814874558611) (lf 1035913683047727132) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019871287689374) (lf 1117012562409111606) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12986944727638820388896) (lf 7305793440084505690132) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424565) (lf 7674737355146901635140) (lf 3424565) (lf 3424565))) (node (node (lf 864779649745649808) (lf 112155286732840) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 704584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 855785094336987158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231))) (node (node (node (lf 352267) (lf 9328574516) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 94563771940908) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 7453151215494289850380) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523817079) (lf 7969876233336327274528) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 15704612970) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 981901273039798324) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 8191029990041315360788) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 7453367404769078444074) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521677) (lf 981870486714122268) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953460897) (lf 105565599039546) (lf 12953460897) (lf 12953460897)) (node (lf 15772459235) (lf 8560289130689348747284) (lf 15772459235) (lf 15772459235)) (lf 3277119)) (node (node (lf 15235080355) (lf 102260353220648) (lf 15235080355) (lf 15235080355)) (node (lf 7047094345) (lf 8043735291414593568844) (lf 7047094345) (lf 7047094345)) (node (lf 136355080093924) (lf 8560172038198548529174) (lf 136355080093924) (lf 136355080093924)) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 56627600613411) (lf 1144026463994478632) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388872717) (lf 17046683734) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 7231844337501482516506) (lf 7315693613) (lf 7315693613))) (node (node (lf 385035) (lf 918836587893719098) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 8634103141776224976940) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 7231817308207136849932) (lf 117112149942421) (lf 117112149942421)) (node (lf 136904835801273) (lf 7453250307880231714852) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 116558702747780) (lf 774704902646890524) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816351084699) (lf 12482723894) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001951) (lf 8191075026037589147668) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293467) (lf 8191264192615101841456) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 1035913683047989276) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 126456320278586) (lf 55531042086981) (lf 55531042086981)) (node (lf 127558718603460) (lf 8191075027137100775446) (lf 127558718603460) (lf 127558718603460)) (lf 3490125))) (node (node (node (lf 1089541) (lf 94567060045864) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 94561624293420) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 738671711003901972) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712696983726) (lf 7674755346455666966554) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1695903) (lf 954875280517398604) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 442420) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 7453277316283856453644) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902398014) (lf 7453250308979743342630) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 729109) (lf 1008892084880834588) (lf 729109) (lf 729109)) (node (lf 69823216705591) (lf 1008918473160097846) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479630) (lf 7453277320681902964756) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195179) (lf 972888582535184458) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 954857684640038952) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 123158187999296) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777063) (lf 7969741119849947774998) (lf 131407277777063) (lf 131407277777063)) (lf 3277151))) (node (node (node (lf 1368199) (lf 1105960) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 1035922479140749356) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 122058139721822) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 8560081971703559094304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 1106006) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 119852807815220) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930389) (lf 5903633724897170210836) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 837755297430192156) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 1035953265466703926) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 7969885233938512265236) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359031) (lf 7969930296323065118788) (lf 3359031) (lf 3359031))) (node (node (lf 1008911880453079184) (lf 139646432870440) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 1026943867054456904) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 936849887629803542) (lf 57731273498665) (lf 57731273498665)) (lf 3457387))) (node (node (node (lf 1400971) (lf 9328836660) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 1116987273641525292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8559955859918876213260) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 7969885240535582031904) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 85765396955164) (lf 14161207443) (lf 14161207443)) (node (lf 1573049) (lf 1144030862041055284) (lf 1573049) (lf 1573049)) (node (lf 120410617757850) (lf 828747003763834900) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211535) (lf 8191264189316566958122) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 10469572636) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 981886979388538938) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 7231817313704694988822) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 29140078370853) (lf 1144016568389681192) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 8412697194487219961932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 8191246163922941165590) (lf 1925227) (lf 1925227)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 774704907143184412) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253730) (lf 704552) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 114912724082885) (lf 125359358771296) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 828753601236353050) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 105562176553024) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 128654404042796) (lf 4228243495) (lf 4228243495)) (node (lf 117112082825364) (lf 828750301761896460) (lf 117112082825364) (lf 117112082825364)) (node (lf 1040507) (lf 7969786163542802956324) (lf 1040507) (lf 1040507))) (node (node (lf 5838921751) (lf 8264916049926136627228) (lf 5838921751) (lf 5838921751)) (node (lf 1532061) (lf 954868679756480566) (lf 1532061) (lf 1532061)) (node (lf 69825364451407) (lf 7305649324896429572116) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 909831590682116158) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 8412724189696705167388) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 105558888218688) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558718357668) (lf 6493992586751244533782) (lf 127558718357668) (lf 127558718357668)) (lf 3342673))) (node (node (node (lf 565253) (lf 9328574504) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 11543150636) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 101165137092630) (lf 7449731147) (lf 7449731147)) (node (lf 9372022478413690945710) (lf 7969732118148251156512) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 139277) (lf 1053954472319729740) (lf 139277) (lf 139277)) (node (lf 91880723694654925561987088) (lf 918836583665713204) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510288983) (lf 909828289194442764) (lf 6510288983) (lf 6510288983)) (node (lf 140203773386943) (lf 7674638259462424887334) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 32437539397651) (lf 1116978477548339228) (lf 32437539397651) (lf 32437539397651)) (node (lf 96114251522628260181950494) (lf 1144026463994478646) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621381278) (lf 891813891221798932) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326251) (lf 999917876880851032) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293661) (lf 1035922479140667432) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151012419) (lf 9372062987713613070400) (lf 56630151012419) (lf 56630151012419)) (node (lf 127008828350631) (lf 828755799991205910) (lf 127008828350631) (lf 127008828350631)) (lf 3440993))) (node (node (node (lf 598021) (lf 954857688331354156) (lf 598021) (lf 598021)) (node (lf 129204361715875) (lf 8043618180232095678508) (lf 129204361715875) (lf 129204361715875)) (node (lf 53331750395977) (lf 6051198665889813790732) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 936849888300892192) (lf 1859795) (lf 1859795))) (node (node (lf 936845490254913676) (lf 1053962168901124186) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3959873587) (lf 139646433034292) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 6493929535256949604372) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 8191264187117543702566) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 864776895194464284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222913568) (lf 1117019159478976566) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709957996704) (lf 7969903248337021779988) (lf 123709957996704) (lf 123709957996704)) (node (lf 3359035) (lf 7969930297422576746566) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 126450682740776) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 1053967664244621384) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 7305766419586253045782) (lf 66527500738633) (lf 66527500738633)) (lf 3309935))) (node (node (node (lf 24740957888517) (lf 102263909990454) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879686315) (lf 8633995055385167888428) (lf 11879686315) (lf 11879686315)) (node (lf 14698586323) (lf 6051207673089068548108) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 7969903254934091546656) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 85766739132444) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 14630469684) (lf 16644571321) (lf 16644571321)) (node (lf 6241869853) (lf 7453178241490100633620) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 882806693846089776) (lf 3326223) (lf 3326223))) (node (node (lf 10537361549) (lf 8043699236229295472668) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 1144016568389795898) (lf 13624713411) (lf 13624713411)) (node (lf 59930430972003) (lf 8191048005539336503318) (lf 59930430972003) (lf 59930430972003)) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 116553870278696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416455883) (lf 125358016593996) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 8191264178321450680342) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 136347495497768) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 8412724220483030745172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857656139946) (lf 8191327228716233981974) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 6346382602072256233604) (lf 119856096297014) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686285) (lf 8634031084182186917932) (lf 11879686285) (lf 11879686285)) (node (lf 981901281160872082) (lf 7453160222693544607756) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 8560262115688654241824) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 1008892084880736284) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 1144039658134208564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820701) (lf 828750302298767380) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 1044936280431722544) (lf 3408153) (lf 3408153))) (node (node (lf 720662262378037388) (lf 9371864809538799108124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 9371900854828492554298) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 828750302432985110) (lf 59930162274341) (lf 59930162274341)) (lf 3227975))) (node (node (node (lf 1204363) (lf 954848892238331932) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 15301640232) (lf 95668720124038) (lf 95668720124038)) (node (lf 936861435992506508) (lf 136354877866086) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485287) (lf 855785094605422618) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302667) (lf 123154362794056) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 4832280628) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 7453223273088327909388) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007709) (lf 972878685588357156) (lf 1007709) (lf 1007709))) (node (node (lf 10604437638) (lf 85765531271196) (lf 10604437638) (lf 10604437638)) (node (lf 1564735) (lf 123151745351734) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 7453232284685629177876) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 1071961177267748926) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964839618) (lf 1116998268757803072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029808136231) (lf 8560027923010472411158) (lf 61029808136231) (lf 61029808136231)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 112159246352424) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 94562832269356) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448519) (lf 738678308073668640) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 8191102054232423186464) (lf 974899) (lf 974899))) (node (node (lf 401425) (lf 1053958870366240852) (lf 401425) (lf 401425)) (node (lf 106114751783085) (lf 1144016568389681204) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288981) (lf 7674728317161321299980) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 909828290939273254) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 954848888547098652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551866527) (lf 704566) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 1044936278552674324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326257) (lf 7674755366246876266558) (lf 3326257) (lf 3326257))) (node (node (lf 123705863938193) (lf 3624304680) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511682) (lf 14227767368) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8781695141208057757862) (lf 7453277321781414592534) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457381))) (node (node (node (lf 1138699) (lf 11543085067) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 9371810775139363586092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573325) (lf 7010429357724455305228) (lf 123709085573325) (lf 123709085573325)) (node (lf 958565) (lf 7453340377673756033056) (lf 958565) (lf 958565))) (node (node (lf 5570256915) (lf 15301959780) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460461703188) (lf 13690830900) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961242) (lf 7453160227091591118868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 909828291207708714) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 864793387868880954) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024067) (lf 8560226080294565445652) (lf 6913024067) (lf 6913024067)) (node (lf 3162431) (lf 8560262142076933308496) (lf 3162431) (lf 3162431))) (node (node (lf 15235063971) (lf 102259413696552) (lf 15235063971) (lf 15235063971)) (node (lf 5973286981) (lf 1117021358502264904) (lf 5973286981) (lf 5973286981)) (node (lf 13282196222757367775272) (lf 7674728322658879438870) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 1026932871938015272) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 1117015860944044118) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 6272613645666841002010) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980775231620) (lf 1138742) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 8265123224305089069100) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 6272586616372495335436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988130267224) (lf 7453232293481722200100) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 116558702747794) (lf 1144000075715117084) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550758555) (lf 17046683700) (lf 12550758555) (lf 12550758555)) (node (lf 53332690034767) (lf 7453205263087864905748) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 7969885249331675054128) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 123157785346106) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 7453205264187376533526) (lf 128108474425541) (lf 128108474425541)) (lf 3162443))) (node (node (node (lf 1597587) (lf 1026906486276390940) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 15704342568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 720652914045222924) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 999900282681540634) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433735) (lf 1105992) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 119852807667764) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 828755799320117260) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 7969930278730879074340) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972959255) (lf 918820090991247388) (lf 5972959255) (lf 5972959255)) (node (lf 35738356211743) (lf 136347495497782) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862815) (lf 7453250299084138692628) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326247) (lf 936857586492899398) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 864785690750451752) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 12885606464) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608643239) (lf 7305658333195195957270) (lf 128108608643239) (lf 128108608643239)) (lf 3539287))) (node (node (node (lf 13221666949) (lf 123154362794024) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 981879282806997036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 104465953677374) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 828759099197227040) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 123154362794070) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 1144019866924613684) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510288969) (lf 8191264172823892541452) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 1044936279760633894) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 10469425180) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588751483038) (lf 1026943867054456886) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179345) (lf 7674728321559367811092) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 7969885260326791331908) (lf 3473717) (lf 3473717))) (node (node (lf 1008894837821505680) (lf 119852807651368) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 126457193447558) (lf 136347495612488) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908841) (lf 882806692101259286) (lf 1908841) (lf 1908841)) (lf 3309929))) (node (node (node (lf 614411) (lf 9060286516) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 981879282807144492) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199888) (lf 7674512144379207122956) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147495) (lf 8191237162221244547104) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1144042957541720170) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1008922871206674484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244874) (lf 8559964871516177481748) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293453) (lf 7453376411968333201450) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875818004) (lf 1008892084880998428) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115288670369) (lf 9150449853951027707962) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 5903651740395191353366) (lf 15369789635) (lf 15369789635)) (lf 3309887)) (node (node (lf 8338730055520019054755) (lf 1026922976333217832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 8412670172889455689804) (lf 7047159881) (lf 7047159881)) (node (lf 15638249700) (lf 7453376400973216923670) (lf 15638249700) (lf 15638249700)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 9060024331) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 14227767336) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140365) (lf 123159932829786) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 7305631313796454940698) (lf 7315497005) (lf 7315497005))) (node (node (lf 647199) (lf 954865384912748602) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 125355869110316) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 7305604284502109274124) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708339416) (lf 828759099465662500) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 3691175955) (lf 7527046286976412385308) (lf 3691175955) (lf 3691175955)) (node (lf 855786745484361882) (lf 1116994970222805046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701855) (lf 8560009907512451268628) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375389) (lf 8560199074089963962416) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 8412697168098940895260) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 139650460008506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127558718603428) (lf 8560009908611962896406) (lf 127558718603428) (lf 127558718603428)) (lf 3178833))) (node (node (node (lf 106501) (lf 9328558120) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 864785690750517292) (lf 3288670247) (lf 3288670247)) (node (lf 7449747535) (lf 101165002874900) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 7969903251635556663322) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 112159514869836) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 139646432886836) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 855785093665898508) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388959) (lf 828759099599880230) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 729121) (lf 1026906483658752028) (lf 729121) (lf 729121)) (node (lf 96111964126363120197550110) (lf 1026932871938015286) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 7674638249566820237332) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 972891881070067792) (lf 3244331) (lf 3244331))) (node (node (lf 4362346525) (lf 981879282806915112) (lf 4362346525) (lf 4362346525)) (node (lf 47834058006599) (lf 125357211287616) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288199) (lf 8191102048734865047574) (lf 135805324288199) (lf 135805324288199)) (lf 3318163))) (node (node (node (lf 1630343) (lf 1138728) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 11543167020) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 5534689831825006821388) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 855785095008075808) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 136348502523990) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 123151745351732) (lf 1466419) (lf 1466419)) (node (lf 15034163412) (lf 6051207677487115059220) (lf 15034163412) (lf 15034163412)) (node (lf 3350935) (lf 7969885243834116915238) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 8412553052910864777244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 15301640246) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958062288) (lf 8191246162823429537812) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408183) (lf 8191291225207982391364) (lf 3408183) (lf 3408183))) (node (node (lf 1008911880453062800) (lf 102258474139688) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259987013) (lf 1053965465221333064) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 972878684648833046) (lf 66527500755017) (lf 66527500755017)) (lf 3162479))) (node (node (node (lf 1663115) (lf 119856096297012) (lf 1663115) (lf 1663115)) (node (lf 59926672416805) (lf 1144008871808401452) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 8191246169420499304480) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 85765531172892) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 704564) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 7010456383720266088468) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 8560199070791429079082) (lf 3244303) (lf 3244303))) (node (node (lf 10805813403) (lf 1116978477548503068) (lf 10805813403) (lf 10805813403)) (node (lf 5033730115) (lf 1008908577555415098) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 7305604289999667413014) (lf 15772442819) (lf 15772442819)) (lf 3440961)) (node (node (lf 55528357437477) (lf 12885426216) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 119860458373196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 8560181045397803286550) (lf 61030076604459) (lf 61030076604459)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 85771235524636) (lf 1138823) (lf 1138823)) (node (lf 10847144912192706764834) (lf 136347495612456) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912724082829) (lf 126459138850916) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 7453232287984164061210) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 112159514787912) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 118761551593620) (lf 7010483400919983849484) (lf 118761551593620) (lf 118761551593620)) (node (lf 1007723) (lf 855785095276511268) (lf 1007723) (lf 1007723))) (node (node (lf 10256777044239291965458) (lf 8412490002516081475612) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1581229) (lf 12885426230) (lf 1581229) (lf 1581229)) (node (lf 69825364418639) (lf 7453223277486374420500) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195173) (lf 936853188446388286) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 123155772080156) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 1008911876090298432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7305649325995941199894) (lf 1892455) (lf 1892455)) (lf 3375445))) (node (node (node (lf 1409392645) (lf 102263909990440) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 1116987273641361452) (lf 7046766629) (lf 7046766629)) (node (lf 6375989319) (lf 909809595953266710) (lf 6375989319) (lf 6375989319)) (node (lf 1007733) (lf 828753601639006240) (lf 1007733) (lf 1007733))) (node (node (lf 2214731789) (lf 116557561380948) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 954865381221548084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882121) (lf 936849886958714892) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243271902) (lf 7969786164642314584102) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 50031738724379) (lf 1144000075715215388) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117051) (lf 1144030862041055286) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144036915530023070) (lf 909828289731313684) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178801) (lf 1044953873154637912) (lf 3178801) (lf 3178801))) (node (node (lf 6510092321) (lf 1053936877918584872) (lf 6510092321) (lf 6510092321)) (node (lf 56630687883331) (lf 981896874993221704) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 7305676347593705472022) (lf 131407143297191) (lf 131407143297191)) (lf 3490145))) (node (node (node (lf 335889) (lf 94567328825388) (lf 335889) (lf 335889)) (node (lf 129205167022243) (lf 102266124582956) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553310987325458780586000) (lf 6124985642184786214924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 972878685319921696) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 14630871130) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 954875276826345524) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 828744804740546580) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7969930279830390702118) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 7527136358968959959068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575609) (lf 15704342582) (lf 12953575609) (lf 12953575609)) (node (lf 123709555343520) (lf 8191264177221939052564) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391803) (lf 8191291226307494019142) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 442408) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 15301640264) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738601) (lf 7453340372176197894166) (lf 66527500738601) (lf 66527500738601)) (lf 3342703))) (node (node (node (lf 42334217805837) (lf 9060286518) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 112161729380396) (lf 11611234469) (lf 11611234469)) (node (lf 14295916739) (lf 6272568601973985820684) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 8191264183819008819232) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946329093) (lf 918820090991149084) (lf 1946329093) (lf 1946329093)) (node (lf 16644571321) (lf 1144034160575987764) (lf 16644571321) (lf 16644571321)) (node (lf 6510321749) (lf 6051252713483388846100) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 891813893100847152) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 8412634117704157593628) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 8412634134196832010298) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 6051252714582900473878) (lf 57731139264581) (lf 57731139264581)) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 5771952168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206375243971) (lf 128656551526476) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 8781559988681230073878) (lf 131407411962059) (lf 131407411962059)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p26291 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c96392808492a725041988952a1c70aa416950e184d20afa86fc06d201d3f5e04d8fd70de543763c186e0a1b701bc36b90bea1b33ff43c250d782c2073286ac0550b760f42869c09b0f221bd285ac37921694036806809aa1a30a5c7f750cf8f0a1e463fd8790a19b01d415180b8a197026c37987f90dc2019400290b0a1930dbc0e6440b80ee102a863c055054a02e222fc3e508bd43160ca806b01ca430e176900ea18300dc04250bf88620de485ec3df07851bde04d86f7217740fc03246fd8dfa026a85cc6af0679137624b84dca16f02cc16750b58bee0fea859c6f3013542c6107821ca147428c04d50af81361bcc856c7f90e7e0b0a3f2c8010fca19524ebc32b13ad42ae2aa8470a1530c0c19b50a786ae0b0a852c189014202cc357833b06aa0b4a806d00d0441428e37c876d8fb61db2850c0b305a5427e13482ca9ff3004c04d8ff90d9542763db873aa13703a484cc053035e048a84bc36505fd424602980e921211e063f48780a12b014c092509380a642460d081228f1b1dc43c6508f86c60b4a7d7c17f1f5d42363db87148e4b1c9404d508b83c608127fdc30301363fec0a15089a0d20d72827c04d209d421e074904c849b0c0c126508589ee11ec28684e69fcb01547f25083816641e2840c06d04994176332905ca0ff0ae41ae507d86560d623afc8010ebd41ee3ed8738a0f3028416950778d2a0bfa83ac0d705a50f2e02b844706f60f2a839c08120e31cec3db86eea0df034c14282caa0db0a94169506b80e2034c142902ea0d31fbc3bb46d58daa1e72113c2a5044d419e34590658d561fb440087fe8e631f84398506380a6418607481248db71b6c3d24fe5854a3f9282fc4730a914176336868a8f67203c40087b28fdf1fc43f748138df6026a3d6c7ad0f82204a3d0c8010f41416e335812905cd3ea633582db05cd1cce3998fa9057940ae0ef902b1fdd1ad633a85130d69416616d82e4a0af17447be505585ba0cd4183505381a23fa2405c80d10163f6a828c44b0171413e0f08204a09b014c0d68120a097093c824c09b1ff21cd2823c7f90e6541160ef85a70445410e3f48728a08306b4093503f8fd21b8a093c053024d40f61aa82c2a01f026c807811e8ebb20343ae503b81b240e62aa81d4a06f19ac1728fd90d1540d639a9017057d1bae3fd86eaa0673fac15f4f818caa1aac7c087e28dbf1b7c35a50318cca1b7c7ed502f8092021a816c06d03be407c815c24f20531c9c813c7fb0e6940368068728a017062c0b2809b01061c9637987f90dd11b5e3c686d581361b5c37e46c98e4a1cb436486d50dc21e2c80547878dee026a368c09b0de61bdc36486d10dc21e1c805d00b00c940961ba809b07861bdc811c7e90f0d408639687b70f15407e0ef821ca03b05fc0e6501b86f2129c1e3501981020af437590178ff61d0280ac0772027111405c50118fd21c02807c701201b1fa437b47458daa1d12805c0070785402602482049fd301c40bf8fe8a00f07e451e50058562400e02a8226a0031f6c3894ff39fe61c927ffc7f90e493ff63fd870e8f071fe43c14ffb8e1e3fe63fd86f48d9b051438786cd1fef1bd404d415b80e6056a7fac0e902411c0e38187db0e553fce3fc86e09f3f01dc7cf4ff18daa1cb23e9c8010fa5083e396809b0daa1bea103c2070036083a7f7c1df04353fb615e8feb81361cfc3fc86f29fd3011c0434fe780aa0ac47f2c1e1044d3f8e24b81109fc319b43598f759eea1a227efc2a71f2d3dde02b837b079d1ff600e803104091b7e40586df0eb71ff4355415f80e6057a1a6c66d1eed0d2e1a680b306951b7636e875a83db07ac0f686628db71b6c3fa4fdd827e05ba7edc66d1fa13f267e4875c9fb31fb43a5c8010e951b663f786d90eee0d627ebc6c90f2e11820f2c1e500653f5633b86b49fa706fc1ad47738ee61d5640687549fa31a7435a474d8e9a0d6c36c87769f9f0b9c0f3c6ab03ce1d32346c6650d193f3608e82f08f471fc43d14fcb8cfe1b02384c6db0e111ec640687b09f9320343f54fc78db21d64178479f8f3e1ea640687a89f8b1c647e1c7f10e993f0615682609f7f0aac1314fbd873e10927ddc4d50d2d3ee620084249f6f151c239c7ef0fe21ef2235c46b014a11ca259c669096611dc2454fb5803200bc1d4427f83c609fc1304fb381da042a7c7c3831f1d3ec603b844d0706102a7d7c0e902153eb6085802d04153eae15f87251f531fe439f4fa780ae0f2a3c4c7891f4b1f6c38145b78b5a16dc3314fa3815602c401947c58d561f140f3c7f1100507960f281e70cc53e8602b844d07953e7e227840a83af069429b41d183ae02840e84f9d8cfe1a6a7cdc5531f3311242384f9781ae3e561b782d29f2719fc34185ea9f230aa431d4f8f80ee11342034f8980ee0df47c44f8d888e14e602b837b079914d629c80b50a693e2e0d28553089214ea7c4c41d088a101a7c3c44707953e1633984d10d193e0e27286ab0f623e0640687fc9eff07a41304f7d8cca1a2c2c58f7b8fda1f0e40087c29ef316fc1174f778d161acc7bac7eb1ee720344054f718cca19c4261868c9edf03e40ac4c0d896a30327b6c6650ce61a327b5c47f090200ca517c611145d3da635182dd06520c12117c1e9055608ba5a0cf69164a13345a04f69897612fc5934243842e090a344c6650d11) (q (ReplayFast.packedGroup 6 0x32647118e19046e01a413681df049e1c4c15e412584a20f34149805303be3b4c092425180d60a4c75a8e41195a0c0c0638165006e09b412846f580a63fd204dc2c10136389475d8ee300d60654181829d03be094c39d87b70e2a0484371ce510dc6418c69a46e380d6038c0b181428243014c0d081210032037c77c409b8582026c76d83cd9c9a04cc8318d2e81370b0476e80531e16026c70c813320c233f204dc053013641843a0409b852601b40ef830304a61cd43fd86f50e6e1fa439486e30d9e0654071876702c6031c11b80390136407c0098065085e167c1b983b5079a39c23a0c29300da077c18182530e6a1fec3a08d0f018e08dc8534f0b80a6390409990611a4d3c260688eed80e23bb277cc0d100e21d9c0b08eed9696021a76ec2c11db706840934ed980d6037c074814302ce34d2769c0df01d21d9c769816502c631b2769cca502ce343a747c06d0606094c39d87b70dde1d9c0018080857b0a4c065835705792d4e12787350e761fec3db87410dde0af4040835521ad1d9e036819506061d9c0a14713a02e1cd2128d07304a1116e11882be85830b0422d8ed31e1238cc7758ddf052208dc03581df018e064c09681310256399c7a48d4b01a21c4a5a5c31f039922462c983aa8e2705fc7f483bd04d23d2c12787350ff61bd43a090ed057a3d1c1aa855503a11c06010802f07991bee0358b4a88b70b0422d8ebb1d6a387c6d8806d0606065407287010292050c37d812d1c8114d635685348df70584036829301a21c4c44886fb1db9224639a87fb0ed21bd4448471380da01c4129825103ba09a48178e8e8e030c0c03682930e261f6c39c825304a207640ee826920123a3a37dc131077a3b6a28cc519201e047c28e870521f60cf228cc51b0a32428c19e445b85820a7422d82ed1af2371c6e0806b032a08dc063830303be094c39b87350e761fa43fd87b70dc61ca437a87410ed21c5410e809b0b3e10bc37d84df0e0237f45a990a71b1d2d4e0ca80d1034a2d4c1aa81cd1bcb01ac0b0817f0286038c6734b53834a031c11b829d06720af435682690a76414c2a88ce70e1b04d46fd4701818e026c21790ed0a3a10fc6fc83391bde03547c683571bca363c01e806507ce42ac6fd46fb80d605240a380df01c6058467380470215116e14e845b1c4a388c6bc823700da077c0968fef1c321ca409587e919fa1cdc8298269049d116e14e806b032a116c18181df04a61cdc39a87e90ff61ca43b48fef215243e41aa82f488b701c47718dc1025a08dc0638e4d01a204c40958ef31a5e05fc0238089077a1c3437d81d10aaa109424b8114877b06942a881ce858340a422d83bd0e023aec75a8e1f1b6232b4149806d0606031c0ca803704da094439a873b0ff61edc37a87410ed21bbc040816102ca39044488edd05820d540e8855102623b6a160c293058122460638293013643b428e8ed906720d5409881d10aaa3b6a380c2ed21fa35e21ded0291df240a422d806b032a0ef475d8eb51b6232b41498303018e039401b826d04a21cdc39a873b0fd21fec3db87010ed21bbc08f90a9067a020409681310a360d540b08e411db63b74287c55103a10ef60ca806b053a143c7718dc7196a0c0c0ef80e5017a00dc12987370e6a1fa43fd86cf0e521bd4009822301360dcc1de859f085e1c3e78583d380ae0f4a287c29d00d6143c18181df04a61cdc3f48729046e3fba287c29d032a01ac26f8dc1196204b411b80c71c9a04c477986fb0e1e3b9c01b8ef50a1e1dbe361867f05f11bce06c84708a1f031c5a98195053a08dc0988ef3025a3934035850f1122155477890ed086a1bcc862900d0ff2129c2cf86e11dde01941f283cf06f63bb237dc29d032a01ac26f83550df63bd4387c1a50aa21c3c29b46fb81ca0a740ca806b16a60cec3b5876f0fd21edc38086fb023e146404d4b53853a147428d90c48a1f0a7481590c50a3a143c5a9502b8a3614345a950299da63c247198eeb198a0a4403581df046e031c1369035049d116e880845b1df3387c7128c991c460a7411b806904da40aa22dd10100d6065487f819500d60a7422d8ee31b8e0c0c0ef80e5169705243b3d07b04a5116e14e819500d6116c1aa8237018e4234814812d1c9a04c4779870d0e1e1cb4356833b215a1d9a4edc69509b51cb62a881a50a791c3e217845308ae403477785a71df11c3627989da88b70a740ca806b1696116c11b908d205203940968e4d02620694779855103a207540b080a5028a14f438786ad0ff61da419d445b853a06540358357046e40a4072872d196239340638037034a04c4779855103a207540b080d9028a3bc4388870f0e1a1fa43fd87f90dc61bd437480650136116c041472d853a065403583030e5940a614e806b1b82321c1818fef04da40a41284b4b89e62d2a880d1011c3e0bb46bc510180d6065487e90ff9d763ad46d88cad05260c0c072826d0292094483dd07b0e2543f6035829d05da371c6e08c87046e031c18181df04da40d412950fb8f6e1dba846c29d032a42a487d8fee8e5b3fbc0a4908d0e5943ee39487e90ed543e611b8f00a1ef3b1c1768dd2a1eb01cc0d590e6a1e703ac01950f183c20acc80150ef8142029429f5049a092094a876c0cf086a026a37cc6f9013543ae1b782f4a1d3036c22380b8a1cf036c872c4490171) (ReplayFast.packedGroup 6 0x32c0b5803f1fd1402e8058133025a34bc8438dc0a1470b6c182500b8522077c85180372015428e0998c6d210e04b46435085882a020a817c0a301420d22805c0cb02ca3fa61368fc08e533efc3ff8fe91c4632640ef826d018208dc3944fe98136333c7d98e4c8fff026c3ff902f1ca33944099812d1a6a421c6e34f098b261a542f947ff81361ffc7f48d2f210e3704784812d1c993c260d18f089fd33fa40998e4c9fd33a940958dc09d4b068c0934b538eba1d6a3ffcfbf046e3a940688b531f7e1ffc04d4da186f63e9a3ffc0bb03be4214843812d201636843ff8269030a3fa2846c20d00620eaa842c0a1026604b40938ce6a0431f0437e86e10f1a40825a9cb531c313a967df82371d4941ee67e9087025a35e2752d07b1f7e026c7528019008e4134099812d19cd4086032800707813a9684290211d494216099812d2082339a83dc09b16a638640d18f0919fa049c0958d78a0e7129c08f5071856a18ea830c54f08e141660658728a0571af4814c35306320d42810c269203706140434e81a0520d22667cfbf046e2d4e7df81df018e3a045a9901b19492d4e7408fbf01362d4c05180d9018e077c810902b018e077c1478365210e406c0d181df1996321c0c980e5026233347bf806d04a61ce481390011fee050c21a81610a1e333a815c1a303be40ac636812b024e321a815c0c7203540260ef904704a63dfe18083489d4b031c3ff4b539f7e077c04d81a316a63a048154b53818e0a3c036826d006e2d4a740c0c71f7e026c75290591a1e3dfc05180a101aa39ec8438d8f01ca064c0ef828f00da1ffc134826b1c763fa40b08e8104a60c041a9834906aa40248574e818e72409c8008ff7028610d421b83011cfe3a0435e83529eff3a9404d8fbf20b2343c0c28047018e077c147808704d23dfa82cc12b2082363a82ac59f07a5405e73d9009886e10d474086bd1cfd3a967df809b205e031c80b90091d4940d60c981311fee357421a85511abd40c622a8538a05f03440d18365205b060c0e6502b9f6632f27b7cf6f0e6d40a615a86bea04332f480dc26d0e51406622a80b8a02f077c805c28f04d63dfa804c04901a20a240c180869feb1af415a83508fff077c394c28f1efd1a462c983ac8b231ffc394810b0b2203bc331869105f53efe7df8e41013604cc6939087025a36c27f7c0d50846022a7f4c047022a042c043808f005a03547de820c9fc342741274fd5808207747e0c08120e2093a092c06d04d607740924fbf81363b1c7d9c36505e93eb6355877b06b53e861c0837f0cc53e6e3aa87489f0f0a3c13581dd1eff40d41274f7982ce3be2777c29104623b66060804104ea3b62009c21b0e563fc47d286e51026047c217806500260edc1b98eee9edf410c8684f4b8d2a17c2785c5510aaa3bd421a8ef09ddf3e9c7774f09808e05fc784476984a6409c3b44ef981c61d9a76ed021078514660ce85188d9b01bc3664125851e0492747c2991d1d3b6603490188e4b01a439246df8d3a1b7a05fc0bf201539c621c90da8ecf0a643b3424d80da093222fc0c908bd203614990a6901301bc85a4807853a4312402c43b2035200634e9030869b1a741a647ff809a3eb23fdc05721d11fe621990bc8fe301a486047e9852e40b23f0c6a320a91f7e02682048fbb1a747f047db8d3a3f522fec69f0bf917ee34f85fa8bf31a7c2fc44e58d4213920a1c06b028502160348084849f01b4127414580d605120a4c06b02910206034808087ef01bc1fb414780d6051a1fac06f07e90fe603783f8810701a404142e98cd60ba2173c66b05cd0bae33582ea892319a4248448f8cd2123a246c66909190b9633582e484a701b412943fb80de0fea345c6650d151ac634e86b0860b1a8c18244e98d4213a2273c6a109cd0c263518308860f1a8c183468f8cca1a3a245c66909151ace34e86b28b1b199c2c645898cce16222c5c6670b151d663f887588faf20043ff46cf8fd21b3a390c7e90e411f063fc90b28d8f1fe4363478f8ff21f5a3bec7f90f1d1dee3be877a8ecb1df43b247538efa1d4a38ec77d0e391c2e3be870a8f7f1f043df47a58f821e923cac7c10f291c6e3e0871a8fab1f843ea47c78fc21f1a369c80d0da51f4640687d08ee31dc43ef47b98ee21ee23cec7710f391ede3db87dc8f9f1edc3e747238f6e1c8a3dac7db0f691b2e3fd86ca8e3f1fec38f46ab90121aaa401c8070d551ffe3ff86aa8fcf201435547e390061aaa32ac7e70ca91b4e3f1865480271b4c00946cf8d9e004a365c6cb00251b1e36380129c3f0c0c0ca8299066d32b622390d4844f015411347418cd6416239dc6a121091ad634e86b48e6b01d47df473380ea3f02394c04d1f6509fe03a827e8e27015c7c346e381b23e6a203c077080d023e038808e811701c4045440980aa3de21e8c077081108ae02a822a84530154114422d80aa08b2133c07504cd098603a826084c701d4131426580ea09921e7c0751efd02260388088810f01c4043408d80e20232091c05302450f360398f6e82b301cc0ac415780e6055a0aec07302b90b0602b83ce857b015c1e8425187063e82117c055045d026e160809b1db6399c09990631a950496399824e81370b0404d81251c4a3aec7718cb500d6065414e830303be094c39d87b70e2a3b6484986e2824b0a4c76d81251c3e))) (q (ReplayFast.packedGroup 6 0x349c001851d028e06bc6b080e7025a06bc6e9833981660b2e1b490c0828f1bd42248f13052e077c6b0830304a61ce4800876d01ce04dc0968dfb0a9e0b2c3568339036e051c1a7c4df0a6d0b2e2a784490a79039e0ef82970606094c39c876d1b1e039409882ed0df639f419e84df0a9e14d2001c29703be01b400182a701ce02840c481ad03620d3c0968dd321ee0b2a1a7c2a700da18e472d82cb90260d8c6ae40e78006147407386f5054e0a5c0ef806d20160d3c0968dd321ee0b2a1a7c2a7052e077c03686391cb60b2e40983632179039e28e909b00060a9c14b81df00da402c0738813213a093c134834f025a0b2c6e9434f83be0a5c0368813213a093c13482a71cb60b2e1b182cc81cf0a9c073812d1ba616441b186bd06a1039e217900b054e363c80b80e51cb60d8c1a7853f0602347a001c51d20c614740018f1303be0adc6b081b32092142c073812d1ba60da484140e783be0a5c18182530e721db439b90111cf6363c21980e502620bb437d811f1c3e0cf433a847b09520d743bd87ae80071bd4789829703be01b46b083032092000c87b80e5025a0bb437d85191cfd000e0ef82971ac20c0c129909d0dde1ce48008f13209210bc2858d5f06aa38a409681b71bf2310461f85910ece051c21982a90006039c6f782cb01a6321c747808304e6105c7c142cb80ae02e403882cb190d38a60ef82970606094c39c876d085e363c07282ed0df60cf426f8de58d5a14fa6b0ce67025a377a6afc29703be0c0c8248253085e1ce4800876d1c3e0ce417686ad1b1e14fc26f8149028e13d406f816102ca11f40868047190d347e26f86fa8a3b077c14b851d05ea379231cce7b086a39fa28ecde50ed20d541b18f131ac20c0c8248d5f04a602cc0d787390eda0ce428e86ad085e18e468f4de59a7e04cc72d451d81c604cc37d851d1cfd35866a581331ccd357e0299049085e048c013801901be3b4c3b380d302c202e416380868ed31da46c7813319cd1da6095812d1a1d060e693803f0306357c67e8d611c6a38a43b480d7016a06846bc8131215638da6b0cd5f19fa38a46b08e3303461da26b0ce290ed2035c05981a51c7210d46b081a11af1358614b81df00da06648044d5f825642ca165d09f1d1d060e01f8d2703060b2c0c180d706ce068c65342cb8596035c85087689abb42747ea476981ae329a2c8cdf9086e37fa165c29703be0dbc3b48f1c8307035c6ae87290342060c15383670595060e6ae8729034216440c180d7052e077c78e8303032a4124129842f0e7240041b68d6121da429a6aec18301ae0dbc6af81a303aa1554093870d9aba04ac3864d5d99ce04c46ae4d5f86de035c0ef8d610596077c0c481a1034a357c071812b026a377c6fd87670aaa05840e84d5f852e077c0368d4b19ce39046af4d6181ae02cc15481cd03aa05842aa85531a3e038c09a87671e91347e6a58d611abe065422190488307035c75d81828e5316446e941838306077c78e90a703be0a5c0c18f1d0606094c39c9001032a164406b836d0e5202cc0d08d1f1bca41aa394c1831e3a0db40ef80d7039a058478b4591825634fa0c1c0d706de060c15381a305970b2c0e6418386de035c14b81df030616446a58729198916461b780d70606094c813903521523de40b090ad0b2140d6036812b21ce356c0b0903503a1060e1b780d721d641bc68f8d4b0256060c6ef4d1f852e077c18181952092094c21787370e72410c8008d1f21da06840d290f79bf210d46fe50ed80e2073405c80531bc9347e09582ed1a3e08cc86850eb81ae02cc81650e781ca04ac3b38d4a9dc70a9c1684e41860636c607282ed0a321bea653c18103991da618187691dc516463b38ca701c616446364d27a1ce3904099812d1a4e418c6d84387870e0e1433150e9834240e2873cec721d600fa7fdc06d05323fea824c06d05320c0c8244ff39fe6087286dd091190d0a1e1439052a1af396c86ac2a721930d8c860418383063de2090c1df0241431622383d2a03b068c80e42cb86460b2a7b7cf6f04a5430606d82d2a17b42741278269059942d602981ad017142ce76d8d788e53059c394826905a942be1b790ad85060b52853d0a719793de60d090c8994f329c7bc8d1ea153321c7bc8ce6a14f3de469f5009a0123fda7eacfd5059541ee2b68594a0e306b415383630691402e0c581931b1d402616590271fab09a41274e2986de38a27e0c2a905953efe15482ce9e2f1d9c0718d3e9e2b06540c98dde9e2706540c58e669e230d9c15390749e03154c0e94ee386aa0dbc70f909121ed3aee153836705a53a6e0d883489ca30c0c0ca81429c4b0d8c15382d29b8f0a9c0d890e68c7318ec31c85730c11026e1ba83c0807f00fc04d8f009a6b00bc7d3409b807e026c77343b588ae0ed2667c453057932d62b68608813700fc7148ccf007e026c099812d1a7e421c6e947ff86f61c3e2298fa6876b1af4838403f81361ffc01f8ebb076a39422c8c26f1fa90ed67718e2500d632d41b280bd006e3efc69a90871b8e064c072859102623c4c0c081a303be0a5c0e881cd0aaa154405180a51e223c5480484350dc21e1c85880650d9e167c1da83730e1d1646119823b1d363c5c02681810b213efe0d1812b024e371a394c037017a3f0201fc7ff01363efc14887292016388c64c81df20f6) (q (ReplayFast.packedGroup 6 0x21d616e807500e621d417387491f9a21dc08e82ed119a04fc678487799b60c0c669487580e621dc43a813f023a334a7e6c2dd0eaa1d74183813f119a383e33e8fcc898f009c00b810b015200a48018b53014e01dc03984f309ea142c23a84c70a520d4c16e879f10ea236417383350ea233843d281310919131e16e8027002e042c053809d039e404470782e70ea21e94263848ca0231e7c4684fc788ee12dc2464e0f906e131c0dc8d131a021a5411d8d168f3f141c33e811d096e040c255879f091938362468c8d85ce31e63a987a6988b11f427a47d58faa0bb46698d6f02d631e25a9c0a7004e048a2d5c5ab0cc51f5603880731c1a33c40b58c8c86131a8c03a8073061231145a947638c22092c18485fb0faa1d8a679c7e70f8e1622647c07100ea01cc6478e0f02d633ca470c8e1066a221a377c4390ddd222e178888b0d1522ee45e8cb511753c7609f88dc90f71a8c3eb485b90b6184443d48ed91da18444344c9f8d463c72649c07100e6327c6494f498ce6404264fcf491a12059c64f4e139f8e2042649cc931c2533de3a98cf6a02f01c40398e11192205ac67a501185e2402e346888b8dba1fda444c07700ea184430a88891115402623884289fbf142c19a8800911332d44444fd59f360bc268fcd1f0fc53e0e6d8848a9ef31a843eb4f6f8f861f5c324858a99ef1fdc3454c9399ee05ac6494f4982c605946334f47854a3c5279ac66b0e961f5c13c82ea9e3b1844125875b0eba0c1278bc06d051e204a78ac1e10451377e6ef832301113c4e21c8379078e433c1fd4f0b887a0de42d383c69e03169c1e24ef984823b3a77bc29d033a1e1a77ac23303b607f2779c0d71de3068c05c4eeb81ae3b9e0d280b89da7115415e4ebb888e11ba75ac2a304f63a960f182609d2b068c15383670691202e40587ea9d1f3dec3454e7f8cca41947b64e7d98e204c462b47b38f66139a73dc2f50d35399e06c80d118dd0fd627083f49cb701340884e4d854e0d22720c7bf100518862fb86209c7701d415680b89c73181c7d840e181c2039462c4e3780a2164c1054e35851e0774135824e9c6711042d083c29c53069c0788122875f11341d747bd83520c4c156834887af0c4c39942d589fe151c3dd87bd0f421fbc248848d07ae191434442cd85aa028c1664e239f861dda586cb0d1c3327442ef8b029bff11dc258848c9bfb03ac0ab410f822a00640874dfb88fa12626fcc4d51af10ebe1c183d2874f0e9c00e83ae9bbf03540454dd3809610846e0c37d075136c63d288029af311f424d45fd8c1a17f2327c7a10f861624327848a9ac311f424e4d5f85b20cc4178437f8cba165c2ca805106fe0ea26aec39f0b35352e28584f09a7f15b43024d2f880213ba38dc71b1005349e0a884f09a3f1e8c2464d0f8cda1a3267ec5710ade00ca666c47d09dd332e32c84ee8f1313e43c44cc5a0d20d6a658c1c7038602e2652c4b50f5d096e12d860699331aac320868c990f41943444c4185b60c2261fc1e304c517f6037806d0bf91ebe832868c8bfb15942fe478988f213a23b4c78b20463fc43c3800b04391d9e037843d0f811ce603880d10171081600c82048e53012c044470d809a082a37dc0d91e011bbe1bc83e30c730f0c86e80648b23069406c90e48a6b129c4028789023d14761498357066d13ae01e80c704820fa403244a98ae6181220bc29306ae204c87d8336879b0aa4142c44b0c6d060e07890928243069c078815681cf13ac1e6405f8b42187a02cc0eb033e05cc0ab403f8186010c20a80848027055c0ad80f909dd000e01f80031d6a004c7268133025a34bc8318dc080273b9c1b7805900be004c11d8ef721220bfc6e0869502623bca02fc0bd050e32c2009c059002642446e040139c46016402f8cb1006e01ac0c980e501ce004c7ef8eea80270a7400940e783b2076c74a82830fbd017e1b780d700d6414c0bf901d050a3de47758e951b823c5414e81db00760394009c2ed0025016606b8d2f025604d46e08ef300b208cc8578e9480b3388c06b836f034207542a88ef5032e155477880c91ef23c2c697803900d60c748388eeb053a1f04370806507da41dc77b4003807e349c00180bb00be03140648059017a039c73d8ca51cb6386414b81df0242060c8318d8e8307051c86a8e66828f0a5c0ef830305da3dba090ce190ed2343c0908e67209a41c400c831b063a021a090c0e306061d9c129816102021cdc83587211c7607f4134808700324252073c0e70242051c1438cbc828f048439481a1028e0db481c41479a7e04d479a412186de048464c828719fa04ac09a8d7921d238da090c36f03be048414390db01ca04c4666855503aa07440d181610ece3312090c1df028e06840ea8555024231b409a8ccc82430a5c75281211a9604d47a441478e1a15540ea81d1034605848738ce71df2377a073cccb01ce37e409582871ab5039e71a82971d4a04847a340038306000c70c8133025a33f48318d788007060c693803f0a3a000c0739087054e435c09690c91ba5039e01f8d270306000c28e80e7028d06ce06d82ce828f051c83181b2828f1bd478980db052e077c6b083032092094c217909d0dde051c0968dfd088610fc6ff8def05521fec038846f190e103401b81650105051e181829703be01b46c78db11cfd039e0c18f13007e) (ReplayFast.packedGroup 6 0x20fc27983530aa21f52138c07700e62374469883d09e613d418488c680f70cd4138807b00ee01cc41f84f309ea236446583098a1611d43cf4271907a13547ce88e080f70c9c236832111c219fc03d869b0aa21b0a124c2dd0152029c03a83050ec21e8c77283530cfe20fc34d88cd09aa2304123c50702063f1a09ec27111e1019e190813d00ce131c123883d049220a2123c0671052019c12342498156029c03988cd0a6e138a123c4c700e200ac00b885f117e22943b288b700fe0e3c1d48cb8827b01dc039850b09e6019c2638321027a2334236807700e601d400184e1014e027403988d1192620a209ec8cd10be01d4039824b105204fc710407d80e201cc03e88b9113e13846bd83e51ae9019e190806680fb01f4644840f190501f620884131bcd01ee013801702161f52033c0ab014e0c2429b888f098e2d4c04e802b00e63e9c0e7881f023a35cc033882d0a1a20aa033c19700ee01c40338075027e04f443088db0a2206e46c18c7b1b1e3634123824900f601f41bc8ff8903f04746ec44e3827e38ba236c0a908bb00a48014309911e01dc039883d09e613d4285847510d21d94055809d00ee01c4015801700ea11b41d48309104e230c45a88a100fe11746598cc704960e4440f43098eca208435184e309fe0c223b2c0ab013a01dc038900889c7404441643098cd236c44398dfe84e739042a44271911e2d4c2638869064209c441988750cca02a40388075005201cc27e813f05ba1a8c7108c911ae609cc3558765060e0bb48018e1c84e321a42638321106609c4464824b0c220b740388027002e01d42838309195e059c0868d2c84e321a4138832110661994351807700ea138c46188e50a0e32d447186150d561d4c441887889c721a42638321106601dc038807500e6138c4638cb50e76231445a861500fe1424648813f118220fc2798fdf1195138e19088330d46141c27186730cca23b43eb87ed09961a32271c869098e0c8441985070e7601dc03a80730c12197427a84e28e7701dc03a8cb500e200ac00b8c4489cb186436244e385ba1a8c038807309c622f44118cda89c719cc33280a900ee01c403a802900e618242b085730452000c272861700fe3e0464884e311bd139627288b51f0211e445c46558caa17ee3d2848a84e321a42fd873b10b609c2441c1fb0e81216e41e86650d4601dc03a8321105613dc7c287ed0fae184430a8831196a20ba138c32104e1207e4638cb5118909c6263873b0ce61994351807100ea209c27f84c5103e1a343f6874b0fae1d0413c8271195d208630b84e48e770c8441045fb90d21994351850310b617ec44488830eb620f43d88887027e1cec44245fb90b6140c43486650d46239c30a87d70fda17ec7b684bb117d17ee434885b0cca140c35188e70c2a1f5c3f686ab0eca0b7441e85fb060e04fc7b684bb119917ee41e85fb027e237a2fdc83d11be0cd4193883d10d2216c2fd85030cca1a8c47386150eb61ec42a080ab014e01dc03a873b11b214dc36186570c11327e31d860a8bf7199428186a311ce18543ad87b105ba19cc0b0854119c220f42fd88dd10461cec46945fb8d4618543ad87d105ba02ac053824b0aca327c18485fb064e04fc30c88e10a6e1b12670c6a30c2a1d6c03b8073118e092c2b283090da604fc23a84f51181239e28186650d46239c3eb87ed1f09336e03f8c9091cf01dc03880750c2e184427288e7196a231c1cf842a90b7140c43486650d46131c262885b19b619cc34687ed0fae18544734cdb898a140c33288890fae1fb434686711109216e28184c519b61e9424481610d4601c4013801710b6041c089848d0c8a1a346328f350fd9216e03b8075196a131428186650d46223c7b687ed10b61f5a66dc6650d461fd44018f6d1111326e6838cf502ca3192649c1cf03723842647c74b1f5131161d6842a91770b9c41bc7530fee1a323eac83719260c0c3ea48998f8e1d3a44bc2d902020b9a440c2d905cd21f63db881290ef199419a834c8fab01c403987d51925079e0f3874090eb20f446f486d8fda1d2c3a0484d8aca162a263c4c705f520fe03b80730a5213ca41bc075191e20dc0b281671a0520de647807100ea31840b18c9a90473c7441844e580ee01d430886151175131e19084c687e70fcc272481b88f21232263c4c71036040441b806310e1131e013801702162d4c03a8073098e2084411881f05ba0b9c3a4875510520b74684483d80ee01cc62244c7907a009c00b810b015200a48018b5300e201cc263883f1132047466c8cf1046e0dbc66e44c7907a009c00b810b015200a4801809d16a6029c038807500e621dc08e84c7039e21b443a884c90db06e446844c7907a131c0138017021637e466d483d907a018c44044c790e6131c43e882110da220c16d82e70ea21e942838fc7110921de43b8cf106ca3382439c897020604044394897903e041441344c780ee01cc44b84c70a0e13e4411881f10560b7417384f509e61d2423a88290a161ea433e811d096e12aa44bc027002e042c5a9807500e6225c43982dd05ce1d243aa88bf1a1319f408e887705e1131e263881a90eb340466a82ed046e34241b18d049037206c0318824898f131c41f80631125131e0138017021602a4014900316a6131c43a4cf199a6315c0b28cd499b72d4c05480292006)))) (q (q (ReplayFast.packedGroup 6 0x9400a869085ab216416a884890df164c43948439086385c0b38ca2908705ac0b18c969073230c1f5811909b6236a418c12d1cd1206602b80531b1a04ac68646d78cda1ac2266c4010c0912e626684b911ad1b2619082f88d371fb4349c74b05c9135e26d81198d261a6c41c84d70d2a0464057809f00ae01541ef8ec510aa0b4c43a4119815a20e404f81d50d36135c34a869300ae01540298819117221fc72c8e3f1b0e398421982ed0192046408e8e571fea399414f86d71e01135e0568839013e075434d8055114e1b24096812b09ae227443788a1092e210c44682eb0e961dd41ae82b7048220c2364c8a7015a20e404f81d50d2622e406480b1015a015c02a80531b2a365c6c68d810a7a08ec21985a50d9222ac454821c91570044002863891530a7c14e8d990d7a3622453c0ad1072027c0ea869300ae014c1f683df114737dc0968e78913719fc34c488d83e207e42ce88a8910f0f946f1487d80a622f241cc69b10721a5434984d7115e0f7c1f2805700a63744794812b092e34f226bc4d70d35045e08c81171ff121061ef83e51e5120e6349883907be015c02983ed00c6221c6fb483990fe014c44d8055108620e46d58db904820da46d4483990de014c00a80231086085c455868110fa22a410581f90476369a34dc053114e1a6c41c869710fe2104451811d1c0d20e642a869b114e0154029887f1072223444d8db49073215441c88a700aa005401188c5041623044648e9306de08f475f48c1846608dc465836f1d3920e645382f511811a6e453869311ba1a6c46f805700aa014c1ef88db1be63b5c1b28f4500c60bb441c48df815a027c0ea88da91bb015c1ef8f6291b7015c02983df11b337cc469c12d1ce9234623b848a911b17a444648cf80ae0154746823d1d712236446821711d1233644c82e4918f08dc42a46938d260bd446348cb80a636940968e3c919301540298db5025a3912349c69300aa232445388691dbd232646488a7914e233c26788a2914f12f426088a6908302c405688409193231c349886900a6380444382371e320dbc0968e82918f1a4c462469b816202b434d48c5816202b402988c102621a6c6ec48c1816202b479e869b8d36210633f853c8d2702c405688410a7a1a4a45ec8bd025a04cc66f48bd9a0e04ac6c348a180ae343468b88a1118122d61118703023d223e0108015022121ae0958dd48d2702b404f805310d61a5434988b503aa21a4701888f110d22d6435869500aa014c45a88bd1b6d22d602b88b4918702b404f81d50642073a45ac12d116a3a2473b88c187c6210a45fc12b025a345245ec05700a6382c6fa83e30476210a40ac77b102922e645381bf1139220e096813319d12106441869500ae014c420884310d2221c6f883e31c0921064418695108219fc058809f08e2223a44dc11d1145223e00a8023111e082c43e805500a6018c43f88ab042e3b846d98241025a3af41b7889a9083210445c88bd037e018c45348bd80c6227245cc0ad013e0754058847111352106056809f03aa015c4278843108206fc4348e7307c63a1245bc0af013e0b4a45ac0551c8e08ec74448a180aa345c11d8d00913f31e47d4489b80aa390c11d8e84911f0154447823f04763a42447c0551dc208cc7584883816202bc04f805500a611c46ea8ec91106221c11b8f0311130c7c16748879096047441c4885846e08cc74b4883815a027c0ea80531baa04b472e487d80ae015443cc56b0b9121d602b82371dfd21ce00a8023041521ae79c88698162027c238451d831e1472432c2912161218e364821c90c31dcc1ad485f83b6217614f821c90b71e043c9483388aa0f4a418ce55046e3922417c0b5014a0752416c42110570df4203482989c20522413c19d054242e2412c19301ca047a411c19b1025208614b82228e7b066408f42bb80de17dc0ef82bb043a208439742bb8576093c39e88218ee2187a15dc2bb10fa187a40fc3a5009a166a40ec1cb08d215723eac4510bfe0e2c1e8479f8ce219cc5a34765996215723b0c055045200a405c473b8fda1f0c2c4461b8d061afa288c39309c715942c4446d8c8a191c706438f88fa154c2aa84f100b235e2184c66d0d1109c6200842a8493165c2ca80511b81079e198835a811f012c047413d863e000a03ec66b03cd01ee7598ec70bee3b42033c6810d31005e7f980648007226c2638b53111e019c190813d0006217c00b869b071e01ec4324017903a01dc013801700e61354086885d08ee040c08e879f19a6339c28584e109e6218203dc5f5015602a405386810cfe218c31e835310d6186c19a8f268007131c1908b53000620a403d8831049601d408e8dbc80f720a403b802b002e01d465a838f105e1a6c26a8827104a0eb408e83931b9d000e263846d06422d4c05580a700e601ec26f813f00061a6c33f838f0a7e38bc03e824b11a6146c477407d80ea01cc710400380e601c4648807f004e005c03a84d5021a405c2aa85511c5e000c03e88bd116e092c08e8d7080fb01dc03884288007005c03b802b00ea01cc2fa8cb50e76000c1d688b7023a01f203dc4c708da0c845a9807b0492092c138838f0d36135439d8308871f02ac054807700ea195c340867f193d0c265a98071004e005c0868309119a230445c807f0206047462b430996a602a4053807700e6) (q (ReplayFast.packedGroup 6 0x23641dc8855084610846948d371ab601bc1bc811690ab31bc2aa884f825a316a1dcc43f081a0b2c0cd869511b2213c2aa80bd006e066c02a85f30b262154031812d1a020ee467f4855825a3412427c8751a6d0b2e206843f015e014c67484230aaa315c66a8191109e0b2c66e484f80a602f401b83e319de015466c8015004608dc14883b90e4a215466b42198daa212c08c80530432129c4348ce884331b5408c884b087e1c3402a805307c6213c4348ce91a52066c4468c6f0842356c1bc88d91a6e01bc08bc291046e031c3c3805d2046045c1e3800f0432403a446c869081a21d446c8d3690eb02f401b80551a520054011823705220ee43928d2110ab09a42c98208909f02c404f88748dab0f7c42544638daa118a425c70d05a2046402b884b109e354c02b83ed1ab2223434a805319ca066c21a80c900aa349444e88550f0e410c2f985931a3a08cc0ed812d0436343417682f906ca352244ec05700a6339444e805707da356434a850b015a027c26c849309e20dac450c1770399223602a80571a4a0a4414e8d331a920d8c45b48558162015c034806f18d620b46a8484f917e0b42425c2d110d222fc02b855500a62274672470d8e1a213c447470d8e1a0b44058809f1095213e38682d10162027c24b884b909642ac683484b80a604b466f470d85a21c3445f8d408e1b0f7c1688057117e34f22e5c6710d190b4608c885511d2232402b805305a222842e583eb1be23c34251884a8b97015c42788a10a16014c0118f5d1e1e37cc1f28f4f0b9622342ab88b911a50b46285802305a20f641f083df1eaa3c642e58eaf0aae1c32474c1190a16014c4348c9307c2325c4748cea992f046441c8c93823221a4285805700a6324c4748ce499270464434850b00ae04c44748d54988b1a2c7ec82e6909708dc42548f186d6156a444c0af013e222486048e786de4302464c057119235541f58d5291930f841ef8d6290ab0464464885511b30da445b48d5894e212a464c50b016202bc04f84710ab60db4860485580ae21541f083df1e6d215679883eb1e5d20e625388d4906320c47a783ef1ea520c61f383e91ec913761ec83e307c23d6a168c3e107be0f8c7b3411990720464057809f0042005446584dd05a1046641c883102320f841ec805311ca2154736812d1bd1231e0ef90b090ab20e4418811907c223941f1805310aa3a1c0968e0890ab20e4418811907c20154029802310aa372c6da85cb046e369446588e1191609d441a4855907220c408c83e111ca21540968e5290ab20e4418811907c2239446388c8823320e408c883111ce20e408c883111d2015c029855310aa2362451c297203d21561f78119107220c4474855300ae014c45183e7023220e441888e90aa6015c42a8e6911db015c029812d1bc5215641c80230b9623b442a88ef856e08dc46748ed8042005426e805700a622dc0988dc491d323942ad48e78abe239601080150302042a471c27520650ee614881db04ea0ee2470c09f002a406a1dcc725010a0ee437688dfa086087246ec23110c9236e33f86968fbf0c7c3ef48d799ee2202465c021002a0c8c08542d58d2a008400a82d4918b02bc04f82ce91831a5416a481b89f2206a418c11900ae014c41883e507b223047af8df10aa204b473948c180ae014c2a785551bea04b473b4831907220c408c4837906e3ea245fc497111d20c601080151fc6015c02988bf07be3d446f18551106122fe45f8f571bce15440968e6a917f153c2aa8deb025a39ba45cc0ad013e015c0e781d502c205fc1aa8eef199122a632382e6914f1fb43a588809143015c02a8ed707d63b52446cead07d63aaa427c84f07d60fb47b2484f9eba0fbc7b048399072046608c884e907320e402b888d1aa60fac6aa8d5700a633942a8889d825a3432446c0571072355c0298ce510d2153c0988d54907302c404f83df07c60f8441c8d6b1ace41846b64839823220e443483d907be22346a7484f80c6213a446c88d10de3482446c0551a5208cc427483987c20f7c0298839111a358c2a888831a212236029854f0aa621fe675812d1a2520e60298d691aca33b42aa88be8a971a2436987ea8233150408c44dd8642042a26bc56b0b2d12e62f985f10ad6166a08bc29110263fc408b821a85ab1b24085411989ae13742e7883909720f8408c868f0fea1efc16a854a90b31e4439342d58162027c0298471025a380208cc4b907c20f6426e82d510720464058809f00aa008c2388edf1eaa172c757823310b11c3602a8edf052208cc0298e01015a027c0968e83039e07540b0817f06aa3b6466845cb8b261c3225cc119097220e4058809f00ae223226ec2d5107202c404f80570b9621fc1f783e909ba22362388f5c89bb0464058809f00ae13742388f4c90ff046425c80570232136c7b245cb82320f641f183e10b96136c7ad45cb87c20f8c16a8839023202c404f84dd08e23d9a16ac8390162027c16a85cb07c621d62388d668d231d2c17545cb907202c404f80570d21171e2e586570b8d0b5641c80b1013e015c16a869188e2354a16ac83907b20f844348d4f05aa1a4408c85f2908f02b404f81d48d23015469485cf02320e7c2c98d2104662164423868f0a023eda16ac3e107b221a46a780551a5204643488d2104660b52439c8691e5e21261ec8f2c8d23) (ReplayFast.packedGroup 6 0x1a3446cc7ed0e961e8446c474d8e9a22024edc69d13b522a63eb87e30fda3f0c454868a992f17a42b58c968e371c6c0b841178bd2045a64bc6810b851a4634887ec9927033c7eb480b90161a32645c32b171112ce1c984b28dab12c408381bd0daa221a453c8a71ed932266628f6c8407080c2cd4c838fde417263dcfc305cd31e60cf80b893b71f5c3f6905c92fb1d7c7b443098d3a1f5c3f6830891df0a8c16948ed8fda1a22474cc7905d523960de816e91c307a4155826691bb19fc36141d3833e074a46cc48d11ab194c17348d38d3a19b43d748cfa0ca1a3a465c66d0ce62ada464c4bb0f5d22460288890918b03047f448c3832a3fea460c1952091022e2e8808a917f033c1614535833614d202fc44100bd20c60648e708e77116439d40858082021226ec4dd106120a60cb88288a23183428848b981864212455c0db1d7522761538ef2849b0a64126480d81962032404c4391011223e14d9044869b19941a6473580a21cd229dc1ab0a7505660d58158911b0aa47cb488986621f6a0d8c1b11fe9221e27f8dfe910703546ef46fb834a1bea3f8c0bd0fe109fe156827e81cf06ac07343cf85560f3a43ec37d093921d62d3883290e70544279486f83921572435c1510e4913a63d884e890d307848014863820a3f1a42ec2a50459082e0168019041521560f0822a909715b42cb4847818e20ca41cc0d5011920d622882af0c0218da419c8ab10c520860ef8820905b0134089481989f2141c282897c8e770f7c364473584f6164c0f182088e4b11f4278471f835637f2386c0c3086e1c92375c4fd1fb91ac63368f750d6118d62d988328c6707a439a453b889e13b429d43ff8aee0ffc30243b9877218cc48881f9123d18ce0fa81f7126d0ee6479890903f623d216ac633016e18d210cc04b010d07f603580e503263fe2056c6130b11022e33785630e761a2a01cc5630ba21a2c3f687c30fca1a942c440258b4e217200ac05301161c3401c83e107be3804434805300721c34045802504320f841ef8e01002a381c2a980818266364a00ac50b0ab60f8402983df1c020f646f4850b11e201546da83e31c1222246e58237002a322c056809f10de369413a81cd064620d201cc0390e1a022c01288c300a603f41ef8869077100e638682190116009416a83e307b2153c2aa80af015a014c01c80810316063c0c88d7d1bc20c34058c35f0691020602980ad00aa00846c58d811b2e365400a8695111221bc0cb819d18f636146bf8d6f1b1208dc186815702c202c201cc3e307b200e42a7855500a601540998d8b1b02365c6ca8015111210fc63d8d8500d202f411b82911fee1bac38f886f1afe076c13a8081020207f2390c6ed0e4207fa16ac08b0e1a20640298219004a03f41ef83e31c0a0b541dcc8831b210b5634a805310de368c1dc8dc900a601546d98233015a027c1b581cd05aa05840588c889033014c1ec83df1bcd1de627c847909151c3609580248dab1e843dd854c890f076c46e434f8a9e0d3a0acc4ed02b109fe185827e8843121c33142d18f7e1de210cc02502560864045805307c2375a10cc02501fa21f4045805307be086443542cb883a11ba045c02500a6015c045814582563742045c08b004a04ac02b8053026a37ca00ac09f002a108c6ef408b8daa009416583b900ae014c10c870d0d2a21bc168812b00c237c46e28d9f0fbe37742108c85028a022c0ba80e31aed1086029805700aa04ac6d78039013e01a413a80b102c204041de8ef51bea1c8421a8ef681630a4476c835505ed022e029805700aa36bc14882191be2027c00a814502ea02c46bb8715200201ac0ca87450df210c415f8def04d210840454145815a027c00a8eec8163014c02b80551b5e0a4405880af004605840ba8d7700d606547288145028636fc26f8301105a09846f7826908623fb41aa82d48fbf1a5484b408184ea0202386c12b00ae014c6f883ed1bed1b5616580250daa04ac02b8053110e37c236ac8690aa60864478805700a61b5409a812b1be51b562aa88468d931b241f283e91ec11b267a683ed1ea50ee61b788b685ab02b404f902c8597009416580fd10310b464778057119e08cc74c42cb8266009208cc595017f197424e402582320fa405f82d1004a0b2c2aa83b905aa014c02b812d1ba10b5602b8021002a0b546ac888f0216135436442d580ae014c16a812d19c90ee602b8021002a343472c88c11cf10b2e434802582320fa41f280bf004a0b4402b8f2f1aa63d84165869509710b2e34a80230fbe0bfa042c275010908662aa8868823302fc01280571a9a23b44728e68822f15ac2ca40bf80c60f7c1ec8119004a014c05f88d51bcd02fe10c83d9004a0b440298555017e338c0968d0a817f0b4410c8555022e01741ec8025023220e4206843f00a6362c02980551b5a008400a88cb02162384462817b1906370c6ba8069052202fa10cc3e307be0f6401282d100a60b2c10c83b9025a276c6f643b990d2239473542cb80ae21ca10cc8691a9d045e01283d907be02c404f8053022e11bc6f3411780c6235408c402585a2009400a81170752125c08c884b0162027c02983df08de20e4674411785a2008400a8fe30232212c38682d10daa0864165811707c6359c2aa812d1a2d045e168870d0232212c36a82190596129c0cd843f00aa))) (q (q (ReplayFast.packedGroup 6 0x1a8c16d86d290fb1d2c35182db10fa1b4a177c2dd06520bba45fc295117d36f63068dbc89c718342714085818202125c6c69d171939be15090a48073199c01c4417831e105a736c5a71dba00923e4c6670f9139ae3338f6e9cd313ec3f14c8d90c60b6c6464e658cfe1afc15a88dc9cc31a0c31886c09cbb041c7d44e599f8a3ea272bc1cb1c913316662868a9cab040445d4e5385523baa724c343068202e2723c5290ab9367e6cf8df49c8b06f42818548879f181c1e785cc80e301c403b842a9c87196432d80fa8adf15bc1ce85949c8314044644bbd8ae208042cb4b6596ca2ef271ec1a3030d388e1198ec09c070b6c7014e218fee1a226f9c1f51be5385e1358358971b1a843518b8c9c170e7423f849c9c1309ac851487f80ee21fa703c329060d3816198832b1485380e195830693d327a428289ea9827053c6094e0185fa3c826f1c56d0b2e378c02885949173010c45c4dff8352057a102c02d040921fe1be803286131994184408190fe04ac040424f8bee093a6fbc47d1ae1357e1588228973319dc6af4b6597320ca45b24df586560d6a6f9cd811c461d026f7c485029e37bc6c584f49bdf13bc27883d1029e3e8a6f6c14b09e137ae30b8a149ba319646b24b219ba22c825b5c32b1621275e6ef89d713b122165b588851d1522be26888ae9bd307d43a04de781ea198a6f1c56d0c12422c2cb4de180963fba31ec0a3014a18f25b5c23d16d5377e198833513c92dbe159822885770a7c15d4b2196de0cd45904ddd9e0e08dc7674dd59ed600cc084849a8daf142c36b4b6b910a3ada088c04f02212c765b5833516393746198832b162d373e07680ef0cc51a6617a86989b97090411d8eb6990728145f185d917d1304e24284f08daf320c36b4c0989060f42601cc09096e304a540ccaf0986300a535ca6b099212d45364a6b950212fc5354dc9973a047458c4dc58cda19cc5b14d5783f6355a6e1c5dd14e537060a884f49b7f155c2af852d196136f62b285f89b7317742ef8a049b6f0cc41ac4d278a52349a273c4e70eb536d62348467017136ce16c8db317fd232633288c89b6712bc24d80fd1ae9191e323858a9b63014484647ad8cea047444487ad095534762b2860d1a39202e336880a9b5f12ec2628a809b5b177c5194d1d8bbe34726d4c0cf08c1369e067829520651eae17387ab0955148637c87b50a411ece33a847b0a361ecc7e84d1183f634445204d599ab218443068a96909b07e44264da583f2270244cc74b10fa1f92426cc9f11322132466c1fb119a21326d1cfd31b3f388c17347078e961c1a6cccfcb08ae23726cac05720312fee33f8e7a94fb2fec53e4c8d820a32326c9c0f52129364634186c091a7199446944e78f62139a6c7c4b117993636285832711b934060828d009b17113c1e8454788b2142c2a3477f85b235d2363c6c70efe0e626c4c1f10b3315ac2cc4ca58ce232926c2c50b0d850ea600d80310751360e16c867305dd360615c83589a87375c0958d429aff113c2288cfe955b19cc3388aac9afb27442f18ad8919f199446748af8986134c5e44015802a22ba6bdc2df05c200ca6bbc57103dd35d63358fce99331fdc64c442d885a10aa6b8c4db093135be1cf8d6d86fa0f426b5c2df0ae2198a54eca9d0c1e184453f48d591aa139a6b4c4af093d21f623a865310f9359e0fa82e49acb17242e28d6388aa3e9a668c50109ee2fda43eccd109390e261c4887c99c307d464f4bff8ce6338254ecbff0c2e2a723d5c74b0f55308661085dd17c935666108615153931ee63d86410c9a22ea6abd05d0d273df43f686510d25191e32388cc9aab011c04346918d221a3a6a9c7190e3a3f0c355864d05d1354633587190e3a3f0c355864d05cd239628188e49a9f07ec0fc89b88e9b04040db874c9a9b07ec0fc89c295f7353449a84fd15f5353627b8503126531ee3328c7a8f5f19943d74c878cca321a6a4cf7b0d1134de23e84991af20df402783aa98f733843f1864718f534ce1c680fd09392fe62578bf911012b9657285010a0625fa5fcc0fd1af1241e284890695cb2fe4284899c95c72b94571850912692b962808503125d24de5728509126d34a623e8051009a127236cc6d90d1534963068e8f09c51f2630a87d68bf717ec3e4457f8afe3e02690c051075934760fb8f7c9a2b03440434d1385b20ee41724ced99da1f22688c1f913890d1e0a9834709e2342632c86c29a0f158c33790569a0719a47c148038cd2340c4014d0583f61a6e34d8f6c9a071e944314d01991a218a67fc67f0d7d338e3378ce2993f0b641724bfb8c1a327a54ac451017129f654a86150c2629f254aca950c2e2fea64fc6110c1e29ea3cac65909e1106e401879508352eae2628107193d25865d5850912c133d60de8fac99e311142ab4c9f88da327a3a6c3310e9933b63d2849099d72204674cfd90d11339e242815509e1339622283d099c71744345448f91aa123a670c66b0f5d33761c1844d07a11f163e2858a8d370b6434d442d881611142164cdb8372258a239c54908e61a2266cc0770932126c1be90f299af03ac0854cd380b2156a644c331191112e625c859c919319c446442d185a20d72668c0fd05cd3326844868c998f19dc19886b299671a0c2e64c8399062042657c4b509922f32606c4c51819328e25a8af6993f) (ReplayFast.packedGroup 6 0x31923ecc0c900c9116e135845a8307063c0cc819518b6315c0c18c588a2b200462f81e1019e1e3c3cb87d9204611041ef8465001a167c115400d87be11043fc90bf078a003463685150a7631ca533c86918b90f761ee88c784a231aa45fc06d118d22463de8c58831706340c5880f94ce315a400c0cf053e08dc1ef88748fa310746b6471389da3ec21c1c441086e10f46358c6f18da0e0c3894487852242c424381df18ba09fe13f8c608e8f168c0008f5e802f06740ca8c7309da3162000c0010016005a2f2c59f00ae16fc2d98c5f18ea0a4411c801f0bca164463783ed0b421b7e0378431219517962d98c750b7e317c11c82910b3e0abc630806d03be42c43718c6f086216861288c6c8a7710cc29d87d90f1e408c3cb83c31b520dd420685a118d114ee0c48295019e10cc30f86230bea1ab42f283c320461e6c6d48465081a15046c5853b005e31640c985fd8246315a2f2c18906e63e7c2768c59032a062c6338c5b05620d841a845a19e1a13b462c81930837298462b400d86ea31a4006837300be31d414a80cf08661bf44098fd70f3a1dc484e840d08ca106c30f859f0b4e317c4488c5d1c6a08bc630441b8a020de41ba8c2b185a183c20d405f8e8e017c12088be80bf09043a385a107ba0a540678433185630b415f86df07861e2c81187cf0f6e1e6c2f285e700be188c75d8da908ca14043e4875b101e1f442fe87870666145c7ed46df852a033c3a382bf0b420f74219800d0dbe0f143c590230f9e1edc3cd87870bce188c75d8da908ca0ccc28b850110011b7e0068295019e1d1c15f85a107ba10cc6158c9b0f361f643c38da908ca188c75d85010a2a19d419986de9937001c06783dd21751d1e2d083dd052a033c21987430e7e1d1c811878f0f3a38cc1e2805f0c4636a4232837306f2144c2fa840d18da362c6394a679c523162530c189024d296e2d3837508820f1a2d5c5b10b5505ae0b58c9a948b29845228a5b066a299a530ce0514b20ca45304b659cbe04c46c34b2196422d92640c131026a04dc66a4c7d98fa09bc1358c8098fb31f41368d9c88273d946ad841318dd3d9620a840f18d93aae2078eab0bee1e643c883f69ec7013c0894eab881e3aaa7afc29f0476432a5d6c41f19b9188614d8620970f03dc0ab4b6b86622daa59fcb3f170e0ca45d642d1837e0b442a44f3984920e9a5f8c5070a122fc2375c1bd0dd5367e0838f389a733db47e48f689a37040463d4071873e01c240ac815111133d6137826d1a35308e32d865f0b85215e2818cf48d9304ac69c413d8cfa04747ea40ab85b6367a04ec5cf07c61b2200fc01f027a0bd200fc01f014e02ac04e80a908ba04f42e780a9013a0b4c6e588569087210c6114f5d90d2135a09ec31902793d5e05480a700060d22402c80521b220a2796c6830ae63cb2263c319098d3bb6018802f05c502fe1cf80bf1ab9138e2ee867109c5352627a8eed09dd138e6a484e29ea71aa4794c5df1e513d461fe852709dd15c603a80771969080e1d2820281a7034c04442018ae208046ae4dbd87e236f210fc1db0466087a7a7c67319ee327a328c65105c93bd620f80d51de933168328ce291db1854476472985220872211c4230e5126463398cc4927b2644082893c9e9b177c6084edf819e3b7a7a2c5730c0d3cf67678ddb05da3c9279cc5071ae93cd627a871f09dd23b60fd86468c9f193c4764f2d8c4e170a794c1f90c8d394e22b8e529aaf11f469745c58d06189c2e24c1f8cda18546ab485b86ee0fdc42d8398960b013c24c4305866a0b7418243f388f60fca0b5c16b160a307a70ac27501823eaa077c0eb01de13c20b5c16b183d21d622088749c230dbc8714cfb817a0192650c4470579325672486c2902b20540f34c918aae03642ad4c8b8cd2141c3eb4c27975e322c60a4167984e059c0b18ca0984f32540b58e14984731ac686816519f5307e64e816319212c160b38e108bab1c842ea8a3093a728a44e981fb13852ace0fa81f716091c863908c1f144d294e6118ab303ea294a611c1f903ee28d260fc5d114591c862ec85df183d175661185d5184d17862f08c228083010413a87210109117622e80b89e3b04dc0968dd684bb18a412e86069e3306a418980129e1f00b484a4f0d889e20aa781c04f02153c0634385f29deb11142374ef38ce619c45924eef814202d42374d6d888a35b276ec0191db90c1e16e83069ddb06ac0ab4ee1835e049a76fc2951fd622fa092cc6318ba04946304edd805e0eaa0a3cc6718ae316462f814718c13b6614782c29daf17a42cb4ed583d20aac8014ebf8ed20f0c75ec00d002242c275dc6110c3d3ae622186249d63100427a4eaf8a5213c2678c2b304591a4e2938cf109dd191e34986430c8d1a4e349868a8db71b6c2e54ead895e1a6a755c43108c10836028820c84e7140c139438b8cba13c427a838b1b153a7622784069d33199428489da9bbb014443f4dcb9b963772749c5a70b463cca423c291108d384e33b8e130fb53a460cf807301b2404a747c19f02ad3a362dd85389d130e0c7d88e390ae60f4a0acc075055602e2078c0f102b13a160cd90729d0715b43034e7b9d960bb47904d85864e361273cc0c700c920de338883684b715cc12d46b58cea384c35a4e778882076c7364e75820e2202739c3d91eb1124628384909ce3)) (q (ReplayFast.packedGroup 6 0x11446358c7318da138441483790c651b3e0108027019a02ec06480b9089631ba2e0c5bd0b82198a319c3fb0602361a28bc0cd024d0256146802d200602521eec02d20050b264148c6c85370c6c3198316812b317c14e829718ce31841858c5f0522318c0668027051a025414e8c67004202e414b8c61005a1ccc1648348812b317c14e8c67051a033404a8353052e318414e830b18cd025614f8c7708a231b422a8c6b06f2115c639829718c20a44631829d18ce025414680df005a18ac131826704f60c041898c5d18b2076c414871100761b3a12bc031058100a62d1829f04760874397879d0ee2145a011c02d019a17f421b80c90b3e00c4412802318be07a42dd8c6118ea01b414d88130f821edc3cb861f0bea17dc636844d07a210341ee8460804720940148023019a095c036806f18c231b4151844d111b3aec05c4257853e10dc06481d9019a1e1c4099043213a088c1768c6518ce0a9c1b1834906020b34134825721023182412c0290046066c0c6819918e6316c63384531139203614f84a70b4e2092150c43705421e1a2acc18318cd15161518d62894308dc73c43db855241421eac3d52049093e14d824e8673167c19c838990ba317a19cc59f0866032406685a718ee115c1548637076a17d46338339219a02e4630807303be230462c433980a6315c632888d109d07ae036826b206504de7f88820819b04dc19c8c6f019a31ac05a83e51cdd069e31a8c74826f0ce46378137086231b406688c6826f128462d813700d631640d38f0c826f0ce463780c907b607ac62f8189026e31d411d8eb9219504de0668c6b071231dc2d98c651e9604da250c33918de03241ed81eb18be06240cf81a318b2319c035829d219608dc632838918c6223463b43db8b3e033463580b5057903360f58c5f101a315c0d68c67053a06240d38c5900d60ce463781a118b603341ef84330f0e408c1ed85450b4e128463b454590660f0c119823b06ea31746328c751e1231a2250c80d18ae07ac62f81ad035e02d4059859f0b4a18ec63a88dd0be1026e1ea809a87b70ce4637880d18ae068462d81af18e61514638855907b612845e4480d909e0ce4637843303d6317c0cf81a5034631646398c670192129c40343399c223c3c62b81a118b603140d38c5900d606bc63981eb18be0a744738c75031202d409b8c650d2a3dec635843f0f821cfc19c8c63046e2032787c0b5014204dc75fc12d2156316a6b1c27b0365239e47380c518b602d405090ab026d239e47381eb18be08ec0c48d6318d616941f18ebf1d730a74708ce1118cd358e0f58c5f0476239c0c4825118da01bc1c48c771c22319c75c8c571ac600bc84a4eb9853a0bb4806859f1da538460d181ad1c2139be6d08c6891cf39bc639843f11ce31aa737c1af034a38464278c5691cf10ec2d047b5852a0b0a0f5c1eb01663c3a3a3c5bb045107ae0f5838918ed07ae05990031e1a07840f48c6103d61d1c0508c5b033e068c62c831718ce31941818e1118c23174631828b04d626b23a3c0b3200607841c48c7718ba08f47cf8c628a47400c62f4389871204de6388e7d026e068462d43898712239c62d4389816604b462b83891e1e317a1c4c0b507061d1c63a812d18ae319434a80c5031206b463382a1034e316403586f90f6a204c3db81af18e61abc7378eb90bea31cc62c8189016a136c26c85410e4a148c2708c6d0712102a7bdcda11f4e13641c2849c9cdf167c2d382bd18d5239e1c180b30342067c0d281a318ae31646398c671ef6319462f8e6f018e032463188e718dd39be15086af00d6062405a86fd100e1dc4253862318d6167c15e4747870602cc3a38c5f1ef63c3c62b47478b4608ec14f81891cde315c0d08c5b018a1d1c1f183e907da31ac63483cb18dd39be14f8189025a316c0cf81a5034631646398c6700d60bb4110900d0e56031c3b68e6f18c53dee0968c5b18ca02840598f7b018e3e527bdc1a318ce0a840d28c730d5e110c0cf8c5900d6062405986fd0ee23dec3114f959f2a318a7cfc0a101663efc18f82d29f2f3b540368c609f0b09ec1674517853e08ec2178453088e11343118c7318de31b41f680c90dbe145c2324f839cce213a7c0cebb18c53dee2cf822c9e1f3c3c80148b58fb208fc2a9cfe518b914f6218837707ed04be1f480e187a60dec63440cf8b3e033c63782ab18c20a9463182b318ee0a3478b87b70c4602dc05986ad0d5e31cc29e85530a9e316c0978c70819f0aac630806d054a318c1598c77051a02dc05980cf086e1bf47fb87711ffa187c31185f70d5a1abc6368c730a7e137c2768c5901c20c0c0a4400f83320bb40048787201e410c00782228013002400588b49eeb0ac44008c5e9edf0a3415282a718be319c0ef82ed104b088c3818824857710f415d4f65851609ac11e89b09ebf0a3c13582be9e1b04b462b4de7824603cc6f341dd83ba0a5c119821c9d77035c4274e5f876a31da719c12d0bf9381625385fc9b3b1e0c204822f18d6167c2da83c507c631d26c5cfe718b9361e2fa82669adb167c31d4d5b87be0f84637854f18e1335603682990f0d024e0498097086610c421a843718d631b46398c7700ee0ebc72985e518c5203e0cd8197101d326e631823d019e0a5411782bf04d63182006c00d08c930b673383df047a00ec3ec4c2b86c6) (ReplayFast.packedGroup 6 0x1ac0a38c6b012a318c063834f0dfa1e34058845108ae112c6368c7318de06c61bc84a707be0f02058cc63018e145c62b8193012a01ac1a786fd0f723fdc813821f18be089c63282ed18ce05240128c77019a06c463982c918c240a410f8c5f03be051c635851718ae129c0c98095005e0334356852509be1384636840b0bea094c18080b08593051c635851718ae03340128c7718c60524113821f18be0bb46338c65036231cc2538027004202e40638193012a01ac1a786fd0f723fdc7fe80df005e0b24356852509be1384636860108150b26066863d06a6180418082c883630d7c0d8434f8a2e315c10f8c5f044e0bb46338c630292009463b814718d6033421f902b18e5089e6318149028e31ac28b8c570042009c066822718c6050c63380c7004a31dc28b8c57032601ac0a38c6b012a037c80784a7049b0ed463941438292031c0128c77043e317c28b8c57032601ac0a38c6b012a0084013802d019a09347fb8813100e14740a18ffd0f2243ec25384a518c20c046398c710c66099c05c85f50c0231b41bc83fb09be43bc29b86ad0aa20cec1ab8c5a849b051c635851718ae008401380cd044f10bc2198f8301710526063802518ee087c62f851718ae064c0a38c6b012a037c01780cd016e0ad41578c6718c20bb4181824d0a3a052421f843909be31cc636840b0c5a14fa012c21f18be145c62b8193028e31ac04a85a7088200941a78c63018e143c176822718cd0d3e01280b7028e31ac10f8c5f0b4e145c62b819301be033415182a718c2319c0ef8f6f06060bb440684a5111e143c6398c710e4e03247fe8c6f069e0522012c14718d6087c62f85a70a2e315c06f8021004e033401280bb0192031c19b80b918de318c1768449088a319c6328c7318da0d8c7bf8804804b051c6358441043e317c2d3851718ae064c035809510261bf47f8878d0a1e14d46318237004a004408e83c68a6b145c62b821f18be143c63282ed18ce051c63584410326025403586fd0f1a204c3db8ff71ffa169c06f802f019a0d8c1a883490d5a0c0431281490bea137c16990c1014a31bc20590bf18d9143e0a38c6b0882145c62b8193012a01ac37e878d10263fc410f8c5f0b4e105e80682230022018c1e14337828e31ac28b8c5701be008401380cd0176032405c8c6f08921114639853518d9087e10f82c3805a08aa10fc02d200a167c633821f18ea16d42d782c28287051c635851718ae01ac0c980df012a403c2528c71094e31cc40990fb1fee3ff420b83370286316c1aa81610a1d14760a38c6b0a2e315c035819301be025480784a518e2129c639881321f63fdc7fe8e510606387c0b0841706aa143c62d42c3828e31ac63b84410a2e315c0c9806b012a037c017802d019a08e463180c720063b547fb8813016e31847fe87b70606052426f8607081631b42fb88290c4a3794639421f8a2e051c09d85cf043e0acc1ee421f9c86308c2e1865d01f5051e28b8c57005e051c0cd870f18e5051e28b8c57043e051c62f8c6505da319c388851d0b3e025406682270586318c1b1834906360b32161c095018e1c4428e859f046e22fc630851718ae087c1768c67090e0b0c035835511210b0e06384870586002c46f8742844f0a9c1568c6318c2031c11b88be828f1c4428e821f0a2e315c01685bb044e3b548018c7518c6318415880c70482319c0cc81471e2e0ca43a28ed88b7b319c71d8c608a3f145c62b8021004e03346e380db18ce431c1768c5e8a3b00bc160421f805e0b0469a845318e6145c62b842f0336111c63780c901be02542268c6d00de403c2518c710dfa1e7440987b71fe2115463b859f18ca147463a85bb0d2a317c26c88210442087c2408c61046e317424e873518c514761f684650a26188a28cce8d18e90cf619e8064894308dc250833d800a086a15dc23b000240320d3c7031041051e0a38c63034e317c11cc2a507b9069e28b8c57033201b404a82ed034e10bc22984550df231cc63b876d104d069e28b8c5705da077c0a38c63033201b404a802f0042009c06681a70e6e1dac3c38253067a187463b82a91119051e28b8c57033201b404a802f028e316411c8c6d0576317c1768519034e1dac3c38337067a1474218843b06aa1ab462d8c6f18e61bec0a78f8a8a3310bc22984551e2e31cc28c8c768577051c62c80f901ee00b42e082bb016e08a228cd0fb104d0aee0a38c5901ee03e42e087008473051c62c80f901ee00bc2268239113a317a11cc44d028e316428b8c57033201b404a80df005e077c17681a70e6e1dac3c3825321020cdc19e85f505721c4c8688c730e56147c7d2873c834f410c82a8820828f145c62b8199064e091406f802f02761c540a484df0b7e16f462f81df057631b47d885f5028e230411c81a711cd0aee06f851718ae066438a8149012a01b426f85bf0b7a317c176851918e600bc1e9859f0576208463b872b0bca1db428e8c5a8b7f114c2268c7309c231b22dec0950a2e315c0cc82451ac63c5c3db802f0b7e31dc380859f0b7a38e463685f70c3d358e017842f11ce16fe2df83d291cf10bc63b843d1d1231b238ac51718ae0664036809520021be4388c42f1a69093638a90fb213a1c4482181df05da093410d82b91c3d22762e083d2904b31b42cf83ae8e6743546324633885e037c016845508ae))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc0e98c5f116a00ec2a941d38012033477b8c671c660d440d3c36718b505666318c5d029f0a8c7c24149859e09a41274147a13231ca0a1cc6b18be0a44064842f001203344008c7708a2115c6368c7300de0de41ef880f0f0e408c70283c0826f31dc22b8c73019210bc0f081e918ba3184147880f03d5047e12b874681f3002406684a50bf9033e2b6859a816300ec14a80c710ea019462f86e100aa411c06682951c6a21d4630815918bd025604880b1012a31c2058c0d9089642aa04ac009019a12bc0918e7c80b70dec31a40278a2e00960628c5b018e318c0648c6f019a31941b7903b1cf900860af8c588023033402a815918c21b943a286e10f1e007c05c90c705660ac46318c7718ce031c120843d0ece1ed41998620801f036c1ed4009805e145c62b814718d6009462c80f701f200242178441087e10e42198c7718e631b463784ed081617fc33186b71f16213a004c51718ae008401380cd001231cc007805b18ee115c05c8f830022024610f8c5a8023051c63580cf18be0f7c013802100b631dc0048c731ca6318c04888470b3e145c62b80950022003c0a18149204206641da8c668123016c63b80cf18be00246398021004e087c62d8e53046e318a02dc51718ae213c007800918e6016c63180110a2e315c0678c5f028602540a38c6b0b4e089a02dc14718d6033c62f85a7001231cc00781430022145c62b80950042009c11b80b1031a316c2c8880118dd003e00880cf18be051c635851718ae025402d8091029e31dc2d3800f18ce0a9c1568c6318c208dc7ba88a318de1cbc3c68f0b14b631b47c48c68812302dc00880cf18be0024639814718d6145c62b80df012203240638c6f18c6147c15482a3023e31dc63087050b4e04da0a7c011019e317c28b8c57012a037c15a82af18ce31840cc82ed21bd016e00880cf18be0024639802518b2145c62b809501be13b4636806f00b6053c63b82b518ce0664861414f80b6009462c800918e613b463684df0022033c62f814718d6145c62b80950b4e003c7898c670bee0ab4630405b816e00440048c730a2e315c06f80910192031c6378c630a3e0aa4151811f18ee318437f8791034d00460678c5f001231cc0a38c6b0a2e315c06684a518e2004406480c7028631bc63180b70a9e147c15482a30a6e31dc63085a7104221640d34011828e31ac28b8c57094a31c40678c5f001231cc0128c590042009c008818d0332316c6338551029a31dc02d859118de20046318eeb06ce20ba02dc551014602dc39681d70682053c0e94011819e317c0a38c6b00b6319c00882a7055a0ad46318c6118ee01b40ef85a7046e2192008c0110292088463b4011819e317c0088c6500b6319c0a38c6b001231cc0128c59012a03347fb9027041e0854109823718c60d8c3de834918c20c048408269059908560678c5f004a316404a802d117e42c463081db06260f5c3de8c5d1d6a09a41aa8fed18c5083e2cf85a71cbd004602d8c67001231cc107801118ee052422b86bd1ada088a02dc14718d6145c62b80cf18be0254176820f002231dc0a487871fee40fc821822307760efc19e80cf18be037c10a805b0d95088e04a87872086408c0678c5f028e105c6354011841e033c62f800918e6009462c814718d6025401085a704421e1c8069023208608dc1118c63002243d41e183df18dd08860a38c6b019e317c2d38619001231cc0128c59005e008401380cd00da01bc4758c6118da113c276840b017243bc3018cb2841f033c62f800918e6009462c814718d600bc06680b7041e01b40378c6118da0abc276840b18ee14fc30185a7196623aa107c20f18c6033c62f80950f0e410c1108c77055e318411b90d08443051c63580950b4e08dc110420f819e317c0a38c6b012a0aa41518c7718c2169c036820f1041033e1ee82c3054a318c063851718ae0ac46338199019d069e0128c59028e31ac26f84ed101231b20a6c4570d7a1cb20a1c021004e033405d80c9017211246374009805a002462f900518ce002462f823918c6031c28b8c57033600b411580cf2005002628b8c5700120bb41338c668013050c631814718d6053463b85a7034e145c62b819b094e025406f83370012403a133c14318c6051c635814d18ee169c0d3850b019a31941b1835119fe0bf20d3c14718d6145c62b80df05460a9c6308c6705da069c7424227801e319c632836320e905360a18c630a2e315c0cd814718d6129c0128c59012a037c06682a90d9e0524807821f05da316c633836701ae0d240a681cc8293009462c802f005a01b40378c61029231b210fc5171e1906c62d382370161050e063851718ae066c0a38c6b094e009462c8095005e00b411b80b10b4e169463b8c75028601b40378c6118da0abc0a4c4510c02099c0aa840a8287145c62b8095033631940a38c6b094e037c807812d1cfa0bb462d87df18cd02c63b48ebd078d00960a38c6b0a2e315c04a806b0326087c62f81b118c602c4063859f004a31cc253843f0dfa1e341e38011046e42c2012c14318ce06c46318149019a00948158c76828706c4631821f18be145c62b82ed028506c60128c770a2e315c0108027019a0aa4367888d004a31dc28b8c57032601ac0a38c6b012a10bc228845708961bf46368c7318de1e340d840b1804a31dc28b8c570326) (q (ReplayFast.packedGroup 6 0x24066823d18ba38dc63483d90786408c09187870332315a003c055001e03340038c6f202a31b40118c6b01920032011c00718de01540668447017200ac00f8c750b764312006c00718de0154066800d18e6112405c844908e2356c422400d800e31bc0078009019a008c1f0809518e231dc0068295018e1d9c39f8009019a02bc14a903d2075008e21c806f000e31bc00780c7012a31dc14a880f0da21bdc2cf803b1e2a3172006c19b0bf9001e0038c7507da003c1208a04800f003c0118c6b004a167c2da8c77052a003400380c9847a299a003c0c7005200d4003803d00761fe46348c5d0f16164c0f0874521c20822006c43307be031c37086e70f061e740064025804631ac00782b7019a3c5462e803b047a00a43728745193608a409b8760804716ec08f400f98c6003c63a80250046317c2dd885c804703846378c63004a015c066814f004610dc2188c7718da0aa403b80b88047053c6328c63004a015c066802318ee0aa487184c70171008e6318023025e318414b80e118de03240ac806d0f0e410c410814f004a015c00480cd029231b403b80b9054e07a4633414998c6008c0978c61052e038463780c902b201b43c390431042204c84e86fd0ee2077c0a485f7054e1894129833518cd05666328c631c4a15620a7c12f18c2077c14b80e118de03246318025016e10bc229844d08aa31cc6368c77101e05260368813213a0522097c12f04660562097c0e118de0324631802500ae008c066814f219a04bc2178453089a115462e8c7318da31dc0ed806f10be0a7c7f881d32161053e0708c6f0192318c01280570046003c63a80cd18c201b414b88a320863fc40c6814f017210bc229881318e6074e530882318ad053e630807710a2053c636418d98c201b406482a9054e31dc63385590541053e2d685b30c1631dc2fb8852825f053c63140e198c603340078c75004a111c0978c5f01c2015c8668c6103be025463b8023059a09a40c68727204e093c2d0418d859a07740eb412f854a16ec3b0402581c2083c012812f18d6063463682cb18d20f64635812f004a063463682cb18d20dd404a8c7703a608cc16681d7850631720c6cc6b004a025463b8441025e008c1bc818d018a316c0d383c30f0a409c16982cd054609a463081df049d074e2208e6d1cee077c62e854518c1069e1f084710aaa31c20c6c06f004a025463b829f18d6110439982d3059a0a8c134855918c2204c2fb81df1fc100960978c6b0046033463781eb18da074c6308075219a431c62f81d700a6315c0128831053a069a012c18d033200920e9cc6b004631bc0f58c6d03fe084c62f829703a6106c4184213825e033402a82a508b907fe0f58c6d18d631bc0ff820fa0da317a0ffc023217e1e1481381df052e20c48718c770ab2093c153909e83d731ac6378433019204bc00480cd00ee431c62f80e103ae318416990e3054e31dc633855919aa410c44781e985da17f20ebc0cd116e43320e9c433019231941b18c670ab20bb466a90431041069e6158c66825f02dc16980e186d23192014c3df0fb100960d38c668047008c62f859f004a438c63b85a718d60ebc0148c6f11563e342154029804a23bc01440af9c66316a014c00f18ea00948718c770046317c2d38c6b0b3e0ebc6368c61004e3ddc63440278bee116421e803d07ca104c42d857b0bdd00960118c5f0b3e00947df82cf18ee02dc15185a718c231ac29c8c6907a60ebc1b98c6d004e31bc21588aa804f10f406483e51d550096007802318be0b1c0138c6f04d2167c63a85f10bde15ec0128c6b0b4e0f7c19c8c770052317413d8c2b11ba3e4416a8451196900a611981db00761f640ff87230dc900960078c750b3e17c40118c5f004e31bc06683af004a114c014845518ed00a66398c6d086201bc06483550c320a7c67f8c2b18ce1abc0ce881321f60cec10b8a32804b015c01280b8804f167c066809518ee169c63584470ff6009601583d28047167c42e400f801e167c1c4800f003e03342d185a518ee31ac1548d94801f31940078023015e423a011c05518be08ec02b8c6b00a6009400480cd18ce0a7473e81d3086638cc6328c6f18b60dbc81d400f801e08ec11f855318bd003e0078c77003e173c06680e10046317c2e3829f0052433405c8c61004e0a9c03688a318ce410c097851718ae06641768383057504be1f48c690ffe0e0c77b8c72804703840078c77003e002406690c7004631ac7f28c5d025e048c0124023885e0a9400f8009019a1fec22983c918de31cc0eb803500463e8a0ebc2a5003e03343fd8c6f07da03243ec86e50dce1f3c3ce85e708ca1a1c2a0854309b631c2070c0e1071104be1f1803b085e002406686ef00ca31b4370844f0f0631cc70283c481c3003c63b80cd053e00a48668c61004e228c7ff86e101c231ac22081d281c304bc032803d01c100a614f801f019a02dc217802703a631ac3fd8453089a31bc6398c6d07da1b7c0148197033a077c62c8c6718c20c4c75a81db18b9074e1f18832801f007c066800f055231bc05c80c9085e1154228845718d631b463990bf00de1e2c8118ff103a6075c377803b18ba3d1c62f8ef7114609fc63341d7847608fc62f8f4718b9074e066801f001e31bc2288c6d08aa31ac85f878d0dce408c037845718e610bc1f680c90552) (ReplayFast.packedGroup 6 0x7ba0d8c6271f95069e71f812d1b55063e339818d8cca419a0c5c6a305ba1f920acc66b0fce1aac3e3875302b1060e30a81fb0f861d2c0acc6510b15053e007814d8cba3ac20a4c86d1a1d051e23e84011e6a12720a1c4011e6905062da8cf0826f1a0c296862f0d7d04be03c8c7d1b3609d46dd4125870e3e9a08fc2b11d3503e6068808c81c31a0c36140cd9d021b0a064c329066a2ea2058c43b07e902be3f186490b11027e06880470111026608081390e0e220204bc5cd0b9218642e786b0812b14ac6f64093898a321a048c329036e2642037c6491ef9019634781390e121fd202fcf251dd20c0c718405d805e0074085405780ae040c082893a80af263c0808af080ab01dc02a82b31529014e03b844f1dcd01466a18131026a337a01ecb6f0c0d00ae6178c310e3500a678e8b64804f0b6472a40258c323a0a011c2f109461f6a010c7e1066a04ec6a5880a802f12d423b83950a0a122a008c0330af2097c007c4010c11002e06a8086801310d40ce87c0800f0ad47784005835238f2000c51718ae213c002800101ae318c1498c67051e318414a8c770522317c04c851718ae001c63580090dc2367407c84a718e2053463940098002035c631800718d600141498c670522317c6168d8a800f00141478c61052a31dc148840918bd0016000809f000a02440498e66800b001428b8c57025a31947d98c5a800b145c62b80011f02001411e8237004231740f08c5e800b000405d851718ae319c0cc800b0f0e410c3e086e1014a005c634800718be0bb480684a1001e167c02e80290009001e003803b18ba078400080a32005001e28b8c5718ce066400080bb00161f04370801718d2028c00480cd1c66316c7338869000e3172005cc670a2e315c00080a3013e0024036806f00163184636801118ba078c6ee8c690042005c3708fff004621a462f402385da086a010c001014608dc29140178002002406680211cce02ba008c51718ae319c11e8f9718be0bb441d4007847a000405d80a500ca30b4003400f8a2e315c7c18000800f31ac1f68518800b14e46354001800a31ac000800708a6203c6394007800a31ac007800718be08dc000851718ae066463380cd00ae38ec6308291018e004437086e51ffe1d1445182bf08b6167c1348c5d0ffa0f4a008c01718de0014635800f000e317c11b80211cdd000600b8c6f00220014635800f000e317c1488237018e008c634803d07ca1bdc000806f1049008e0028c6b06f600146358fa700220014635800f000e317c11b80c7089a31b403782c10b3e00942438c66804300f41f287d8802f02540028c6b004e005c6368c77000a31ac22380cd00ae00ac0118e3b18c217dc0038c5f03be00440078291046e00244518727204e1e44129830108de10341fc84df02820082015c01718da01bc0028c6b088e004402b800f000e317c1488237018e033401588bf004a16f2015c00518d6009e2cf8ca0804b0044007800718be0a4411b80c7001203340f4900c8047319c0ce818f18e61b8c62d4017800a231a008c5171cfa145c62b842f002231cc21a8ebf18dd00461c18c770a2e315c04b800518d6003c063884f0bca3b4a006c445059500160028c6f001a0024066818b18b6048c62b819b0dc631ca006c009019a048c0028c6f001a025463b400d801e001c62f8c57000a31bc1488237018e21d422081b107c2129c6388c730a9e3e62002c3b1001e001c62f8291046e031c066880102860f7c2198c771066167c0068c6100ea0abc05c805318ae004440b87870dee40848218005023a086a008c199002e319a006c00718be003c11b82910866031c1ef88330b3e200463b83b1028600240068c67056a004400b8c57216a01cc62c8197028d005e0cd824c8023001c62f81df00da10cc1ef800f052208dc0638009019a1e1c8109043043604742fe400d800e317c0ef806d0866003c1488237018e002406681830f0e410c0f4821a800f003c0638007051a0acc15582b118ee3184633806d001a31bc21b801718d60f7c02f801118ea31740f085150046167c311861f0d5e17dc6398c6d1c6e14ec1ea8c688047003c0638007055631840068c6f002e31ac1ef801110aa317200bc00d18de001c1558c61056631dc05b80171d1a16ec63483af004e31b200bc00f001a31bc63a824107da2812008c03b047a019437287451ebd003600382ab18c20acc63b800f018e003463a8241002231747c38f5f0bea17dc3a18c6d207e1f442758c688023003c0068c750482015400481e10022377463483e9140900460f0800f0482001c1558c61056631dc14680b7015201540048c6d0bee00442758c6900a200cc1bd838118d6182c1f18a02801b00346568c6a801b001c1558c6100da0ac463382b318ee0a3400780c7088200340118c6d0fa20df420e8f890bea3a0c1d5801700a2204c62e909d1c69008e00382ab18c20acc63b85f7001a0ac463380b7001e031c15b80250046317409280b106ae069c62d4025847a3174011c1e11c6d003663483d9001a001c1558c61001e0adc42a8f6518b9003600382b318ee11041558c6100da0ac4633828d016e003c063859f0b5e08940118c6d059631a401e837507b2003431c402398ee318403682b707e217dc1bc860b001a280c1ec8c691c6e3174145826b137d00362cf8441018e))) (q (q (ReplayFast.packedGroup 6 0xac24e8d79095e164435386a506360044018837d063a333427a85291c5204ec0e8820d02aa0c5c1a78ad903f604045d08bd51aa223921a7c92d03f625c218bca63089e06dc48a4155986a311c0948c3a802300541d58eb102aa004218ac0150d0615cc313866305be0b846bd887f08920c5427a4253907a11f42bc8253023109ae34f8bdd0b1611f4015849d071a1a9c352863f0fda1fbc3e1851f015d046600a847d093a20f408c8e0b074a35ac6bd80330cc605541c54253802a1fb43e187ef093a0e342bc86a70d3e1a9431f85cf015e2f7470583a50b1e35ec331402b8b160d3c248867f01fa16442bc86a70d4a094c25784970b4e0744135804d008e0f240678271063629cc0158ac912ba2e7c5d08b9b00fe06e418b402b8d4e1a94173892d15a201fc0db802a85cf1a9c32686a505ce1d2c1e5896f17aa2f0403f81b7062f07ec211426b8b22162c1a784910b4e074412984af0af219fc07e847d04d6198c085815519ce03a427a850b0792180c18b83270c9619042048b191592154c5ce440988122a9c569892d023a10c2204c64d0c9619046d18bc90aa62c9a1e4c5910d4e1a7c3268ba317ae1024585426b85c2042a129c579063a162c23e8499009e15e41a784910cfe164412983c909ea055413543c9802a11f424c883d06fa10046bd83c91a6d094e0e8869f17962f5c12984bd1895124633f84d50b5d0d3e07e858b08fa16442bc86a70d4a16ec128834f0a52349c75782831c520e2425782f918a2315461e84a7179e31ec569434f8af20c7426d841d0b220744625834f20c6310c2488dc88b77162c23e8579199a370427a852902aa136c135425384a62f5a2d7c0150a5220fc26385a48b5b315466684a704a231422d3c31d0af1096e313825a8b4b14a435f45a3868a18b43604431836e30e220ec4310839009612280248b431a7c5f24591863215e22c5c6a117a515fe313861a8ab714a42ad440988120b9a2bcc6a316f115de2f788da8aeb035c4774569898620da1cbc375072d019626180648acf07c434d437185f60dc22acc5090319154e08e82d90f55153e16c8d008a970ca470b8f688a93220c0c345478d4239a21f9c2d907e50936309824c8a6f12d436d85070a6d15162bf8d02818b03140638cc88a8739ec6eb4111892e044229fc4770a9514ee3138cb28a73133432e8d2e847f159c11f4537896a234229ac73b1ce63d82299c66f0ce62772292cee12082237208cc39f0231148e7cd82f286170c2c470451f984230a228ec07318f1146621b8ede866f29b4534851b066d143e28785179b722f7c28ac5e3144d143e5f485e1146113b625a8c0a862717dc18944e785722a7a26fcf6b093903ee0ad80fa89af198c24284830065133e4bc898512f6206416444c78d86156c1108556894b20b47b1859a8947140448344a1974a25d4248c1bd17b1121e24b810e88bb15e412c860688b7055424280fa862306a41888b868763028405a847086d30ec41b4895a88af3ee42a38d2e88ab07ec03e445383ee07e4520444f94da291c51c8099122911262bb84050c15110e21b8c92887b33d400044398a4e13ca218c8af097a2f6a211c66b1aa605c220ec8af179e133c607421988520864212441b8c2a184c53f44178646269a0f7c25903dd104e09285cc88131d2c1e5428982020a221c3c697095e0e1a1fdc6a10d462b021fccacb125604fc55c42899cb21baa140c2810512166c6e9860887eb04141c343f38ce631121f0c66511510f765b58b7c87b704044ae43cb8f761dd40df83cb1fa50f561918974879736142a443c98ada198a1e3c10112a90f164b3810115990f0665a8e8308a2101a1dfc1a30199044e017801d02250ed60f884d6842704fc08382128763254c1b4c36912d20cd44a1416f89fa05bc38c87171f861ec446a4389992207342ad4387913e206a1c1c93d0206040457941bb95721f84552419188860a540c881bb20650e06281887a86e71a8c467436f86520c1a1b4c32b065225421b1c4ff12690d4e68b812b1b2d084e72c821286a32e144ac810715890d3e4ae81bf12dd0d1e349821e867b1f54277433b82c637d219cc0f702b9088606c8220866f13ec1f94333886e36a2158c02d05610ab632e82ac846f08dc77c4313881e14f204dc43301350bc60d0903a85db15cc2e2425d8aea097216ac03719f5027e0bf809e8597035421142c98cd23292163c6690ca90b0e21b8da6857f199464c42bb8a0e1b5201cc66f00710ac600c8dee855b120c6e842ab8c222332147c28f11890a865408c02850714cc1a3427f8a0e2eaa13dc251079610a20f2c04d03c909ae085810f009e37ea060c0c111c5099e1578601187d097e4208f2e84af0ac41164253837206fc4b2424f8d1e1fb43e187ef0cca31ec69980ae849b14041ca84c50c9d09061948232847f158c2b486c680cb0474032423ba0be172a11cc681192e21e487884d684670b74707422b81d203d424d422989fa04fc27342278ad63572112c66513b5088e6fd87d1199908862258006843f3244237855684371f0c3d0858b0d523f1a10ac1070921084e083850702dd083e045838d19c61fb443e87ea841308c470a41ff8c4e12a20f5c6670cd22f120f4c4cb180907763048605055e18ea0ebc06d209504be0978c7d18fd075606b81d48133047404c41d384be) (ReplayFast.packedGroup 6 0xd5e1688e6306ae0b347834413803e224c45988a510e20b6c3388c44823f06140e180fd0a5e0be408f8349054e17cc6e589e71396281c2b489fe8387061400b82f91dc217cc0e186590d06126c2ea85510825070e0e182f9030a17cc2148ee106461b042118e610c5a0acc15785d51e7a3ba45888b2b0496291a214c07300ea007c02f88928847061417c85f31dc214b4168850f0827351c6ed81291cc5070e17f81850a5a2f7c08f90410646070c28783a19bb604ac6a341c383161af435d80170b9e17ac1d0849d03861ffc32f8cb28743197433084128387126c24e8663095e0e342b085890f961f1c3a987f30d1e2dec56d874103f629d20c2c017030a038436186c50baa17ac769865905f23c947a08f330812376c5a9812720c638a405980b5038612740c383a106463782204cdc9094e2dcc1948b24830b0c8c20481850be6143c17f8207059a3c1c6618ea9047a09d44d844098be6143c17f8d47208204ac6ed427384e6363442b43f5836e026200ac01509bd0f3e00a851c8793005426b43ab802a131a0f2c01503c9088600a822080a7005402943a1802a1d921cac0152029001e00a80068717005467e4387802a39221a7c0151cad0d1e00a8e90865f0054729432d802a21fa18bc0151ba90c5600a8db4861f00546bd42e9802a3362173c0150e710b4600a8cb08173005405c4033802a00ca0acc0151ed5005e5e38159002e2f7c4ba850715b2041c18d8a73179a07ec163c8e910c50afe0db835c8577184c5e141eb8c1a2f920c5c61514e505c62948d2e82b30c7400b4119802a36fa07fc5291d5e3024279407984a2173201ccccb0b49005e5e38119002e062c01c807916f22f6427f80fe80f320fc0ac4039831604640f58039057e0b1c5ef8bd909422e944ba801115b2041c5e684770962221c15d8d1f0f4e1164306871d17ca05c4200807908510b1e28384ff12dd0afe01c8b7906462f7c5ec8a730c2a13fc008845515b10ade20084f28073005c33f81190a521b0c1938b79174a2f3401c8975064629cc56c8df3140900e62838038853304745e6426b802613ca0c5cb79178e2f0c28280ff979a00e66468ad8802f2fa45ef8b79023207ac0088bc7002e14a45ec8c0d179a13fc596867108ee0b7401c85450afa161416340398ce211dc64386890fda1e840c5858111a1005e01c8bc7002e2f7c5bc811900222cb407f8bd9181a13fc1278bff15b1093e30a831f14e503fe00a8b2d05ba22c440e819d17c6093c2b18467192a392418f86590d8a29cc7578d2f0c3204ec3b18be480732f1c5ef81190072142c2948bcd0ce2143c5ec84ff181a004464384730c2a12841918a7280733bcc2878bc703d604645bc8bdf002e03fc5ec84ff181a0044643860d17ca100469781ff08ea00e45f140ff81fe2e94596879f1eda1fb43af836f1ed204ec1228eaf029e11d45f285650315094e00888ce849f14a426c8556849b18646de420d8a52083200bc017178d08362d7821f0cb21a4a036cd030c8a1eba00bcbdf03d600445e18be900da14143f187a3002e2f320cec0150d0604dc64a4159802a19fc2948e6511ba20741a18c951b6a35fc21c886f002502b62828395049a190c32285fb015905562b983ce82332f1c08c8bdf17a62de418f8a7309f22b6416d810503f60ba43a887a510c62f3209cc2450c0d04665e381190cfe04e42e78b7917a62b64082838682732de409c8bd309f22f7c5398ad90c2a07ec008815882732f4c1918ba515b225d40db821282332f1c5f48b7917a62b6426583f481ff12d45e6403995b219bc16d90370b0e00e2062c011018a19cc5f1868b0c4e3d143f6824512f90316337856305ba031206ec5f31e5a3e3c0ff40c58da61fac671406d8c262f7a025c6a70d4a17441274031874a207c24e40118d3a2fac2d0804b095e162c018801117b2363c5e3400f8802003c78c84f2809700445e38579063a1a9c326864b12ea2b640838e0c806314a42d786591a5e0d1a015c5290cba195c27785ff0b49004600a85790b1601b4141847d0056127400883a5006219fc2d1883d00960c740628531017216446fc81d1074211ac07f82b701b903fe2c8858b005601b46fc857908fa1274008831d074a35e42578031018a142c35380ff02322b241688ad68233164401585790b16004423e849d074a0e8418e806d1bf235e4257831b062e006414181230cfe040461982e71b9103fe353895d05a225ba062c67f08fa33fc46e8725199a17fc188866280db162c0158d7909b6162c2c8847d00563abc71482f9186e04ac61e4011802a162c23e802b093a20f42bc869f002200c47058d7b00da2f9c33f81190b1e198a036c0310d3e16445d188ad0b1600ac6bc84af0af21a9c326864b0c821a9415f868d0e161b743f582530f521a0c18e8b2b17962f844b9811d1c1e0cbc0db813909560bcc256832d01fe10fc10b80c50ded00c634f858b005635e42578579161601b4018867f0792040418e897280631a7c2c5802b1af212bc018406d8d3e162c0158d79095e1354018cbcb17ce09ac2e54011802a162c23e802b093a35e441e85910af21a8418a80110ada382c6bd86631eee19fc26d85410a523abc66682831c520c3c186840305f23a0c6268c51189e30f462a862d00da0a640ce85ad087e02e405d8520802315e42c5847d107a)) (q (ReplayFast.packedGroup 6 0x1a1c0f5856b0a1a004419b8683026e0c6408f87af095e12641ce8fa70b8618c47ae43378cca145428680110eb61ec425485450b9e1a1c0d8c1eb096211cc0d8833714ed12662b585cf0b32127c24c904f0ffa3742239c51515b2145400886650a1a1aac3a98ce11409113e28a854514e619cc28a85cf09521a1c0f584b1089e143400887af0b9e1a1c0f584b1089e2b6400886650d561d4c67084728a8b145459643dd87ba35e2296cad109f62b5219bc33714e1145626985e30b9e14542b5859713be159c6be452b8a56260c27d899a8a57142427e8bf6862314a4188424b961628f4566824b158914868058d8286230c4436140278ce6009a258c56b096114562ee851487c70fb41f18f2e8a3f265c27d897e8a3b13f45fa44a98a2e15ac6be84a9178e145c2b585cf1afa12a42b5859703e22cb4657869a8953173c2cb81f10bc612a434d89de8a1f141473f415f82be052c29480cc876b0ed434d44ed83ea2812036c4ed00d914365f2861114e513b6325848a89bf275c359424b849634e219ec65d0a520cf42d244d79d0632d43158406899715ac43c837b1ac90b9617289310a062bba263cbe50c1e2f0a258c39f0b2912b65058509120112ae28288fe87570eac254c4c9142d128651789c0893b127450285d917c512762f185d7145911fe6f589c4871714ac2ae41e580320e941c585cf0ade007c2ca865d0cae0792117c10708fd00f6117803c88ff245430b896a88e727fc25d8a008717007c2e7859d0b2e0e941c541499a1e1fdc3bd87ed0ebe0cac0a48e0920f9115626184cb18011026282898087ff14245f742bb8d460aea1eec47d1e690f2e27d898885d30d8c17443c78986134c5b943ab93fe12d44fe4363960a126a0f2c1e509390c1e65184c315d507a627681e885cb141c1b142bb8d3e2e420f5c50f03d509ce13983cb12d907ae596801703d61fb43a58bdf15b20b6417281f914090a967c38f688513047416e83350512383a129c3351ee61d7412987da8537047435a42898eae384c3af82538a16094c183425b823a146c709425382761c92127cb230a022c9a126cb770a022dc2107c107188907ae345905d0ce62cc2064c1eb163207ac0648b6683d70f741948b6b166101e603c84a8837304744ff41b1802228e4537847d1b65062e27d8bc0818b140c0c6405f8ac619bc332820e802f2cb402f8975002e2f6456c8bcd013306e425e8098802f2f7c0f58017018a062c02f8975165a19fc26a8fbb0aee173c5028ad9109a09340d88be48317031402f801717be062c5f489750a0613f45ec8bd306320c7c17e8a73095e2cb46828ad8849b2f34193833f16f208cc3ab875f060e04ec09f847317a508ee1c680fd1ad1062e5ef81eb00be2fa44ba818b15b107ae12780c48317346c0b7c4c31799050e08e8dda81cf04dc3418db30cba198423f8d65024a084479685c31b060eac19380e7053503161268bfb018a093402f814303a22f7c4ba8be909422f642688253031607ac12d85d50bd63a1a0a1c05f018a09340a184ab17be10245f48ad9179a2f4c08084c309fa31ea0a1c2830a520e22062cba5049a017c00b8011018a2de45ef8bd912ea2b64281828905b604045e98d7508fa35e40f581430575031612680c500be005c17e88b116f225d456c8bd3054a06dc080813f0a1605ba114c01108aa2aec58883c70efd03165f48bdf049a017c062801712ea12845ec8bcd0a0612ec11d40c580be005c00882fd11622de45ef8be90f3e25d45e68bd308f608a40f582bb07fe07ac33380c516590ffe2e785d5026e0ffa114c4fd0cca08a40c6850b0baa186c34183aa84770044464823b03d60aec285850d1aae2f4a17ec47d1af23abc2948cd284e713f42848bbe849b2e9400b82fd17be093420484d500be199c2578011095612841398bd8849b093426d425397b2140c5f4850f04a509362558bdf05fa12bc00b801117d22f343cf8f71036e1fb43fb87d30ef60d6c19384090f5e13f42848bd3178614a423e8171199a1b141268be488130c6c0c543cb89f625aa17ecba5002e0bf402f84d50cfe12bc4ba8b7917b2140c56c83cb0202323a17ec2fd081212ac5d2850f036e17cc73144ab80be25d2239c47d1d5d0bf600b82fd09aa2e945bc8bcd17b2070c59643ff8c4e0ffa22ac95509fa2dd2227c44f0a12140c5e0444f92de14044b544499dde157221fc55d1dde03321ffc3ff1f4e3cb221cc43f0d89102600b805f081213540e8440980be074417b855108721b0c07086c51f2617547698f411e4a3ccc2048edb1bb5110605280b5039910fe0d183488873068c02f81cd01460d2202fc32100bd104616d82aa881f10e4208840f197110e67958415197910c67ab8386885314bc211c6370d89057e6ff815f0a5e1b0a02fc31d00bd104e56d84c315a5017e5d2805f17be2de456c8bd9037e0c8c53981fb0e821d2c3ba907f1409017e02f801706af13545fd42a58cfe0eac67f41c3865206fc4308232830b2b5c2808ad080bf017c17c841d09b617cc2878f3e80bf143c02f411f8b923594084ceed0249017e00b81c301fa104c08f81850a5214bc084815f024614b40b082f90be63c946ed8e311b92039419183571cc2333c799805f1e861104211822f054a3ba478380c71185108e79e8ecf1d262ca202fc2a905660abc6e5805f13cd) (ReplayFast.packedGroup 6 0x4ba2bece99035d15e630a8a928a6b0cac09380b510550cae7148ee10e4906be0d7833506622da20d7cb1306562c6a090c1210dea06bc27845118146029431d42618c12098430242e185c23c820b5c16b06d106c619881b089c7199c3e243ef8d421a8c5c543eb833638ba1f4c41b152e185c5fe43e78d9237321f1c5eb010d0d4e3398092825b0d4c099812d19dd059e1f383ef07c5059642183d902ce00041f4816519f10fa668583d91a190f9e1f183e707d63d621f1c3e307ca0fa47b3429193f6281c47e8e991411087642f821d05223c6a260c5090f91050676a81411d05040e269810282633b2c0988daa885b3b141ef8ec8881709442d98d3e84c30abc13043e39eb60fb47aa4067937626fc479806713690e4e77f83d91df90c261848a1884bf42dc0e7409d813a14d2100c3e507b237c2081c4c1143d021e1f18086817f097c4208848810f3cec1ef8f3280e3333c7698cfe80cf141c081839319da1442024c5e900cd005605f8071073e382c2168049002a080404380a501aa102c7de445b89c6142422d45778aee142427d891a8aef245c27e8a788adf2dfc28489568ad300bc0ab4567927e13f457f45538aa624cc27c89308aa7141c27e8aec8a9324fc2838af48997005c56e433b9c060cec7d440af899602ba2a2c8ed122514b66e2868a8a4324840838a868a3f1a2c057c7ed0fde1f0c057451d8d46063a107c2d9041d0ed635483b48a2b1ef4362450d9516338450c44ff8d0e17c2271c92f09f624ca267c93b09fa2bf20b1c32906de058c4c844cb871a3582263c68309630c4433144ad8a12063a24ac5290c350f161cf8d608497092c0b7c4d302dd0afe0fc8c9e84970afc1258b1f156a007c4ef8a570d1e1fdc3bd907f03ea04cc34842bf803e0f14191824b156a1a3c3fb877b129e277c15f8101047a1a421e2cb1f0497092c1e2801f0ce61a243f6874b095a128c44b8ce112450f16125801f0ce61a243f6874b078a12b43f58755092a128e0318ad8892b225c2518329092912b6485889713a1128e3398c9f0db208c46c1424b895a128c00f86730d121fac3aa87ed0e9612c4191831d049512c66708323151a090418e8a5e895b128c00f86730d121fac3aa8a1d048212ae18e89f289530c6c51e44a3803e19cc34487ed0e9627dc5668ce10646299224ec503119d0f1656683c511011266644905b1731125618d8958837f06fc0db8cdb176510c63358e70867f0cfc21840ad898a02b2037c64100dd0c4632d8310804719d401144818cd63312104c291041102be33380ae812713fc0494443852a110a11cc5e9047101be352806e88e712fc271407d8d4601f20dfc963037e267222dc4fd15c1113e3398cea862319841888eae818301a4060441d9496322c48944138a52391c1dfc3bf0d8510267a68a1c845708ac84a43ff8a3e142428e43f98d0616ba1dac819076a142427e8bec87b72ac42628aaa849f093c5f8840887970f2c4988505125d0f2e283850915bd0ed635388190796133a1b1c9090a12283a19ecb370a12252a19bcb570bbe277a18bc6710ce62d0a17ecb85167e0cac58e42ef85b22c52170c1311b990ac6339866f16a909ce351869f13e107960f28272830b19bc0c2427387fe262a127cbf1131909361fc81ba846b0b8422d41b98372140c2848b34845308a44c98505130d08a6283850917e507b64b085070a0a257a0f5c4a3141a140c47f41e58a0e14144bf41b9928a14044a441b183622ccc28489468363141c2828944831712b428384aa830b19c43398b44803f007c24e411f85b2367a073c6570679007e073851509521a1c00f85cf023e07ac2b58bbd03ca165c2b781f1062e35f47568b2c823f145425485cf023e12c423984a90a2a047c2e7856b0b2e07c425880110cca35f45968c9f0ea6131c355411f8a2a046634381ea81cf039c18e8185031604dc34185450ace145413984a901ce1a1c2e781eb096215ac00f811f03621984240847d024a057c29685c305660b440dc849902320e9424a8548837312bc2498d890d3506c628a868703d615ac0c2818b026e1a0c2e784a9023e15142b380e70962007c33181ed1dda0b8c00c82b1062e14b425783b48317039c18e8545095214542e7868703d612c413985670ad203241b182d90ce61a6c2908f49046a06e20c2c51504e61a1c07385cf095207ac258801f063a154c1268185049e062c23e8d71074a0e741588033083a06c434181ed099506c6339868d0d361fb43f587f70ebe094c3bd8ba90a9629da073c5150b9e12a434381eb096211cc11485450a2a007c25485cf089e3bcc28680110cca1d6c3d78755095e06c40738d7c8363145434386650a1a00443ad87b10b9e06c425442298a2a12a42e7868703d612c423985450a2a12a42e7868703d609cc2278ef30a1a0044332875b0d561ebc3aa8753095e126419b868305fa132c108822908260bbc1ed8fa884e70c8413945698a5a2b7456982891575062e668818b17a1159e28a850d0022151433983630f5d154e2a285150a1a004456c8bd917fe12ec5e64473978614244ba43638a2a05ba139c5cf0952145434381eb096211cc1398ad10a1224b2139c5150b9e12a434381eb096211cc2a2827308fa113c2a984af093235e434983631ade335c27a4553804e25d2239c44f095214542a286730b9e)))) (q (q (ReplayFast.packedGroup 6 0x242c080879f13be235c4e84041940a277c4e8890b09a6009a01dcc4511ae0b6c58a4035827e2bf2014c6870496033c425808f005200cc0a082f7073e0e3418d834b03da3a7c76081db019e0e7c206884b0ada17d42bd8281196e17c42cf803504fa0eac0208efa806705042e485f0805300a40198a80806b3b041348ee50b361fa2019c52b0052023c18d868705ee157c257834b04560b82014c6870496023c29580cf06360d2c1c6857d1b8a00a434487ed0f4217440d882fd11a2309a014c52b0d0e092c42582f7011e0c6c1a585f1081600a423584db1e423cc479b83df019100a61258687011e212c2f8840b02820bdc014847d0a560c6c1a58033005a00d41ee8f211d4e3b2c79882e90456309c064829d03b60edc1d98e2d1bae00ec03081fc806b092c0678687011e15b4019884b0be214ac6e2857d0d121fac7b9814105ee00a423e831b092e0cac048847d0496196c07b807909ea186431480348123092c42581410d0e0bdc295808f06360d2c2be85ab1e8a09f4442809113ae0f9a019c24b0d0e023c42585f1081614ac6e2857d0d121fac7b9814105ee00a423e80cf073a15b4101831b069615c40198d4908ba09740f784030c3216c416b80351af2087c07e81210a1622ec2a18097156d00d66e284970a6a0b7c44282d301ae22f2014c52b0496033c047831b171a1a1c1a58269071a212c2b6857d1b8a00a41d48fb505c6057426e84210b7216c417b8d3f03da0ed41be8f891d3a374c1968f23196e3b0478f8e271e4e321c01a819708320a7c38640298496033c1ce83c10496033c1ce856d011e080c295884b04b2034c1258571006605642b686870936418c6e780ed05f21a142d58d3f080e110401440d38a5637142be86890fd63dcc343824b011e09642b68203019e0e742b882f9092e00cc0ac852b1b8a0c6c1a5884b0afa05042f880fb0cb60ce403c861905be22142cd80d30aea05aa07dc497073a16ac69f84070a6a02d407d408f8496033c1c6884b0ada15f4343827905ee050416682150b92023c113839b0746133430c85b102060d2c0f683ab02d20d340f441698fba286429b890e820715b42b8830f03a60f22047c24b04f2212c0a085c9059a1a1c17b80cf071a15f40478103110a16ec10c8641045d040e12580cf109609e404781410b920b3434382f7071a15f4442868f0fda1e842dd8308811f092c4258141059a1a1c17b8885049609e442581410b921a1c2be85bb0522040c12580cf011e125c10a83a5073a15b42b8832b064a074c11a408f8afa1a1c13c824b109605042e4868f0fda1d7c3a580cf074a023c16682f70b3e3a9c76581691e0a33040ed85110412087216fc4df0121085613c824b10960b340a0868705ee033c1c6857d05be089c442821487573a7c76082311df508561d5868f0fda1e842478215142d14ae1258279109605042e44511819e0e74425856d0ae20c3c0e981590b550b7e125884b04f2050434382f7059a15f42b685d70a7622142dd8a330a5608920e9c2df03a513fe50a8547144508563bc8215139d123e4828779120111fe0fa8f4e84331a1c0c5868b0fda1d2c3d08219044a0a442648a18845f062c112847e84331aa410c84ff099208bc2474309831601b418444ff939a185c4d44219936a185c50541dd880213340ee85110896086213cc24b09fe212a137c5991a7d06be51e8923112e295a0b4c34b0496033c047857d18a63a9c6608f21148a0da40d7826f04f201fc57488cf167a2e0c4408169188107be0a081ee8baf16cc7c78d3e83a7212c0a081d288431a1421045d189b20a8470045378a6e30522e6c6130c2a29222b7d05d0fd619b434e856f07d206322b7c3ff0ade0794129833c8837106c2e6457d8b9e212c00f41af948a0da40d786170af911fe4f1847f031d17364dd8617141d166e7118e9e8123243c4fc89e3012227d22afcc27097e0322273c4e7146113762b6859a81f303e441c855e82cf005c26e90c502ce005a2e5c90d142601fc4e14235846a00ca273c4e717710bb62e782ed0e4117262b686830c4e01e22e3c62d0c5602e21a0c3411cc1171633982dd1115170e3138ed51e89170612283f1196916fe52b8617167116f62f88dca898f11f407384c684ab095412543c58c262ce200ac3c5002916ee4e086171421161e2ad85870b5d108e6fe871f0845122e3448c870fda1a8c32587a1091627aa2d6c6a10d46297228ac5151d0511262e7907b003d10a605980b5068610a2211c0b3016a0d0c21142558c4e3d142bf8d9104aa11222cdc4210b3516a677186c48b4f399431b43e387c6005a2d1cb8f176a381c5a845a188a21afa297c6090c0a18b475244d789ae0df465a443f8a5e10fa2cec4d51f39165e2948c130cc2196c2cb45998d6e3332297c551077d11262978348824f3b8409381a10891165e0af8eae8357056c0d481ab0d85145628a84f0878f1a2c3f6875f09a6130c1e38b251ed22e722cac43d1a3110867d0842089c7190c27145918ac209822c7c5630b51162e1c684591f7105c60b8850709fa2a0a2c3c65900b23aba2bcc5790c2a36ba0a7c36f029e3da22c2cb810a0a2e120b8c91909f2246a007c529005605c40078d08829f091409d814e84531a2c3f687c9154107b61b482fd184e14dc59041b1845206c40f64581875e40c4302412f8256) (q (ReplayFast.packedGroup 6 0x39c25840958282040c11d88ce8023004404a8f53012e2b9a04ac0970022177c09486730d161fb43a582bf015a0c6c2ef8a3b024e0252056c0210cca01f4056412995520f1479440978022177c3098f2902920514356809715c6116c2638128828b052428486130022051479485df012e116c493893f20ba0cc43f587f704a61dec4948d81063624420a4c6130022177c0a08391044a3ca401084ca828b004401d81451ea6142449541458c26004479481450ce6004430985df007601bc0c681f70d4628dc18d8ab8828b184c008803b1e522a92008ca11004200440a1c5dd023100463098021028a052432380110a1223dc1dc831b11f20ca4481811d0b890046309822502820e440a18011031d050e0108142829300ec0a289d9007623ec284861311da063c4d786a3063627920a2c021028a142447a41458c2605041c882250995050e00b8b308283199428f86430c8233ca094c4fb0a12184c01d80210d0e04642f583910116093c4d2894d133214a4392899505f238a40a1407d80fa2c0a093c6150c2628ea013c4c3004d048618b80fb18221d4c2618e20820b1d2c0c181ae82070f84320864d188903ee4d08b03112e2d5a07cca6b08aa23b418340af820a0b1a030c56919c900ee01d8021015e0c8403040dd8f2a1afa057c687003e17542e182ec815b21ec55e407d8c262b9a030c31f00c101e647689c080c30184010807d07d2037479481eb11da26e44d589b30ce6235c056868b00f203f405789b481bb27445718a3d012b07dc037407d80c200ec010831907d201f406e809501f6131c476857701f103ee0c588ed01f326b428e89aa81bb00841f4831901ba27244e389cd11ea1a8c25640dd807601f4341802107d20c643438061147a07dc06e84c715fa06ac562893b027e0bec70d40dd879601ba03ec02107d20c64030807d01ba23b44d689bd136623cc35185090901037603e809580420fa4794806080fb00841f4831900fa14cc4e489cd11ea1a8c2ac407d8d0e00842f68061147a07dc17d8ea880f323b40c686a1136d01860108079062e289c58183e900c22a5a03cc02100762c0c04a8a7d06320aec03c80f901ba0aec53e807d172503e60f284c707fd01f60c78a5300f901e601082b100f20d8c0c640f78cca12d429f409580420fa418c809513de0d8c35180dd831a19c450d4095804200ec58180950d0e01e426380dc80f3008434385ed00422a5c5fe8b57134207d403f8079195212bc07c409596ae2a5c22a807880770c7c01d406f80de138c0c6403b8042145c01d406d9b5a3092022cdc3152d00ee01d8021012a0c84022403b80760084343806d08a60bec2f98ea880db00ec0108b0716b211fc54d403b864200ec010868700da07dc17d8f011d51023e1ec8ea280770c8482e87ed0e96008407b803b011d03de53d83e906423a6448f40979ea60f2a04ac9c5145623b44ea4045883641743f6874b0d3a011404a8183139a130447a409591e626a444b89aa811f3ca411289110a1228ea036c3190add011682e87ed0e96089419e8937112e344a01dc6150b9a184c15f8a3a806707d474b40298d7e0a142ae40259dde055a010c103005200842be8025063a0c8c2df8b3916a22d0458a850106e50096067856d005200842be868706420be40128097063a16040938185156a2cb45a38b5b00760eec0a2402580520c8c0148321063a008455a8a57162a2d8c5968b1f09a60522010c025005200cc010808f0afa19cc54e831d04e606345128501142100ce022884b0d0e00ca010c021004b0c8c0144021805203ec0368021005219cc2be80cf0642009426b831d048a0f1a012c029064201b4010808f0afa04844e882d90ce61a2c3f587551ee61fb43af87ef0cca16ec27f8ddf004a008c4f6406d805203ec01084af041a01162be808f0ce600a434587ed0ebe0c74022402180520c8c0104045946600944f9402182061a1c42580cf0042025c2f84021804200a4190857d063a19cc34487f70ef61fac3aa87ed0ebe1d2c3f78665008a05740a08c9e808b03dc57e854715cd008601483210ada033c2b885f50afa19cc34487eb0eaa1fb43a581610d0e0c7401082d91102327c022806d0b2e14a4609820d087e19640ac826f00620254757851505f20cb40be81770c02171c0ec8e471aee036c10882f302523274725828f1c9d056601480cf063a0e342be86730d121fb43d0808f02b21a8c2dd8a170a1e28420accb850b0a23445c4406d8afa19cc34487ed0e9600a4190831d00421fdc3bd87eb0ebe056464f875502ba094c036415d85b22db424c8b9682b300a42be86730d121fb43a580cf063a00841c6875f011e16ec24589e9004a14342828a1482830094036cbbb0a962a82012c877004a0c12010c029063a0c842be86730d121fb43af806d08fa2b34562836f004204ec7578b0e80db033c1c6857d0ce61a243f687a101ee2b9c578850500d9048618e8028811f023c081c02901f70c84125408f81f61a1c014832310960504166808e81f70c8401440f7947a185c57340ed820e11b446c868881a719cc10740c990f62afa04bc1370c4e1a0c0ff85a5105502465448e751245023e17d888480f319cc6748ce080c31a2c3f6874b19c2359c0dc864d031900a6014831f0afa1e7c0308cf7035e128c0fa8ce105d604044a7406193a2) (ReplayFast.packedGroup 6 0x3c20081ff00be01940b18351171e2e245ca847d018a12ec025406596da0e045da405f8046092c007875f03f20b6433986670d4a160c3f284751a5e3ac4285813b0b4627dc2688e44807700d401386730006092c2fa868b11da3d3c3f681f903e61d7c339896712b23da4194899120b21b6201ac0270ce6000c34587ed0016008c1258667006a24ec02f803b099e3de457e405f8fea1efc007840103fe00ec5668b0115ee2c2428181bd0976022c2c5854c8077185425440358006009c1258023127619cc34587ed0ebe2b34562814f006a0dba013cab5004e2ad43cf894f00760404622400b8006092c011800b00be019403e831b00dd01f601180030496002c02f80650ce6000c34587eb11da1fdc3bd8f730fda1d2c15f831b00fa299443388891b6e331c0c881e680fb23b44914065961e0c6c339868b0fd63dcc3f6869d159a28f44448cc70f92142c30c8539099d017e0058ab5004f23b418d8a568017002c0138129000619cc34587f70ef61fb43af8f4f03f2092c2fa836912ce0d6c1ac80cb054a2562013c00b0a5a009c4a78b1502062d8a013c003163d002e001824b0046232c34587ed0ebe2ad40058027158a0dbc01a893a8017092c5678ab90376002c02f813b0299009e0a78ac48017093456740039b720c7c01388ed000619c43398a4c8007024401380030016183434f868711da0254692807d071a37da013c0030122002c306869f0d0e2ab4692838d1bee2bec0c64003863e0c6401380910016159434f8667000619cc16c868b1a4a1fb41c688988007009c048800b0d3e18340118095000623b42bd80930bea005c0738a4d09fa11cc527838d00c9024e06480278632002c0488027155a17d40118d250c1a0e3434f8003031a133c032c47d0a523584757881d033a108a013c0910016009c55b88cb127e183434f80230af634940c6838d0ace11f46b08f5115f203f4265906300ba04740328fa702da0f641008c8508d23552048c319063e002c306869f0122034c04988ed01da19cc16c80c51b3e2a12076ca5104fe292a049c60d0d3e151433982d905562474049891881a7002c048860d0d3e0484172818f024d0246005860d0d3e15ec06988ed01f21a3c3f6874b01221072073c91308222502069c0d30046000c00585650c1a17d42bd80f90d1e050c3f685290fa620740ce842904d60fc41fe85f9070e1392069c00b004e034c306869f11da2a2c52c811f1249034e2b2869f15ea232c55b8ac705ba03dc57c400b863e002c4768a571b4a3d3a005c0d300162c2c18c814500462ab434587ed0f86039c57d80fa81cf11f420081471a920e3401685910b11034e2bd80d301ce35644768f29137d039e18c8027027223b4076818501ce1a2a09cc8ed14b22494094c6730202235a069cb0b01a628f2076c6270d0607fc128815481a7009c0118319161e185400783fb155a133c0c640c9804e01be0948d111e9d002e069800b11da15ec03785791e52191c6a783b904fe26d2037c06f01d9002e51e80d31616185418c82e50046199c0908141024e0e34339868b031a1fb43fa86a307f603243df8ac308023ee413884c508ae002c32e801b04c1034e18c8027004615ec09c88ed01a603e40a4800f16be1484227414982e203b654480ed1245034e52c8a8b01a6249209cc027004615ec5858139001e03e40a141458c2a28f20a1c5530d1e2bc457e87ed08f21e8402b848c827315244658ac70d4608a2094c8ed14b1049e51a83db15462ac430a86a3093904864888929124e24c449a86150d460d4a07dc6670fae39ac1fd81fb0b59009e18f802720ba039e3f6874b035d009e013866d183e2c2c68e89d0815b02b427b84fd133d02b660b8503133501f603e84f709fa247203eca8f0a06246a037ca930a06248a036c47b1711009e18f869d20ba1fb4333806d0fae008c3a580270ae60c6403e84fd0a0e02b402f8897157e01bc56040ada0ba1fb434e8023015a23b420e806f149d02b65578aab00df11f4037407d929e017c4ac406f899a34bc30c86d680bf41743f6875f10ee0c1430c8138804f1a7482e87ed0cce01b43eb874b0632009c283805f112e1a7482e87ed0cce1f5c3f58af1158a094c267405fa0ba1fb434e8ab511da295420e805f1485009e2bd893b11da009a036c61520ba1fb40828a3c804f244c48883b91e9d008e2bd80270bbe008c5084027804e00440f88f4f002207c41e28646804f2b9c011c01103e2008c30981430c8d008e70c8613002207c4037850915c60f2c0118027127d00ee16d82ee804f00440f88d0700de24e4263845a804700440f8861320ba1fb43e1858d0722191c4964011804200445fe80110042008c03e803b0252008400880271c82307201dc0e700fa008401d8011062e008c57280270d0e01b417c81d1037e3122036c6650fc60b2472087af1f86301c5fc8b4e8047009c008803b004202b42848023024201b409380fb02531a8460c40fb8cca1f8c7e180fa824f092c34385290afe1752090c02100220482073c02100222c0a011c0ad0a12008400880e7004e199434e88d30eb62c0c608812705b20cc40114127804200445ab407d8022008460840239ee61d54011402780420044056807d16ae009c60841038fda1fdc3a5875f0ef60cea073c03b004200445db40ad802200844d0409788fa))) (q (q (ReplayFast.packedGroup 6 0x36ac0e880090256348c18f905280b700240948e3f02fe016a027c1971dc23b32021c00908b204a471f8043009e348c128806280d3011c7d74063884a027a027c129009e38fa021c009025238fc084804300b7348c027c12b00b5010e0bf9053169606842438130801332ac0948e3f009e067c70e80631b56002476181310256348c24b80e503463b0402180a7025e030c08781610382230c2ba8eb2809f018c09880631b5604a471f81090256348c65380091d86018c6d5812b1a46125c02783210229018e0948edb1c7d010e0948e3f0086016e76d8daa8087010c0948e3f02560604691404380123b0c0218ecb026204d469180e91e05010e021804d80c6000a021c1291c7e04241de8ecd086a013476780091d863adc65580c300d21164021842d00b63b4414a80730a82049c16180c108c609a4745840d0b2636c2039c1cf03a206241aa8518808700dc06187d911fa1b9437387450f3a11840218464809b0fb400140438a8201fc0e88355058900fe7658131026a4244691400987ca32ac20a838d08b204a471f8043001202a4788804d20e900260948e3f025e10540048269007e1bc43ce845f0a8203dc094836d1c7d00260948e3f1e223b0409780c300d20424004816111721ba4167828d0f8206640ca8118801304a471f8f111d8204bc20a80c300d2042403987990f2e1e44167828d05460aa43e080091d663b440cc81951d9a0c4c6d58e1d01e23b1a039c45f0a82097a026cec100e601d403b83191c3a3acc21383031129010e6558eb7009a1e0475b8cab0086013620a86ed0f261e6c3f88085066609a41368e8b1da23acc0f18267055e098c76385f50a79010e75b8415008601a40948e3f204640fc16a812109d6221411e80f31a46013406f809b1d8a42446d580f50886041476840f582362f3204dcd23025238fc1ba843307860e5c04d83990cf212242b1810d2122086c0b98dab0f9a38740c984430b1d037e691802f01be03a40758dab1c3a064c2218ed10c6a3b141ba843307860e5c04d83990cf208fc2c7821b0f9903ce0948e3f025636ac0998ec501e6424c01780f50b6e0b02099c375073215ec1059092825f10dc21a8ed1065e3b32094c1b50266348c83181a681e703cc8494127832e049a084c1090005049e0cd8118824308dc16a4109824202940848da11d85042608483e51d910486216810981b238fc0508108823338747148daa8213069c09986f51a45041e0178edd1ac2101a067ce5d0e921ec43ae87890b823102062c4930759014e09780530b29007e4e9801f1566353451f401f94522acc54c400382122fa40018119003e173c42581f1165a19cc062868d0fda1d2c64f8ad8818b04240b78be8800703145bc810915b2000c4ba8be9020e0c8c06741078e821d4c3fb879f0d15033e53984ed15b10316093800395b204245f48161000600440f8810917d22cb40b7869a8007041c0018bdf02122fa41cf844900062f7c1cf810917d2048406781f1025212bc24f8bcd01fa19c4062412982122fa40018bdf073e048406781f102021a42090c16100062f7c0848be9002a03f41f98b2c820f2cb45e3810702122fa454088a680070584084800317d10426090897515b22cb416c8109112e1d243aa8e0f1799048618e8b79179a2cb416e8ad9021204845ef8a05027a0afa084c10917d62cb4198833502722e92090cbcd02422f8c0848beb165a19dc56c811d025229cc50282d9042e148c6704129965a04740908be302122fac33b8ad905b204a41798217140904a65968ad90eae1d2c44b83d4824315ac76b86810bd215ac08b823906f604846b2410982522e94084813986322de2094ca05027204a4539413982120c6c5bc4127863a25d2084cb2d002e04242f48be3140a2b6433d821705b6049c3a48755027104265028ad905b60c0433f8017165a049c3a48755179a19f4707811d064e0bcc6cc8211042e042443c8be282730a64179412986aa2cb456c867f002e33840fa82b90d321d3c2e785e90e62090c5f141279bd23ea4539810107a9048643480b71b4102b60568bb681970bec50385cb0195047e0ed820904621ca2044c31d04c9007618d8b17063e0bdc20b8323023e094465082bd1eee022c1608425014a02d45a6801d1676056c09f8089081e38aa08fc9e116ba2cbc2ed8b4907760c7c17b85f11e6504260848fa6820b16cc76941038346069446e40819902020207dce4d054e41e207cc5511d1e13c207bc1d5016641d2076c82f0de5039e12b8cf11f95034e65d83d91971032e65d83df197d032669e83d91a75023e0478ea0818b33dc17540ad944e0ae454b409583be0a5c0eb40938b4e33fa048c4011bc5022e66783af05820e14277407d8ada0772037c56d099900f60f0803c80db0ae451e406580ca401c4e0406583ee07ec4e8405f8c2a2702029c001087a09d4695404b8a4e0ff4135403b84a209ec215403580a61682013c02707d635ca013c193032e3762011c5310c5e186a005c401029613ca001cdb9000600d4013831b0ce61a2c08287ec8007009c339868b0fda1d7c01d803507e63d3c47682d90016000c333802307de012c3f285830ac6063427e80ad1522095460d404b8096058c0368b8a80972ec423d8bae8047009c339868b0fea1efc3f6875f006a3d3c1f9803b0016008c001824b0cce) (ReplayFast.packedGroup 6 0x14a472388dd001e024c00f8011001619fc46e8015861a0332005c01d0a520004723800f012613cc005883f1cca156c46e801f017203547578315002a19fc6f3807109220084011c695117900860c3805b1e72005c0b2812d1346174c4d0401f83520adc77740158002391c00786570056005200ec01105f20004005855b09b20cac45e400f8a5211142258038801714a40008e4701de002c00e800f003e043c0128724803f002c00f847d021d007e00e802b00160c4400f867f0cc5007e00e85290016000418d8011005603bc030810b006200ca00ec00b0002391c294801d08ce005432c8eaf003e1b140d4830d1bf9007e0008e47003a14a423380150cb213bc3e88eaf0cae022c049855b001603bc00883cd008e02cc1598dfd0636136408580630062007a00ec00b0002391c00e85a50896005200ece470a521964277805d19c9005601d86370b49002e005865902f63aba005c5290d86004400581a902a20332005c5290d86004418e902f00760004723852909e60e542d280011c8e112c01d85290052002c2374001907e14a40008015038e05cc75784f30cb200ec01a803e802b14a400080ef002200541df85870cb203e200ac001002614a4077883f0506005432c865709de3abc00e855719220d1c1a286c50b8e1f441118113094a17b40b3401d8a52005432c84ef075e195c000801301de0044257855505f2043c0888063017e0f8c0348bcd165e2b6c4bb83f5174d0056000852901de00442d7803b0b4a11040878111012e010c31b40138922043a003c28b064900060008011107e14a400388dd0d861b1432c84ef1d5e38a40cf80130b8e01543b785d5002a17b479e401584962d82009c0070a521b0c32c84ef075e2374000801101b20be41f14007800200442948007014a071c06c902f002612440388093002e003c1d385ef0139004e008831b0065001e0d18011107e14a40098007056a11441a488730399004e0d18001002207341918529002233fc0194001802214a400080d700260c6c74a86c505520c8c220801480273f042d44001802214a400084f309de067c32c86c3019a00ec2d287bd02a232d422086368003004429480010b4a19647578cff05f238a4009855500a1004e294800119fe155c36280110b4a196475787bd1d06004c26c8d6f1ac1004e05b844102a210e2000c011107e14a4228883500260b4431b85f5001e15b420283d3006e005405080bb19220364068801d0cfe124446e80cd04920c3434a802700ca015c000401d8142003c00882f9003a008478a85f11b96021c5024001800235046968d311a8a10d41368094803b004417c800f003a0d2435c831b012e00b200ec01105f200dc007801d004500b61c184e71a61008e00882f9045a16f4065401d8ada0a2c01e801d0be23cf40438c82802b20fc29483cf000e34247574013814600ec32c8eaf01662284008c83f0a520c640088013039207141a78045039600dc13580b911ba1b0c362862d0cb23abc02c8e8f005e0f4401185570392136400a85d50bd60dac1d04023802214a40098319107e0d3c36186591d5e016446e80370aaa0e3c47882a11a85004e008831f0a520c642ad8e470642008c67f85a501ba1b1432c8343067e13bc0ab8dfd103a00b400983d71d06041c26c402380960c84294881d0046156c03584d9012e1ae41b8406b8a520c8401b849111ba043c1af88bc809714a418f8011067e23740118370808f003c31b40239c8e0c7c15481b2802314a418c80b50022391c222832104d5004601180b5014a02dc18f852906320724025826b011a1114228844d1afe00d42ab86c50cb203e41b28367005a357c1028011008d01a66ae802080cb0bd4073800880c711f42788d611a52335a021c27108fa35840218eb080c313642ad401380c2004a02dc47d06fd013e09f80ce808f2214065401f84960bdc00f8885011e281a022c1cb038a0d0409b80b88087011c0758179021500de7148ee1006d00ce1038043152e2c0c17f8032808701140278065008628f47a78a568087013c022805b00ca081c1668063159a01b40214063809e0114476405b80f22742022c04f040e011458682f7066e00cc68284c3081100ce16680ad0066289a027c2cd09ce081c00f804385fe3a5a01fc2d1007714a42d282b50d8500de6c984f0803333745d6803a801304a471f803f025238fc08480091d92155400c83b1039d00660948e3f00123b242aa8019195600dc05e810902c203b4238846b016e10bc2238445089610347628ec701060de4374877d07ee17d403d831f011100660048ec90086107c76381291c7e00640ba8e1d02fe348c0718161025604d46d58ecb05e2013c770836106da3b347608eb70876138414980c70d99010e021800908d63b22021c1291c7e00640bf8d2300123b242aa81351d9500660048ec9025238fc0848019039e15547658131026a01a4691401980123b241658ec3025238fc0c4819f034a068c0d08e1d1d9a3b046d5806b0256348c143809f1d6e103420f80c705263b1c1bb843b21a602c2004c10900b604a471f80190012073200cc0431d8a04a471f81a11b56069476684a708b210b45e6400980c6016c00481291c7e071403990531a2a348c00c812b024636aa039c109025238fc02d8063038a2d2a031c1291c7e042402d81cf0342)) (q (ReplayFast.packedGroup 5 0x242a000c9d10002242c00389f702020012000c0011466001c00589f6800300045108003001a28c43cf89d10012285c27c84c90d1a1fb450e874b0f422344259838d144e12e418e81f10e8227ca004c007001a28c43cf80030002288450e847b097e1a343f687eb0e9628c44e8831d064627cc0048032801b0004510800d0b3a285c27c8a1d13a2153c4ef400d800e0bd2005c00b13bd001e19089d11216004451084fd001e00344ef80fd002a001c3bf4011801e003407e89df11021d243aa82d9143a383c0008a33066a0c644f94007802e0c644f98011000e28ca008c31f064212842dd856d12160c644f986a90022288450e813f009e11ec50b8d5d03e214bc3a083f109d21d2200bc017144d001e00c8a2113be1aa4190890b027e001c50e401993be1ab400b8a27063e0c8425085bb012201bc03e85cf0c3217a443b8a30802f0c7c02f40158d3a1a84519801114410016007890b06aa004c0028a1706ae28cc3a689de800b004c48581b7000a27cc0558213146600045104005921600543ba8507000a02bc50e401592161e841238a1c800b242c0db835d143a141c002827706362702009ca251216277c04c8a1c801f0104518400d93be242c4e88a1d023a225c08087510f4a091c50b84d50456337c1b58080801728740058a17001a22244088759023a2e644e8400b943a002c23b84b70f59002e00581b712160cc41aa86ad143a047428d8a21006e0bd46e6831d06950036285800b036e242c50e851b144221ac14489f280172874198800b144a12f4289829b0ca61eb2005c3310016288412d82d913a1002e50e800b095637d43b982408017287419883551216079c40a87750eee142c3d087ef0eb2091c7b88233142e28c44f984d50e4a054c1c440098e8210c40f8856100d1001e19a87b2800b34043268802800314a400880010d060384002872503520052002c005000213641fc400580020fe40088529092a15fc248883f026e18c400280b9000e0024341803f01c208841738311024a004c209852505ea12bc318889b0092173c2da85ab002e120c05f80c51a42006c18d888500ce098c0294009907e000424a8631000a0fe42488e47062a002434a85b30bd2005c1d3800b021e015c064400b80021254002883f0d0618c47238315026e14a42bf80ff0022304c0a8815e8013002c44d400781ae036c7234005800214a40708011050603ec00083f90142040c1c5852901c206a4279800d022e005c77a8eaf090a15fc00c82830922125400880051cb60bd42cf889b0b6a00241c980d3023e023a002c1ad0206001401182ad1fce0c2c003400b80220bd2000c01d0002) (ReplayFast.packedGroup 1 0x268003063a27440008012800727cc0008a2513be287400181c313ed000e4ef8a1d13a2000451280990642))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26291 : (runProg 6 (evenMask 217) (s26291,get4 s26291 0) p26291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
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
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h56 h64 h68 h76 h84 h90 h91 h94 h100 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s26291 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z5131 u84 84) u100 100),Z897,Z897⟩,⟨Z1905,(R Z5755 u107 107),Z1905,Z1905⟩,⟨Z2761,Z7283,Z2761,Z2761⟩⟩,⟨⟨Z268,(R (R Z4324 u91 91) u100 100),Z268,Z268⟩,⟨(R u94 Z1110 94),(R Z5268 u107 107),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 Z2119 121),Z6906,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z7478,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4911 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1447,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1447,Z1447⟩,⟨(R u62 Z2362 62),Z7069,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z7691 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u94 Z690 94),Z5007,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1695 65),(R (R Z5539 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2566,Z7189,Z2566,Z2566⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4064 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u3 3),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1957,(R (R Z5857 u56 56) u120 120),Z1957,Z1957⟩,⟨(R Z2849 u56 56),(R Z7333 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4476 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R Z5311 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6938,Z2194,Z2194⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7523 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4933,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5441 u91 91),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2423,Z7090,Z2423,Z2423⟩,⟨Z3491,(R Z7737 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5044 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,(R Z5592 u100 100),Z1756,Z1756⟩,⟨Z2619,Z7209,Z2619,Z2619⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4138 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z989 4),(R Z5207 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u7 Z1996 7),Z6211,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2938 57),Z7417,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4560,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R Z5332 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u12 Z2251 12),(R Z6997 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7588 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z615,(R Z4952 u91 91),Z615,Z615⟩,⟨Z1588,(R (R Z5474 u91 91) u107 107),Z1588,Z1588⟩,⟨Z2454,(R Z7132 u28 28),Z2454,Z2454⟩,⟨Z3546,(R Z7766 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z787,(R (R (R Z5070 u56 56) u84 84) u120 120),Z787,Z787⟩,⟨(R Z1787 u3 3),(R Z5656 u100 100),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2659,Z7232,Z2659,Z2659⟩,Z3763⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z4224,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨Z1070,Z5234,Z1070,Z1070⟩,⟨(R Z2053 u56 56),Z6889,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),(R Z7450 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4648,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5365 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z7044,Z2310,Z2310⟩,⟨Z3351,Z7625,Z3351,Z3351⟩⟩,⟨⟨Z652,Z4981,Z652,Z652⟩,⟨(R u94 Z1635 94),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2507,Z7162,Z2507,Z2507⟩,⟨Z3593,Z7825,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5100 u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R Z5698 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2682,Z7262,Z2682,Z2682⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R (R Z5137 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1920,(R (R Z5786 u56 56) u120 120),Z1920,Z1920⟩,⟨(R (R Z2770 u118 118) u125 125),Z7288,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z295,(R Z4348 u91 91),Z295,Z295⟩,⟨(R u94 Z1119 94),(R (R Z5274 u56 56) u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2136,Z6912,Z2136,Z2136⟩,⟨(R Z3092 u64 64),Z7486,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z473,(R Z4915 u84 84),Z473,Z473⟩,⟨(R Z1472 u30 30),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2368 62),Z7073,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3437,Z7699,Z3437,Z3437⟩⟩,⟨⟨Z705,Z5013,Z705,Z705⟩,⟨(R u65 Z1703 65),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z7193,Z2581,Z2581⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4088 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5181 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5869 u56 56) u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2864,(R Z7356 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z325 71),(R Z4490 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5316 u90 90) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,Z6957,Z2210,Z2210⟩,⟨(R u62 Z3191 62),(R Z7529 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4938 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1554,(R (R Z5449 u91 91) u100 100),Z1554,Z1554⟩,⟨Z2430,Z7102,Z2430,Z2430⟩,⟨Z3501,(R Z7741 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5057 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u100 100),(R Z5597 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2635,Z7216,Z2635,Z2635⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4150 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R Z5211 u91 91),Z1028,Z1028⟩,⟨(R u71 Z2012 71),(R Z6311 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2942 57),Z7421,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4580 u56 56) u120 120),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1222,(R (R Z5340 u90 90) u100 100),Z1222,Z1222⟩,⟨Z2256,Z7018,Z2256,Z2256⟩,⟨Z3318,(R Z7592 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z625,(R Z4959 u91 91),Z625,Z625⟩,⟨(R Z1600 u91 91),(R (R Z5479 u91 91) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2477 u64 64),Z7138,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3563,Z7783,Z3563,Z3563⟩⟩,⟨⟨Z800,(R (R Z5074 u84 84) u90 90),Z800,Z800⟩,⟨Z1803,(R (R Z5673 u100 100) u107 107),Z1803,Z1803⟩,⟨Z2663,Z7243,Z2663,Z2663⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4244 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5247 u100 100),Z1076,Z1076⟩,⟨Z2071,Z6893,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7461,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4698 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),(R Z5372 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2320,Z7048,Z2320,Z2320⟩,⟨Z3372,(R Z7650 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z659,Z4990,Z659,Z659⟩,⟨(R u94 Z1643 94),Z5510,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2522 57),Z7167,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3608⟩,⟨⟨(R u65 Z849 65),(R Z5104 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2694,Z7268,Z2694,Z2694⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z5145 u56 56) u84 84) u120 120),Z917,Z917⟩,⟨Z1928,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1928,Z1928⟩,⟨(R u62 Z2781 62),(R Z7297 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4366 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z5289 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2162,(R Z6922 u28 28),Z2162,Z2162⟩,⟨Z3106,Z7496,Z3106,Z3106⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4921 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1485,(R (R Z5419 u91 91) u100 100),Z1485,Z1485⟩,⟨Z2406,Z7077,Z2406,Z2406⟩,⟨Z3445,Z7718,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),Z5019,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z5573,Z1724,Z1724⟩,⟨Z2590,Z7197,Z2590,Z2590⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R (R (R Z5190 u56 56) u84 84) u120 120),Z971,Z971⟩,⟨(R u7 Z1981 7),Z6043,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2869,(R Z7360 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5320 u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z6976,Z2243,Z2243⟩,⟨(R Z3232 u64 64),Z7559,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4942 u90 90),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1560,(R (R Z5453 u91 91) u100 100),Z1560,Z1560⟩,⟨Z2441,(R Z7118 u28 28),Z2441,Z2441⟩,⟨Z3512,(R Z7750 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5061 u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R (R Z5629 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2644,Z7221,Z2644,Z2644⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4172 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R Z5215 u91 91),Z1047,Z1047⟩,⟨(R u71 Z2019 71),(R Z6543 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z7438,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4596 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),(R (R Z5352 u90 90) u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u12 Z2261 12),Z7027,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3322,(R Z7596 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z635,(R Z4965 u91 91),Z635,Z635⟩,⟨(R Z1604 u91 91),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2487,Z7152,Z2487,Z2487⟩,⟨Z3569,Z7800,Z3569,Z3569⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5680 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2668,(R Z7250 u28 28),Z2668,Z2668⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4268 u90 90) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1083,(R Z5254 u100 100),Z1083,Z1083⟩,⟨(R (R Z2081 u100 100) u120 120),Z6897,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z3021 57),Z7468,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4724 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7055,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3380,Z7673,Z3380,Z3380⟩⟩,⟨⟨(R Z678 u30 30),(R Z4996 u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1657 u128 128),(R Z5521 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2542 121),Z7176,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩,⟨⟨Z864,(R Z5111 u84 84),Z864,Z864⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7273,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3927 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R Z5156 u84 84),Z932,Z932⟩,⟨Z1940,(R (R Z5825 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2825,Z7301,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R Z4388 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5301,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6926,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7515,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z499 12),Z4927,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5431 u91 91) u100 100),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2412,Z7083,Z2412,Z2412⟩,⟨Z3454,Z7723,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),Z5031,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨(R Z2610 u122 122),Z7201,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4130 u84 84) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z977,(R (R Z5196 u90 90) u100 100),Z977,Z977⟩,⟨(R u7 Z1990 7),Z6175,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2875 u120 120),Z7385,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4524,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5327 u90 90),Z1193,Z1193⟩,⟨Z2247,(R Z6993 u28 28),Z2247,Z2247⟩,⟨Z3255,Z7581,Z3255,Z3255⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4947 u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1577,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1577,Z1577⟩,⟨(R Z2450 u107 107),(R Z7128 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3522,(R Z7760 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u12 Z771 12),(R Z5066 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1771,(R (R Z5650 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2648,Z7225,Z2648,Z2648⟩,Z3757⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),(R Z4182 u84 84),(R u12 (R u4 Z152 4) 12),(R u12 (R u4 Z152 4) 12)⟩,⟨Z1056,(R Z5221 u91 91),Z1056,Z1056⟩,⟨Z2030,Z6885,Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z7446 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4620 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z7040,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3333,Z7618,Z3333,Z3333⟩⟩,⟨⟨Z647,(R (R Z4976 u56 56) u120 120),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5498 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u110 110),Z7156,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3575,Z7810,Z3575,Z3575⟩⟩,⟨⟨Z811,(R (R Z5089 u84 84) u91 91),Z811,Z811⟩,⟨(R u4 Z1822 4),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,(R Z7254 u28 28),Z2675,Z2675⟩,Z3821⟩⟩,⟨⟨⟨Z247,(R Z4288 u90 90),Z247,Z247⟩,⟨Z1095,Z5260,Z1095,Z1095⟩,⟨(R u57 Z2089 57),Z6901,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7472,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4907 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5389 u90 90) u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u62 Z2354 62),Z7060,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7677,Z3386,Z3386⟩⟩,⟨⟨Z683,Z5002,Z683,Z683⟩,⟨(R u1 Z1672 1),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z7182,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3618⟩,⟨⟨Z879,(R Z5126 u84 84),Z879,Z879⟩,⟨Z1895,Z5732,Z1895,Z1895⟩,⟨Z2740,Z7278,Z2740,Z2740⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R (R Z5134 u84 84) u100 100),Z909,Z909⟩,⟨Z1911,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1911,Z1911⟩,⟨Z2764,Z7284,Z2764,Z2764⟩⟩,⟨⟨Z269,(R Z4332 u91 91),Z269,Z269⟩,⟨(R u94 Z1113 94),Z5269,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2126 121),Z6909,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z7479,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4912 u84 84) u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2364 62),Z7070,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,(R Z7692 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z5009 u56 56) u120 120),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1698 65),Z5541,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2567,Z7190,Z2567,Z2567⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4068,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z943 u3 3),(R Z5171 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1963,(R (R Z5860 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2850 u56 56),Z7337,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4478 u100 100) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5313 u90 90) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6939,Z2196,Z2196⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7524 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4934 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5443 u91 91) u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2425,(R Z7097 u28 28),Z2425,Z2425⟩,⟨Z3495,(R Z7738 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5048 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R Z5594 u100 100),Z1757,Z1757⟩,⟨Z2620,Z7210,Z2620,Z2620⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4142 u84 84) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R Z5208 u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1997 7),Z6219,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z7418,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4564,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u56 56),(R Z5333 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u12 Z2252 12),(R Z6999 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7589 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z620,(R Z4953 u91 91),Z620,Z620⟩,⟨Z1589,(R (R Z5475 u91 91) u107 107),Z1589,Z1589⟩,⟨Z2459,(R Z7133 u28 28),Z2459,Z2459⟩,⟨Z3547,(R Z7768 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z788,(R Z5071 u84 84),Z788,Z788⟩,⟨(R Z1788 u3 3),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2660,Z7240,Z2660,Z2660⟩,Z3776⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4236,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1072,(R Z5235 u100 100),Z1072,Z1072⟩,⟨(R Z2054 u56 56),Z6890,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7451 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4652,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5366 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2313,Z7045,Z2313,Z2313⟩,⟨Z3353,Z7637,Z3353,Z3353⟩⟩,⟨⟨Z653,Z4985,Z653,Z653⟩,⟨Z1637,(R (R (R Z5507 u56 56) u91 91) u120 120),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z7163,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z7827,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5101 u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2686,Z7265,Z2686,Z2686⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5138 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1923,(R (R Z5787 u56 56) u120 120),Z1923,Z1923⟩,⟨(R Z2771 u125 125),Z7290,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z296,(R Z4356 u91 91),Z296,Z296⟩,⟨(R Z1125 u118 118),Z5276,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2157,Z6913,Z2157,Z2157⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7491 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u94 Z1475 94),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2401,Z7074,Z2401,Z2401⟩,⟨Z3439,Z7712,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z707 7),Z5015,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R (R Z5563 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z7194,Z2582,Z2582⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5182 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6029,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2865,(R Z7357 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z326 71),(R Z4494 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5317 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R Z6961 u28 28),Z2212,Z2212⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7547,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4939 u90 90),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1557,(R (R Z5450 u91 91) u100 100),Z1557,Z1557⟩,⟨Z2431,Z7107,Z2431,Z2431⟩,⟨Z3503,(R Z7742 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5058 u84 84) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u100 100),Z5598,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2640,(R Z7217 u28 28),Z2640,Z2640⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4154 u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5212 u91 91),Z1032,Z1032⟩,⟨(R u71 Z2013 71),Z6335,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2943 57),(R Z7424 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4588,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z5344 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2258 12),Z7022,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,(R Z7593 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z629,(R Z4960 u91 91),Z629,Z629⟩,⟨(R Z1601 u91 91),(R (R (R Z5485 u56 56) u91 91) u120 120),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2479 u64 64),Z7139,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3564,Z7784,Z3564,Z3564⟩⟩,⟨⟨Z804,(R (R (R Z5076 u84 84) u90 90) u100 100),Z804,Z804⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5676 u100 100) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2664,Z7244,Z2664,Z2664⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4252,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5248 u100 100),Z1077,Z1077⟩,⟨(R (R Z2077 u100 100) u120 120),Z6894,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7463,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4699 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5373 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,Z7049,Z2334,Z2334⟩,⟨Z3373,Z7654,Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4991 u100 100),Z663,Z663⟩,⟨(R u94 Z1644 94),Z5511,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2535 121),Z7168,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨(R u65 Z851 65),(R Z5105 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7269,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3885,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z919,(R Z5146 u84 84),Z919,Z919⟩,⟨Z1931,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1931,Z1931⟩,⟨(R u62 Z2789 62),Z7298,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4376 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,Z6923,Z2164,Z2164⟩,⟨Z3107,Z7497,Z3107,Z3107⟩⟩,⟨⟨(R Z491 u90 90),(R Z4922 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1487,(R Z5420 u91 91),Z1487,Z1487⟩,⟨Z2407,Z7078,Z2407,Z2407⟩,⟨Z3446,Z7719,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z5020,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R (R Z5574 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2602,Z7198,Z2602,Z2602⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4112 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u7 Z1984 7),Z6103,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2872 u120 120),Z7364,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4508 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5321 u90 90) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z6977,Z2244,Z2244⟩,⟨(R Z3233 u64 64),(R Z7568 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4944 u90 90),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1563,(R Z5454 u91 91),Z1563,Z1563⟩,⟨Z2443,Z7121,Z2443,Z2443⟩,⟨Z3517,(R Z7752 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z754,(R Z5062 u84 84),Z754,Z754⟩,⟨Z1767,Z5632,Z1767,Z1767⟩,⟨Z2645,Z7222,Z2645,Z2645⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5216 u91 91),Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R Z6555 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z7440,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4608 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u12 Z2262 12),Z7037,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3325,Z7599,Z3325,Z3325⟩⟩,⟨⟨Z641,Z4966,Z641,Z641⟩,⟨(R Z1605 u91 91),(R Z5493 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2489,Z7153,Z2489,Z2489⟩,⟨Z3570,Z7801,Z3570,Z3570⟩⟩,⟨⟨Z808,(R (R Z5086 u84 84) u90 90),Z808,Z808⟩,⟨(R Z1817 u107 107),(R (R (R Z5684 u56 56) u100 100) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2669,(R Z7251 u28 28),Z2669,Z2669⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1086,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1086,Z1086⟩,⟨(R (R Z2082 u100 100) u120 120),Z6898,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z3022 57),Z7469,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4904 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5380 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7056,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3382,Z7674,Z3382,Z3382⟩⟩,⟨⟨Z679,(R Z4998 u100 100),Z679,Z679⟩,⟨Z1659,(R (R Z5523 u100 100) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z7178 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3614⟩,⟨⟨Z873,(R (R (R Z5112 u56 56) u84 84) u120 120),Z873,Z873⟩,⟨Z1879,Z5716,Z1879,Z1879⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7274,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u3 3),(R (R Z5159 u84 84) u107 107),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1949,(R (R Z5829 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2836,(R Z7310 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4412 u56 56) u120 120),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1145 7),Z5302,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6934,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7516,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z500 12),Z4929,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5432 u91 91),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2413,Z7084,Z2413,Z2413⟩,⟨Z3456,Z7729,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5033 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z5587 u100 100),Z1744,Z1744⟩,⟨(R (R Z2611 u118 118) u122 122),Z7203,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4131 u84 84) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R Z5197 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u7 Z1992 7),Z6179,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2876 u120 120),Z7405,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z334,Z4532,Z334,Z334⟩,⟨Z1194,(R (R Z5328 u90 90) u100 100),Z1194,Z1194⟩,⟨Z2248,(R Z6994 u28 28),Z2248,Z2248⟩,⟨Z3256,Z7582,Z3256,Z3256⟩⟩,⟨⟨Z599,(R (R (R Z4949 u56 56) u90 90) u120 120),Z599,Z599⟩,⟨Z1578,(R Z5462 u91 91),Z1578,Z1578⟩,⟨Z2451,(R Z7129 u28 28),Z2451,Z2451⟩,⟨Z3524,(R Z7761 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z772,(R Z5067 u84 84),Z772,Z772⟩,⟨Z1773,(R (R Z5651 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2649,Z7227,Z2649,Z2649⟩,Z3759⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R Z4192 u90 90),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z1058,Z5222,Z1058,Z1058⟩,⟨Z2031,Z6886,Z2031,Z2031⟩,⟨(R u121 Z2957 121),(R Z7447 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4624,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R Z5361 u90 90) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7041,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3337,Z7619,Z3337,Z3337⟩⟩,⟨⟨Z649,Z4978,Z649,Z649⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7158,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3579,Z7813,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5094 u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R Z5691 u100 100),Z1823,Z1823⟩,⟨Z2676,(R Z7255 u28 28),Z2676,Z2676⟩,Z3823⟩⟩,⟨⟨⟨Z261,(R Z4300 u90 90),Z261,Z261⟩,⟨Z1103,Z5262,Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6902,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z7474,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4908 u84 84),Z436,Z436⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5390 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2356 62),Z7061,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,(R Z7688 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u94 Z684 94),(R Z5003 u107 107),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u65 Z1689 65),(R Z5530 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7183,Z2560,Z2560⟩,Z3619⟩,⟨⟨Z882,(R (R Z5127 u84 84) u100 100),Z882,Z882⟩,⟨Z1897,Z5739,Z1897,Z1897⟩,⟨Z2741,Z7279,Z2741,Z2741⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,(R Z5760 u107 107),Z1914,Z1914⟩,⟨(R (R Z2766 u118 118) u125 125),Z7285,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R (R Z4336 u91 91) u107 107),Z270,Z270⟩,⟨Z1114,Z5270,Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6910,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7481,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4913 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1469 u30 30),(R Z5406 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),Z7071,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,(R Z7693 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u94 Z695 94),Z5010,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1700 65),(R (R Z5548 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2572,Z7191,Z2572,Z2572⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4076 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R (R (R Z5175 u56 56) u84 84) u120 120),Z956,Z956⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5861 u56 56) u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2851,Z7347,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4480 u100 100) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5314 u90 90) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z6940,Z2198,Z2198⟩,⟨(R u62 Z3181 62),(R Z7525 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4936,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨Z2427,Z7100,Z2427,Z2427⟩,⟨Z3498,(R Z7739 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),Z5050,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1758,Z1758⟩,⟨Z2623,Z7211,Z2623,Z2623⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4144 u84 84) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5209 u91 91),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6245,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z7419,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4568,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1208 u56 56),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2254,Z7003,Z2254,Z2254⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7590 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z621,(R Z4955 u91 91),Z621,Z621⟩,⟨Z1594,(R (R Z5476 u91 91) u107 107),Z1594,Z1594⟩,⟨Z2463,(R Z7134 u28 28),Z2463,Z2463⟩,⟨Z3550,Z7778,Z3550,Z3550⟩⟩,⟨⟨Z794,(R Z5072 u84 84),Z794,Z794⟩,⟨(R Z1790 u3 3),(R Z5666 u100 100),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2661,Z7241,Z2661,Z2661⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4240,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1073,(R (R Z5244 u56 56) u120 120),Z1073,Z1073⟩,⟨(R Z2055 u56 56),(R Z6891 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7452 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4660,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5367 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2316,Z7046,Z2316,Z2316⟩,⟨Z3357,(R Z7643 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z654,Z4987,Z654,Z654⟩,⟨Z1638,(R Z5508 u91 91),Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z7164,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z7828,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R Z5102 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2689 u56 56),Z7266,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R Z5141 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1924,Z1924⟩,⟨(R u62 Z2777 62),Z7294,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z297,(R (R (R Z4358 u56 56) u91 91) u120 120),Z297,Z297⟩,⟨Z1129,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1129,Z1129⟩,⟨Z2159,Z6919,Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),Z7494,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4919 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u94 Z1476 94),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2402,Z7075,Z2402,Z2402⟩,⟨Z3441,Z7713,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),Z5016,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z5565,Z1712,Z1712⟩,⟨Z2586,Z7195,Z2586,Z2586⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6031,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2866,(R Z7358 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z327 71),(R Z4499 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,Z6965,Z2213,Z2213⟩,⟨Z3211,Z7548,Z3211,Z3211⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z4940 u90 90) u100 100),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1558,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z1558,Z1558⟩,⟨Z2435,(R Z7108 u28 28),Z2435,Z2435⟩,⟨Z3505,(R Z7743 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z5059 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),Z5616,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2642,Z7219,Z2642,Z2642⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4156 u84 84) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z5213 u91 91) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R Z6455 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2944 57),Z7428,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4592 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2259,Z7023,Z2259,Z2259⟩,⟨Z3320,(R Z7594 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z631,(R Z4961 u91 91),Z631,Z631⟩,⟨(R Z1602 u91 91),(R Z5486 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2480 u64 64),Z7145,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3566,Z7798,Z3566,Z3566⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5077 u84 84) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1814 u100 100),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,(R Z7248 u28 28),Z2665,Z2665⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4256 u90 90) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z5249 u100 100) u107 107),Z1079,Z1079⟩,⟨(R Z2078 u100 100),Z6895,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3019 57),Z7464,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4712 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5374 u90 90),Z1358,Z1358⟩,⟨Z2336,Z7050,Z2336,Z2336⟩,⟨Z3375,Z7661,Z3375,Z3375⟩⟩,⟨⟨Z667,(R Z4994 u100 100),Z667,Z667⟩,⟨(R u94 Z1646 94),(R (R Z5518 u56 56) u120 120),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2538 121),Z7170,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3610⟩,⟨⟨(R u65 Z853 65),(R (R Z5106 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1837 4),Z5709,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7270,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R Z5147 u84 84),Z921,Z921⟩,⟨Z1937,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1937,Z1937⟩,⟨(R u62 Z2790 62),Z7299,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4380,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z5299,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6924,Z2171,Z2171⟩,⟨Z3117,Z7506,Z3117,Z3117⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4925 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1490,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1490,Z1490⟩,⟨Z2408,Z7079,Z2408,Z2408⟩,⟨Z3447,Z7720,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R Z5024 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R (R Z5578 u56 56) u120 120),Z1729,Z1729⟩,⟨(R (R Z2607 u118 118) u122 122),Z7199,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3677⟩⟩,⟨⟨⟨Z35,(R Z4122 u84 84),Z35,Z35⟩,⟨Z974,(R (R Z5193 u90 90) u91 91),Z974,Z974⟩,⟨(R u7 Z1986 7),Z6115,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2873 u120 120),Z7383,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4516,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z6986,Z2245,Z2245⟩,⟨(R Z3234 u64 64),Z7572,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4945 u90 90),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1566,(R Z5457 u91 91),Z1566,Z1566⟩,⟨(R Z2448 u107 107),Z7122,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3519,(R Z7755 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z758,(R Z5063 u84 84),Z758,Z758⟩,⟨Z1768,(R (R Z5635 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2646,Z7223,Z2646,Z2646⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z5217 u91 91),Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R Z6559 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2948 57),Z7442,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5355 u90 90) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2280,Z7038,Z2280,Z2280⟩,⟨Z3326,Z7613,Z3326,Z3326⟩⟩,⟨⟨Z644,(R Z4967 u100 100),Z644,Z644⟩,⟨Z1606,(R Z5494 u91 91),Z1606,Z1606⟩,⟨Z2498,Z7154,Z2498,Z2498⟩,⟨Z3572,Z7808,Z3572,Z3572⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5087 u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1819,(R Z5687 u100 100),Z1819,Z1819⟩,⟨Z2670,(R Z7252 u28 28),Z2670,Z2670⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4280 u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5256 u100 100),Z1088,Z1088⟩,⟨Z2083,Z6899,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z7470,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4905 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5381 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7058 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩,⟨⟨Z680,(R (R (R Z4999 u56 56) u100 100) u120 120),Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z5524 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z7180,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨Z875,(R Z5114 u84 84),Z875,Z875⟩,⟨Z1893,Z5726,Z1893,Z1893⟩,⟨Z2719,Z7275,Z2719,Z2719⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u3 3),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1951,(R (R Z5840 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2839,(R Z7322 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),(R Z4422 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5307 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6936 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7518,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),Z4930,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5433 u91 91),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2415,Z7088,Z2415,Z2415⟩,⟨Z3458,(R Z7735 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),Z5036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R (R Z5589 u100 100) u107 107),Z1746,Z1746⟩,⟨(R (R Z2612 u118 118) u122 122),Z7204,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4132 u84 84) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u7 Z1993 7),(R Z6195 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2877,Z7407,Z2877,Z2877⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4540,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1203,(R Z5329 u90 90),Z1203,Z1203⟩,⟨(R u12 Z2249 12),(R Z6995 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3257,Z7583,Z3257,Z3257⟩⟩,⟨⟨Z605,(R Z4950 u90 90),Z605,Z605⟩,⟨Z1579,(R Z5463 u91 91),Z1579,Z1579⟩,⟨(R Z2452 u107 107),(R Z7130 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3525,(R Z7763 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z774,(R Z5068 u84 84),Z774,Z774⟩,⟨Z1777,Z5652,Z1777,Z1777⟩,⟨Z2655,(R Z7228 u28 28),Z2655,Z2655⟩,Z3760⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z4216,(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨Z1062,Z5227,Z1062,Z1062⟩,⟨Z2041,Z6887,Z2041,Z2041⟩,⟨(R u121 Z2961 121),(R Z7448 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z386 u68 68),Z4636,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1248 57),(R (R Z5362 u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7042,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3339,Z7620,Z3339,Z3339⟩⟩,⟨⟨Z650,(R Z4979 u100 100),Z650,Z650⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5501 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7159,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3589,Z7823,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5097 u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R Z5694 u100 100),Z1824,Z1824⟩,⟨Z2680,Z7258,Z2680,Z2680⟩,Z3824⟩⟩,⟨⟨⟨Z264,(R Z4316 u91 91),Z264,Z264⟩,⟨(R u94 Z1104 94),Z5264,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u121 Z2115 121),Z6903,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z7475,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R (R Z4909 u84 84) u100 100),Z440,Z440⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u62 Z2358 62),Z7062,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,(R Z7689 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u94 Z686 94),Z5004,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1692 65),(R Z5531 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2561,Z7185,Z2561,Z2561⟩,Z3620⟩,⟨⟨Z885,(R (R Z5128 u84 84) u100 100),Z885,Z885⟩,⟨Z1899,(R (R Z5740 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2744,Z7280,Z2744,Z2744⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5136 u84 84) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,Z5768,Z1919,Z1919⟩,⟨(R (R Z2767 u118 118) u125 125),Z7287,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R Z4340 u91 91),Z294,Z294⟩,⟨(R u94 Z1116 94),Z5273,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2131 u107 107),Z6911,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,Z7484,Z3071,Z3071⟩⟩,⟨⟨Z459,(R Z4914 u84 84),Z459,Z459⟩,⟨(R Z1470 u30 30),(R Z5407 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2367 62),(R Z7072 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3433,(R Z7695 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z700 u110 110),Z5011,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),Z5550,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,(R Z7192 u28 28),Z2579,Z2579⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4084,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1972 u110 110),(R (R Z5866 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2862,(R Z7353 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z324 71),(R Z4486 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5315 u90 90) u91 91) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6953,Z2207,Z2207⟩,⟨(R u62 Z3182 62),(R Z7527 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4937 u90 90) u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1553,(R (R Z5447 u91 91) u100 100),Z1553,Z1553⟩,⟨Z2429,Z7101,Z2429,Z2429⟩,⟨Z3500,(R Z7740 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5054 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u100 100),(R Z5596 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2632,Z7213,Z2632,Z2632⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R (R Z5210 u91 91) u100 100),Z1025,Z1025⟩,⟨(R u71 Z2010 71),Z6295,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),Z7420,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4576,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1210,(R Z5339 u90 90),Z1210,Z1210⟩,⟨(R u12 Z2255 12),Z7011,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3317,(R Z7591 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z623,(R Z4956 u91 91),Z623,Z623⟩,⟨Z1595,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1595,Z1595⟩,⟨(R Z2475 u64 64),(R Z7135 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3551,Z7782,Z3551,Z3551⟩⟩,⟨⟨Z799,(R (R (R Z5073 u84 84) u90 90) u91 91),Z799,Z799⟩,⟨(R Z1791 u3 3),(R (R (R Z5669 u56 56) u100 100) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2662,Z7242,Z2662,Z2662⟩,Z3780⟩⟩,⟨⟨⟨Z194,(R (R Z4243 u56 56) u120 120),Z194,Z194⟩,⟨Z1075,Z5246,Z1075,Z1075⟩,⟨Z2058,Z6892,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7455,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4684 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2318,Z7047,Z2318,Z2318⟩,⟨Z3359,(R Z7646 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z657,(R (R Z4988 u56 56) u120 120),Z657,Z657⟩,⟨Z1640,(R Z5509 u100 100),Z1640,Z1640⟩,⟨(R u57 Z2521 57),Z7165,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3606,Z7844,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5103 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1833 4),(R Z5703 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2691 u56 56),Z7267,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5142 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,(R Z5800 u107 107),Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z7295,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z298,(R (R (R Z4360 u56 56) u91 91) u120 120),Z298,Z298⟩,⟨(R u7 Z1132 7),Z5285,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,Z6920,Z2161,Z2161⟩,⟨(R (R Z3097 u28 28) u64 64),Z7495,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4920 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u94 Z1481 94),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2403,Z7076,Z2403,Z2403⟩,⟨Z3443,Z7714,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5018 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R (R Z5569 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2589,Z7196,Z2589,Z2589⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1977,Z6041,Z1977,Z1977⟩,⟨Z2868,(R Z7359 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5319 u90 90) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z6972 u28 28),Z2242,Z2242⟩,⟨Z3231,Z7557,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z553 12),(R Z4941 u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1559,(R (R Z5452 u91 91) u100 100),Z1559,Z1559⟩,⟨Z2437,Z7112,Z2437,Z2437⟩,⟨Z3506,(R Z7749 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R Z5060 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2643,Z7220,Z2643,Z2643⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4162 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5214 u91 91),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6535 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),(R Z7434 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4594 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5351 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u12 Z2260 12),Z7024,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3321,(R Z7595 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z632,(R (R (R Z4963 u56 56) u91 91) u120 120),Z632,Z632⟩,⟨Z1603,(R Z5488 u91 91),Z1603,Z1603⟩,⟨Z2485,Z7147,Z2485,Z2485⟩,⟨Z3568,Z7799,Z3568,Z3568⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5080 u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5678 u100 100) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2666,(R Z7249 u28 28),Z2666,Z2666⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4266 u90 90) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5250 u100 100),Z1082,Z1082⟩,⟨(R (R Z2079 u100 100) u120 120),Z6896,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z3020 57),Z7465,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4720,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5375 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7051,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3378,Z7667,Z3378,Z3378⟩⟩,⟨⟨(R Z675 u30 30),(R Z4995 u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1649,Z5519,Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z7173,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩,⟨⟨Z859,(R Z5109 u84 84),Z859,Z859⟩,⟨(R u4 Z1838 4),Z5711,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7272,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3903 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R (R Z5154 u56 56) u84 84) u120 120),Z926,Z926⟩,⟨Z1939,(R (R Z5820 u56 56) u120 120),Z1939,Z1939⟩,⟨(R u62 Z2792 62),Z7300,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4384,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6925,Z2177,Z2177⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7512 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z496 12),Z4926,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1499 u125 125),(R Z5429 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2411,Z7080,Z2411,Z2411⟩,⟨Z3451,Z7721,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),Z5030,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R (R Z5585 u56 56) u120 120),Z1734,Z1734⟩,⟨(R (R Z2608 u118 118) u122 122),Z7200,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4128 u84 84) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z5195 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u7 Z1987 7),(R Z6131 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2874 u120 120),Z7384,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4520 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z5326 u90 90) u91 91),Z1182,Z1182⟩,⟨(R u12 Z2246 12),(R Z6992 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3254,(R Z7578 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4946 u90 90),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1574,(R Z5458 u91 91),Z1574,Z1574⟩,⟨(R Z2449 u107 107),Z7123,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,(R Z7759 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z770 12),(R Z5065 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1770,(R (R Z5640 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2647,Z7224,Z2647,Z2647⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6884,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R Z7444 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4614 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z5356 u90 90) u100 100),Z1235,Z1235⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z7039,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3328,Z7614,Z3328,Z3328⟩⟩,⟨⟨Z646,Z4973,Z646,Z646⟩,⟨Z1614,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1614,Z1614⟩,⟨(R (R Z2501 u110 110) u128 128),Z7155,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3574,Z7809,Z3574,Z3574⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5088 u84 84) u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1821,(R Z5689 u100 100),Z1821,Z1821⟩,⟨Z2674,(R Z7253 u28 28),Z2674,Z2674⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1089,(R Z5257 u100 100),Z1089,Z1089⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z7471,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4906 u84 84) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2351 62),Z7059,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z7676,Z3385,Z3385⟩⟩,⟨⟨(R u94 Z681 94),(R Z5000 u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u1 Z1666 1),(R Z5525 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z7181,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩,⟨⟨Z877,(R (R (R Z5124 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1894,(R (R Z5729 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2735,Z7276,Z2735,Z2735⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4060 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u3 3),(R (R Z5163 u84 84) u107 107),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1954,(R (R Z5854 u56 56) u120 120),Z1954,Z1954⟩,⟨(R Z2848 u56 56),Z7326,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4472 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6937,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7522 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z519 u3 3),Z4931,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2418,Z7089,Z2418,Z2418⟩,⟨Z3489,(R Z7736 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5039 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,(R Z5591 u100 100),Z1755,Z1755⟩,⟨Z2613,Z7208,Z2613,Z2613⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4136 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z986 4),(R Z5206 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u7 Z1995 7),Z6209,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2934 57),(R Z7413 u28 28),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4556 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u56 56),(R Z5330 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2250,(R Z6996 u28 28),Z2250,Z2250⟩,⟨(R (R Z3258 u125 125) u128 128),Z7584,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z609,(R Z4951 u90 90),Z609,Z609⟩,⟨Z1583,(R Z5472 u91 91),Z1583,Z1583⟩,⟨(R Z2453 u107 107),(R Z7131 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3545,(R Z7764 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z777 12),(R Z5069 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1779,(R Z5655 u100 100),Z1779,Z1779⟩,⟨Z2658,Z7231,Z2658,Z2658⟩,Z3762⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z4220 u107 107),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1067,(R (R Z5232 u56 56) u120 120),Z1067,Z1067⟩,⟨Z2052,Z6888,Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R Z7449 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R (R Z4640 u56 56) u120 120),Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5363 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z7043 u28 28),Z2295,Z2295⟩,⟨Z3341,Z7623,Z3341,Z3341⟩⟩,⟨⟨Z651,Z4980,Z651,Z651⟩,⟨(R u94 Z1633 94),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7160,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3591,Z7824,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1825 4),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2681,Z7259,Z2681,Z2681⟩,Z3825⟩⟩,⟨⟨⟨Z267,(R (R Z4322 u91 91) u100 100),Z267,Z267⟩,⟨(R u94 Z1107 94),(R (R Z5265 u56 56) u120 120),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u121 Z2117 121),Z6905,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),Z7476,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z451 12),(R Z4910 u84 84),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5396 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z7068,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,(R Z7690 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z689,Z5006,Z689,Z689⟩,⟨(R u65 Z1694 65),Z5536,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,Z7188,Z2563,Z2563⟩,Z3632⟩,⟨⟨Z887,(R (R (R Z5129 u84 84) u100 100) u107 107),Z887,Z887⟩,⟨Z1903,(R (R Z5747 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2757,Z7282,Z2757,Z2757⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26291 ok26291)
