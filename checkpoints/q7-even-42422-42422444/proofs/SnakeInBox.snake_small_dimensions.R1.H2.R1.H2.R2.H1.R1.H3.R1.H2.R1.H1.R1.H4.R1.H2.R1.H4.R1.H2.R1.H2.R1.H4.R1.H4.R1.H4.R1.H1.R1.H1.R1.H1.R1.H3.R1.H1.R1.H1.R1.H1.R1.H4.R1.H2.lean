import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33146 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506547) (lf 108858631127110) (lf 155653)) (node (lf 1035923583015338118) (lf 981870486714007580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1080983764853276724) (lf 1695823) (lf 1695823)) (node (lf 8121032745) (lf 7305703363693911605260) (lf 8121032745) (lf 8121032745))) (node (node (lf 7527046286980976582794) (lf 94561490010123) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695639569) (lf 105557411708968) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610110882003) (lf 1080969471201902650) (lf 122610110882003) (lf 122610110882003)) (node (lf 679987) (lf 7969714098252183502870) (lf 679987) (lf 679987))) (node (node (lf 10256632915856673923090) (lf 94560953106456) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 532533) (lf 1116987273641361452) (lf 532533) (lf 532533)) (node (lf 990912328639266970) (lf 9150539935839179931724) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140204243140798) (lf 7969885240535582031904) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10671579287) (lf 1117009263874179096) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 9371981911925203976236) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 1103490770692259866) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 855785096081817648) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 8412670146501176623132) (lf 11745468587) (lf 11745468587)) (node (lf 6510223437) (lf 1144046255204073524) (lf 6510223437) (lf 6510223437)) (node (lf 16175177957) (lf 7305604288900155785236) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 117657073008692) (lf 1695919) (lf 1695919)) (node (lf 1080969475564863632) (lf 1080969471201902632) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002144061472918) (lf 1035944469373550650) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1071957876451164182) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 981879282806915096) (lf 2214797333) (lf 2214797333)) (node (lf 140200686117039) (lf 963864884029112364) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001999) (lf 9371909876321398472788) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 7305676355290286866468) (lf 3195149) (lf 3195149))) (node (node (lf 106113677910173) (lf 1117015860944044056) (lf 106113677910173) (lf 106113677910173)) (node (lf 127008023109831) (lf 105557411708980) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497681061) (lf 134701986218032) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490121) (lf 104465953521726) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1237127) (lf 112159246352408) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 94561892663336) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 7822338321638029361206) (lf 14430134467) (lf 14430134467)) (node (lf 16175194287) (lf 738671708118220820) (lf 16175194287) (lf 16175194287))) (node (node (lf 96767761850508) (lf 105557411708939) (lf 96767761850508) (lf 96767761850508)) (node (lf 105015777091763) (lf 981902372551442472) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901717) (lf 1080989262411497530) (lf 8120901717) (lf 8120901717)) (node (lf 17114783959) (lf 7305631313796454940698) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236565) (lf 864791188308672536) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 9150449846254446313516) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245099727) (lf 8486511197877514797142) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 90166933454884) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 1035913683047612444) (lf 11208532131) (lf 11208532131)) (node (lf 860241) (lf 1026926274868150324) (lf 860241) (lf 860241)) (node (lf 131407143526599) (lf 134703462809670) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490135) (lf 118759604551760) (lf 3490135) (lf 3490135)))) (node (node (node (lf 42334217805837) (lf 954848888546885643) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 116553870114856) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 8855419040162426601526) (lf 121510599237829) (lf 121510599237829)) (node (lf 1657386792662138960) (lf 8191210134026410508308) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 29139004497941) (lf 1144037459110920203) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 1144039658134208552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007636) (lf 8486457142587358347328) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007261) (lf 84669375315994) (lf 2007261) (lf 2007261))) (node (node (lf 990879889489084556) (lf 963875879145439256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624729795) (lf 8486466138791496826924) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 9150621011627589025888) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 882796791798988838) (lf 3211559) (lf 3211559))) (node (node (lf 125905692565667) (lf 963856087936040988) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 1008922871206674484) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498665) (lf 693631313797922828) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539301) (lf 1071961172301643838) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 9518817198302440800260) (lf 3424633) (lf 999907975907491910) (lf 9518817198302440800260)) (node (lf 26940786663461) (lf 1080949679992553500) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 1035951066443415604) (lf 5302214727) (lf 5302214727)) (node (lf 16040878251) (lf 972878683977744396) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 1026915279751708683) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 119852807700520) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653084887) (lf 963882476215304250) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007251) (lf 7305658333195195957270) (lf 2007251) (lf 2007251))) (node (node (lf 100615985488019) (lf 112155286634520) (lf 100615985488019) (lf 100615985488019)) (node (lf 434205) (lf 7527091331768779194412) (lf 434205) (lf 434205)) (node (lf 14832853197) (lf 9371909871923351961676) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 8191327234213792120864) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 1026938369496236056) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 100059450884148) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 134700912672800) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 7305793455477668479024) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106501) (lf 100064618266635) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 9371900838335818137628) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1008906378532044854) (lf 6510223377) (lf 6510223377)) (node (lf 15906676909) (lf 6125039689778361270292) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 125353654517812) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1008918473160097832) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 1026938369496236090) (lf 5973401685) (lf 5973401685)) (node (lf 8121147447) (lf 882787997316579350) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 105557411659800) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1035922479140782124) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364451415) (lf 8412724220483030745172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 7305703376888051138596) (lf 3162383) (lf 3162383))) (node (node (lf 123705863938193) (lf 1117018059967332376) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035945575865442438) (lf 119852807700532) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1099008066820260004) (lf 134703329247300) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391821) (lf 107764488208452) (lf 3391821) (lf 3391821)))) (node (node (node (lf 335897) (lf 123154362794008) (lf 335897) (lf 335897)) (node (lf 792728653582860428) (lf 963864884028997672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043744303020015894674) (lf 9150503894947532996662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114718439) (lf 8191102047635353419796) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 116557561364538) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 1008926169741606952) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288921) (lf 1117019159478976570) (lf 6510288921) (lf 6510288921)) (node (lf 16577650871) (lf 6493992588950267789338) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214830101) (lf 105557411708952) (lf 2214830101) (lf 2214830101)) (node (lf 106115624272048) (lf 8265060173910305767468) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202699612319) (lf 9371972927815693402198) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408153) (lf 828759099599880230) (lf 3408153) (lf 3408153))) (node (node (lf 11476983971) (lf 774704901304713244) (lf 11476983971) (lf 11476983971)) (node (lf 12175202411205714526218) (lf 1144019866924613684) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805726941351) (lf 134704670769240) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 118759604682840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017453136398098442) (lf 3489988619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 125351036878888) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 9150593966940080570422) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792259289136) (lf 891794095449096212) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 46732801122309) (lf 819740897712504856) (lf 46732801122309) (lf 46732801122309)) (node (lf 12886417590) (lf 1117024657037197352) (lf 12886417590) (lf 12886417590)) (node (lf 1558297154224275482) (lf 8043744292016778559552) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 69826975096895) (lf 738678306798600224) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214846487) (lf 1144019866924613656) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8486484153190006341676) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212121) (lf 8855473108646722584676) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424553) (lf 91266445082662) (lf 3424553) (lf 3424553))) (node (node (lf 125355399856260) (lf 1035913683047710748) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920055308) (lf 1117009263874179124) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121032807) (lf 720652911562194956) (lf 8121032807) (lf 8121032807)) (node (lf 3162479) (lf 891820485338775620) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 122052770775120) (lf 1335429)) (node (lf 7046766631) (lf 7822284264148849655836) (lf 7046766631) (lf 7046766631)) (node (lf 7449862223) (lf 1035953265466703924) (lf 7449862223) (lf 7449862223)) (node (lf 130857723248810) (lf 6051207677487115059220) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1302667) (lf 9328607284) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 131948912001064) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415255) (lf 1035940071326974010) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 6494019608349008805910) (lf 2023603) (lf 2023603))) (node (node (lf 963857191810515078) (lf 131948911853592) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823350956091) (lf 8412535047308448284716) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 9371954907919625748556) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732825) (lf 1008926169741606936) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276495052932) (lf 963870381587218484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 1103489671851704356) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 96764003221552) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 94567060045848) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 9150593952646429409308) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1116992771199549494) (lf 6107603027) (lf 6107603027)) (node (lf 62129856897103) (lf 720657309608706068) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 401425) (lf 139646432870411) (lf 401425) (lf 401425)) (node (lf 3557072917) (lf 963886874261880872) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1144031961552699450) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 891795196571336726) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194837147) (lf 119852807651352) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371810785588483047582) (lf 7527136367765052981292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658223678075989245982) (lf 9371972926716181774420) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293455) (lf 891813892295540772) (lf 3293455) (lf 3293455))) (node (node (lf 1008894837821505680) (lf 774704900767809564) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7047094343) (lf 131948912001076) (lf 7047094343) (lf 7047094343)) (node (lf 1892455) (lf 134705074077790) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 1071964475802632260) (lf 3391829) (lf 3391829)))) (node (node (node (lf 221195) (lf 136348502523928) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 1035922479140667432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 8486457137089800208438) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114718383) (lf 792714905257377812) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 126450682773515) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1117012562409111592) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043093) (lf 1144050653250650170) (lf 136903762043093) (lf 136903762043093)) (node (lf 206716307161176) (lf 101165405175834) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 121506840682651) (lf 119852807700504) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 9150503889449974857772) (lf 1597507) (lf 1597507)) (node (lf 8265145767599913156766) (lf 8486529214475047567450) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277083) (lf 972878685722574886) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 7822194192156302082076) (lf 15235113123) (lf 15235113123)) (node (lf 13893214411) (lf 1008918473160097844) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365720846502) (lf 666609716033650700) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440993) (lf 7305793463174249873470) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552868493) (lf 3892641803) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 139646432870440) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 9150666024534118629430) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507124990128) (lf 81370840432660) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670533) (lf 954848888546885656) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 918828887084269612) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733439179) (lf 8855419045659984740416) (lf 121510733439179) (lf 121510733439179)) (node (lf 1720444884563509310) (lf 891813892027105312) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112411) (lf 1080976068271767576) (lf 4228112411) (lf 4228112411)) (node (lf 5704884293) (lf 8855446056262632734764) (lf 5704884293) (lf 5704884293)) (node (lf 123709958095064) (lf 9372026978707803340900) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391789) (lf 828759099868315690) (lf 3391789) (lf 3391789))) (node (node (lf 30239321546787) (lf 819740897981153308) (lf 30239321546787) (lf 30239321546787)) (node (lf 121509793800333) (lf 1026938369496236084) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161893) (lf 7305649320498383061004) (lf 7584161893) (lf 7584161893)) (node (lf 3375473) (lf 999906875724660804) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 7822338307344378200092) (lf 7046832169) (lf 7046832169)) (node (lf 14966972615) (lf 1080990361923141684) (lf 14966972615) (lf 14966972615)) (node (lf 1974509) (lf 675621313334919188) (lf 1974509) (lf 1974509))) (node (node (lf 1433735) (lf 116557292929076) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880044) (lf 981890277923356712) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798002144061571270) (lf 963886874261880890) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1108019663920054450) (lf 891813891356016662) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619768341) (lf 864785690750451736) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672799) (lf 9371765739143089799212) (lf 69823216672799) (lf 69823216672799)) (node (lf 8265136760400524181660) (lf 9150666036628746534988) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227913) (lf 8191102056431446442020) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293657) (lf 1144034160575987736) (lf 53330676293657) (lf 53330676293657)) (node (lf 6912925767) (lf 1035927976698888244) (lf 6912925767) (lf 6912925767)) (node (lf 13134550210374361710628) (lf 1103478676869480486) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211591) (lf 891817192172601406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 9060171800) (lf 13221601413) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 8855473069064303984668) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 7896071254737473241142) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538181550126) (lf 6125057704176870785044) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436219409) (lf 100064886734902) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 1035944469373550632) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 1144034160575987770) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 1071939182068891670) (lf 16712130791) (lf 16712130791))) (node (node (lf 981871590655615114) (lf 131948911951896) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362592289) (lf 8265006130714777223212) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195679) (lf 8412697199984778100822) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 882795692287361060) (lf 3227925) (lf 3227925))) (node (node (lf 1008911880453062800) (lf 864776894657396764) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 663621) (lf 954868679756480564) (lf 663621) (lf 663621)) (node (lf 61029808136231) (lf 134703328395332) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 108864000032838) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1269899) (lf 85771235524636) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 100059182432296) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 8486466144289054965814) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1974385) (lf 101165002522644) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 139646432919563) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 1117015860944044072) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687700) (lf 8412634137495366893632) (lf 123159866687700) (lf 123159866687700)) (node (lf 136905708437688) (lf 882790194729222170) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506840682637) (lf 131948912001048) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 8855392013067104190508) (lf 13356277955) (lf 13356277955)) (node (lf 9371950412022486253726) (lf 9150621008329054142554) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244321) (lf 7305766428382346068006) (lf 3244321) (lf 3244321))) (node (node (lf 55528894308389) (lf 85765799706652) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698537163) (lf 1117004865827602484) (lf 14698537163) (lf 14698537163)) (node (lf 9076870067985174806694) (lf 6493929530858903093260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 8781541996272953114686) (lf 3391845) (lf 3391845)))) (node (node (node (lf 112711552966797) (lf 119856096297000) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1008906378532012072) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 981890277923356730) (lf 65426780905495) (lf 65426780905495)) (node (lf 974931) (lf 1071938082557460500) (lf 974931) (lf 974931))) (node (node (lf 116558702747780) (lf 1035913683047514136) (lf 116558702747780) (lf 116558702747780)) (node (lf 532539) (lf 1008900880973856812) (lf 532539) (lf 532539)) (node (lf 120410684874907) (lf 9150593972437638709312) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310257855) (lf 855771895499833376) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805829787) (lf 1008922871206674456) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 8855464070661142249516) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709823844512) (lf 1103472078591655956) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244337) (lf 101166479114282) (lf 3244337) (lf 3244337))) (node (node (lf 10847144907794660253730) (lf 864776894657544220) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1062962225558880396) (lf 1144031961552699444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7047258153) (lf 828755799320117260) (lf 7047258153) (lf 7047258153)) (node (lf 3482023) (lf 7969903275824812474438) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 1071965570347958342) (lf 286725)) (node (lf 1035927981061849222) (lf 1008892084880883740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1117012562409111604) (lf 5436465223) (lf 5436465223)) (node (lf 16040960203) (lf 792710507210866700) (lf 16040960203) (lf 16040960203))) (node (node (lf 7527046286980775231620) (lf 94567328546860) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 112155286781992) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748167) (lf 1116998268757737530) (lf 119311441748167) (lf 119311441748167)) (node (lf 1666396739890462770) (lf 720658410730946582) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777031044749778962) (lf 3489988632) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 532525) (lf 1144008871808237612) (lf 532525) (lf 532525)) (node (lf 999919527894007962) (lf 9371900864724097204300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140203706269886) (lf 8191246169420499304480) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12819095707) (lf 1144030862041055256) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 9150666019036560490540) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 134700510019610) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 101166881570864) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 8486457122796149047324) (lf 11611234467) (lf 11611234467)) (node (lf 7583965261) (lf 864791188308705334) (lf 7583965261) (lf 7583965261)) (node (lf 16175177933) (lf 693635711844433940) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600842271574581133446) (lf 119852807651339) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 1116998268757737512) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1080980466318344250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 855766397941694486) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 1026915279751708696) (lf 5972893717) (lf 5972893717)) (node (lf 140200686117023) (lf 981879282807029804) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701911) (lf 8412697198885266473044) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 765702103586127908) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954589) (lf 1144037459110920216) (lf 123705863954589) (lf 123705863954589)) (node (lf 963883583311200390) (lf 112155286782004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 125909316706469) (lf 1103500667773452336) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 1071961177267748926) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 116557292929048) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 864785690750451752) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 7896125297933001785398) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 738671709728833556) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 112155286781963) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1008923970718318632) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385241) (lf 1117018059967332410) (lf 5973385241) (lf 5973385241)) (node (lf 17114783927) (lf 720660608143589402) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888236557) (lf 954863182198259736) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 9371810775139363586092) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612375) (lf 9150593984532266614870) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277079) (lf 972867686445547556) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 1080949679992406044) (lf 11476967587) (lf 11476967587)) (node (lf 860249) (lf 1035933474257109044) (lf 860249) (lf 860249)) (node (lf 131407143526567) (lf 134704670638160) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 122058139484240) (lf 3359067) (lf 3359067)))) (node (node (node (lf 80999653353768227677749252) (lf 981870486713761803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 117653515960360) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 9150566945342316298294) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792662138928) (lf 855765300040679444) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46731190542357) (lf 85764591550488) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1080990361923141672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 8855392024062220468288) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 972862188887408666) (lf 1941725) (lf 1941725))) (node (node (lf 990878240020267148) (lf 1026926274868150296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 9371909854331165917228) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 9371981940512506298464) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 891803991053746214) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565637) (lf 981870486713958428) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 1026937269984591924) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66528037642343) (lf 693631315408535564) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359079) (lf 891820483728162884) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 111057654382666) (lf 1106053)) (node (lf 2751782949) (lf 1116978477548388380) (lf 2751782949) (lf 2751782949)) (node (lf 7449731147) (lf 1080987063388209204) (lf 7449731147) (lf 7449731147)) (node (lf 16040681643) (lf 101164465848332) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 100059182432267) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 123151745237032) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 981896874993221690) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 747680006884605974) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 116553870016536) (lf 118209782145171) (lf 118209782145171)) (node (lf 368669) (lf 7896026213243641315372) (lf 368669) (lf 368669)) (node (lf 14832853149) (lf 8265123241897275113548) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 972865487422292000) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 1035945568885194776) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276964839618) (lf 864791188308672564) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007331) (lf 1103473179177041956) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 882802289357127728) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 85770966892568) (lf 172037) (lf 172037)) (node (lf 26941055131685) (lf 8043744272225569259548) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 1026920777309962294) (lf 7583965201) (lf 7583965201)) (node (lf 15906480301) (lf 828750302298767380) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 126450682724363) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1026932871938015272) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1035945568885194810) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800679) (lf 891795194960723990) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738724379) (lf 112155286732824) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287656622) (lf 1080958476085575724) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825364418639) (lf 9150593983432754987092) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 792723701350400036) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454621) (lf 1144039658134208536) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489704943750) (lf 123151745237044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099004218327990436) (lf 134703463465030) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457357) (lf 972885284000301124) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188972293469110276) (lf 125353386082328) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1062946280693907620) (lf 981879282806915112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 9371864823832450269238) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 747678908983590932) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 117653516009483) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 1026940568519524392) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769369) (lf 1144040757645852730) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 747682207518474266) (lf 2039929) (lf 2039929))) (node (node (lf 2214830093) (lf 112155286781976) (lf 2214830093) (lf 2214830093)) (node (lf 106115624272032) (lf 8412634126500250615852) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699579599) (lf 8855473100950141190230) (lf 140202699579599) (lf 140202699579599)) (node (lf 3424537) (lf 792724800862027814) (lf 3424537) (lf 3424537))) (node (node (lf 12013854883) (lf 774704901707366428) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500821782538) (lf 954875276826345524) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407143297191) (lf 134705073422430) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 1071975470918910040) (lf 3342687) (lf 3342687)))) (node (node (node (lf 95117487743109) (lf 9328558120) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 126450682724392) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 9371954895824997842998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 8191246162823429537812) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83417800140907063963435012) (lf 85765799510040) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 819749693805723692) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154224209946) (lf 8265105220901695832128) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 69826438225983) (lf 747685504442744864) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228128799) (lf 954875276826345496) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 8855419034664868462636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 9150621013826612281444) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457321) (lf 1071947978161913894) (lf 3457321) (lf 3457321))) (node (node (lf 1026915284114751620) (lf 1080949679992504348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 1144030862041055284) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500754985) (lf 720652913172807692) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211631) (lf 909834882237677636) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 130849266532432) (lf 1597573)) (node (lf 3288670245) (lf 8412580074508629049372) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 1080989262411497524) (lf 13893198023) (lf 13893198023)) (node (lf 130857723052202) (lf 828744804740546580) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433739) (lf 105557411659787) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 136347495383080) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 1080976068271767610) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 792716003158392854) (lf 1859795) (lf 1859795))) (node (node (lf 963870385950048390) (lf 136347495235608) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823350956087) (lf 8486322023603420708908) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 9150611993433217990732) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 53328528777241) (lf 1026940568519524376) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 981884780365135924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 55531981545509) (lf 134701180911652) (lf 55531981545509) (lf 55531981545509)) (node (lf 3350935) (lf 999895881279586352) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 9060122648) (lf 4630683653) (lf 4630683653)) (node (lf 3288703013) (lf 8486529180390187106332) (lf 3288703013) (lf 3288703013)) (node (lf 6107619411) (lf 1144014369366425654) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574799) (lf 7969714097152671875092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 663569) (lf 139647305891892) (lf 663569) (lf 663569)) (node (lf 1387137825643986964) (lf 981901273039798312) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 1026940568519524410) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 7969903249436533407766) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 123151745187864) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019320927797406) (lf 7822284272944942678060) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195735) (lf 8855473099850629562452) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326223) (lf 972878685588357156) (lf 3326223) (lf 3326223))) (node (node (lf 1008911880453079196) (lf 85765396955164) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 663623) (lf 136347495383092) (lf 663623) (lf 663623)) (node (lf 61029942616135) (lf 16443179112) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 108863999836230) (lf 3424597) (lf 3424597)))) (node (node (node (lf 352267) (lf 139647037456408) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1080958476085461032) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 9150539923744552026166) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203773452495) (lf 855785094202769428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403111059) (lf 131948912001035) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 1026943867054456872) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930391) (lf 7822338327135587500096) (lf 136904298930391) (lf 136904298930391)) (node (lf 206716307046488) (lf 972878684917268506) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 86322065875085) (lf 123151745237016) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 9371864818334892130348) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161194654) (lf 8855464095949909688410) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293467) (lf 999900283486847014) (lf 3293467) (lf 3293467))) (node (node (lf 1351717) (lf 8412490002516081475612) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 1026932871938015284) (lf 13758980291) (lf 13758980291)) (node (lf 1071983720075411622) (lf 666609717644263436) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490145) (lf 891817185193279550) (lf 3490145) (lf 3490145)))) (node (node (node (lf 95118293049477) (lf 105562176487464) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 100059450884136) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 918839882200645690) (lf 1761367) (lf 1761367)) (node (lf 16175186096) (lf 1071938082557263892) (lf 16175186096) (lf 16175186096))) (node (node (lf 85771907383428) (lf 963856087935844376) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 954857684640104492) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 9150566950839874437184) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720444884026638398) (lf 101165807829024) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 4228112407) (lf 1144026463994478616) (lf 4228112407) (lf 4228112407)) (node (lf 6778626117) (lf 9150593961442522431532) (lf 6778626117) (lf 6778626117)) (node (lf 1013431976714764448) (lf 9150666050922397696102) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440941) (lf 7305703380186586021930) (lf 3440941) (lf 3440941))) (node (node (lf 30239724216359) (lf 7822239228152575868956) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886822541) (lf 1035945568885194804) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227497) (lf 738667311682322444) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408241) (lf 107759119499332) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 10920940892388331929636) (lf 8265060165114212745244) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714439) (lf 1117019159478976564) (lf 16040714439) (lf 16040714439)) (node (lf 1941733) (lf 7969669061156398088212) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 116553870114827) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 1008911876090232872) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8191327264458147414166) (lf 981901273039798330) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040053) (lf 101165136740374) (lf 2040053) (lf 2040053))) (node (node (lf 1677910037) (lf 918828887084204056) (lf 1677910037) (lf 1677910037)) (node (lf 96111964126363120197550110) (lf 864785690750566444) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 8265105231896812109908) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 747687705076613156) (lf 3260681) (lf 3260681))) (node (node (lf 87045020344130017658339344) (lf 1026943867054456856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736550504854511682) (lf 1080963973643681844) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1603336999258325028) (lf 134701315129382) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 104465953325118) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3892510731) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 9150620974244193681436) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 8265006136212335362102) (lf 14295916739) (lf 14295916739)) (node (lf 16175194343) (lf 6272631656766815633428) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 864791193073483830) (lf 10805715085) (lf 10805715085)) (node (lf 65424633159703) (lf 1080980466318344232) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 1026943867054456890) (lf 6510288981) (lf 6510288981)) (node (lf 16712130775) (lf 972859989864153110) (lf 16712130775) (lf 16712130775))) (node (node (lf 981870491076804746) (lf 136347495333912) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362477601) (lf 8412580083304722071596) (lf 4362477601) (lf 4362477601)) (node (lf 140202833862871) (lf 8486484176279750525014) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277077) (lf 882795693897973796) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 954848888546983964) (lf 1335331) (lf 1335331)) (node (lf 729157) (lf 963875879145439284) (lf 729157) (lf 729157)) (node (lf 108203214782563847118798918) (lf 1103500669115629636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359063) (lf 1071965575314260038) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1400971) (lf 85765799510027) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 3892740136) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237843) (lf 9150548930943806783542) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129856913457) (lf 972878684514615316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 1080976069815566412) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1035953265466703912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454570708) (lf 9371864829330008408128) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1121531563521802424) (lf 882790196339834906) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572181645) (lf 136347495383064) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 9150539918246993887276) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 8486529217773582450784) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 855775195645329446) (lf 3277089) (lf 3277089))) (node (node (lf 55528894341157) (lf 864776894657495068) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 1144026463994478644) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 6051225687487578062860) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424613) (lf 972881979022901310) (lf 3424613) (lf 3424613)))) (node (node (node (lf 6346382602072256233604) (lf 123151745089547) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 1026920777309929512) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151174) (lf 1008911876090232890) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 828750302432985110) (lf 974899) (lf 974899))) (node (node (lf 30238247673875) (lf 1080949679992307736) (lf 30238247673875) (lf 30238247673875)) (node (lf 483381) (lf 1026915279751774252) (lf 483381) (lf 483381)) (node (lf 999920078253867210) (lf 9371954901322555981888) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140203773386943) (lf 7305793446681575456800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805829783) (lf 1026937269984591896) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128261) (lf 9150611975841031946284) (lf 46734412128261) (lf 46734412128261)) (node (lf 1859683) (lf 1103472078725873686) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 891806191687614506) (lf 3309873) (lf 3309873))) (node (node (lf 10847144912193109418018) (lf 918820090991296540) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1062970472097464460) (lf 1008926169741606964) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121098345) (lf 7305676342096147333132) (lf 8121098345) (lf 8121098345)) (node (lf 3506545) (lf 909835983359918150) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 286739) (lf 3375481) (lf 8191327255104513048646) (lf 286739)) (node (lf 1035927981531652230) (lf 1026906483658801180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 1144034160575987764) (lf 6376005711) (lf 6376005711)) (node (lf 16040960171) (lf 882806691430170636) (lf 16040960171) (lf 16040960171))) (node (node (lf 9961593105864873607178) (lf 94561892663307) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 91882494582086001678942224) (lf 116553870164008) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748119) (lf 1144019866924613690) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023669) (lf 6272631657866327261206) (lf 2023669) (lf 2023669))) (node (node (lf 10256777044239291973655) (lf 3892641816) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 532509) (lf 819749694074175532) (lf 532509) (lf 532509)) (node (lf 15101305051) (lf 8265105227498765598796) (lf 15101305051) (lf 15101305051)) (node (lf 1148553160883421374) (lf 891800694129475616) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966579355) (lf 981902372551442456) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 9372026947921477763116) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1103472079396962336) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 972878686393663536) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 9059893259) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 8855392004271011168284) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192781) (lf 918834384642457654) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 693635713455046676) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 119856096297012) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1144019866924613672) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1117009263874179130) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 7305793441184017317910) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 100059182432280) (lf 5972959257) (lf 5972959257)) (node (lf 140200551833775) (lf 1008900880973905964) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701903) (lf 8855419056655101018196) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260685) (lf 828759099465662500) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454623) (lf 1035953265466703896) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177349128326) (lf 116553870164020) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307497435301) (lf 134701986414640) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 891820490707484740) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 117656804573208) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 918828887084204072) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 8265060179407863906358) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735759) (lf 6494001592850987663380) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1543675923) (lf 112159514787898) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1035945568885194792) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 1144039658134208570) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 720660609754202138) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 981884780365135896) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 7822338316140471222316) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245099679) (lf 9371954913417183887446) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293463) (lf 999889284209819684) (lf 3293463) (lf 3293463))) (node (node (lf 12013838499) (lf 1116978477548240924) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098593296452) (lf 1080969471201902644) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 127008828350631) (lf 16442523728) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 12348883024) (lf 3391835) (lf 3391835)))) (node (node (node (lf 81000833945388945089052676) (lf 1026906483658555403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 119852807651368) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 8486511180285328752694) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792661942320) (lf 882786896194338836) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46732801155093) (lf 774704900767711256) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1117019159478976552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 9150539929242110165056) (lf 52232909840411) (lf 52232909840411)) (node (lf 16376496348) (lf 6125057710773940551712) (lf 16376496348) (lf 16376496348))) (node (node (lf 990879889489035404) (lf 1080969471201902616) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235342531) (lf 8265123224305089069100) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457250336) (lf 9150666047623862812768) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 7969885243834116915238) (lf 3260711) (lf 3260711))) (node (node (lf 94569074278532) (lf 1008892084880834588) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 1035944469373550644) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584161895) (lf 7231844329804901122060) (lf 7584161895) (lf 7584161895)) (node (lf 3424615) (lf 7969885260326791331908) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 999917870841004112) (lf 1138821)) (node (lf 3288670247) (lf 1144000075715264540) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 1117015860944044084) (lf 6375989319) (lf 6375989319)) (node (lf 15235375275) (lf 891789699013197836) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 100064886702132) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 125351036928040) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804250415303) (lf 1008918473160097850) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 7969741119849947774998) (lf 2023651) (lf 2023651))) (node (node (lf 118209782210711) (lf 123151745089560) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 8043600165833586163756) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 8486511192379956658252) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 999887085186564128) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104918) (lf 1117010363385823256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 954875284410613892) (lf 918834384642424884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859779) (lf 1103478676735262756) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 891809488611885104) (lf 3522871) (lf 3522871)))) (node (node (node (lf 303109) (lf 85763786211339) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 8412724189696705167388) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1035927976698921014) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 7231844334202947633172) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 131948911951883) (lf 5435957261) (lf 5435957261)) (node (lf 100067571941522) (lf 1080976068271767592) (lf 100067571941522) (lf 100067571941522)) (node (lf 48934106603545) (lf 1080981565829988410) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800663) (lf 7969885235038023893014) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 116553870114840) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287656606) (lf 1116987273641410604) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825364418591) (lf 9371954912317672259668) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244303) (lf 8781442902787499622436) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454609) (lf 1080990361923141656) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436399685) (lf 125351036928052) (lf 5436399685) (lf 5436399685)) (node (lf 9003074083391570215076) (lf 16443179088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490125) (lf 999906881764573252) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138699) (lf 126452897726488) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 1008900880973791272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 7896161326730020814902) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911023) (lf 6494019607249497178132) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 119852807700491) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1035947767908483112) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 1117024657037197370) (lf 8120901657) (lf 8120901657)) (node (lf 1693419988264484952) (lf 792718203792261146) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88521223397525) (lf 116553870163992) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 8486421102795223040044) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699579551) (lf 8412724223781565628506) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162395) (lf 891813892429758502) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 7084324429206577840156) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 963882476215304244) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805189808295) (lf 134706147213416) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375457) (lf 122058139566174) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95118293082253) (lf 100064618266664) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 131948911951912) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 8486529194683838267446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175186156) (lf 891794097059708948) (lf 16175186156) (lf 16175186156))) (node (node (lf 83418980732527781374738436) (lf 864776894657298456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261814) (lf 94561892728876) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 8412679173491640680512) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563640414) (lf 747685506053357600) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375612447) (lf 1008918473160097816) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8412724198492798189612) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 9371981942711529554020) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 972868785957175334) (lf 3244331) (lf 3244331))) (node (node (lf 125355869642884) (lf 1116978477548339228) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871749) (lf 981902372551442484) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274537) (lf 6125057699778824273932) (lf 7047274537) (lf 7047274537)) (node (lf 3285391) (lf 909834883848290372) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 999917871512141912) (lf 1204359)) (node (lf 57727649128485) (lf 8855301932278463594524) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 1117018059967332404) (lf 14966972619) (lf 14966972619)) (node (lf 129757540335786) (lf 7231799298206673846292) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695883) (lf 112155286732811) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 139646432919592) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653068487) (lf 1117004865827602490) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 855785094336987158) (lf 1859763) (lf 1859763))) (node (node (lf 963870386419851398) (lf 94561490010136) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576148527) (lf 8855256905078282829868) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 9371972922318135263308) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 7010510435711887654948) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293661) (lf 1035947767908483096) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276964839556) (lf 1008906378532012084) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1603338648727339076) (lf 1103500666968145956) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3506497) (lf 1071953475720249392) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 9328558104) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 8855464061865049227292) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 7527136373262611120182) (lf 5839151123) (lf 5839151123)) (node (lf 69826572574767) (lf 8191075026037589147668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288604689) (lf 100064618299446) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1008922871206674472) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1080983764853276730) (lf 8120901719) (lf 8120901719)) (node (lf 7986667575) (lf 999881586957221910) (lf 7986667575) (lf 7986667575))) (node (node (lf 711654513434574986) (lf 125351036878872) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 9371981933915436531796) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178773) (lf 101166076461092) (lf 3178773) (lf 3178773))) (node (node (lf 8265006124671624773776) (lf 819740897712603164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 729159) (lf 139646432919604) (lf 729159) (lf 729159)) (node (lf 61029942616103) (lf 134702925938750) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 972886383511928902) (lf 3473749) (lf 3473749)))) (node (node (node (lf 614411) (lf 85770967089180) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1116987273641295912) (lf 3288719399) (lf 3288719399)) (node (lf 12544182333624451366932) (lf 8265105215404137693238) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203773452463) (lf 882806691967041556) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 131950724382778) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1035951066443415592) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 7896125303430559924288) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775325369) (lf 101165405372442) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223348365) (lf 125351036928024) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570617411) (lf 8412670155297269645356) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161129118) (lf 9371972930014716657754) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178785) (lf 101166210678822) (lf 3178785) (lf 3178785))) (node (node (lf 29140078370853) (lf 8486276978811053899804) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698520779) (lf 1035940071326974004) (lf 14698520779) (lf 14698520779)) (node (lf 1108012517094375590) (lf 6051207673089068548108) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3514795) (lf 8191246185913173721150) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112710479093893) (lf 116557292929064) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 864791188308672552) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 954868679756480570) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175169712) (lf 972858890352525332) (lf 16175169712) (lf 16175169712))) (node (node (lf 116558702747794) (lf 1008892084880637976) (lf 116558702747794) (lf 116558702747794)) (node (lf 4228341787) (lf 963864884029063212) (lf 4228341787) (lf 4228341787)) (node (lf 122610245066907) (lf 8412724209487914467392) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310388959) (lf 101165808025632) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596055) (lf 963886874261880856) (lf 6375596055) (lf 6375596055)) (node (lf 5167947781) (lf 9371954890327439704108) (lf 5167947781) (lf 5167947781)) (node (lf 123709958095008) (lf 9372063014101892137072) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178801) (lf 792726999885283370) (lf 3178801) (lf 3178801))) (node (node (lf 56628540153895) (lf 8412535038512355262492) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472097464516) (lf 1080981565829988404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121032805) (lf 6494001588452941152268) (lf 8121032805) (lf 8121032805)) (node (lf 3441009) (lf 972885278631592004) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 7896161312436369653788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1144040757645852724) (lf 16040845519) (lf 16040845519)) (node (lf 1941709) (lf 675621314945531924) (lf 1941709) (lf 1941709))) (node (node (lf 1433759) (lf 116557561364532) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 1026926274868150312) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798002144061571222) (lf 1008922871206674490) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 972878684648833046) (lf 2007269) (lf 2007269))) (node (node (lf 2214797335) (lf 954857684640038936) (lf 2214797335) (lf 2214797335)) (node (lf 106115691372703) (lf 918828887084318764) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 8412679184486756958292) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 828755800930730020) (lf 3293449) (lf 3293449))) (node (node (lf 87046200935750735069642768) (lf 1035951066443415576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118211393151171) (lf 1116992771199516724) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603338648727093284) (lf 134701315325990) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408201) (lf 972881985465417790) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 9328607256) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 94561490010152) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 8486367065097252634678) (lf 14295916691) (lf 14295916691)) (node (lf 17114734831) (lf 6493992585651732906004) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 1117009263874179112) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 1144037459110920250) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 999881587628425238) (lf 16712130743) (lf 16712130743))) (node (node (lf 981871590588432522) (lf 139646432870424) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1441187619047604256) (lf 8486367059599694495788) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862863) (lf 9150566962934502342742) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 891802891542118436) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 1008892084880736284) (lf 2617548835) (lf 2617548835)) (node (lf 860229) (lf 981890277923356724) (lf 860229) (lf 860229)) (node (lf 108203214782563847118798886) (lf 134703328591940) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408215) (lf 111063023091786) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1663115) (lf 85771235573788) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 105557411659816) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 8265123229802647207990) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856716849) (lf 101165002719252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 1008922873824018516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1080989262411497512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221012) (lf 8265096213702441074752) (lf 136354006221012) (lf 136354006221012)) (node (lf 136905573990584) (lf 891797393983979546) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 720662262378037388) (lf 139646432919576) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 9371900847131911159852) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 9371972933313251541088) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 8781505954281794551846) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 918820090991247388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8043708269824413548682) (lf 963886874261880884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500755045) (lf 7231817308207136849932) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457381) (lf 104460584615998) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7526974222789667537028) (lf 125353654517800) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 1035927976698888232) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151126) (lf 1026926274868150330) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 7231844335302459260950) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 1116978477548142616) (lf 30238650343447) (lf 30238650343447)) (node (lf 483373) (lf 1035922479140732972) (lf 483373) (lf 483373)) (node (lf 999920078253867162) (lf 8855473088855513284672) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204243271902) (lf 882793493264105504) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12819112095) (lf 1035944469373550616) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 9371972904725949218860) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 134702523662358) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 93465468338218) (lf 3375413) (lf 3375413))) (node (node (lf 127005875298467) (lf 954848888547131420) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 1026940568519524404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642281) (lf 765688909446594572) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359091) (lf 972886377069412422) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548883) (lf 3408249) (lf 972886378143219782) (lf 548883)) (node (lf 8486322024707295297670) (lf 1035913683047759900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 1026943867054456884) (lf 7449747535) (lf 7449747535)) (node (lf 16040878283) (lf 101164465651724) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 94567328596012) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 117653516009512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881991) (lf 954875276826345530) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 6493992586751244533782) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044239291965458) (lf 105557411561496) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 434221) (lf 7084369473998944649260) (lf 434221) (lf 434221)) (node (lf 14832853205) (lf 8486466156383682871372) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 87967910199328) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 1008923970718318616) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 9372062976718496792620) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 134702523744288) (lf 1892579) (lf 1892579)) (node (lf 3359031) (lf 101166881767472) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 9060024331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 9150539909450900865052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7584096337) (lf 954863182198292534) (lf 7584096337) (lf 7584096337)) (node (lf 15906676941) (lf 6051252713483388846100) (lf 15906676941) (lf 15906676941))) (node (node (lf 139277) (lf 125351036878859) (lf 139277) (lf 139277)) (node (lf 3959873587) (lf 954875276826345512) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1144030862041055290) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 882787995705966614) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421454868) (lf 3892740120) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200551833759) (lf 1026915279751823404) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701855) (lf 9150566961834990714964) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293453) (lf 7010555471708161441828) (lf 3293453) (lf 3293453))) (node (node (lf 106113677893777) (lf 1080989262411497496) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035945575395639430) (lf 117653516009524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099008066820260036) (lf 134702926594110) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244363) (lf 909834889216999492) (lf 3244363) (lf 3244363)))) (node (node (node (lf 335889) (lf 119852807421963) (lf 335889) (lf 335889)) (node (lf 130303739076749) (lf 954857684640038952) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 8855355989767643299894) (lf 14698569875) (lf 14698569875)) (node (lf 140203907735727) (lf 747678907372978196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812111379) (lf 116553870163979) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1117010363385823272) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 1080990361923141690) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 6272631660065350516762) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 1144014369366392856) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194036617376) (lf 7896125292435443646508) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202699612367) (lf 8486529212276024311894) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326231) (lf 1071946878650482724) (lf 3326231) (lf 3326231))) (node (node (lf 15235063971) (lf 1144000075715117084) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1116998268757737524) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 134706147213392) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440987) (lf 999917876880851032) (lf 3440987) (lf 3440987)))) (node (node (node (lf 81000834017446539126980612) (lf 9060122664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 123151745187880) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 8855446061760190873654) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488242360368) (lf 882786897804951572) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46732801187861) (lf 85765396856856) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 1144040757645852712) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 9371900858127027437632) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2089087) (lf 738678305187987488) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1116998268757737496) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8412697176895033917484) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 9372063005305799114848) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 891803992664358950) (lf 3309863) (lf 3309863))) (node (node (lf 125355869642914) (lf 1026906483658752028) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 1080980466318344244) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454243881) (lf 7305631306099873546252) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457383) (lf 8191246189211708604484) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 118754235842640) (lf 1204357)) (node (lf 57727649128487) (lf 7527136358968959959068) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 1144037459110920244) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248842) (lf 76972793921548) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695889) (lf 3892740107) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 126450682773544) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441649815) (lf 1026932871938015290) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 8191102048734865047574) (lf 2023635) (lf 2023635))) (node (node (lf 819742003734659206) (lf 125351036780568) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 8264961094718503436332) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 9150593979034708475980) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 6272640672762163413028) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1144031961552699416) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 954863182198259764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859747) (lf 134702523777060) (lf 1859747) (lf 1859747)) (node (lf 3277119) (lf 891809490222497840) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 9060024344) (lf 1409392645) (lf 1409392645)) (node (lf 3020251173) (lf 8855446047466539712540) (lf 3020251173) (lf 3020251173)) (node (lf 5839167571) (lf 1080963973643714614) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 7305631310497920057364) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 270353) (lf 136347495333899) (lf 270353) (lf 270353)) (node (lf 3557187605) (lf 1117004865827602472) (lf 3557187605) (lf 3557187605)) (node (lf 6510288983) (lf 1117010363385823290) (lf 6510288983) (lf 6510288983)) (node (lf 8523800631) (lf 8191246163922941165590) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590831888008332066826) (lf 117653515960344) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287591070) (lf 1144008871808286764) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 105784551419033653416149022) (lf 9150611997831264501844) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260687) (lf 855785095276511268) (lf 3260687) (lf 3260687))) (node (node (lf 864779649745649808) (lf 1144040757645852696) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 581701) (lf 126450682773556) (lf 581701) (lf 581701)) (node (lf 1099008066820014244) (lf 134704671424600) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375445) (lf 107764488405060) (lf 3375445) (lf 3375445)))) (node (node (node (lf 106507) (lf 131950455947288) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 1026915279751708712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 8265096208204882935862) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718415) (lf 792714903646765076) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 125351036928011) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1080983764853276712) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 1144046255204073530) (lf 123709622509781) (lf 123709622509781)) (node (lf 206716307161192) (lf 882806692369694746) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88521223397517) (lf 117653516009496) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115221553312) (lf 8855355984270085161004) (lf 106115221553312) (lf 106115221553312)) (node (lf 9371954918371161194702) (lf 8486511200076538052698) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244315) (lf 101166210482214) (lf 3244315) (lf 3244315))) (node (node (lf 12013887651) (lf 7527046286976412385308) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 981896874993221684) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720846534) (lf 7305577262904345001996) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408225) (lf 130854232637544) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479126669) (lf 100059182333963) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 136347495333928) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 9371981917422762115126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990128) (lf 972858889278717972) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670547) (lf 918820090991050776) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 864785690750517292) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350219) (lf 8412697187890150195264) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884563640382) (lf 882806692772347936) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2080595991) (lf 1026932871938015256) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 8486511174787770613804) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961569) (lf 9150666049822886068324) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309867) (lf 999890383721447462) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 1144000075715215388) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1008923970718318644) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 828752500785184780) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309935) (lf 972885277557784644) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 9150449837458353291292) (lf 7046766629) (lf 7046766629)) (node (lf 16040714443) (lf 1144039658134208564) (lf 16040714443) (lf 16040714443)) (node (lf 130857051963562) (lf 7305586274501646270484) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302663) (lf 112159514787892) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 954868679756480552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976533143) (lf 1144026463994478650) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 882806692101259286) (lf 1728691) (lf 1728691))) (node (node (lf 7896026205551422750854) (lf 94561892663320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 9150404810258172526636) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832738461) (lf 8855473095452583051340) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 747687703466000420) (lf 3211529) (lf 3211529))) (node (node (lf 53328528744465) (lf 1080983764853276696) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 1026920777309929524) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339044) (lf 134701181108260) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3547567) (lf 882809992917844030) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 100064618266648) (lf 11074117765) (lf 11074117765)) (node (lf 3020201997) (lf 9371972895929856196636) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 7822284278442500816950) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291535) (lf 720657311219318804) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436088337) (lf 100059450884107) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 1026937269984591912) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 1117012562409111610) (lf 5973401625) (lf 5973401625)) (node (lf 17114800375) (lf 82470352060438) (lf 17114800375) (lf 17114800375))) (node (node (lf 8043492070650799079562) (lf 126450682724376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592305) (lf 8043645201829859950636) (lf 4362592305) (lf 4362592305)) (node (lf 140202833862875) (lf 9372062998708729348180) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195157) (lf 7305766427282834440228) (lf 3195157) (lf 3195157))) (node (node (lf 1008911880453079184) (lf 85765799608348) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 860231) (lf 918839882200645684) (lf 860231) (lf 860231)) (node (lf 57731273252903) (lf 1103490773510832196) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 999907981276201030) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1155211) (lf 85765396856843) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1144008871808172072) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 8412679167994082541622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372026984762097385646) (lf 891813891221798932) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161207443) (lf 136347495383051) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1080987063388209192) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570708) (lf 8265060184905422045248) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905708437720) (lf 7305793443383040573466) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 121506840682645) (lf 126450682773528) (lf 121506840682645) (lf 121506840682645)) (node (lf 6644359235) (lf 8486457131592242069548) (lf 6644359235) (lf 6644359235)) (node (lf 9371954918370892693662) (lf 8855473103149164445786) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211553) (lf 1071957877524906022) (lf 3211553) (lf 3211553))) (node (node (lf 55528357437477) (lf 819740897712701468) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198019) (lf 1080976068271767604) (lf 13893198019) (lf 13893198019)) (node (lf 1108016365720617126) (lf 6272568601973985820684) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375461) (lf 891817186803892286) (lf 3375461) (lf 3375461)))) (node (node (node (lf 112711552835717) (lf 117656804573224) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 981884780365135912) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 963875879145439290) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 999880488116797460) (lf 974947) (lf 974947))) (node (node (lf 116558232961156) (lf 1026906483658555416) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 981879282806980652) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 8855446067257749012544) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310388927) (lf 1071957877122252832) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375858207) (lf 981901273039798296) (lf 6375858207) (lf 6375858207)) (node (lf 6778691653) (lf 8486529189186280128556) (lf 6778691653) (lf 6778691653)) (node (lf 123709958062240) (lf 134699570495500) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211569) (lf 972878685991010346) (lf 3211569) (lf 3211569))) (node (node (lf 10846928735012546469922) (lf 9150404801462079504412) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 990904631520952460) (lf 1117010363385823284) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66527500738601) (lf 747674510937079820) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457393) (lf 999906876395864132) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 8265096193911231774748) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510223439) (lf 1117024657037197364) (lf 6510223439) (lf 6510223439)) (node (lf 1941677) (lf 7231817312605183361044) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 117653515960331) (lf 1695903) (lf 1695903)) (node (lf 1080969475564880016) (lf 1035933474257109032) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076770979996205891734) (lf 1026937269984591930) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007253) (lf 101165136936982) (lf 2007253) (lf 2007253))) (node (node (lf 5972893719) (lf 963864884028997656) (lf 5972893719) (lf 5972893719)) (node (lf 140200686117047) (lf 954857684640153644) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701915) (lf 9150548947436481200212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 7010528450110397169700) (lf 3178765) (lf 3178765))) (node (node (lf 87046201075363972785569808) (lf 1080987063388209176) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 127008023044291) (lf 1144014369366392884) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307497681093) (lf 134701583761450) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457353) (lf 999903583229689918) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 105562176487448) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 819749693805658152) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 9371810780636921724982) (lf 14698602707) (lf 14698602707)) (node (lf 16175194319) (lf 828752501322055700) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879587985) (lf 1144014369970962486) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 1144030862041055272) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 1035953265466703930) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783975) (lf 7231844337501482516506) (lf 17114783975) (lf 17114783975))) (node (node (lf 1286173) (lf 100059450884120) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 8855301941074556616748) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862815) (lf 8412724221582542372950) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211543) (lf 891802893152731172) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 1026906483658653724) (lf 2886000675) (lf 2886000675)) (node (lf 729169) (lf 1008911876090232884) (lf 729169) (lf 729169)) (node (lf 108203214755541699262988326) (lf 134703462613062) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424599) (lf 111063023288394) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155085) (lf 954848891969896476) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 112155286732840) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 8412697182392592056374) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129454063665) (lf 855765298430066708) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 1008923973335646294) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1117018059967332392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007638) (lf 8412670166292385923136) (lf 136354476007638) (lf 136354476007638)) (node (lf 2007277) (lf 891797395594592282) (lf 2007277) (lf 2007277))) (node (node (lf 990879889489084564) (lf 954868679756480536) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235326147) (lf 8043744281021662281772) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 8855473106447699329120) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 954848888547082268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 981901273039798324) (lf 1679437) (lf 1679437)) (node (lf 7047274597) (lf 7305604284502109274124) (lf 7047274597) (lf 7047274597)) (node (lf 3506533) (lf 999903577860980798) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7527046280383705464964) (lf 139646432772107) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 1144014369366392872) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511405016791359471638) (lf 1035933474257109050) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811059) (lf 720658409120333846) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 1144000075715018776) (lf 47832447000599) (lf 47832447000599)) (node (lf 483357) (lf 1080958476085526572) (lf 483357) (lf 483357)) (node (lf 999920078253801626) (lf 9371981922920320254016) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140204243271870) (lf 891800692518862880) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966595743) (lf 1080980466318344216) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 8855473077860397006892) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 134700241584150) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 972870984980430890) (lf 3391797) (lf 3391797))) (node (node (lf 819750800901554310) (lf 963856087936090140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097415308) (lf 1035947767908483124) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584161833) (lf 828759097855049740) (lf 7584161833) (lf 7584161833)) (node (lf 3391859) (lf 999907975236288582) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p33146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c03f45a98d3a16a20ffc04303fd081e02182068407010c101420180860802102c0430409089e02d8226a077016c81d446b8d3e11aa1d2c0450749043e020810e822b010408a41178082045a03ec05700f901ee02b807a8103015c04041138082044a088c0410221169e34e85a68b5f1a742d745ab8d3a16aa2d6c69d0b5911c634f847088db1a7c23644698d3e11a2237c69f08dd1b6634d86d88db71a6c36d502980b240a209bc059026d04d602c81348277016409d43a7808a0e9a1d4c04507510e8e02283a2a28f1ae436b505586c2415280dc043203545163ac819aa287163401350dd816243728a0c6190ce944fe31386e4a27b18ac1fa511182e20ae4888513b82fe15b40d843ab808a0eaa374c6e90da144e62aa8557087e140289bc61f049944d631e87028e9b204c3a65133818a0464080513183b240e286cc4190bb141b62f2906ca1934364033473b8fda1cea3d2c25b21911e663cc88150f491cbe14980a28a631bac2984085810a1cbc081512f899e0e32895c17100a244aa0eec1dd06020a0a896c2b90e3944ae06482b921c144a6047829ea24f00a403347338e660212892c46509c1448e08e8102a2070cd414b50cf861e066a866c11d22051ca6394808483db07b40fc47ff902e1ffc3414767862229ca016c20b005a012a3a2c11d015e083412a871d8e3a1f243b381f7000a000c867471d8e3a1d14866478f8fda1e3a86ac0c902de014c17b82b9025a4444383c7410e9d0026004808521aa1c1a3b7c7c90edd44860208189091604423c8c17100a21e4288fc1c304991e4618d812d0f221f243a950d9a1b2021288ec037047e446e0e181e48e571cac042511984d619b288bc2fb1981439e01d90e6a22b1b2c17751138e321c8a888c0c90201087617b821c99632fe417d8cb0a21f10cc28e84e8a21b14746ae50bf808642fa885c43108a14426029821ca20f086c3b5880ca20b03340b25103815e05a40cd81010e821d62880c29103c91c9e3b787c90e4d43fe05e8241052d43f628f878ca1f7099c0ff476b8ff21daa859c431098a42ca387c70f0f6d42fe13390bea1f3419c2b150f78d461b3a40ec81d0f8b205c3e250f58ac643ce83386d09013202c40447318e620212878c7c10faa208a3d8c8170f6143be0d5834ca1db1ab429186f0a1d7060c19950c58bba40e2853c0bb2189206640d8819214d43a620e8554a1cf07040f249cb85f6272a872c2fb16051d8e4018762a1c71d6438cc8030e31437610690dca1c302143978106a1bf027c19950dd8056012a390c8150e41432e34190cb0fad436e0d5834ea1b31ca4409871e850b02ac11a82848e5b1cb4042479b90061e6a866c04b00020402143c28701091dee39780848e131c24042474190061d02397c74110061cb2384c72f20b60402143c731050e1c243bd50c580ae0554862473d90261cf23a8c7ed0ea11d7e866875ea1af05bc08050d5902a1caa3aac7550339431e05a819b010a431c3aa413980b204e2869c33304d20d3a868c08b052d1d0e3a187ed0ec9433e080804b0e7a433640987148e6f205439b50cb90361ff20f6c767010a1c2439841e783ce00440f6413d80b204f2864c1bf03ed04f6069813c8eeb0a0c0428775218f204c39450c5806a01ea861c08b011a0cca860c04304e642fe0e081fe9043119407b47f79042198c386c70d0fed42f635186ef205b40b436650bb802642e601281e4a063016409e432d8d4640c2195c32d013a0caa85bc09f065d1e3626384270bf641aa388c7110f1942d634f84d10db507360e581cd0d3141e628b9078a167114c858c7b70da21c3e387880ea15f425c389c713103142b60c98562a15701bc1ff50a98d4a17a436650a78d461bc2852c8070eff205c3bf47138e26201436846b18d620e6423d50a38142155a850c6bd0d360b9c36d509f964e0bec57d46d78d361b5a84ec6a30da1426e82b8026a1331ecc22950978d5e1bc23c3c81b0f0d42562b090938f62205c3e7509186022bea847c81910361df2846c43108a5422e28486e48f67202c3d950898d6e1bfa843c7af0f87206c3e15085817e0a5a841c1ab0af11c2e385878b057d420623d907f8f5e1eee40d87baa0fb0d3483dc295051a028a83cc1a700de058283bc6b5096641d607f847ca0e71a1c81e507184de089a837c61d0a120f541fa506d8dda198440c881b0fe141ae36690698ac2419e404880b0fa141962549063885e1142830c00f00460e32821c3612085417e66385eb15214176047809f0361416e3f68742a0b3025404d8026a0af07140e3869889371b1424d804508260e9282ac04508260e8a829c66d0cea09ac828c41d0145413e0688448a09b143c1fd504b8d1a1a4c24e456582fe15420dcc51f0ac906ce0dc808b0365412631586e48dbb1a6c36e50478d361adc36d504584d6195a821c05d08260f72250c4a10d1e126a2a9c04506b20e922a7c553013e153a820c62b207f1a2481ec5170dc940ee0e48226a0731b3c2cb9037900e1f6640b87d8a06b1a2431590338a1e1b92818c6cf205f1bbc816c8052057206c40c502981b604da813c601204b131c36950238d521b42810d02105f20c145045021942a0bfc640501f887610f4013501d84fa19a280dc1c904da081a80cc51d0866139a80bc4af0842405a687c423084e343a80bc3990789) (ReplayFast.packedGroup 6 0x1b948d6824ea53b1894126529b8126021c14f5299801a00740f45297857e4a5638886cea52710fc2a185028e171c2c40f5291857e1c46388881090b30bec42c528f8a3e13a2446c2fb11194a3600d8091021d4a2e38784528db71aec36d4de1828e05046f052898126021c14d52878c7a19c2942c30911214a0e13681c904011e661338798a50300e403f527f956e0dcc55341d1839e074434c527d8f8a1f3c2b14799838208021e6c40906a60e6c3cc83cca4f715b42ab5279817e0d1414b527784be05dc39652758d561bba939c0bf24e305f4051526f8a1e0fb4372526d817e49ae0bf80a29f573eac1dc8fc0a4d3106c1d4526784ca08ec932c1c3044d498e0be826906860ca2930ce0b005e397240cc8191009497e21884e8a4bb17bc2ce925ba06e1b3a926c0412499496601f9166a4af1aa4366524fa49e0bc292ac66324a71c34406524f8d7605f4927481d903a13a2928c6170c3a0f72927c1b709a60ba436d524d808a1282925c41b0df90d9624383650dfa17041d24727845a1c9a91dc11b2475442601d80f68e4f018c3939108a49305bc064812ca48f09a4194524584d20a5a889d11300c5490e02d826f0145490630e8610a47f09cc0ff523d81b240c291dc0c5028a05bc0968707020548e601f8026a46f162491ac6c70d3148ce0c080d3022d48c6243920b88320ea23bdc413241504160b4877b020948be0c1826f065148b612282a1817a01fa14cc2a1011a0a62915c24b049a056412350af862e42ba914c51700f20592913d227245229bc2f98c14a45317f42f78a68a44f307c53685f7182548961348332a4472ed41838b2ea44317941cc9000a3830c348e0521f93fa0c1463a521d8afa165a90dc42f094e114a90cc7d31045485e28686e4a42b143423452138d7a1b62908c43f09f903e6066813481eb03e400780f4a41f10e4234520d8c321b92905c36107490e56310867487170e2c0098394a4130d6c1c652078a3e158a902c507087211aa901c3d5233d48063d887d90b2a19f422851ff86f20f9a8fec69d0dc947ee21c846ea3e71424351858107aa13ec8f9860ea3f3131c36851f78d920b7a8fac43708d947ce316851b0dd947c634985a90b4e00fc1ae838ca3df10dc23551ed870616b28f5c5810c1d47a60d5834aa3cf14241ea84faa3cb1f3c2b051e38b0a009a8f0c51f09d5477e40786d0a133014402a91bf086242643e351dd84de0cba8edc5090d3a44fa8ecc1990acd475e078846ea3ab16142c18026a3a712f4228836d07fd474621c84fa8e5f0a2c39751cf8c8e028a0d1c1a90346028a8e6c61b0dc9472e30186e4a3930a441a648d18b0216a2455c8ab05f623428e3c2910ce1471602a804f238710941f251c1831e0d2a8dfc43109d943ae13790eaa37b015c05d80a2a377003c0f251b98a2e41e4051805702c146de2848500a36b0d641d1419b83361d5c03151b3805e02a48d787f923631cf438f51af828e018a8d6c69d03d146ae2c3860ea35314440b245418a8210fc27d51a78302034c09a51a58c560ff28d1c6c10dfd46860c0810e820305cc15c8100a33f10fc282853309f546760668179029a04d28b2c61b22c9087e09a813901b613ea0dfc25b037e0bdc15c821ea33715bc37251438b1e450a853c0bf214e055401a824500fa03e48ccc513232f1a7c37251958a2a1b928c9c6c30df9464629d8570a31f05f40d7518d86ca0d8c34c47a5857203143d2874302010b8e891838c843f0b8c10f518b8c8a1bf28c4c43109cd461e13586fe8ebf06f4016875f03ed461638a84050e51460e360853b0e0146068898064a2ff0624087517d8c3a18528bdc64f0df945e62c085a6a2ef188c37251758c4a093a8b9c1c70b0207a2828c18b20a145c632b916f8b0e18528b6c63f014545ae01f838ca2d3044401183a28eaf1c843ab5167a2460e42828c27720a145962c08614a2c7161c2ea51618c321852871d0e30339457e20c83a2a2bb0d641c6515b804a0e3a864d0c90dc9456634d86e48eab1ca43aa515784ee195a8a7d14f065145561ac83aaa2a70ad41944247848e1b928a8c5130dc91db620d855285c70b8c3b6514f84ee1bf28a6c2b505d1452e36086fca293187c12551338c3a1b92895c3590721449e0ac86e4a2470d7c1ae8698a19300dc12383f300fd206e360853b0df9205e3e98560902b03dc409c51502c1202e218880386e21142171c7630f490b6e16d869105c5200602790c88937126c24e421d80a60872298c4110a611ff612f912a8ff305a489947ef82d2448a3a2c1690e891fb602791268fd300ec0f2412d80a204b2033c04f00cd04be028812e80c7013c03143c980aa0f221e5c05507950196027806480d3013c03447e5884a0f8a10fc053043d0f3602a83cc8fb7202c3f247bf90161efa3c5c80b0f151da640587688e97202c3a547d590161f6a3d4c8170f511dc640b87708e73200c39c472990261ca23d1c8130fd11e5e40987a28f0b1e5c3c247d38faa1f4a3e0c7d50f811ede3ea87b68f5b1f543d647a18faa1e823f3c7f90fcd1eae3fc87aa8f3f1fe43cf47dd8ff21f723f1c81b0ff91f2e40d87e28f271e4c3e547c98f921fba3adc7ed0eb51d7640a875c8d07200434147fd8ffa1a0a86bc0c921ad43ee02190faa16b1aec85a507180b641c21eec05d07b9020e02b808280ff)) (q (ReplayFast.packedGroup 6 0x20e435d88dc90cf0a942be921d0d66432a41cc83910ce237646e84b70992237a46ec849095e2112433c045008210dc24f48399072212425d88429073130c26488dc8137026c04b86bb1071005e43380171cd739ac73bc6bb0dad39ae04d80970aae398635b86d690cf005c80680411d6a219c43bc11f095e2122433c017008201142508845009221da41cc6b70aad005e775801710ce20e2709ce61023a04847094e619c56046c73d4e49802a002c07b48bd8a1244ca433c09b012e155c268804910cd20e600b80970112010441c84d11f8622f40db82e71d6a012498c48bd917a005a71ac4630dc922f672480451c6920e67e1801709b21aec022804109461a4c02185d5107222f271ac11d1e1a0edc78148bd802a002c07b8e490236047471a48399072025c0448015001606dc1a082e701ee0114724811b1cc239dc73582b90b6e22f2724c04500823af41db8eae9073010c020801500163a3c08d80f71c9120de0228fb6802f3bac252809b012e21244298017242620dc36c86bb0aae20e4186931c90733e7c18b8838a63b205c84b401790923bac42984a50016005c36a931d266a20dc173883f03d24ccc98a884d0d564cde40b86f0a66b214c99a86af0016005c0f481e5262a18a442685610f9a40ac376862d0c5e19bc42753358d5e0ad402280430ac21f3481586ed0c5a175c42691010c5e213a98ed31d105d205e40b8822a6670c4441c5331823a048470c532f9dfa0ef47835323808a010c32185d69dd74c5c02280411dd60b9c991886709a24c647558875876e3ada433c867105e011400a800b10ea03dc072932d9cd24cae1db8e709cc74c541c8486d85ce21b441780150016047408d93190572134407b8e370682398a991d3171dd60b9c02486b70086002c00b8837263a07a499393151ed207d44264eeb8d3621cc7759323009221240ca882b0132022402280430032002c98e93271ed2400410683af1f223fcc14b82430dca4ca628a851707194c9e0228043076e08447b15325a62a212a991c049107d3bae04b8089036e3baa439c8730602219a42fc23b052d215642a885ea643142c3724e29808638dc1088e28a63f39441088e449dd7010c77582111e0d4406005801722020ba298ec043263a085c78bc2111e2d4c760218f6904163d0298dc84d0732211298cc82f10ee03fc43653178d6e1b6298ac04500864c4e2bf85d49e6301141058f30a6234b648f2530f8c56422a986c0e524351836305860d0b9d07b612a81eca617142c0b25309837a09840fc476f88360e923a9c5870c2d1d4604f808f036d1c9e32585870b9d13d61ad83dc84a71b0c37f421d89ea40c2001c1cd03fd000617b822d000604b4000800504a5000e3a987510ede1c9410e800300c5094e1298726a60f05bc0648106a60b0da434c53038112021c1ad803d004d4c0601e838ea5ff05cc08343cf8a120f3c2a052fd86022ec297dc1ad0ae94be60b091a925ef033481852f58a76133c2b84a2183464b9244cc89925ea23dc0728a20a5eb0384073897a913324d44f380e317c5217e415884301ce20ca42ac89910aa039442f489981c6038444c52f3900e1f642ca52f18d7e1bf2977c6a50d994bb621b92eb8d921a62974c37708b21ed43dc87dd0f0a166c973c67f05654b962888574a5c71b0c18f8700a5c310fc27d877b094542961b985f50b2919ee2f7867b0fba165c33b867f0d9e4294159467b8f022034159867b0d9d4b7e0be9242a5bb076415987810f061f743db85970cfa114a96dc6a30d994b6625d85f125af0ddc90052d58cfa11342cd52d38fe619a2968c3d507f94b3e2ef857d0b2a0f8c966c7ad0fbd48262d485a7007e4822965c58104421842964c6c909314b1e28f84e6a58b18ac03c824ca58700e4041516f80ba016c8b752c184f2198a95fc7d50fe9224644892bd80ba003402d801d22ca07a2448c88300ae016c30f824e910f037c15948839106224444352bb8f7611f26fcc2351bf14ae60eb859ca56f108c33052b580ba016428584fea5671ae436c52b1855a1a6236dc4d30db5220e17e8882a55f40ac377528d80ba016c8b28057003e003430e928c8d071a0c956c7b708a14aae02b801b001a016407b8162a553188437252a58a2e0fea951c6150c2e186432b529d8c7619ba6edc5051bb5216642c82eea51b0e441fe488385f6220a915c057001a016c00e81e9049d3c9e02b805b049a092431492989e3f015c02d829125393c56371824c90d7015c02c886a91230c1c44847c98a1a133c8f747318f921cc2787c05d00ae0fea6edc05d00b214dc27f488d8bfa1b3a435c5110356058242cd28d01260174006805b003a1a6c0ff8859102a0d141a0888d1e2a22444358f0f03ca220c6ed81d722ca22a26edc05b1bb53c3e1a2805b1e1e48aa78ac815068a1a6c95285150dca0c1c78782fb110d3c3e006801d254618a40f44ddb9bb63c3c17b8f15041a3c9a787cf1f1d0a0ae478752a78be6165a952c0570036003402d805901ee058c371824d05f60c1c44348b9897e4232446c88d11714a1602e80590a0e4a9242cd28510b22172942c2ff25093b2621784ad08a53b1e3c287b8902b015c00d800d00b220540ae4ddb80ae016c02c8ddb1d8e08b476452a588721402951c05700b60164124824f068a4a863718160a53f015c006805b003a) (q (ReplayFast.packedGroup 6 0x46c02280431ece40047c7900904aa02cc86e817523090d5615d804500860d547b390011f1e3f5c12a80b3041a3f921aac04500860f049938f631f1a3f4c12a80b11fc90aee022804108510226022808905763d4c6db4089868a0114044829d9e060ee41de9000811302640448019001620c414e862b0c520e3a15dc04505760d148cd88dc81db03b40228eff008a20ca076c04500822104076835502d210a675583c11d610d562eb8121015e00ac022804300820d547b18eab1f1a031486e820d04aa1c54410873d0ab61fbc43b8ffd104e14821aac5d7024202bc0228043078210a40ce87590e320d5486e8f6686ab01147c740ed908202bc2eb802b008a037c044804300821c5c1aa842901da36ac7a68e99266a3bac0b488210a2246a48648f3081db0d5421483c11082175c09080af105605a4076833f033a1d643a0914d0ff110a62ad842881db1c5c1aa83c1105e175c41580c510820484057802b01be02640228737066a3604225851501da059439a873b21fe1cf438d8101005a3cda6c0c5d710820d541dc83c10e2e20bc41580c50e6e0cd406f80990112011400c800b1fd20e349148296905f01140218f66905701140208eb08e6f011486682b91fad0d5638b88410bae011402180411f663d8c75580c50e6e0cd419f835521991cde02287371dba02640448297053e18940228dbf012e0054372850b20611cde02280431ec6048406f80990252057487f882e8e2f21042eb8121105514860b480c5024202bc01587150e2e1c6c39e87290e6e1d6c3f780ed033a11cc225855b0a42005c26b48418bae025c0228015027e050442081351db921062eb813f07720f044208147008a3604706531988c20e3276bc50907f536066c08089001601f403d862b012e005409b8509008a0fbc6db86e49b030224005807d00f618ac04b8015026e142498c83f49083050409f80450112002c6c0883f1dae210403e51df8d4e11ec3e091dea66b175c09080451f6610a442453338e42018a214c55d085101960a380a900c93e9600c800b0a1a3e928bbc50f22ed4cae349846ea1c7011402186c50ba9237e929866090430474871804a8baf20841de83b911be175a033c23500cd208646f8821008a3c0e7818fe29cd3188404dc57f0b4d001e057811d104a214404d800710a5237e1db83b3075e3fcc410d101002a002c41088de88ab1ec422a48df91be39a4995484187e22102734c3b311bf011446f82b7856e39a2992c1bd03ed237e46f91008b7718bc2dd53238e1e1b4a98ec04500821a4c34684a29bcf379c1e253199ea61b928a8c6970d22128a896c6a70da1449638784508e5b1cb415d51018e5a3cf2003c007217943861d98fc0a1970efc7d94db79b7e0ee46db4f3d808a0aea417c82f1e791d7e105875e9fcb05cc8964fd1903243da7d2c50f07193e7e31286e49ebf192437f4f538032002c34f869d07213c0e1e08fe89df7006400583910c4e0e32724cefb07663bf246fc4651c911e6e871802c8e5b0ecc1db88de87370ecc7f743579fca0ee47fe435585723f4a15dc2bb077e0f0480342bb9ffa0f0c80042b7878239b2003c5b904c21cb43cd839b000e0d5c1aa90e105760adc36687e310093b0642886d121521b4c350884d0bea4c92757c57f0b5138a6349868d093d379e3d0880e9bbf097c89648df876a403a2ebc0452001174e2eb868d0ba5237604b8089036d236e74b811d1ddd16661d78fa88853005c02283b308520efc7758fb50b32449472b486d88e6135a2ccc3b3008a10a40208e9902360efc7da80170b32137a420c3f30dc920fe41f8ec1028a379a41fc1470282377a3fec6d30e1e4192214c42907820efc1d98017008a137c803442987720efc1d9841f084210a42138017008a0104239859910821ff446f91251d4a047477d47fd802e025c04480450086010400c800b036206dc0a68157068221b441f869f0dca18741c78ea51ebe3f443fe8ed690db1a7437286270c42236a420c59907820ecc02280411082046c758484187660f040228e6c907f011400c800b09c20e447f2459987720f041df83b30842109c00b804510a221043698807101a20143ec87e72056166442590071fd20e0c2704599909e1664426883f0c5a190c42988558d461bb22ccc6a50afa16fc2cc882f841620ba41fc04500861b142ec857b0b2920e61ea860e906f18ac03c83fe9063006400586230c420e3a414c6bf2645041687c86d281f7141c372409b8572097c4148104802f025c04d808901f606dc00b804500820f041d98eb1023a3c1207dc839002e026c34d8097011221240db88dd01f6108433a88411062454426c483387823c12418c4d1105e20fc04c8089052e005400580f72452005400580f7105621540ca8e288137026c4368833105e212417380170d36005400588dd01f6108433a884122020a4441886e503aa144c28b80f710aa0f04721409b90da1b6435c809b109a20dc0218eaf1ea53c062be859481fb0a441a740fb9092237421086231081002607e80fb00113bae1d983b91f493abe2db8fcc9d5b1af417386d890db20e400b8ead076601140218041078201247b3886d1d613ab600b86d901360ecc41b4e8f8c521b92735c0e508b120e641c80171cd6011473dc3b32009237e022804107663ab408e8f0091bb2124213884e9073) (ReplayFast.packedGroup 6 0x109c2ff8660a6ef03949bac2a50565337e1808cdea6e703948594ce78602339a679c30119e54dc61798d8ea6df008c00980f6a6db19dc36651d38a2e201c3d891d2a6d70bfc4f153698f6e1f7a9b3c36906b6169a976c5e326ae207e976881ea5df178c97753658bf61b329b1c18101a604da9b0c68108a54d7e2f78662a6bb201c369535b8afe4d529acc7f30cc14d5e355862f0dd94d5635c85cea6a7039c07288fea47711dc91d535188624b1a23dc45108f60eb42b0534f88861a62843c431237e421c228534d86ee4d2e900880691db039c07288eca26300fc0f447cd8bee44c23e1c7c30f994d2600981e8a68f105c33853458602320a9a1c4bd08b14d061478250a67b4cf499fc2fb060231d299ecba505f22ee299dc09d036d4ce62b39335a0ce1b4a993c2f917694c7640c86d0a637148c2b1531986ee419297cc03f07fd4bce0f185aca5db202487b52d183b2390a93ac62f24e94b3e0bc80a2a5970e1c1ff52a786ee4972946c265053d49ee40386cca227461488949638326258a939c19911cd4946177834aa49f0bec657521f97620bfc4f551f38d6e1c028f5c2fb11d546be8d78a0386120bec50151af97560bfc4f251a1a326466e17d830913f9464e4ef82ff17494616180830905f627e28a9cbad05fe279a889d113225f0c1417c89d8a24b0be452d511393b60bfc5d051018a224be2000c25700010d962468364a15f1abc85750e38c3a47ca022c5dd008916ee35585ba8f4b0dcc967417382e61e920dac0bf036920ae353882a80cf00c403350dd8a124b42864c69f25d9425e1349272a07705fc93d4877805e46ba298c1770a61072e0e588768e2b061438a4065805e019241bc517106d40b630f92ca9ffb143c9464fe582f604427d2c313212d3e3e06991a091a3188446847ed814e1fb27a9c61b23d508760c2821c9e7b09b481d4f37883a3cc613880a29e07106424391b49df710942b04edd86020bec4604ec18ee6187c17d83071109222630f861b11113a660d592e49cc71b6436b85d10b9e09cc1638419090e46d42d58ddf838207fa6c0c0e51d9122b60ec92a68ee7186445687730c3e220413d88688ee71dcc30c88ac8ee721a430f861b0c3a360444088a7112a1dcc0eb85f30faa36de1b9859c9b03013c029861f0c36220445381d70471330e18f8252942317840eb921c937f099c10248dd8042003c0f448778586080a0dac345036921d60e0820290db0f748b248538d2a1752428c5810c3616a2427d2510c21213608e8dde909719a492986d290930d049274845868a10a2421c41d03161bec2aa48418a864842419c2fb05f224a2418d21f05f20bfc508482f8bde178c65f482b895610bc23f48298be22082413c3b305392096363857f0b9d20862ff85fb15bd1cfe014873e843b036c10e47f9837a097c0fb47ef887213f23edc58b004d1e5617d8cc28e8f1a8c81686ec8e7f029c889804a8e330cbc8c983288e2b105427b85548baf18742c683d30c1d14be29785d7139207644e945d783aa075c4f3452f936226fc0ed89b288f30a5c312829e885302fc0d781b7052e0a7c207c5111f3d103606582c5021d0aee31786ef103e1e2c3ed82bd0cfe16f2076c03900f5022625684b3097234aa022c6a50afa4bcc367402b8a2e0592003c089000e01041d98874800f02241d783b3076e001c7f940178a2611ba005c6270d3a40ca003c5d702364404044802b000e135426880ed002d001e15d910100561b54003873f06da1294044804500820064005839110864c5498d84d31092005c28d84a3085a1144081c7b10f9e159a042c33f0ce900ae01591011ea6138477d8fa50dc900ae42880070e7e4404252842910923b0438a880e800f02142eb8119220212940158ec1101e1f4c428855b09c2117426f847302d21cfc0448045008601042b0851b081a4c7425190e30d921b0442685e9000e3da2015c0850ab6175c08c8f532202022400b8477108a134477d802b0dc902162eb811922020aec04480190016212404286d509a61354731931a810b175c08c884902d20db488084a5018a022400c800b10a210a41c884dd108611cc08187470f26103c04286d1081a1c64297440f8d421a9498a884c810b44042eb811910a210a426e8473108620940b4836d094a031404486d1100e20143d8902b08f2214c37886ed081e098c057808488f3011402086c10a76128c216845088531e5439f9101094a02242eb80df008a010c3e4842907064c6c23b84791096174c2fa862d0d9a2034402870d20561bb442988290cc2213a3cad101094a02242eb80df008a010c00c800b071a0e3c89784d508524c6c428847708f2174c98a862d0d7e214c389c7130dd91cfe1d980888e7b138c2a8473b82ca04da39bc169016a02121aac1e50b59066e0a380998152066a015c089076e0ecc88085d7018a1cdc2308355005602643f7801710d900ae00c800b071a0f7c015873f0e420194707473781121cd61db83b30e3b0ebc7f947198862449238bc4490d311c563e985668a431f4c3ca44298f9221121aac01900160fc498c42bb81120edc1d98fc481db11dc422409982ea11dc0814089808a02247dc83c11f65022679e85d701da022404c8097008a010c15d811b104a0d541a088dd0ada10a41e093271ec63e347ff8255016205d48a9871c8853)))) (q (q (ReplayFast.packedGroup 6 0x29c41838a56a9cb0f1c27354e3860e2faaa70c62307fd537e9b4910aa9bb190c33647978f2e1c7aa6dc54b0df95366a1a80a2a9af0e5c2e752af96da0c1c60347f1a55e1fc2688c307181d341668285291a214f960ed93e4a8170764a0552dd8be64b72988c4bb26211e863d087dea9ab2df41838c16a80f4f941839406a7cb4f9458154d3894e4eaaa68c517283150cea198c008fff15f43ff54518602514259fcb3f1789261628f85231309533e0eb8902967f0c1c59f5311884e4c42a66c1f51ed14d6696c9358a99709c484454c983ea16f2a63d089083a47caa62c4150aa14f360128448a4bf523492f5091a1224f345e054c386060c0457b509186064242a60c30127c552fe5988307176d2cde59b81d7153152f68c683aaa9770de488594b9a6d21672333c27b0ccd52de21183e2a96b00d407b54b384ea000aa58c5a7007e0792a57c08f0aad40be81786d09cc715fc73154ab814209c4a5554ad8bfa09fc42554aba346154438154a981ae044aa53c6bf0dfd529613e827b152d528e220939ea837506c80c54a18996526aa4fc27b0cc552762208698a9371094a4cc5fd292f09ec42554958db21b7435d84d8a927004401080f6a9230dc421084bb212a442aa47c0a90e4221daa46c7c70f66442aa45c52326ad52265a785ff1489521ea37803902c541de219851d20ed52161b6910aa17300fc85c838ca90709f413d8a9aa9030dc4832547f887e50a2a3ec80d0fce16f2a3dc62d0df9507e094941e9173039445c547984ea07faa3bc57f0b5551d615282bea8e7188475754718c4216ba04cc527013141a683486d0a8df057c0b180bb00fd51a60088025071948d634e857f24694a3e218928ea7df130ca324b4196824fba9e0d3c128d1314635486a518a11abe35786ee96b72d6c5f452cb8a2e189c03a92ca9a5b34b4265898285771abc15d546d854a1aa415e546b898e3372a34caf306062ee2606d469181a12ec5f45469898e13045f05465934212ec4c04d1b882a155a044cd1b0976131c4c080891a3d346e68d84c128c9346e68d84b51a55519e1d185d2a8cb12a46a154638d461aa43528c6ea3cb443c28e91e4a8c3105420b93caa8bf0c0c57553e3a7c62bc2a2ec6a90d4e2e42a2dcaf506062eeaa2cc4c9095e24baa2bd457180a14745fc54578a46147c5f648df8846237aa2aca5d060628f2a29c4df08d1513ea27893309722fbaa28caff06062f12a27c4cb096224baa26c265017a0a6aa25c5fb0c0229b2a24c5fd0bd63062a23c41d0ac951160438091036e2052a21c4cd096a261a61cc6a90d4e30e2a20c0a1011e0a6a80ec427203950fe0af8163017606daa1ec62d26b550ee20e86fea87302842a852a98d3a4aa2a1bc5fb0da550d60d3834ca8670c1c5b554318d1e117436b542f8a522152a16d25521ed50ae31785e30cc150a62ea85d1284f106c1d154258a4612c43a35423a0ae0792a10c12909d94e4e2199392a83f063c0af541d8c4e40f2a0dc7bf0f8d5066311915896d30c1c5b45417860e2dba9c7c51f271d505618990eca827076c0ec8a4ca7df4fbc5e354118d8e162c34c540f83b6076452a540d8842158259ec3071679502e0ed8a4aa81314a469f540783ae29c281bd0370d994c06283843908d248141ad9300a80b1b1434c4ad383aa2b4aa01c5070872500601f803b08dd0d563108354a7ff18843364b5b860e2d6a9fec1db156d471e31291c6a77718b48a552ada55a1f7a69ec42f1a7927364e693baa793076c0ec8a42a7774eec9e449cd86020c244e649d38612274a855c51721554fee1838b76a7f32f0c1818afca7ef03942294b4186022d029fac35b27e700fc1c84b65860e2d929f8c37924012d061838b40a7df0c0c58053eda7da0c041838b42a7db2c0c1818bc8a7d702ec03d53e981c624f255bc1d5156d4f9e579830b13bd4ede9db87dea7cb076452b53e386062eda9f0c5230dd94f7e18589e8a7bb0c2c4f353db8d1e1c029ecc7cb100943162be86a521892e663528b98a7af12f460451e38b5e16a41c391e2a233075c53047c1a23219d223dc7d30f821edc356842f0a4611ea9eac4d90dad4f4e21f92c8a7a302740d753cf8602279a9e6c30716754f2e35b86fc939b0c1c4e653c993920c0c4ed53ad8d4a4eb29e3c62d0ce14c161b39304a78b12ac25e8d3e86ab00940098354a7770c149dd53c3860e27429e0c301060e2cca4e9c30713a54efe20b80a2a77b10b422953bb86162bba1aac36906b60d529dcc38d0b594ede3db8458a76b2fa41848a26a76727741828bb6a763076490e53af88421e929d6c5dd0d9d4eae1bc9062a75310c42178d38a74f226c17d88c6a74b4e9418482fb10b54e9642b82ff111d21861848860a747039c84c53a1896a1b329cfc6c10d314e7635c85d8a73718042f48adaa73306540c8899aa72f1b142ec539580ba407c234846b06b603bc01353938a52139a4b1c96314254e4626384cd1335419e2b190670d994e3e2918d38a3af144c1c291d6a71b0bec64d538b8602320617d8c80a71306ac88051e58f8a47929a2c2fb26894e1e25e91d30da54e1617c8baea7074e0c5d94bbf97560be45df538385f22f1a652c2fb1949320e17d8c82990b0bec6425381860231e617d8c7899730bec65c537f97520be45de537d860225a29bdc30119dd33c61808cf0a6f3) (ReplayFast.packedGroup 6 0x89a70dce811c66047470d554d8b02188430886150c7e0d541ee554b85220942740c11b02423a02606cc0d060e46c2aa4c2910ce94c9e1b383dc8b8f171c1809326aa8f160445d54f9886e137a12ec08b29f1031e12e80c685ef09cc10040c785ee031aaa2c41907492a9655286211f271a749904aa5aa8a2a947c986210d3a16042d6803729e640f403f808f07b953ce2c086211ea618540e195369f1b0f6c7a94d3d9f160ebc7c64aa58c422a947c994709a4f53cc69e8d26826304c427e55458c42160c7c985a6a5231a8c948909caa871b1c7868698954b090433a4a8185fa2a4a53aca7f152a0c3c552476795021d9c53a5443898e510a63acbb905f631d2aa0cbe12a7f0bec64e553d81ae1a62197c08d01160cba244c4810912415a7c9cf9300720e5405e807f2a77145c95455398d924d3aa9bc6150c82089aa90c5810c2a446c2d44f0d85523c32a8ec2c50d3151ae24884850d314fbe17d8b24a70710fca9a51b1aa1e34aa7c9c621236208fc2d188bb91761842786c2ab004d1d1675e8f0d1f261d147b74a8186260c5c540534584ea0802817c6a3205d1c4e3518712a65319e422851b1a3624c5628a92a8a4c306648eec4210acd46c601c80790c42423e1c685830b5134ae9f79465099234aa7dfccbd05f6303a7a4c6dd0d7a0ba26b3cf87041a3d5269bc6c908860aac34c4d2d9a5a0be41808a5a9a5b548452e481190222a92020c61f008222ec2c085a924ce19d2551ca6f06022a8a672c51b103d320e64184c11a593346642830118191ba63748ca6990b321467284bb19f13216260946a990734dc25d8d66978f24c4294892e8083160430f80410b512666187895c930b26144c88529130d22fe4cc88738a3a263a40ec2ad2245204617c8a948f2f00f407b477d8efa0c0417c8bb28efb320c5e346ef80f24a92374c2fb17d5171e6428bc8881314448ac4097819e034434c40418c3e16042d380410046078c99480970793187c8ac4097a68a025a061cc810bfa548204bc0410046005445d823f03c6088c110805b0b021a7430f80c3012e0aac35e869901b6034480f815d02c6144428b87510cae0e3404d409785d2025a061c2f3012f22ec11f92670c1604fc11480970836030a1a9c2ab05b9025e45d823f24ce182c110813f0452195c04b85c701873efc7dc83530791025e1148581117608841119267047e010432b80c3004604fc34e8097065607fc7058f8728523e847aa80ab08e6110c34c80cf01aa498474f8063057246c497f435182fe155a04bc2ab246a036c06b80d105be05740be832e808322ec93381e30446016c45f8351004e010c04b931523ba1ae436382eb008221cc1f0c21904223d221a8c61f0b0222ec02d82210c16499c11f88bf0c96169c0e9862d0d3a0d741f085c90006448c16186d906a2160431688bb00b6088430581d324ce08fc45f864b0c3e169c34e801906ba0f842e4800322460b5c161838106b2187c20486e50a161ba42a784e1093d1ba625186e88813068c88491a886a3160431688bb00b6088430581d324ce08fc45f864b0c3e169c34e835d07c21724001912305860d641a8813f04520f221f0c38106ba0d641a88019027e08a42ea86a10d721b1c36282eb07924e0c37485110346059420484fb01be146ca8e908f07c11026288801903460584a93818508111ba626b808907633ed41d88fc088134e0c00c8511034615dc0b28161094a037c094951d07c20bec3be87852056204437686ef0dd220721f0d38305f633442fd8cce87933efc7dc8f871c163f1420480ab07c20f243cb8068a0b3145c8d24cf385e60b72657d03102b92076679881d195d22fe45d823f03c6182c11182210b02187c32b809f083a41642d3835d070222fca9ac50b09f522fe81888bf013e023c07b9533836e057245fd0310a2244240b148bb8b021a7430f8615082e169c1ad88b526420f7245ac61f207901060208fa11eaa3a7c15c88b511760c4445f508fa11e1bb2a98cc6718ca179c53c5519a0625462a97c2fb191949d61889274aa5b147ca484d6195b207d46b0552b8d3a5422a94c06d02c1549e0d180a300da4402a91c44709f94e2e294881ea68b4e0c9c593450bfa548a666c2fb19994e0ea9393830bfa44968928a5caa4f2ec417c8bc4aa4b0bec54955238602548617d8a80aa3f07d45c4551d85f60acc15283011845546e2108bd6aa3344240ae55178c3e1b92a8ac69d2a25207e40f8854a6fb4df449e55138c3e542628886e49a3f347c2619508aa231334496550f8982133448e550d898213344ba491f896a133448f550b8d8a174268fcd1f096e2602a84c4a913193a9675383b31d4945fe24f917f0931541e2ee85ef1831541617982daaa070bcc170550186b20e9a83ac52920e951461838a64866309a41984b3fa8a22cfa83ac43320e953fe17486d8a5d3039497454fd860e2f6a88cd11915e52b3e2fc8acea9f7146c74c481d8d5a14a4219881d0dd953e60478558a9ef0dcc2fc92b8a9eb14f438154f3886210cc68f4d3f8a2a11aa68ec99b097234fa4c4c4b1099626223c8c4b11a39031e0638790a9e341ec1a754ef8d8a1a643edc5890fb553b61838a4ca9d712e44d154e986fa11ba878d0f108f9290e180830714852cd61808b34a63b1a8c98e54e7860e248295dd2bb100933ce6798c0294af)) (q (ReplayFast.packedGroup 6 0x1d5e3ab8adf15d2176c57255e195be29bc0ed8a54a4a707540eb8c149adf494c3344d699ad235bc56e85e315b535ce6b98b9703aa2c426b9c1d903ae2baa6b7c5dd0bde2b8a6b4c5eb0bee17f46b447578eae35bc2f38d6a8eaf17842f98d72833f17e46b740658152051c0328757033d577e1068df6abbb46ec07942cf840a080416781ccabb7008407955d9812e03ca8cbc50d232d04be064812e83a3074411355d78306087aaeace71076639b2ae9c41509e957462718136ab9f0d7c1c755cd83a241c2ae3c00f2b8d572e17d8b2a88ff062408a4347807e009c1c0847e85b30b641668346ab93168c23f55c780460e3a40ec02500462072ae2c6290b4d570e30f8408947317c451c426d926624bc291893c8393072413681feab8305ec0af4f9d81a63e72adfc41306c20eaaadec411080e1582acbc61b2b2d56ee312824aab730f548db55b78a0a14dc27e46338c66149437655b58196044a85cc275040936060c3811496971ec46c048418a0e210222ac455148911fe01f81ea88ab11543008b5088ab291423f8455168e1ef635d84d10dad1156522845508ff17b42ff85f9169a2d3c85c8b4a88ab11545a484d508fd115622a847f948a17b48a38b4c88ab11cc22a86d50f7a2d3423f8b09148a17fc2fc8b4f169653762bf94731cd242ec01f9429291307f40f2447fa91211fc3108b4b0bf2291223fc91b01fe2bc415294dd08fe2d4a3dec5ed14891156578931716a61b6436e86bd0d762c245a382a508aa2d1426a891b169203fc23fc70b062e2c7222ac6d90d762d1c35c8b4d0d7a2c2436e84a50d421a34578842f123603fc07285e50bbe0e645a78b4b08fe18842d387bd06da1152ad9c0e308b156c62c4839f0ba956be20a83dcab5b18748ac55ab8cc24afc2ca55a988463f12ad3c5870ba14d1e9a3863f0c1d569618e83469bcf379c36655a387b613ea202c0b9080a1dd2ad0c03f27dd567e2a19382ab3b16e42da8fb885631f643d8859d0562115aacdc6230c560a62accc1cd0405565e2c08610ab2b18f430847ef8a0e1fba9acc42726b11e763d8879cab270c7c177470b8d5a1c2c8764435818a10d423e431b85f60c6aac8c3c70c1d563e095910eab1b0a9c15e50f5897a43d2ac5c43f0a86128a929d2530d9d4a2e94586ccab13074c81c55878c7a3d4aac2c18b0665560e2e59344aaf71aecabd4f718c323dc282cc07920b147b631391ecaa9b0c0489740678156019a86ec61d21b921de0548876a5eb1414aa652c98a164b22552c6291549483e283920e9cc7143497a479b815e1e6a1fcc6b91cc50fde1fc86e307ed5606147828901454d062829340aaff16241d1557d8d6e1bf413b91f2aaf7134c36b55798fb21672abbc6bf0caa1bfaabac03d071955ce29f8574aae306b4ab551cf8c8a473aab7d56b0dfe1c041a583492adb09ac936556b86460c84051556986421bfc13590eeaacf06b41a653418a6e15d291dc1950ac5206640c92da9f8f01b49a04e099f6a3a747048ed31cb648ec7e355658c223cf42ec556380ae01741fe556180b20174280449d8216127caa2849ca00b40541db9004aa733c34a9c553380b2015c04380912a65557e347869101b955762c183810b4d00060558000aab3142caac508fa11e16ba2e4c5c90d3146a60d591a8aab70c4449f5559aa6a14042a08185014554ee36385d4995f10e421e9030802b4c5400a4aa58b0a07842d44015aa76188434e80150dc922ee046933a859705e4818404182ca05840669108802b00541658aa50a16144465786210b0222ec0209553a4ce19c2657d47120c21e5c65784f52aa532be04f8751195d555e155903086d711041b5549d8d925272aaacf4304163db2aa9c0411ea55236a46935085a30b4434c555185f22bb2aa6c5332421548e0c2815caa4329841b88a5eaa330bec64b534f870210ec2374f718c76184278ec6c5269d0cbe0be832f036d37e67b88df91e394fbe02e93eea9630c4c1888b04a8ff3c3494e4c7785f631daa33c08701260a5aa2fc68f28fd4bae2e9950b20a94b260999522a53b10fc975524daa16519a89cd13909fd00660508018a48b138496451b184ca09ac30850d58b021884757863b24ce1842165c2cb255142e631090b885970b2c1ca50b99cd242e475742cb8596005431087c121094346180945e85970b2c1ca4f9d830204427bbc5810b5254847a8c03f0b4d38ce310929c981b027486842cb91a246ec28a80150a162a94165808b2a310b2e28a850b23760a5c04e9518818f0cbc9224019811e0a5a00ac6210d3a5424310869d232a188434e86e5002a1884aa440158c4219d400a8e3302a2055c0d0813f068a0d0c60683352376499c2708019056a031a07ec695038a52c2063ced31eee396c0638f9c803342fc0878ed31ea23ddc72d8f9d1d3a046c86a40158a162a94310869d2a9a0a4407e824d069a160427082ef05960b0418e8699238e18fc42180c12486005400c924d089132768d884c105fa131c64e554f830640c2aa6ce332376442471991bb0a2e142c552815d2062060c1a692672a9946ee01091ba9c67188434e8e330dc94fbe1ad8026a773131c2608c9ca1cb0c1c9f74e8185fa4392719c621154a552c28585171c664ffc31085812a6e004401293b8996f300c17d8cb69c6718841aa85812a9a4ee41ee80110142) (q (ReplayFast.packedGroup 6 0xbcc8fb474d8c7e3712392c69b05220bcc1de8db28e130bac6d9463f877218fc39287090e6b00e451347258782519231fc6250cda1b8434e869f0e120e2c31f871b87f6182c1274709878236f231fc6e10d3a1a7c1c5803f07f60d6c1c844958d72122631d95a6883f107c79a820b1ea9107e10882171e250fc64df81c91ee10f8647c8a2301ca27a214ec29d042208646fa429dabbe380a12ec3e11acd08deaad894082e74d4c9f489ee82cf05cc0b341cb842e06fe1088ee4833b0c441898c2882e705cc0cc8193137105ce54d81911379059e4868907032a238a096c11b02e502ce98f8e45041a392a057c0d90269012e6e78f1a805b29749e48a9c80531864336863b046e02cc1db86190cda18ec11b80b30766001c30c866d0c7e1f0433a863b046e1cb414e819d24da1a6c78380af1f8a012c829905102ce06240c28fdd1d6e3b8408e81cb21ae416c38d80291c1e00e41f890ff1e8200b40df8f688053032408e80af0052050c09680630452440c86641cb856a0ae4b0c8f68825b0324391871f0e4a1d043a6875b21ae433c096404b8c3219d4336863b046e1cb47e280070c7e1f0414e819d24da3c1c057961d0d36022c14980bd04ba06fc70781cb1ed200a401f803d10a23d04738838b041604840a383df2302012a14ec6190cda18ec11b8735016508de918920b092a1b5a059c84d000e1864336863f0f8219d4396829d033a18ecb0e80b30e5e3ee412e819d014602f4706869b037e3d9c0e5800f007e00f48908f3f1cda3ac4105811b046e240212ec4d509a2155a0e5c1cb10a242ec1c681e51eee12241ea825c83970e2c1c8835b209a3b5c2aa419d801a007cb1f8f11072102ce426900101660a7439686190cda18ec3e086750d3606240c5817f030a3ac47eb8f051dbe04747dc81bf1ece097c15c819d0ebe00fc79f41bf8d36072c22e82ce833b02cc0b38fd71e0a0474064805104be0ae40df91110e1238343a0841f028606720dfcfd701160fc487f8f3f181a08f47bd820b037d0fc630c91c90dca0fc403f484d909a1cb2b30d2090715213600386190cda18fc3e08675112249b431d961d0d360a741e08eff015e1b94230856903963d8c10896610aaa210c0b381891fa621347555661aba614241c588512c6b499c8b255d387d613bcae941cb8f3221440e58207002258d20e5c69b0d7a1b6410081cb0022459ab2fc61922b1597621b9404a4571894915516180ba016c8b0565b884a159ab2cc42f0956114aab1c6272ac5204e02b80591025558e28983832ac545d602b805b22e9595e28d92e2a2730254048805d00b244e2b2ac3c12ca70ef473256519e4e0792722c2110432391271ec231045a38f2b27c61f22dd1d4e02e805b0ea5593634886950b9d45c68b88612ac97046c7295649876e0a72788c09501224a1426a84d10aa1373e1088219042e3c4241fc83f1b9d214e3488852a5470254049805d00b64a8ab23c4650721581e35f85872c0d591621f8502a3c7189c8f15643804a008c15656118c4e169a995c57f2c2147b62898383265647b2b20c62923f958fe02d805d22c94bce314838925e558f612780bd00f958ee2c281e123d958e62a1914aa8cb51946e2562d877a0f041db8db92c5a36faaf6c3b3077257b2b19c9251286039c474562f87a2183aaf6d62f1b8151961d98dc0a827541c60885e318254ff60e4950aa59b299c60381d715f12b4ea098ad316d936a61f492cd0b3926a66d4869d0d3e26a45234da98d3a1a7c9fe49a983b22d52091c1232c661a6c49d869f1302039c47e844f094a519434d893b0d3a26a448981d90dc21b7c6d490832bd936a634e869f1b52363cb1bc03f03d258d60128390ac671a7cb1984c1125958ce34f84c12c655366ac094d8ac670bec4a65631835615cab17cdbd2c5b00fc513562b837a07e612a81f899d72fbc1808ceaaac3152c8c54a278d3a1a7c8954975944e03944f648f3925e23cc0738974930b1b8434480952ac2154245fc985117e268ab14c6c705c9589e3b784a2ac4b187cb11c5870c215886971956d1985587e28995aca9931acca64561d8c32586e31e866cac3342e44df866eac2f3d5474f82b91f4158560368250ac270f1c8d551958d3e4652b08c1c90bb1583e2439054ac1b09cc001560b85f624cab04d20124f5581634c85d9039a5812b03c6490b9d456e008915aac0b09cc16981feac0700d4041560184e60b1c00155ff8c5242eaafec649198557ee31485a887f342241fc93caabf324cc17d8952abef144c1c18468aa7354e401355f58c864ffaab6c41d2ad957ce32493caabe31b042a687008e230c5c35485eb1e961c4487b55ef883a10548d5558d8d7e19242e84f4b83ea563278dcf1b041a082c7954f1b9e36084c7a555eda2b20bca878ca4704fe2d6207dc69f01f541ae28f88548eb31a9c28e906a8de31ab487886f0833b1d640ce41378a0a144409b55eb8f92143426795e9807a11a2840d063085e4202af3c6a911193dc62c38f7083bb1d843b1875d0ef20772068c0cd01a213f2af2c51508dd33fe31d91aa987b33fc63f831718793afeab587009c430dcc2ca4de589aa1b5a6eecddd028a05046f24ddd9bba051c75f4dcf9c42373aaf1d1630cad387e70f81431c59388671781431c41389671b8dd3028638923abcd690ead3b160a381451d89) (ReplayFast.packedGroup 6 0x1dec82a84830b9a49321f7c4f72989040601d909a800b1d043b1800502010e6e01c835b07de0e3a1abc357076a0e6a1abc35707760efc7f156c39dd63ecab38c68d0d2a59c2b04c0f101de1f6a9b6c27304094cd61bc84bd2c1142b6265933521594ce6263940d0f9e1f443ec880926da42924dcc4e7078e26e219dc33b26714d2e9a586d2a3a710bc8e947a18f42405ab60c7b50c5a5afe3869664a9a715f4a6985db26d2577a1afc4d106be42d2b5ec523266d45163129194a1f317e435a83990afa07d42df50f5834e0d3a7a5c6b31e951e6610087990b0a16a23f8c64319851ce607f96bc88fb43e489644358c5e1fc2075c6b926b64c4c75782751bbd00ce21786a7097a1b4487a8807100a203c3d887bb0fa65964831847d086a15840198169023203ac05b873922895af618b82a70e155aee26a846aa5774aec3665255a4aa1b3a841c51121054a2e071928aac631444b1856b98982202aa64c57d29915ade28684d50ae13d9e28785749def17b40fa8f669d433bdc08e8ea083bb08240de8235015600c40ee56b58d8a127ab59c16d02d62062b58c21f09fd5abeb5680a30a923afab56c54722f55566aac83d901465aae2a28130ad5319248d586170c3e3cf2b53c0d50559348669084c5131d5a9630a860f04e2195a3f8c7f10cc15a8e31794b0aa1b12d4a8656478a2611a2742c4651d21375e01e96469acf3a146b38dd6a80b15fca0241b7817e06dab50d64323195a7e24f80cb22fd5a7601e846520c203dab4dc2df05c209cc7bd51ef84e6081a555c27f1f0d1036555870086bf10dc8f78469007a0e3c011835f06b2126424f8189021e10348645699839a4d12b4bc301122916be30d85ae965b0bec59656958a8610fc8f35693896244b2b48c31121d95a3e28a8164ad1b079c0f48625223d1fde2458f9c8de71fdc379568b85f62a42b44c2fb15192a065408a54999b333460f568798420bec66756858cd61b92b41c48b08fd5a06ab595f1239d49fe35f853d0ca61bf2555c34b069255b437f497d92fa49fc5554e91807a4dbc1c84e8580be359c74282351d2159fe02f822d1bf159f68c683a2a7a302349e8567b80420094a3491e3072149fe1b8927e92fb0ddc93f43e187c225f407180e7126d25f64be80e117c94ca699486d0acf318f4661514fa29e1c02b3bc161006a057ab3ac03b006e058ab39c62501f559c68c683a68f87158c3e184e6a4fb147c93e84e884cb02841358265109d59be2f285f115b559b629c81309073187441c5037a3ee17d481b566b804a089c13885d6acd3163c7ba5667a3aa16aab32c4250cc14b9e3ec877f25ce165ab31c51328313c5e30c88d1007e45e20dfd663042e06fc78c855d1e2d3c661088f18acc7598c7748f450aba3d02b31d66304163bb42ae8f6eacc7082c7b4562d97fa299457b8a1117fd589e31e86feabef1894aa4516d8c8245b2aefc3790b29173e1c280168b1316241cf85cea77f19e4229526b8c560942791c31f23052e0e011801301e52dce07180e513c9289651280e301ca27aa512ca2501c22f9a5a8cb8316e610945a8404380ba010c13a93be9c07017420a926a9bfb3c8c7018df3045637f2ae7c1b1017e0d22ad5ce9b02363962a62c1852989569e0c29030ab070bec4a5555b8d1e1a5c16f4181a68a184209ec181027954761488348a963176c2be95aaa8a718647a995cf0c1d37660218dd8a7d310dcafb53ab8c5a565a975c1c925d54a4618b82a701fe12e49485371860e48e29a9c4ab27554b0630f9625049618b4960531f8c3e4652940c51528a549c634286e4a4932c3c1838b94a4730bf45d551f78bea16728c5c1a102a20454aaf51818316155a7bac3d522f91bbe31586ee9e5709dc938494781ea384a11bc237128e0c4c18b89489e473c8c7ba82311e553c8e11a822d1e45444601c93eea207195c20b8614a1ff34ac72d50d787a2433e30e91aaa0b70fbc940505384760a626ecc1c11bb139161328e4490bf099442f4f7b839a0802248c111021e1214248951c9e37187c1284f1381b2036c2e6c5c50b9a1a622e4c5c30b913c4637b86090d313b9637e868d0c1d3b5e13591cf01460a7c20e92e285a30aac06b82d09d0f161c30585d09cdb06143804e4584760a6a1d5c41b07551d0e02182d70d32448c06b901f089107ee0fd8743260d37d606a953c9bb3448c91c41f783120442002c00503ed374e0be84289ba3374c1e08dd08e0f4c1c38392489bab473c338439b875e0e6a695cd2b12f3130426684c712f1373e47888f5097a23f2665c4372c4d31ee26284cb1a5130f65138b4385fa0c0c5d04b1b987a332c1878c6e933330f418983111859123624684830d3125a64b48b0716360c5c5a14969a9622c641878b2e928f08dc4cc8968846f08dc4a34c3b98760c5c63d4b87970e2dd425e8b5c9b730bec58e4d679ace08c41158dd89acf37541168e86985305cc4c149d19852359c4e880e51391359e07080e315e530a648e88e501ce2452098c50b0261289e180830705f62c6a4dcc51707e92506419890792920c0449348f98dc21a6c34f857509c1238e20d95830b9600941d5484d8a7a462a3e0c30114d11d7e01f83928e9b1a6c9b8471b94d60bec547463f8c7e1c6c6e28725876e36fa38dc74d0e4a18fc370869d0d3e18943368db92c5a0e2c39a871a8eb7))))) (q (q (q (ReplayFast.packedGroup 6 0x536600394d8aa87001caa151d5800e4752b10c0072c413afe0038ebe868f001c1a35581800e5602ab5c0072ad555c60039570a39f001c8e7556d800e55b29f7c00727dd51fe003947e9e1b001c7865527800e549aa78c00729e1478e00391e2a72b001c9ca52df800e4b7a936c00724d9490e0039242a12f001c84b472f800e1cba8dec0072379068e00381a2a373001c8dc5051800e414283dc00720f5028e00380a2804f001c013501f800e407aa51c58d294511f628e847cae8314dc8f357398a865ce2b9fd0550bb15cf629b8e98ae4b18f429b97212e4a44d434786c32b2a48bcadb573b85923602b9cd3cb0a16567cb9bc60322b15cd61b688368ae314142b8535d8bde4d72b99c67d2bbd4ab631591588cef0de499a86770cf24ab42ca527ba7e249eab98c4c526b9219e0ec85e110cd50861e38cfea50f22d431f8623250d416603c905902c60f1ca1055658b0e5592b97c5172b595cb62699190ae5718746f557298c5601e41275727817a058287ac007081a0c8cab7958121e9288600386bf25e249fc380827714414f3601093cca6bb4fc49ae52c3ac0e5634821965ca2f71a3c99384f322f53fde32793ca8c2f161c32486169fdb1afc7af4edb9fee3fb42728eda8107020c961803508dd575e28483d52bae13faad1c0072e0a568c01357258a0a14dc349868d09f6181cb9057238d32450e00391428ae314dc2b857218a6e1bf2b8fc619250d40fe28483d50c3a479c27f903f088e04d2b8ec64925e10b2e1658164a6cb0b1c0e44dd38686374a145c00700f25c5414582930a2e48a40b18c0f07a21bba946c0bf2519237e9b285fb11bd5c6e06581109beb37d40884ec79d8e4dd2a3dcefb2cca3af628d947a8eb312c43ac47459fbe1d147b782b91d790aee0fa85e705750c5630f861083e70a9c0f98315057947ee1d78efe9ddb1a748e64ee98a0e47ea0e5c1cb1dd2082c77652e189c60f727f0c62923293f6629992e09ebb3f847ae85b71fb15c66258847cae2f147477d571580f249aa290c62908110cf6290833cae2711943cb547d8afa51f2a94c8390d26479a9eec4ab20c540a60d3952893a7274c9ee8afa9ad710e48144ae595ca17b42fc8d6a95cb2b7c2ef8ae4ac9b209c38ec71d200152ce34a86910d2e1754a59964cae23183c30a827103a140661e39018a06f0dcc81b4c938842109c649570f8c920fe2b40d6831b0247ca967d0551ea511c628a8470a59b161410150f196ea1c4458745858b0a07042d44f83864e57c2703d6812ad6468a6f4c4bd15e52b4e56992cc828b37a40a281431c6137a66e881411bd1303e02c92ce97f7515c6078bfa963f1414286844895d302246e440ab8156381c05c8dfe815702ac0568f8295bb43c4599482185f62c7a0cfc19f0bea20843008adc833f20a40cf8ae8ae1b08ac6f7570b87220e343138eae89e713cc20a9326955717f455557098bd65c22a9cd01f08dd5276a4e9538ae13331c17d8c18ae0f1a64b82c447088a009ab81cfcb0cba3e12b80c6ff0ab15bfe25584bd15855bf62c096d52d494efe3d893beadf755344ed53b3806e07a2507d3b30602283a4f6c2ff05f627b2b7cc4df26015bde23280f4adeb187c2c782230c213cde02d8f36981f303c2948beea81350246ae504b83ee0b9251dca3b138a17744e04a3b8bc217dc51d4e299c52412a4e5c309060e272ab79c1d703b22c0ab78c7571f915bbe7e7959d1ea95bb651288fb01ce24e271ece3d1ba15bae37f956d0e0104f60ae930b02794ede1bc93b72bbd5ba634886950ba141961fd80ed07e91e7625490650f3a0f12b73c5df0afa3882b72c6c30a6e1c02b71c3d5219d5b861929576a6c74d8c26484c317c14d8e49984bb1259036e09d813926c6036c011809f074a128ab6fc18502714d662f89358adbb1b041ac924b07495b6e21286689d8b12f48464deb8c9246aa6f1cec51bd605046f156d9878e4782b6bc6a50bd61b3aaa2c41707b930a60be914e9453015c124417382e630a451480e117d5037608580dc9c53551471456d58c9a46aab69cb8913e2039c61356cdada65b3449356d381c2038c5d25215886e48524c0c0bb035d25d64c0897501c603845f44981930223f4073893aad9f5b3c5d656d18c5e5992741ce3702363a0a7d1cf9b1f0219747d1449f858a127a507c309141d5b3e17c8bc0ad9b5b344fe80e511d55b3607380e1129925964cf8965032a23eab65c48b234e4842420c5432c72210436091a70c924b82b64c63d2c71487e90f82fb06122822925c54b24955b1e34a86910ba20b4c37f56c597e20bec65456a9ad525aee5d382ff13c15aa618482fb13fd325617d8c949bcf17ec6f34d0b884e108c685565d8b0e5aa223dc4a908f54f8635693e0a9571a7cb2e53478c324d1aa2fc69328bd05c604e94aa800305c400056718a1a5aeaaf5c6872ce1513611e944c8b131b142c44c3d845230f2a74c51329d156362c3958cab93071cae455bb852256ea4c2c091130956c636295b0ab2b1864aca554b8c4a552a97dc50f25f5474628391d0a2f3186c8bc55618d82558267fc61919fd54de21b95eaaa1b1864a9b4acf8be22b3aa2fc44528bd41d63569074a9570c84a5553958a2a4e5268fd50d1a3d50461549410a73717d49cd54c586b20d8c237524da0aa0fea798c60f0c2a106c798509b8826) (ReplayFast.packedGroup 6 0x35caad82f32efe0e8c39655ffa7a600fc8bc40c3818657fc17c8a5b0bfa2ec2affca5d0bfa2f12061c301018555368c2921f2a9a17f452e5449806e00ec0b24aa18c8e2a84b7f4cfd8afe4c4c1ac942895434f4c2bf95fb2f3529b6a248a6c90bf021442f961d2dfd217e42f808527a657d4a254a9f86022a7c2fe85eb19f91276221849c90bf217cb7f8647ac3a0212192c3250c8e094a42fc0850d864f4c34e88910afe34dc55084372822217c149c3810525217e2bf94770b4e57fc42f57a387065842550c5fb2f46224404293d32bea0c04bd28aa12efe0c7c97195f12aee150c79195cb2c825e9ea6c85189543180455057a5a7a61a742bf8d3711220e1c1bf8027154a5e6abd1d3d30afe169c314979aab970c1cae540858c020212bd0c30716b14d8636888070f621dfc9b082b2957744243cb85aa95732ae42f18abaaf3f0bec5424085810a17ecb844a6d94d6178c5364a9f953e2a82bcec09d01160a6a54fc5e3153d1c6e2f1871aae135a2c5364a8f951e080224cd7092f3a178c24c57098bfa5c22bceca6d0612270ab7fc6010bf617a45714ab1adfe2ac2a75d6450bfa487a8fec3590e59217e34e88910b4e1b8ca7542938afe0e246944085810a4f4c14986210a1a47f2149d3d3010a1884bcd8aa52f3a57dc33a82932f3e078c42f97a120c24fbc8b257a1a2f24f4abcfc85127a55e7634e9176af371804b2255b18d3a160469b4181a5060602a81c18f26152a6e54d830114cd48ee5c0830718393c2602596449c372eec17c8ba6951f099c12549c198ee2eea24ec6c909391d0e0ca91dc8b13117434c4085a7a6021436580150c0217a424cca8f05fe270207ec69501fa16a21d8c52324750b5e13382ce810b4f4c31088910d8e39a4a39857f007e0b5c2c482d70d964f4c3108e6928e60214a2184df007e1b1c1c691f106b24c4c91a82c30761021616b86cb27a602147349473007e15fc36380150d3a22441c1837f09ae0224a148f0d03fa5c1c2a792350e8606cc70d8f090c02059a16bc6cb27a639a4a39803f0afe188434e889105ae02147349473007e22441bf8f0d0afe1b1c34e8891246a34dc6ec84932a0502167349473007e15fc36386211122021424c8589aaba50a40fe8d28893312647349473007e1b1c310838d23e20d64989923505a60b0ca8e80fc893339a4a39803f0afe1b1c1bf942903fa57dc0f240859cd251cc01f857f0c421a74448808505af0b5caae84372a850b5e363869d071a47c427095b10b120e7c16b8498810b22447349473007e0dfc786869d0afe1b1c31092351a6e376424982e1010a58a2ba6c6c3064e5d32bccc2f906022eb2bcbc30127f15e5626584b11315266e4cd84bd12f55e4e28286e4af231cbc33a4a3b9476274a9e9d3d3273528ee36585dd0bee28ec1848a6aa81350246a653fb8bee17ac9fd8c10ad5710fcb55578f946e2df40308d14ac8b5e3417d83071481469e9c191a72c895e3652d82fd14795e2ea058a64af13022c0478554a95f022ca5753d3956a4f4abc3c2ff06162902bc2c69f08721a62694c69f203e550a55ac6190c7619b23c8c7911a512ac655884b115695e0e19280a29c37413c70d88beaf031b7c33a45578aae061428056b593fe14a4500557f823a3a6aa9bc5d30ba21064abf53b384964ecc12652158c7e30322e2c6930b8a128a874c6230cd9170ea9b921485af172c2e196b5021a0b5c94e90e8abd357a423550698d46147c834553baa6e133c90ac38f2429124e34984932a7553ae080846e9a8b351449684b917b9351625584c5125d348669084ab0972260a4c7d4eb1a8a132c4c754eb896253aa65dc2fb19755dfe971841d19855df62918032a7a71b2c0cf45338a664f4abbdcc17198b0bec662577985f64dcc65945358a6a3a62bbbc1fd2a755dd632a865301455dce182830917815dc6786949c8e27148c2588712aedf3c3434c53f58dde4fd441b54ef888253bab81d7031f814a2e1778fc88913131494543f187e21222bb6c6230ce95dae2679214a44b436c8f4922503163a62908c5152ed5126e2859211087e126c9c1576b8d3e4832bb4c4a521054c76a7d931c89430f6c307449b89c23e3c250849b073e1deabb3c0790a2e0582385c0ff0e15416628b90588e4f192c32680a28827192c393841323555cfeb9f91aa88fb12c423e576589be4812b03c6e304a1175e32485d70746581abb1c17b02295d867dc8fc5075a3ebabafc08f013e06babaec03924595d6e2a580a2aeb3069c0d08341298e55dc051575786865baabaac0c12ad55d4e1a09316aea3220cab5574faa9e40c4ba6c53f0e010b2e1658162a88f1c04a2386feab270d34ac9834ea9f311bca7c8470ae970c84a93574985de436aba3c69f2a2d5d1640e838eae570f54b955743ac8659f2a9cc53f261a559c8e754f58a8e1c0a986c2952619381eab08e06a61b41ec8e794f48e1f4c343879692800f001ca9c4f37800e3cda607c007181d55be003956eae0f001cb835705800e5c12a4ec007293904060038100add7001cb754f31800e3cc2b04c0072c1155660039558ad5f001cb57440d800e1032b33c0072ccd380e0038e02acf7001cb3d47db800e1f6aa77c00729dd41f6003907ca2db001c8b64e07800e381a888c0072221568600395a09daf001c76b4f2b800e3caa6eac0071ba9)) (q (ReplayFast.packedGroup 6 0x9a70bc11b1c2e38ba7c4c3b907663e22717ce2d075e38ba70bc121023a38541d78e16a01f161ca5543bb9fde0eec1df8ff295af0fd43bd9648955b008c1c84aa9955210842138aac95532b5c489c423155124368078913098e2432807c4cd09922b627f7cfef07720ef48074fb58c7633fc9758f709d5718ecab2499f9d6e0ee47544971a1963ed24b6c971133e108c4b64ea59d563a92870c26905353eee01f838e9eaf591cab1901e92e310842138970931b510c4c64f4d9e9a16d42db8fba9e9b3d342d98f569f6b43847da57dfa2061842138c271044d3fd6308861300ba450a7f7cff507823fbabeed0fb247e0d32becc03d07215b0e046809d036159361d18356ac935924b264eab87720ebc7554fb3883246d27d4cfa907820ee47d74d439f665f622ccd6c31dd616624c6cd43099212bc4c64d43934212dc6a150cb876a432abedc62723315f667e283b31f715f5e905926927955f566c0847f0e015f4e3e587ae9a33108468c50df8142437abe8c14b07d152e61bb94b926315f3e17b82e09f533f141de8fa89d7b4d6475e9310af9b108cbe6479d8bca108c1b8879caf9b0dc41cc879caf97475478690c8af6b0e240788ee8a7b34f643674c8d991214746464cdd8d865c8266bccd706f23372badc2750dfd5cce3ec87b10b2a58ee33e845685635ccc15850c7884a5994b2d8efb0cd256f412c816d218d47b6255927a800f47b41c1963b03c6001ab76c4c124f55856846910b20b3037c82c517580b6015c1274f9385f631ca63ccc791779288e3148f928e5f45d43979615014528761848a1d0732288ab6ed7b517ba12c45f049b98a3a26e247ac4c711e943462638932942743445098b8a98472e2c17d8c22ad2f06444b1567f86065a5a48cc919060e24a2946d715251a5ca2476c1671de920c64768830acf70c144d955ff81e203bc8ea55c183ea2f0a9e4c20d1f014e6e41b93ef0ddd4e661838922a4674f2401681d715dd33d62138b4895735bb4512897e945f1b1421b84cf2bfd15362a6975a942b045491995b52b81258e50a8199145d23de47b939912c633d21b2cab906c9171634685c48cef12f433b4ae5a7362b92aa3d6dd2a014ce62fa9338a4970074aa351e38b06478a55cc6c12495160e2c18ab8a9d310eca74415782ae118c07a509b86c2426a0eec25503b9462e0ab918a86bf1aec1af5559887e55623ccc2670f3157b613c967eaa8f0044b3d5273878257b27bbc61b1eed2c1e30f9546945b0be44934a13860e2c1a47bca1311ee066451649e5860a49cc4f2495f898213344af4961899a2582be4c6270b5112e6260894d09723262be3d05507e95f160448fc8872700f41c9496b86ee0dcc4b557c3898213344c157c186ee0dcc6434961896a2582bdfc11b1d7530a66148700af2f2f9c17d8ca2a8ab59142fe969ea7f30bf41838bb09487290ca2a454ba346152cab5482190422bcc17e8ba490430c1c4104b3daf2e2cf49fc57bd998e177466057bb8c5a535a676cbf1060233b266fccdf17c541661b69058a5fb4bf46408bc4a5fb0be497e579999ea0c046034d1daf3231f417d8bc09313262468e4c4f80be0fa2150c241054105ee08a8d8102f60d2a2bbc53b23060d042bb4aed95da5eec4e44c4d94ce12f45304b1b989a2c6c6274c4d897a12c462657bb85fa2762bdcc30913754f0e18493c2af6f039cb2c57b5897a12ac5f757b38d96489abd8c1930acd5dce5cb830913e95ba660584bd17cd4f3ebb993cf1425502634b869100065ba29c7d38f2811061e0c481870e015ebe60384bd17c54e169c28bc2af0f0bec1808c7eaa470bec1808c7c98ab32cc28e8ca8963712ac62a499993322c6aa59c68b296553c6a918550a78b5584703808b034e53c23c8d3c50f212e663548b98aa731beca9c4c598d4a31629ebc30705fa2eb26b1c2ff165134d669a84bd1ac5488e9eb8be493635e1c4d88307136531ee4d9830b1479266e63d899a9d033a049114b05960a0bf417d8aea960b2c141838b88af5b336c1878c96a2ff008c220917eaaa3217c5d682fd15f541f6046808b011e069c199907c944f289c61e955115dd287e2628a1e95db0c2c17f8aecaf5726c41848a3c98b31a9c3548c58af5318ac8cc57a585de47a2b4fd5cb2d3d5e6e5cd82fb185d5a2e2bf97a2a89717ec300968b28955a7e57f82fd17613ece1e083b71f6557fe3e485c3073e5a7a58acb1505fa30baab3c81d071955368c1853b25f655aaa75d10b180133463658cd0a7a706848e4485f85f60c1c59340c3949e0c1c5344085a7a60214361885f0186186cb0e94eb2dfd50e604e9438a9d715fc448955d0b4e50a40fe82928b131a742d18588a09714f40514ab986fe5842550d59722ca193c1ee4a8fa5062a3a54fc07107f5035e54f8a6c8187021406b831f0185191e55c85eb1a65035e32396ff1542191c42f80850d864f4c34e88910afe035c93f96e12e9a1c0429b80a3209653acaad95272a99556eac09566a9d746ec85d84492a85412e04286c301ae1c0429b974d27a615fc5508647001e078c01f85a720621b8cb3a94ea81af4f4c550885f010a1b2caff80d72096030e32380c2a09715fc448904b0b4e1b0c206869d05c60b0c67e504b8d8618a438091bb2176079478681fd2095035e26d857f0d861a74448961119fa0dfc0fe9543004e) (q (ReplayFast.packedGroup 6 0x27524e7c4c728191e6e428879b139e2b845738a7127ca43124e7c8510f361b2c1778b27139e5bcc79a49cf982e2df44d58a372f1e03840ea8e3f2c0637ba3cdc44f139e156c36582ef136204fc0d5908323d23bd425284cf26da360479a96b31eaa5efc3cd49cf8d9621441778b2716da43dc4038d6306e6273a5b6c8510d960bbc4e98b27a3d22c469b6841e95db2c443888b26889f214422793fb01861774c24444f9e02518c4288aed24b62db42278ad31bd212f46268307148d113e2ce921d244634d487b8807060e4b9c2278b569bd32b4c0eb81d91bd12bb65769644b0a70bbc1a44aed90a22bb44df98470d960bbcc29585785de47f2576cf010d960bbc2708aecb0ab28dc1848c169e03611c42886cb05de3c0486d89bf15ca2144c29cfaf083e25f2780c6cb10a2611c1778f00b0a308141398348b09f365c1058d9cb09b09dc1a6584b93a20c2c29757f3ac864c12bd7c05900ba13fa780c0f515ca3cd472e8faf113227440eb897c96db5ebc18397f316d9358e3ec8f010b3a14bc1858d62b09329441838a6ab08f21441c547fd89821ff2c00c69d0afe4bcc1c0984330020a4ac22c2fb09714a1634e92850872483ca088292b0874a1421c9542ad37042cb4d584185f660fe17c8bb6b07b4adca5b95918c5a5642b65d63f0b5e56c4c1c4fd985f632b2299c6c90a0a3f64b658532a16f028485b55ff8d2657fcaf2583b863e4b8c2b6834cb0730e241c097cab06f145400780f1059560d628a834502c205940779030b0670c1c48b43539c5e009c34b839f09450b6e1a981f705b560c62a192e29fb314147ec582f863e330cbbf974d2ab645f2c16c31f0d861032c15cc9b01ca2542b55c42720d15566b558fc70a161504aac95810442092ac14c2fb16452dae5ac910b16d5609e30d952aa92f109ca4b54eba9d62f9ac12caf105fa2e8ac11caf705fa2ea291cd23915f11f96406870d100e1ea43f258218c523abac0fc2fb140d60769b988eab0370bec6435819898a605e49382ff11cd27c618482fb13e160564eb82ff1711604e4d9981185fe296ac07c2fb136d26f618489bcb01b18f4acb4b95898e2e52799d57326192bb679982131f09272e4e58aecb0171a7430d9216a7cf2f9c8468c00a7874f0c9f35809b0120c2418388e4b013245418588e6b00f131c5e849cfb00e277418389ceb00f0c2c1848af0b00b0c9c7a9580387aa20e428496a5083a027cb58580184465bd48b2864b07b91f963f296652fff0f1c3168f5296ff1c445bf57fd8982442abfdc4c524f55fe628f90ac9d57186475557f79f6a067abfac711161104b620f812c9e33085c78c41098d86042295dc6a725755fce25e8b54aeab161c324950aae7f5c742798616864f58fc8be4109864e04241724aaf8d860b94890870094ab1dec3b78612922345f43814061938a2abc0308a54921324442128908ae2f161cb9f5577ab1a35a211cc27b047151beb3a946ea2fb194432780a295232a445428a8d151645f454154a78f9e1fcca3d42a1806e0a82397c6250e5d2c965928b1d2e2e2c82427c53d0d1a1be4877944d245a004c4274dcf864255da50fcdcf0996287a94bc6a9054e4a5a61dc6bf0c3e192461d8deaa59b1afc30f86491bd65c7437f84150646154261dcc3b0dc91ffe21987fe95b3186c9664ab195622b6456384a715793de613d9254825b3de472e8e9f1eaa04b47d04135864604d2838d755069905c60b892649f131924b12971d294e08848384d3d9f1234f2bf8c43f273d0ff698283fcafdf03fc75457c5882e1bf250dc4270846286abdec6150c1e194493242df8d860b7c0fb8700aeb72a841ad9164a3df13548234e1f89c20e941ab4ddd9bba387c6e84207840e47bcbad50718a7e0ca250bc17d0e011c161139071013a028432897010e0918163028a16ae831844309858d07b939b609c81831cd904c62a48130991b323464543d787ae575e327860e9c2304747084e3b9c7a38ea38bd1230e2d4f6e37a95af0c1d47ee26d97c49feb45b430844a19fea016c8a184a1004d30ee27786fc94631074b52482f905e5ef250bd5cd0dfd268629b97412bae4f6a187c61d20650676187819d1875259e4d08967033228c24b3c9671342285a724ce49077247eabf6c51b0c5a54a2b36d66d01455fae2c392411e7a1742bf4c77b0eda183a56bc50f0c3a2b5abf3c43d02755f9605082069acf046c6b357e38a2e44ca0cac19511f95b562899132acd749a4336563d8b0e5b549328614986b30d418b831318e530d6612831118693bc67788eee9eb31d4481d4cfb8b6a16cc7ac4c6b8b1a59acbf0430f997a33ec1878c6aaa1b023404786569a0358f41254cf999f23404697517d8bde19da689c61d22fa09c43074d0186e20ddc6894cf986e60ddc68049a18326064467c4195934206544b34ef1875e3bc2a6dc6192a1a183a886c6c10c9e536a6aad10d1aa910d63558434a5474a8ca4e57e187a645f22a0c3d90a815efe77a811d1d3d592e20a86fc9a1314746845647a8c61b3a782cf05077547f60cf91fca9df1db439652ebac963a525a2c37306ee2d122e1c4cf2ed60d642e151fd89c234ac7e450cb871659227f7c39f29653c168fe83909d4b5efc73a4e839e0e0ecc7824e1d9d06048408e8e1c87770eec1e18fee9c2f385c7524f1d891a1752717cf1d29de) (ReplayFast.packedGroup 6 0x2bcc312899b052243dc402902b0d96368c6dc8de916ee3c0617d8c8a9bd343dc402902b100e0ac417d8b77193536e6add82210c4a3f1c78f829126425564343808909b64d1c6d780a305de0c749e94da3889e0f9c5758af3133654bc6b1d0f7100e0ac4a9f499b95d648442278aeb0c4a0f9c5798f1f052243dc402902b10a21b2c4cd8cbb16ee5a246b182fb1965358eaac932109b6368c1098d9495d72bac1f3885114ae43dc40787d3101a1e7c40387a90fb20c2417d91af078a27ea604cbef23360ac63ec82b097df0bec5f0c30913f52bae1f3844f15d62f8423886a32b06606c26280e505f64d840ec8a8297c32bac22783e708e2466cb988bd1861247aa575c3e710a2295e17d830914090f9e52b83e710a2305c5ed8a710bee113c30f919517d60de449e84c52695295e1f38a2f93de0bfc5da43e7945e113c42886cb07ce17742fb9227112f471c31d8a6a87cf295c2278a2f15d60f9c98f8bd1112e187c09f90f7100e1f1419a8bcb17465df45e69559179e4a3c28f82f51fa10f9e227861f14ae36e45178aeb232a0f9a592d28300950f9e87b880d0e1a1a8c59283e704f25b6c6b143e7a1ee201c3ec880d0e1a2c94604861f0f621ea4351824b04a2017c1f383c717c218b4b328d6297c32fbc8d5928287cf470c1f3837917c130262be942b2bbe10945f04bef964a2fbc33b91c32c262f925f7cbe118124d4c2c3950b17dd295e6dc844f145e2bac6f4847114ad37a62278a2f15d621ac28881ab1b721a8c52f8bd70c3e544c6f486871c7e09e492a862d0c5e18447808bd494af21ac28881ab0d46187ca8986871bd2295c84184a524f6298471f827924aa18b4317861117ca3c0674c823d2bde05840c295809c7f436c87782c7309d37a6a8986870c3e43dc406870d0d965d241448de90c225f7c31692c1065a2e6c18b8bb09bd314440d5823d02c243acbd24db9889e28bc5758af31e3e0a44312813f21ee20148158335228a36e45e58bd12efa2f34aac8b77179d36e62278a2f15d6451457990f7101e1f4c406879f100e1ea43ec86a3078a358e5f097fb126534d6177834e95e70a44877830d29f63f42575caeb15e6291c30f90f7101a1c3440387a9243e46bc21296652db650ac316827904a2017c8e183c723562de65d78b2785fe27a2579caf315d659cc148861f21ee201481591af164e278c5bbd3c720d52c9e17f8ba90a3e42b44934af395d62bca592cc0b0cee2f9a579ca47232619dc8d74aeb88e2291c3519193303249ea52bcbe72ff624e2523c9dd05fe2e8a522d1ab1477017c1e391c288e31a7c2384a2f90a21e6e5348049126911c630f9216889f3a04522844f0f3628bcb2289cb1476021418390f7101e1f4c40387d905f60764973859d01be0db477495e508e210dc252921116462c945954a3b860e36e42868085060e1a7c87b88070fb21a8c51d89012dce0dcc85284cd14a215ec363920d148e294a51dd0f7100e1f640ec8db6945f1e6c34f844f010a43dc40387d90d46291451789cb0a2a28ec52f92b9241a2f5c13d83b91add28ee51d9644948f108c46f97bb1bcd28ee0428b26878b5b9c1e24a2f947a012448a479b889e021487b8807148a21445178307148e021418390f7100e1f643cd4a2f810a43dc40387d90d46295c51d8aeb14be28bc5304aeb810a43dc40382fd0fb24ae45d28379304928ee52b808521ee201c51d8aea94af02143518af115e649ec2628914948b2144aa849b18c5e4ada227c851089e26c436585872fed27262fa8a4f0bfa2de24d8c9b1089e16c442895511392295c87b8807101a203c3d4879f0fa629141838a5f078a299a522d0f7101e1f4c406879f100e1ea42d88a4d078a29124e4c8512aa22724b798b771a230c1c17e8bb496ef2c645a98b6d8d522d163678afb900e0dccabc49c990a226c44e4869f15f60c1c5a28bd10616277428a9807292e48345eb4b45aaa22c9e87b88070fb253da57dcafb1b722bc257dc851089e26c4aa890f7100e203c3e9880d0f3e1ea42d88afb078b131ca06842106e6147c29183e3079a0f1257dd0f7100e1f645698db6939326c442889c914ae43dc0618807148e0c1c52f8a670cee29824e4c9b110a22724a6a8afb29c653f433b8d1095f72dd45a9867716b928ee0eb8a3a95f309ecb6d4aed81ca4b9a517d33506f22b4c2ce49b1945e295c36582ef15da26c2575d0f7100e26c40618a47060e298452f976927e1291e3ec8a45147a291c158c379056128be4288a2f0d965354b798aea94771f641838a3b0b3928be22789c90d9628bc1778aeda10647a42528aec945f28bc42886cb13a6075c575c2ef1e6928be42886cb15d628bc48f82ef23d22bb6186931c95d70124c0449c990a243dc40387d913924f5c18392b9147753dc51bc3771795272687b88071392427a4eac3790b3927263ec89c909824b5a4e4caf30f3707645a2859c889f2144365844f0f361d5c30c919514751e6eb22885116da1e6c22790f7101a1f9c34f88510d960bbc57689c9146e27540eb8f34946f076479a49d595fa2baca64862f241a2bfa4e4d0f7100e1f6428a8507301228dc4ea90f7100e1f644e4962d2ff22be2576c69f164e2bec1838aed16ed2bee603893515f62f4ca50920d18252db6a6a96f3218a48ea593c51513a528de1838a1127bd27560ec8309218a)))) (q (q (ReplayFast.packedGroup 6 0x2a461bc845694af161caa14a458412495251dc05f2225262e30c809d04de3fd24bdc51b2e3925be5e8981692131304a8848a992de0dc44bd4533a33e1dec299485da1ca48e2427c3831ead1276011849c863b186c18e400585720012084c2ab02110f5e2c683d690831a7cb6a47eb8b1a5f82302c507108110361348dd287275ebcad1431d81425bf216bc6ad2d7902de09f96cc800b097c002405f863a02dcafe805e827b136c574405f863a02dc661860504d65dfc428844f00be1b2c09e861f05ae58840d091bd00b6093a16bc61f232a0a3c661826b063e5dfc97182b5027e0cd440a94d90a9a60bc0c2818909b6022475d8ee31e160324866413d863a02dcbbf860510ba330c365885104d60c7c227805f25c61b0c14d92892f3a069c05e840d0fd64e2409e9835072504f60b2815d027a1b84aab821d05ae0b921c9d36f0726387a3f5c31d016e1b0c18f8851089e017c42e860525121034661826b053602f40d392e30d9660c428596e526160584099821d0fd61a7c16b96450d96137ca2195548fd7136c3cb83ba8c0b0c74428844f00be02dc18f943519860d340d088a8816f0c74302884f0fd602dc1478323115322448be47eb90a20c74227805f0c0a3c9c42780b706461fac522917c8fd70c8445440b7863a213c1918605131602dc978861f2c9e57bcac040b7863a2144227805f0c0a213c484898b24c60cfc191813f26da224479a8f551dea02dcac047319476058205bc4011f9e098411486e70c3e1cc420a84190c263f14ace823d016e18e470587eb00624cca398c4011f9e09843738fcd1dca05b4821959d1f8a22ac31c80b70e61262e428831d089e017c302898b109d29160d38fc700da1b8c9508a3b82ca0334aa7498b8d963c9c30f8fc704a255ac51d84150c1e1a1c4c54a3b8c3e1b2c37e86851317449c69a4909863a213c190860510a2113c02f88a98a16187c7e386e5253e1a14b5748838d1e54d2427c6050d960c74428844f00be614c147884f112245f40d09250909f187c8ca86ff0d0a1a34990860f2086432a37cc2ef08191816428831d089e017c302885d0d96192444186cb0ca2614c14d81a724a11816302885d10a20c74227805f0d961be417792c3109d220e177884f9622591237cd8530dfe468c381979d28821a142a89389109e542230bc4db1b5d181618e963910a2113c02f850b10ba1b2cb9e88a90642220c1778d8113161be4b5781a7069e02f40b0821d07de18145888f351f8a5efc4848ad28c0b37ac30b86df0c09262e454831d2c72360436582ef10a2113c02f885d2e7a142cb8e86fd26da1a3c79a8f551f9e3a7c7e684fb15a656fc7dc959d08ee341c6a58ac5131652845b048a98d960c74428844f2c72614c37f87030d7e26fc177847f2c2e2c1242ed61d0639113e36580852c3a1d5cabb86bf0c92161c0e486ff2e7e184436f960c80bf0c7402f844f10ba0f9c971851b14ce26cc856890290bb2144227831d00be272c79188a907ce2912227c31d00be330c51d844f03b20bec86283090c92281a227c31d089e017c661885d0c5a295c8d78a910da6132cc0b4a91901a5afc5234a57a5c6146c60589eb215a24e242eca3b063a017cbbf831f13965d347918a4503b20bec8628309140e21746e78a90948b291435396ba948b5aec52391ed08e2464a51dc31d00be272c42888a994ae4b8c28d88a913ce24d4856982f180d017e33d805f13e20c744e5844f15d628ec02f81d90d521b3c8629039100e20342bd877f181255e438682fb26ea0db4184921f01be281c774864925824ff4966405f863a272c2278aeb197a2914b7a923f00be5174baa8b9880bf187c3678807101a1ea4523870d235e487cb6d82790496094402f91c32c262c9265ec61f197a1a847af8b98997b1b3c406870d148e46bc90f96652db618b413c86ff04961afc5924cbb897a51ea575caeb0cf52bce29d971c95d7272c51d8aeb15e61b3c403847118112bce35489f095db0bfc4eb4aeb863a28ec57689cb08e229148c18aea95db0c744e58a3b103611c4575d45d0d9e201c3d891932d764d4c5234a91aab6028a522c3230c92193c44890b92b02012a51dc8510f9b295c8a9467b87ce604a29ac2ff1365113e18e863d238e272a1f3c309301d0c76227831d07ce17bc2fb95f72e110f9e428844f063a0f9cafb96890bfa445a18ec5350f9a0f9c18e844f14764c7ca8c82fb197a19dc653431d8f9a14d41f3844f0d9611c451d9513063a5a1c17d8c97152a329c0ec935d024619ea18ed5130d0e06ac14895bb23925d249a38221063a1cba51dc53507ce266e18482fb14191f3629a83e710a2331229ac44f15d64c7c227853513360f9c4288a450f9a606c17d8aed15211f36428861f21ee203438688070f521a8c1588d6305f65e5c54896652db61f3431682790af6094451d860e948b113c29a899b07ce214465d8a4505f6323a522c61f21ee203438688070f52445cb3296db0c5a18bc13c82fb197e29141284535889e11c41f3853515d6113c579981b15da0bec5414aeda1ee201c17d81d915da252a579d513035643dc40382b105f62a144a681d925ce04846c2453595d60f9c22788510c3e544c7e3868915e60a2429a82fb0d46327cbbc89548a6b21ac29a966c95e7544c36597491c7e5a224cdcaeb089e451422783e715d6) (ReplayFast.packedGroup 6 0x3d5e317906c830307040c04f0b8b4e16a401f949c9e0b08049e68f7a86ff0dfc1c38f0c95274fbc1fd49c5938a0bfc5494ee58c3245b43364e4d8c925592038c07101812a5e1bb8a969c7b5e2ca0581d715ed374e6e88e3d046a3932480cdd31202076448a4ee39706531216fc02105520b7a71fcb8329d138a6bbf855125c5387e2c39711208655921e8c61d011e0f448324a0b89aa42823d0c3730f425b9a4f6c9ed17660c245054b2d965a2c0417e8bb2965b0c1c5964de989761aac1cc8523210135962c38c6b285134662c68e289a1f343c68c8d649bab479c41c8f752b7252bc0c28f36946318748f383d51461374e0ed94ce9b7313348684db1863e5b92689c3d51a2536b667f90551d55368e2c89232849b088c1c940dd8886037202bc05b00ae09326b1c62b1f065584bc84c0980e660da5b5c1a52b49093e02c805b00ae4a841274add86ee0dcc6694aab8d165422514c6972939281e02d8a2886fb30241be844f0b22281c03c861d2e2a01d4b464a078c7e22d24f1c5871f690df6015844f0b22358c1be8d070c3a20dc37783d3232e4fca1bec9e306f901d628b807525f10df6503837c9393489c18389c8940f543c183890886fb113c015837d1a0e164442093f486fb358c01586cb05e2281c55586cb05e2133c6a18fa920aa0df4a809427219d281e365802b05e2281c555c5f51f91281e365802b05e2358c2fa84dd24061b4c40387b105323e1c2c881e7140e3cd455585dd294a2b72503c5f50da6201c3d88b6b140e0ddcbd04b6b8da6201c3d88b6b060e53aa518ca310c1d36061e980269ac700ac30e844f0d961644176919523f9341e03c861d0a2e4a34b949715245205841108223019a0a7c952930307fd2cdebc3938495570a64a058b3714ca2aac6004c098056289a1c9c50b25920e4a603c43f112d2e56869834a953f1a7cbf149e38d3e5f8c227498ba03e5c8a00bc3f702aa005a137ce032f8900ae0158841153d00ae2278a9f0d9616445ca826f005618ac8398517253e185c0d081a71316278cab546178a2e18ac839904100f248a40b080cd1812553c41c86fb23cd00ae1378b95089e2a7c28b8591005606840d392ab0c2e49c4bab8dd5180d185e2c88a9f172a188c603455f8832106c381402b8d9634d42c881e704de33945ca844f153e145c365833f1a0e1b946c38d8f15a6157c0379079215600ac06687968abf145c372833f06425d4414d95611b5a157c30b4d0799ca0cfc5ca8a9f0d96164431191fc981349c43808185206213dc1fd433389c23c12137c44f153e145c137833318120d0c9629715116a43ac0e19675235930261378b950d9616444c5c2ef2a3a47f2080ccbd02010cce2278a9f04de1b2c5ca8c0900f2145c0b08291239243ac962426f8d962e54604844f153e187483991610d9641f4199826f30a60a344c58e032ada183a4c5c44f153e1b2c30e9073066609bc9284333889e2a7c30e907322c241f42c88b9503ce145c9068d0713160ccc0d091151b62361c6c78ad30aba36b2683ca9f089e1874839916120fa1b2cc298ce5034245b4b17907a99cb1b2c9284b95889e2a7c28b81ab172a339422786cb1d3214dc29e853f271201bcba897a499cb01e40b08e99030a44040d5851700f2058431584f7209933161778db284df062c199826f04ee49025cac44f0d960bbc9124a9f889e16444f8931f153e16444f8805f089e1b2c5ca919504865d2265ec025269130262c89856953f2a7c2c88c078d96615a5cac6cb089e017c2c889f10356144417780410482436a5a2d15b2b8e444257dc80f0fa6203438688070f5247148634a9f8b2257dc4f8c1e700bd278e30e917d2c5d206685e97ed1031266e7eb85b91eb51ffe03b8390889f444c2fa844e8913266c517444f93c6272c244844f0d5227c2227ca9f089e1b3c40387b10ffe0c2417d8b448fff201c3ec87ff06da16740ec83e6953f2bec4cd49a18c5614241ea88bd0d121a1c27d91b71072061454f916c891312248d79193097a0ddc9a547ff8c5614241ea88bd21ba4a7c342868700e2185411096ae8913113c7fe8afb145e2e544d089f123261aa436788072d7610bcc0b848901fe27643ff9297061a3fb25cad10d2a99278e420844e8fff27644eb89e313d2278415387fe97130c1c58c4b6d85f62822592d06b2b224b1a57dc44f0c3a466457d8b24968b28042ee89fc964b43dc4038b2505f6464c48492d6964b1a8c5928309016e464cc0b90b317512c9635189d9140260744fe49f193e26052588c9eb18022f9c60584bd02833b140a0928e95f722f43448aeb8d0e225a0a0c141240d281e60085dd17cd271e21c88979072479c2fbc62d19c9113e2c8844e8bbb0ddcbfe444f8bba113c5f745dd948e113e2278301225e113e2278309138e17dc52e89c70bee177451d86cb244e225c0f349c7889e0c242278a3b03a60bfc4e3837323ee1f7440686cf0da61aa45ca49c79476074c50386cf100e1f642ce8379138d281e3548b88938f2bac8c9444f940e2bec2fb844f138d2bee51d81d315f62db44f84afb940e27bc57d85ef2c3a27aa57dc9d70d5228ec0e98b44940f28ec0e990c515f617bc2fb89b305f6270c8898a070c76471c0f34afb9476074c57d90f695d711c40f3481b8c7a206a574c6a723d9094eba686c322fa1bf4129853d2f05)) (q (ReplayFast.packedGroup 6 0x408e2948433285e5ffc2734b9b8da6408c0428b9aa42f481c49c4153806a03340a980f2a41707d47a752078c46586a8fec50f2831452e18889268ccf15fc2d391b501d5190e321892d07f224d4333914b125d199e48185f90d6e11cca5c89010c9257f474443f992061adc1fc857f2bea3ab4316957b127224bc33386270b064724a1446678bfe24b44958f8f2902108c31487b5122a1c34333514baaf6190e4998643126a3ab4493981705fa445c8a589148c8724b435b8ebd1272190c8e391f7922a0bf449346418c8228b449446419ee218ec8e38640a3db4ffc49a51eb84fe240a809d4412025461e21896148b7b1a949ec85bc83d7007402d800d00ba07ac30f8614a29718a47c7c09b1d5e03ac01f915c967f187caeb447f9f1e11fca5484fc939309f413d8a5c9247248c4e481e705e63cd2491cb3f005a248c13f8a429247272414c82f31f0d243e491893503aa243a5a0c50f0a2228ea4e4c9c9168143860d185372e4209dc3805013853655ac8c34f95840a1afc00143ab8756590ca5e4f47aa86000a796c04b2d323cb410c82131e8d3cb67ca82171e59400e1a790e10695152e2a5914a985b0bec6164fe59ed2404c2dc90009ed73dac2db90028aaf155c2a740d381a63f928f1c4e10a2a53e2080d29902013d5606597129e9f3d3c1e08f54a3931614a3c51b794621a2489951ad834e303a8d1c3d521d51bbe1ea86eea3371a1c41c51498266111cadc424d8c3e09448a480730499464e83785811eea088c87183872e0945b631386bd0d36026c2bf838706fe1a64b83858528bd392e35e93d493771ae436284dc921726ec53080e11215390e721820b1c9525962f697088bb317644b25153a4863cdcb804cc98a2e590260dcc1b1991377e0c98ddea26b166c3db963a98370bec60d495f92120c044af46b1a9de0eea073c9f701ce314a25bc4b70d614166218912d100e1ec43e2965920b2418a40bc523102e4f82897c4ad094e24ca71dc45d0721374e352947d2759359e6b38dd31c753bfe00895da9d073a0c1db83c11dfd44a6271854ea1ff138487f4fef8286382a20ec41d0ae92dee0f38d9715bf578456f9253281e2c0256fcadf24a62dea717c01f1fde38ba893c4250ccb4eac33251178d3a5072836c51506bd377e25f906c84eb15fc35c94291bbe028413a83a326b54456173982c9f9f0c5c7a54f798be6527a7b2c6c70afe160cb459611070e50a4a44970a9dcb17f47bc48ad8cfe22b2744c61f2c4a0724b8b4e1fa59e4d6a6acd27f2e9a5b8405149e18a5227826aac015139533de1ee80a1011e027c7e74b3b80ba18849b38b3b07ba023c04f8ee498c7078c0f0802697830ba435e82f296ab0c2c48a4b3b9676188434e9321168b57dc4e54b3b8c421a749909112920b241417d890295c70714b534ab7aa4a29ba23acf6508ea3a224b1c69920ae0364ad045c9b01a18f431095530b0244d4310869d0b5a574c906420984ea0b3c2e482c3296507e612a8209264907760de81dd041207e2107c65b0b6a083c571402d9b4600b45e081d5167517664b181932d2e33da234cb55156e2f8a1e9c1e700be289a1b3d6092bc9073e0e786c70c7633fc30c869f07a611a41b383db228a387a234c3d30d8e161c8b08cff0a2a1a7c365846928221a6452b82ab01e257a423795a100be4514363869f0c763dc430c8f3d1b5a5594ae6848f2a0911a6363858722c218ec21c843708d236b21e9c58722c218ec67f8f710c3220e41e984691e7a176434f91d714ad11a62c396f5181234a20e7c02b0b0e18ec67f8f710d3e164436581c906fa11a41758b4508ca318c0e7909b0b31318e07880ef0c3218ec7b881c90bb2161c8b08cff004e0d849cb919725012d1630c863b1ee207242ec859106fa33fc28a846f2b8e456c5a293ef306e33fc31d869f0b0e3dc40e486190bb2145423795c722b64ac436286cb232e5be22ecc68f086e5c5a234c5152602410c2ec868f2bd211a48ad939495a3356463181f515a135266aa938f1a9119be3b7866c8c83070c11392670c82186433751118c3a600a880c5f106e64adc95f859ca1d7459418e9264a1cb5d0c1d150d998620bec5ce4b17962e0c1c5ce50d38476079a868c807100a1f148158b2480f70fdc89e815f00f543369e690569aab4e3c6aa507382fa05fc8f94f6f8ea2543499d8656853f0274045829e94eb090c14c47678ece29d22aac5552cf93d1605091289e333c647a2820b1edd2b0e0b2907302c506de0db809d21792ab60078aac953b4c141ee4a97952e2a7253cca7901fe2b0a85ec0bf053d11b680f846ca16709a484450a5a6da42e48444e7f9c62046c73f4cf5a41649a437e4b4f969e10842118b70969f33d45a742db8d860c7c16d92e29c47107486c4de1810a0cb26eec6a72741155620c8574888311041b584a3082a15521d6cddd107e0eb40a2c1451d8605146f08e2285ef0bdc9a29088a13f573c1a55095954a009c0f191e2a11b1b24786969b004d41fe34992f3203d41f628f9095211941b68369206a0f334ac4ba84e101ea39ba839c179036d41b6849908ca0831a6c45a503987aa3dda69ed7c71a79037615580dc8f3b0e643ce4ff58bca26c27ebc6c729b93f3e9328ff49f8f41fc8464fb988721a7ca0194229ee708c47b94fb58b0220e27afc56124324d5a7add48522f1) (q (ReplayFast.packedGroup 6 0x190649281f5120506e61ef893d084206e449a86b30c8200543de892f124e0b5c18883170d5a24a2359c4a928b119061ef81b9126a1084320893b0f7a24bc40b862d16763d4a320c6a321e6239c5aa940d0a3e1902356cead12491906b398930825724cc25486410a12144c28b8931125a239c28f837724be04ac49346418246597c49d44a9894a12a473b893a8953048c26389351e6a24ca136c26d125a24bc897893309b211ec40784a91276048c8548935126e190442844a988f6208c9f0862d228e24dc6f4837723d909b6496892f225e1ab4373826d126624e42548935084e1e347af893b060a24da254c9390dce09b44969311126506e6495842106e6048c49d859107f224dcb7385df0fbe1e843d687d3125e0fa4836835f11ce141c0a581b912610fe649a81231276250475689e2872f24d449683792dce1f7c3d687b70fa60e5c4999363275e2fd4a06910b078e239c28d938312610e5e49a812312765b9c3eb878709a6240c5168929214224947e78926860b1ae42548de5072e24f41fc8929060a0c0c473852112290e5e35c8de5072e2f1c282964123ed12a64978933095224aca2c84210d665c3c49e46b3902e18b470f44a98afe5e8c25484d9228d12a62bf85830c4e3abcbd1892f106a09d48b6970f126224f429483978afe24bc496869b106a1acc1cb892b0c4e160c7578f512a8609d21cbc4a90d5a52041b887af210240ac1cb943d0dd91ace005861b23e10b7e091893b0fc62502091d1f71282187c41a802b010a0b7c49c9679127a43dc40386b3126259cc4d0892d1256605c1bc93f12642048cb9946b38056021416f89392cf224f487b880520560a44359862d065a41acc0b830d21de24ca359c2df238e24e216fc02b010a0b7c49e95fd198624dc31689030d4a43145228dd285bf1acc16f85ef23ee43dc30f8807101a203c3ec87a90f3e1f4c4939817136224c437783c5125526c687b88052056201c3e2851f20d64d5c7e8862d126e0bd4b6c91aa8d6700ac4a042df92660b7c49886b3127a36c44a046b3926625048fb861f05be24c428285ef0d661b9481a8aea85bf17bc4d882df100e4eb436790f7126e1a9c49e8af3125d26c64a086b3925617bc2c886b300be24f40e981e70d464974238837912590b7e3d8861d124e0bfc47391950bba24b216dc2db05be4d123f1c5910d361f8c49b8643120617e4359892b0a264124b9789ca8fc716442ef87e30b22177c4d886b7181624cc75e961f1259302e28795ac9363485c3f1c92b0d671f8c49a89b10d6624b24d8d1f7263e605a359c44b0d66190c49b47fb85fa24523f1c93507be24ec015805f1986074c3169679220224e2359c57d06f2577c3eb8927106a1accc1682e7008a24ea359c57d124a1fec35982a70fc610bc218892f12625ce4c0b47fb924a16c449d802b126a214443a8c0b120510d634d85e508461aac4d88f57086a1fcc3fd851b0fb21ea43e996e7126a18a48a589291bba5e4c5e384d32c62605a6eec6291266147c4988a2301f6239c496936317e92426c0b8909101a1c348a449098bf63774a1b892f121236e473190f71279452649584230bf619a48f589290bf604fc19a98271b7224cc57d9436a25b129425a890927d224ba425ccc9122a17ec13d884b084e609c49950c18392430412550d5803a0034b285021a5c6444a7f7c2c5022523ce1f0839911e53d467a885a89dab3b547f78ef49bef37cc1058df681cf039c5ce4f358d3a0c3c79a486da176446c4364f35872a3cd42c086211e9b169c8cb96609e6b214431085810c2a08ec7bb401980324d1a719d0d51c6535ce7a696ee947f1a74a0241db9ae6296451f81db14f52b86a038ae116fa075460b490f95be363a480c901121d3a3e56f8f34973706b40d28dcf24fe028a588c0e301c22e3a512ca250c361a745889509243d2c46512921d09965ba45888be717ae2e6c40387b106e253aa605c2ef24152fd61b884212fa24772588cb110a16487a5d8c36d22f12c467768a2495ff146c1c94a25982628945fa84cb17ce12ac89688070f624c62512cc13144a302cbd984cb17ce13041bb86d3100e1ec49f894eb24062f5a518c311176128967478a311826132c5f395070cee2f5c1be8c19275a203c3e988070f8a1ec425e8bb105fa2bfc5888c21306224e460093e7230e2892588c4cb17ce12f4588836d268653ac3778ab89463304c60c93ad101e1f4c40387c50f62132c5f395070cee2f5c25e8bc5204230841818aff16220db4a75843f14621a1c45e4b1189962f9c25e855b244a41bc5885021978a132c5f395070cee2f5c60c93ad100e1f143d884bd2d2a53ac1b6830320422bfa747cc13229217d42658be7097a304c33b86d317ae201c3d88587244e0db4a75843f2e563a3a913c4cb17ce12f460986d3100e1f143d886cb0cee2f5c4919021a04248968c3807921ba30028a4c4cb17ce304c1bb9148a3af10c4868514989962f9c25e8c13005602149a54e8f912e3082265c4cb243d2a7e30d91948997132c60985150d3e3a3cb4f44cba3ae00ac042914918162a7c5eb893909961b4c403880d101e1f643d4879f0fa6273c1e2851b25c630828ebca9f17ae45246058bc51272132c2fa86d3101e1f4c93051498a1a1a7c9fc951715fd2a7e54f921ea28710e48a489c723ae450a90ed117243d) (ReplayFast.packedGroup 6 0x189ca954b558d665f6c4aa46b392de256c2fa865512ba09b4183891721ee201c359894b056225344ad865512ba17d487b880f0fa620343cf88070f521f6423883c506511ace4a0895b0bea19544ae826d060e245c87b88070d4620f428b86b30d3e450c238920d12a20ca487e89588d6701e4315826d0fb2253448281d925ce4b5406f938723520ca232ac95b16aa1acc32a8954901314448c8465584da20f4183894117a2245c0158cc3063e5dfcaf894d9120a19540ec90c512ad1ace4ad826d0d6620243d9830717a2245c7f08bc7129a4ee45d8932897eb021436746b384da1acc88b8bd08d6709b44ad8bf50d662f1c1944bf58bf658744ac46b38ab6256c4a586b30fea1f445aa86c104da20f4183894117a2245c7f082ef27724f14a3d8958975709fcb6d46b38d662564b3c89408d67256c04287f516aa09b45d5894b060e25045e8891719863c8c7f0862d2cca1aca5d5d11712dd2d561368b5512aa2eac5e3c30717a2545448b4bab92b60ca45aa8955129e09b4b498bab129a0c2447588070f62445ca40894a97572d544aa826d060e2f447f0891696ab256c1368b5504da0c1c48b931f12dd2d564a786a7129a12e421786d1100e1ec4bdb935311d6252c1be8085060e245c03c862b20b24e1c4a88135065124562bf8dcf1d5a09d42d58915249607fa579c3c727052bae28792ac95170c0441848f1861223c2533c57f12291abe18b86ae9217242c07180e513651e5e7f0862922121e5c2d645d78c96175a2bbc5770db5291635494749473038c6ef435d86ba38ea51ac5871a310f4628783d08f43177c3d049a19e3e26822f7c5ef0cc128ce09a974e945b03547f7458b8b165dda097c16f025d001eab180069443289460f464b8c96435a1a9c6c506a5282e30f980294070e0cc0049b18d1a4f6a06dd6df01b5267e34f98428ccf12fcaef837929bd15de269857684eb09d42c190bb0c5255747c745718c42199c734857107023e3a4a9c08521ed24f617390b4927724dc49849399ac231a249bc2fb065124d69b68f4e92670124136493184da0124533492f8e1a1eac3ee8e2106e615ecc1e492d87163fca495c11b1d6d24a63d887c5230d249e3638cff0c76161c34d8495228e4d5436c89258586426a333d4730b0609d2209c6b90c36104c33349158d7233f42d549098c3e03ea481c05f280607a2473c2e925650d562c0861b29e60d5467b484b8b02186c009838925e62a842d792652f7a20d605083dc90471b0434f8ccb0ffb590ca5147fb9c06597471147e38da64d3441047d7a3c606ca3e5c99f02361ebe73883b91ccd1eb62c190948d6755040428bab12a64ee407286d310ba280c40387b1277e39ac9b0836d03a620dc02f40078a26001a301d5f5002915c613a8eae86530ca4545453781ca3b1c73544178a265902194c04912a50bb64df985084ef18bc2f1942c826b14dcb8e8135268106be0d78a39146506be2ef85e5146905f617997ce826b09dc0be8cdd0d86376c09a90e1082e1acc2b8919f09b904d613b817d19ba14dcba681350a0a06bcb5880bf017618f43058603226e1b9434e892284ef05f43618cdd0a6e5d346ed85050c9e4384b9b96b082fb04d4b92817d230614dc380868f0a0a13ecadf91f3026a0bb46a1417d82fa04d43d6827706511eb63d681352e421a3c34695b7245e0c5429b81352796248a3d6c1350a6e14143d684ff09f605e4347914e8f5b14dc3d68703026a5c8434795b7245e565a3d6c69d0a0a472a3cec83113b504d609a93410356272a09ac5370a0a1e74b9e813509f60f6428285371bb6545c34287012ae24d0209ac68f088e04d4380479d8a0a56dc34495168d67151c20b91d08c8748b40b045bfa83641da254c30704d910d6184826c87f360cc13642df85f609b20a5c14b15f509b616f893504da0c16182893505bf0b7c0dc430592820c1449c95f723ed0c160dc8659121224ec35b83f91bca1ef4182896d125e5f5c910893687f30fe4484893b125612a449b8435120624cc2f384250b7d190617b861b0b0916fe496892b03720dc47f98f6928d20bda254c909127606e4321894087f3242449d81b92e1e0fe2182c7bd06090fe6484893b126e0fe432044358372398426a84d3125a1e74497435f86e21ff449781b90a7620d45109816837306e40959195302d06e6493861f0ff504ae1af8935125a06e44958379025624e41c58423072f17c47f9435f837224ac095893906be24f44a08397126e10d48fb439783720d7c756861b1f1d0d7e49d81b90256242449c41b9837224b4136893506be302c499435f825624e449e9359262218b428d851f2a5224c2136d817199247da0dcc93b024624d40958939225a240c4259816825724f40dc839706be04ac49a8f3504da24b4a4a8f170b0221442c184a91e6a24cc34e88350b7e0784afb977105d116fe8bc836d1eee40e41e3948d126104ae35985bf02551ace13685bf824647f449d43f99d5a25021cbc1b9125a24f4495835f0b7e24d41fc8937072e24bc356d31926d25b9a2dfc69b1e6a09b4428917900521aec78b838d292a0b8c1ac9151058a2b8a1afc35f302d06e62df81b9125516fec0b966306bf24ec00a8123126906e649e83df037224cc79a850d126a0fe4091893712761aac2be96e70bbe0d7c3eb892f12821f2c1cc8a0b0b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b6864810b146a1a7c231951685bf0bcc9418ae5083e23b20a5c2df02951d6e16f800482fb042c15580210d9205f43ad419592ce0652475c69d06fe168ca4e44f5926e2efa1aac8eb09ea0d52481c543234e562a27ad5612d9213d4ac3435591d62244a3896c90b025654b8f823b06a923ae4488f832ac2358c1ca907b144d239688b91128a9707b43608ebf0a9619442a6483d83420d32297cad31202064c297482b81a20bf447248199bee085c1088dec902f0a24148823b2fbd1eeea548a2d0d311e9e0e489bf04951e9607a9109116a46ea3d0d80f13651e0e32d97088f03547c5d742bb862e0aea3a3d633162227cc07289d68ddb16940f346b383b20de415987810f061f7489a46559cee1952355c2fb1955195636b86b90b25165e136859585f603422c9c72d2a020eea296c8dd221114ae1d383a9004a5f9227bc309303d12ee071826c896712cc16b44af9dc60e8a23fd0972dd511de2b7964088eb14fc50b9572888b09ac859442b809638744824413829a03d21fcc1f518890f2ea418a4c86bf0f04998431d9cfa046c7164237871624144be88da83db023c04a864f0a9503464b7890503da2554002826d03b20fe411b84a501a21a6c30f972f264246544a58951297625320f6c14b03da09b42bf80050d3620f44b783071282245c7568629154a104c8bc8f51232a38bc830802683db2f4466483f8829725bc4ab814b12960c744ac94d10009052e4ab831d12b208dc25281ed06520f2c316842127fe25543d296e70f420f1c3ef894f02960d7a1e5c1ed065210840f68329038625744ab86ab046e129440b894f0796146c376921928190f2e1ef8957063a25641af83c70f4a2cec4aa435f846e0014268894d03da0ca40e1895d2a5a25449c1896e863b08dc0f6832903862574002831d0a36148c28f894f12a213444a6835f12963fd41b887f30f5252dc579896e86bf07b419481c312ba0c74291894f0a3e254421f851b23cd0c760e1895d03da0ca435584271ead08de00286d7046e25640f68329000a109c18e81c312ba1ae435d8957129e12bc7af431d800a07b419481c312ba148c73b894e846f001436b86bd127e1aec4a7914712ae07b419480d1120a07d411b89550c4258642578f6c846f001448286d70d7a24fc35d894f228e255c1368867085e10cc4a689512ce660ca113c42725b24b4a0e1c1c3065207b6002826d12de0c1cae18916838725bcb0e83f912b2001435b80d10d36187c45a9321232a252c4a8894d086252441b884bb0a361144b6086fc82971f4c28d940c81a303444ab85ed120903460a5895501a238cc4ac414b8bf22412068c5ff120900164ad835f12b217ec1af89590caa25744ad800501a218b431789570b0e070c3638907044e25340a5895110725e1415489028297052c4a7865503da2572113c35f12b219544ae80d10c5e255c2c3862d000a25545e388070f8a1ec40a5894f12b64d4c4a58839219e25441e38529231107b6294895b0caa25740e1835f12b2034431789570b0e18b40a5894f08661b1c25a94d723bd070e4ad800512aa2f1c402902b0296253c32a895d127e0df4015894b129208dc1958ae9282a3e944a683290a3614a4286895108fe47441788e9508ee41547cc40d1838600144aa8bc7101a1c341af895912b619544ae86a324ba034448b8f791209070e4ad8bc7000a255432a895d100a40ac0a5894f285e25441b6906f06e6252a068c95b06be25645e388070fb200144aa865512ba2014815814b129e50bc4a8880d0e1a4d7c13c88550a3603442bd87b103a6164c1268a3b27ba271c4a640d18b2a165c1b681d320de093451d4005978e203438688070f8a0d7c4ac814b129e19544ae800512964adc3168f53078e4154068939312a10346428835f12b22f1c406870d12964adc316959703863d4c35983290296253c40387b129022534286865512ba3fd44ab861b0b021ea441e8f8d280634a4250847f2656034427b955f01de11c4475830b122d03464a592b70c5a12840688ee906da60f2002c5810d660ca44ad814b129e12d45e388050f7640ac406870d06be256432a895d107a20ec1ef850f16aa25447da881907aa3dd4871862d063a10e42228747129a1374a13851b0a5614b427f8f9d180e0f2c3d39193122e089c79e8005293e06ec4158e8d0cc2198c1cc842b03d900160a5894f08ee2f1c406870d06be256448b8f3d293e001423a4c079ff211dc7594b5592b6052c4a78bc7100a40ac40387c50caa408c4ae46b392b6052c4a784b5178e203c3e9835f12b219544ae8523284a5034213862d12961d647da895086bf0fe4afb89408297256c359895502960d7c4ac93ff0c76255c2f5890486bf256c2fd814b8d6625544ad8b5512961a7432a895d178e20343868c0712b24adc7fa862d12ae186c7a986c5078e052c194835f20865594a89896e86bf256c32a895d16aa252c5e38c0712b2203438686b312aa4adc3168f53078e052c1948ff512ae1b142c088510d3a20f421f8f8d147e4bd44b180d92ed6318c4a6983306bd052e406870d084619a440787d3100e1ea426391c32cb60cec0a54c078d66255432a801517a310d44754bc78caa257487b895a96ab256c5aa860112092d5635989550b022d544a686270caa25744ad90f7178e0ca48eb8c0712a12f1e359895512de) (ReplayFast.packedGroup 6 0x75644282fb1101013625b81d5111e0134275c2fd110101364038409010a1f14026805100aa173c45892e3305e146c498826d09d642b44518a2310ad173e403880520561f143d48409009a014402a804f0b9e24c48e191e1112a464c45145cf911e1a74a8985ce83ab201c25b82fb0ee221c4308888503aa014a308c61b05f61ea411c830910b508e634e8cc92a12230c8e2832880a7013c02982388813102430847b38c52026a308cedd112616fe17c888e896f233c17d88a68957184446c445591820bec449440988aa12ac20484550956195425284b70b7e1dcc136885722b2038c2829099114516fe32a84a50d363b04bc985bf105a4e8c42345bf81ca42641848862896f1154255865509aa218444d44099d82102222ac93b08aa12ac3eb87b3096e3b0418482fb0caa16fc46584d1118d16fe32a847309b2465442d44b78caa014402a826d1136134444f84330a3a443c2df87c711161efc17384b7256622aa3d9c655094a42643d9826d01c6215c3f1972f11291f8e32a84a500aa01441b890868f67015402891bf0f8e1ecc45c82fb10751f5e45182fb1199115622a84aa8f974c842e746f983ea1b26485890488ab11549d2461185f622c22e7c2ff10ad12ae45782fb11ad115634d8ec126410f2e78f83fe878b113c1f1869f0a2a545c22a82330056113c1f1837d078a2ce458786a90bea0dcc3678045101a2dbc38681cf16e22d3c334827f07950f1622a802b14261aa499c851b005612ac2fa86cf100e203440787d90f521e7c3e983c527d912ae1b980452e3a2cf222ac2330056113c1f185150d3e0df42558b3116122d2422a86a9098e1b3c40787d3241a246c5a791d88957113c98f83e2893b10f421c843b01e6302401343e38bea12741be802b04661b2c64284ab0b9e334c5998c3706e6187c35485f5084201143688ce1100e20343d4892f07c6508467145cf86fa00ac2fa8add269512ae01586cb190a0df466b95410bea4d2a24fc6a726a612ac858449d85f20c041be8931174600ac33b933c849b142c1269449072508ce22082331a21110661e844100be08a42c881e688831104236c2291395110618384410452217423682fd1752147c28986a30d3e48343c693f888db30f401584410a2602141199139228511062208229010a217441084bd0fc511063658233005608a41818c8527da4f0435185f5269a1b32119cc3d26e200ac04290250d9600ac042830708822884661862d101a1c34a4f95fd0466431453542338056330c31683070d961104510880d0e1a08cc9af4441acf200aa21bcc1317e22f8cbe68bd287ff016c02e8093012a45c21ddc0f303d10e769988e7e83db4c7c889806b8d3e006c3de861f0dca0b542a5828f03da01ac1ce825083db1a7c00d87fd03da187c07d884107ba37ac1d286c107762a841ff43bb87761a7c30f86e505aa210407d80f303da1b0400d83dd004e37ac1d284411cc610dc34f88431e22035441144419ea60ffeba2964887771a7c30f86e505aa1ef4360801b0df10b5600682d4875b357c0fa8c66873b00fc1778fa886d75ea402f411f9d36047c7e042dfa23e0942079c02501e50b5600e963f006903ce30f858f01e5071e02d819482fb187c0f481c701e7088c0ca407da80207a201ac6e303d245d200dc03500360aac30f807d232a03ca09dc05d1b0100d603e861f007a00d409d851307fd04ee3de807d007603c409d407d80fa4c7c21b85cf02fa00fc51d87bd13d905f60be931f23ea134424789ed12de02143e5417d80fa05f40f5c03f2c91065630895450c2905f603e84370b9e006c98f8a3b05aa27b203ec61f232a006c15482ab0c3e05f48ba802700fa0d6416a94e90f9228ec0f581b3032a3a0a16ac6c9086e134424f90b483d7006c15482ab0c3e05f48ba802729d224f409dca3b13d901f600d82a90556187c0be9175004e53a4b6587c90d2a1b2421b869f1dd211b4af284d11476340403e813b03d60b54251835306c20e74aa496a485ab043416a82c5213d07ae0d982f3032a0b7c1cf8ef082774b8cb8e82de80fb3404155813b055245d40138695090e122c1b5860b14761b2403e8cc30dfe581416f407d88825e240bf8e1700fa0eb447e417d80361a540be963f03d505f600d86950c3e05f42d382a903d105f600d82a9055660e40f4414b9e022f3a00dc17d0296134400d83bb0f9243242c0900f0d925d1c28985150a0e11840d980db22e600dc1798ae51daa39747d78ef5024223dc1b988ee82fb052c268801b201e187c36484370d3e45d424e817d2e4512760a584d100360eec3e490c9201e10dc2e7849d2bca1f5c51d81950c3e16344768a551c9123b62c082de893b1a7c23095168297006c1dd84371a7e444a00dc3bb219216042c7801b23ea44c400d900f093a23b200dc93d077643242c685810b1e403c30f86c9086e1a7c0a5801b001e042c46e8a8f15ca4234172833f068210aa0a5c93d077643242c0858f201e23b40f4803f0b022b940a59649091e1f2a476c93d07761f2480790c90c3e1b2421b869f22ea5c8c2e785810b1e187c5478ae500be23b4128807313d923b602f82911a1e3d047b48e711f8a082c1a2890502423c1a1ddc61f0d3e38d41dd42df83660b7a0c9c931128227940c989da877723b436490c90b02187c21b869f020245d4b91803d0775)) (q (ReplayFast.packedGroup 6 0x4acc114833502f63a7c25582ed1e9e029c05d828322763f340968175068609747c38255080a3f12096c0a725663ab417684ab0db21aec0bd8349214e090411e812c8507029c255869b02b2545a053cead0db21aec0bd92b305da12ac19a82292bee195470580a70686585c14184d5035603d43a38e5c8507195425592b30db21aeca4a861f07924654230905d07525d82053c0a71e9e09747c3970904aa0a0c3bb87212b521fb2255d2b31d5a0d3c4df8289051e1b6435d817b0d1a4c5cafb97bf120a129e20f8e4504865f7a23ed0df22ad119e19195170c3e0a3c16a956b22fa0c54309868d2c95099630d8f5309de1b92081c509227d03ee177808081cf1adc4f6408191221a3c1a58349017e099404080e7051a172425587030a06191460740e78102099435f86c305da3d3c1a583490d0a473409a80bf04f2063c35b86c30d7e1a8428485070a1603ec073805f163639143688807101a1ec4386921f02065b4c17d8931224e2e32081c93b224e310c90d8c4081cf24e462d8c4918e2039c62984252436129c08140fb84f2142c35b86bf01f6119cb84871b13d9119e0fa8499183503ee28586bf01f607d427b86bf0a161b0c593878081f7142c2838509026a1adcb848ab113da1b4c406870d07ce24c4b6d8a5e8103099409a86bf0d860bb47a7834b069202fc35b868508ce11f425b86e501f61424040951d0eae13aa040c08103ce017c60d8adf03ea01846f744eb8d6e47ea25bc46704ca1afc36182ed06920d2c44886b70d0a1b8c25b87572ec6585a25bc28d2d0a1c0c255c54724d911f605f86bf0d86224435b868f02625d8cb0b8757239e53d483d44678d861adc86c802b172e0bec61542658d7e1b0c17683490696224435b846703560694bb1930d04ca1d5cb0b84ab00565dca132c4670d7e1b0c1a581ab05da1adc1328c1b08fa12ae4fb82ff186111f690589c484cb119c005834911220d2c0d2930d017e017c13296410ad62442132c0bf0d1a0a6c85d826488cf1afc36182ed1e9e0d2413c86b70d42119c28d87030c5a12ac25b951d08fa13aca98925518cd13ae2758ad51abe17f492a44eba4165c242f1925488fb12dc36186bf05da119c1a5951d0d861afc35b8f4f095600ac0c7976308fa5bfcb2086b70d7e1a3431485a723f611841c083a712e111f63ab961718be11f462b44b788ce0d2428d870304d60d2c05f863d053512ae60d8ad11272147425544678d7e1b0c176834b0d6e119c2af8a810d7e1b0c35b82ed1e9e157c1a5818f08ce12dc27581f5162d157e1a5818f0d7e1b0c1768467096e5c641a5818f0d7e1b0c1768467096e13ac2af8f4f03ea49222afc6c30d7e0d2c0c782ed08ce12dcb8c893106961afc36182ed08ce063c25b971929d913ae35b86bf183613ac42e847d17fd13ae35f86b71836505c23e8b68896f0bb425b8b61060e2fca25bcf4f096e29241838a62896f07d45858307172112ae62d920b158d119e36186bf2a3a12dc01584eb0956119c6a344abaa3a063c35f86a109562b146a08d4b0bfa5e5483344eb8d8612dc0c786bf09d65c6462e8ac92416353a275c18f096e11f449d44b7aa3a1adc35f8c1b08ce12ae3148f4f0d7e1a342d384b70abe35cc37a84aa896f15948aa84ab9f9a16dc7db44678d6e1afc3ab84671f9a157c2b244678d6e1afc3ab8fcd0dea35ca22acf4107663cfa204d38d17bd08e62f093b080ab01548bc41d5868206ca02ac0f508ce1a7c2d286e480a71e5c85d405187e64a840b280cd2e25013e2928637103d013602785bf0099013e180804d88aa014c0268409009e00ac4a996790955013e25b80531e6a01342048055115657d40278051204e2382028c40912a60142027c40910fe254c02740558d961a94b6b890d0da1014e3b98409009a014c20484550d521a8c35288ab00aa222cafe88b080ab102435482fb116e0bec22a84090d4a22ac35195fd11b1014e2fd86ce80a31024b6b89e31155013e204886f10f61aa48fc404d88aa201c02685cf0ee60144027967309d5013e25b93a7081200acb3c8619010a1ea49d293210d121a1c027805305f6236444b88c280a7102445888971129013e02a804f23fd014640380530d3e201c3e2805100aa18648ca81d52cf2465c3b888cd11b2478419441d5881200ac0ea40538f8a014402a80530f7e0bec11c47bf8f8a231c17d80528ee7102436588d305f628822e7c5cf100d1dc640382fb12621dcc3e2805100aa22c48f087cb1145173e2e784eb8ee20bec2754771910a0c1c44745cfa74a18a43e2805100aa4654511805305f6231c11cd1bf1199014e02880550b9d013640387c50f521154204805100aa013401580530452222425b93a50472465451182fb0b9d07564328309114d014e0ea8307081200ac40388a710d21dc4029861183a621422e7c89b237e228a026c04d060e0bf4447404d88aa07549d28807009a102404285cf263e0bec20487c50f52014402a804f118e46fc466850b0f7e0ca48e184bd0c22230a3dfc2fb00aa01443e291bf119a1024a8981350d121a1c46c88970562230a2e7c807009a102404287c500a2015498f889b237e228c3df9513026a1a2434388b1112e2254b9885ce8f7f015402887c5113646fc451850b0f5210240278931238612f444a8611a40201e41ea836d2349173e20486cb0eb5) (q (ReplayFast.packedGroup 6 0x435446a842304f2199202ac515000e14ec403877f0afe21440e986c7010a186cb1e90551c9a5594316860b00aa037c9a78fb92f46065202ac2fb05660a8c1838e812f0a2c849c58b2280671a5c151888708dd001e019885105a2015409582d3000e0a6428683830c4e28942388aef147a09fc69e4007aac615fc97981e11992001c5c18d2888e3189c512822913920a6469e42d380aa289416882d306062eec5db84b50846526452e42d385a6015451282d115e22bbc57a84b5084652b451e42d3ac7e186c019857f1406169a095c0550256289202ac2d100aa15fc01988510d8e021479a86211cd22efca27955d1ea233f44cf94570a9e40547e682c30b110b461688a252bee3f5a168c033025611c42bf8851217604ac363942903fa439c0f280372352272a095c05500662144363853b101e1f4c498944f084e04ac7dc94570ac104ae4988427289e14ec40787d30ac200cc49880550d96515c2e4928480ab14ec406870d010a015466187f10c5a2894330812b0293109c498412b8fe214ec406870d198618b451280850cc609e418f80330a1a590487789ca80ab0154afa8a2480ab239401988510a76203438680850d962d0c169893102560154889412b95e22bbc5d58a3c80ab0784a22829320fe4a02019c0552bea289402a872b12621b2c044853b101e1f4c01992e30a36109c2b0403391ca00ca02ac53b101e00cc395893102921b2c26b80890afe1a7404288511eca3f2466487ad00aa0b44752812a8293228444e847b116500ce0a495f500651cce5d18a5b17562e8219cd83f174500ce512872b126205243638339179a2f2c5d182ff05f200ccb2b8bb6867324c4b6e853b101e1f4c406870d010a51ea0a4c61b010a14ec39596dd1262201c3d8873302922894734857f1ea20ce4389862d22ba209219cc6cb002a5aa20a4c80f0fa6201481588070f621cdc876931b0a463bec19c8bcb2efa052490d473797ba2f341b887e48e571cacc1389ca8e57002c169853b100a40ac40387c50f621cac3998737179a408c5e747378a76201c3d882d300161cac399880520561f1439b8bdd17da35144054737a04652045ef473397f22faca408bda8e571414b2042d3a4fe04d434e86c71fda0c3c324869d1ea656341698a9c8a771cac5fa86a70a761c6c3528bf32bfa386a395c71b0a762fd4353872b2bfa0c0463b472b8a762fd435286a70d551c6e04286d321ee14ec690808521ee14ec369898f0a76021487b8bf50d4e2fe4183847116c514ee29d871b1cc6006c04290f71d011c6e29d801b10ba0214812470b8d96248a29dc0850da61c2c668871b0a76021436984a510124082394c1e310a11c6e04290f70e161b4c38d84c526f91c6e04290f717d6021487b8ce70e171c2c04289790da51c2e04290f71e465f0c36946f1a0c251a4156404d809a431a367c04d0ea91ace0268736801301340044689809a49da322c04d0e65184e026872a8bc301343944287809a0a1a2e7c04d0ee9172626f801b09c116fe1c2901e8b6f46d404f81108b37109ca8d45778a7a454a2b5d19b11790de61bc81d90d6619fc340859b26d22a422b2c8750f4d093e94c824e8abf43e4be9931889df0dcc51b44b7a8a2292a255c183030a47ca038c0710145070e37381c288132e4c5ff8a651e962ea20e1d61d0385089e9bd8bfc8387089c60083010385089e255840903860c040e184b7038617c4113893129860cd4ae19112838712ac0e1840909de24cc32a84a51c7a4ba4a7344ef956624145328655094a38f497441c38956070c6008d250caa1294b8481d925d2265a0e1c1c3153212ac55982370abe13bc482455f90f24452277ca77046e1adc75e83770be212ac2c88ac9046e1adc2bb97d515d60e2c75480ff1581070e2f884ab0b2208dc35b81c3114a09b45ef8bbd222a0ddc75e8b93126215dcbea8aeb17da0e2cbf741c3a71a076432a84a5046e4ba40e144ab846e13bc25581c28a07135432a44ef84da12ae25385f1095613bcc1182370caa13542688bed114a1adc88a97a92faa2e4c07f84ea89df12ac9bf44b784fe2992255c04909563ab425b90b50092129c560823723de2b2411b90b5208e5a0427780ff14ed13be2138e9a896f012425385f1046e12dc32a84d509a25a0453b8ac9158203fc2138eb689d7342c75b44b780920b9c255c3011531090e1219822894f300423ec2fb196911de31e93fe880b4e049bf42ed811a023ca9342db81ca4d82141c5e7293d090e183982882f707d40bd4241901e1f4c406870d1975070e17d81c2847b0c7c66182e705b508de65c8c0484635fcc1ee417b84f6441caf34175845a08d4790412d9bf257b41188f2481771b1498940a781760d3c144828f25663ab44df86d90d1a1aec32a93172bee05ec05384d515d6129c48282370a42251a053cead0db21aec0bd80bb06960c341a780a70caa129495993172bee04b411e8175120908f6afb931725663ab436c868d01760d3c1478289137e129a096c9bf1e9e16d4108890508fa3a8205dc0a70caa129436c86bb1d5a4acc98b95f705da04b412e83492e120c3405d89050bca05d653e8ae7158a2b5407f870b0a461a04378412d8db2029c09682430d1a4acc98b8816825b4acc75682ed0db21a34afb841f2bf659bcb8440bb8caa11dcb3740a7809a1b6435d8ead0caa) (ReplayFast.packedGroup 6 0x614bb3805f11ba442415082a28127021c29d880f0fa64b8c28d807119860c7cbbf86c3018e27c428b893b2556024c1a6824d0c7a04c628b979d202646e403791052b4d024e365818f193a158a043c53b101e1f4c971851b00e2031c8ca8087263e27c4311893b0126063c26385628127330c18f8815069a5e7476b80bd3069021e038919519860c7cc168349010e024c94c866b06d60a6a038c07119860c2a038c13100e228ec0f5ccbd0ede3eecb2440db86860d1494c97570d820202038c0db00e204c436581eb25c61ac42b685c883d7036c09881eb24d2106c3bd876f0aa61b0489e86e12d4107ae36582ef1a8501c60f580db0c9e01c451d830525325602182c34d063e0c2a038c64f01b6187c0f5824d060a56040384305803a003401a8f0e83d7036c09880c70d960c8caf89269060a07acbd484d70e5907ae51d80f303d607a2182d74d06150936135984c81b7036c01589d2827b448c1fe40db827a1b2c4f880db002638fc19940db810a5dfc09883a50d96350c4f88891027a330c971831f0d86031c39694652c92137c24084e11bae036c104838501ba3c34557413d912204c43618f2319ea5d346618085027a3b5c05e89f10c3a2b5c826946524dd04f60988f233076164a098d5fd0615031e0988543026a1b2c1828355010a031c28497a9027a4122063c305049a04c42a38543018e04d43658a3b197a24243af84db2c990d56063802b049a1f32185c02b0f990c164e5824d8a1604c42a48547060a093430f929f24e245f4ab586fe849b04c412680c713e10c16098824d018e0c1430f89f0860b04c40d380c7049a0c141a686fb0a16150c09a93210d0e183c1f7902913e10c1614789f0849b142c2a485470a8604d42b583d50c3a44cc3288985014601bc1fd4131860a04c4045903f018e0c14185813113e2069c04592b50c3e560403682df049904c618592b52ad63afc381868f026245f2185c3d911065ab2182d2e30056031c3e642d18d82567c9498903015e0d94bf842418d821a74bf986070c16186c32497f114aa2b8cac541119e223d4a063c69d018e186c99041038d964a2a063c0c7026a1b2c27080c701ea1b2c08181111cb60bbc0428e748223031c0888b4515710446063810323b604d408889d130124f0c185830716e62774a4d890a8223031c08191db0d3a04d43658c3b07c225bc8d091af0bc64bbc072880d101e044438687d304825b6cb2d86c304f2063c69a4111860a27740718bca820704d44bc40c790a2500c2839641018e481490785a5232a5772063c6cb02063ba42d29195018d040e2329178818f04d430284de805300a408180c70caa188475684d10ae259ac34e86e508c25922081c1030c42031c07e8ead0caa3cd434e84d9022215fc24680ea8223188408182c50cde3cd4a4a86550daa5924081862101fa1a7478b8f77241a0fac17140c78b020e54081862105a21af436b811128ce484c07e835508ee1a74a3580c688930a4c48244038d3a15fc78e43558d3a0b343cc85850b8a3c2a088c2d1072a040c31081111fae1e62088c2d10d7a040c31080fd072a303423b88d123760444063c0c705c90b4e2018f5c85a3188422481031eee3cd459d838305a50b1600990bb2aba160c84741038b020b1434e810305a218a42d492090b690b1616882c50c5216a4ae28f3506aa14641f585b5ac6a0e521aac62922b10b4631491592b8a118436b95f71e910b167f08f352bee0b4c66482c51e6a392a162c6292b8a57dc7a88aa51e6a1a748ae949505d20d5416892a300520b148a845b39ed616d42d98f628bb70bec18245bda28a444a1d8c4c70b7a27ec64483b1192d16f626389cf0e8627fc2918a0c8b7714ecb2344b9894a213c04442af855e297225acb9d03ea29ba204c4b50a3a102225ac453174e298c7a58b90892b4d8407280d088f70c24506447188e21a74987447190a2078453686d3101a203c38687d318322f54b6d965b1df609e40c7851b049a2de2229c6ab17e511262d3868d29fd100e67d899a85a70ba4a4a42778c5e1b9c2ed857d056a1c6c2de92ed04ee43146f0880d03f21f9c38687630b7650ac20180b90d110b462c38cff1ee218ec34d9147256612549aa892503910abeae08b8a85471c04a2394f085270e741e08e1c8257359cbd540558c4246544e54033a17646ec2244007800e00ccc22812b222e00cc003853b100e1ec436582fb0526321c02a8c888527001c29d88070efe21440e982fb025600cc3d886cb05260acc18082a30c060b42151c53b100e1ec417d82a30d3a203c3e9880d0e1a0214157882119324cf431488df2a1218b41948cc31df6148c65342af860e0394a40813f0d3a2c84314804d2a120ca2151c6790d4e200c64c4293800e14ec403885105f604ac019857f0d3a1b1c3d880850d020a8c14982d1055e114c41088c919321ca40f084232e0e326c3ac98272a810b46651948119590a4e2bf869d0c4239a47a882e2825700cc003853b100e1ec436582fb09724684b548055885e4fdc002403380aa272c003885105f60154b1f808503c200cc289850d0a0e0a4c1948e6919260c24b548759140100ce42881e103a6001c29d88070efe00ca02ac51500aa4aa4664885103c2001c29d88070efe074c17d880d0e1a04ac019d07f0afe1a74363829300661a62095c05b118a)))) (q (q (ReplayFast.packedGroup 6 0x2fdc5f480dd0222305206ecbb3054e10bc2be94d30d062f64b9a89ec818f031c06e81050d6e549435b8c950d6e1afc60d85e70d825f3492740c78d6e2cb406381119992039a082c6b71949037606e86b71999037623b80c7818e1adc3ca40c781ba031c35b86bf1836219c082842f1949041635b86c1249d037635b86c321b1031e35b952481131b0435b808881030bec650406baea647ca013c0270d7e373c2c3971d2bfa1924040808f00d61a6c32a80c7273a121c87240c7acba13cc7ca40818d7e192437f83410ea65c742c38dcf0ff655ba035c0270d7e192437f83410ea65d5cb8f8b9b003a01ac0d389ec80d719243a9801d0a96137c687898d1f8101866fc812d2e1a37fa013c02700d60184b0e875701020c7c9b6801d183643647a781f52a4a12d2040c01d069236cc06380812a2e0b54bab40c783ce3a3a030c06b00c2330c177406180d60bbc971817f004e07ac4488061035a45f2030c6510c9e01ac17792e302fe46f4013961d0eae0d1400e8f1b11222b7c8be8df31e82069c0308b5100964a0c6fe4093925639c2035cead00d61944839864f237a1adc32a8027112242e4bab917d034e4c5c1a091f32d0607ac02589051e3648c4b24915b1d0a09c4095406baea64222013c69d00d61adc0138cc31ea64f2ca3082650461009e013806b20e658fc35b97570ca2193c8de8327034e024c30d869d0dca193c32a85810c361a7406e84d10a32031cc1897f104821bc42d640dd8d6e195426c823d0a0e116c11897108127186c35b86552c7e1a74b208251222a078c0499178818f146416884d881271184ab3406b804e11dc2c0861b003a306c68788510b4e0604aa380710c9e024cb20806b0342069c193406b803a41e403581308127160430d8f510b4e214434e80fd058a21b40f297f1071a4c8477f976480e316cc7f24027834a06b41938f530b02186c7a6401d803a009c314964100ae002c2868071034a06b4193858124123d4a038c027003a590402b850d001618a40638071063e47c434e858122f24824bad86f1022101c600e802700ae59045a0800b2bee031c1a6828f1c8a5d6c8bc4057803a009cafb869d02b2015c14780711c8a119a038c8510039015e00e88510d96037469a801d004e18a402b815906460c8403883410126069c87a826f3009024e00e802702b218a406e90c12bee024cac696fe8127058403880c702b20d040c78027003a078c314805706460c8406e96410d3a160482e95d9020a46f478a81710a3607b43fe971d0dfa1464631860b07ee110c04997e9094505c600e802700e2031c736815906460c3406e95f70d3a1b2c9668c592faa1b342a8880d100a203c37e870d0f0e1f4c1d5921f235e1024a3d82fb1c12323420b84da82c3510c01386cb03da4ee417f8a1e82b30374365815930a5041608291ae82b30564013828f051201c438088910a99056603880dd018e1b2ca23925080e30074013868d00e25712084c02f02d2066a038c01d004e57dc34686bf2bf601c41478e4503c21ca436080dd2c82031c36596ff0212040c36584b92eb5042623084d680e3007401386290d1a1afcafd80c700e2183c0f086c101ba5904ae295a107d6042428c813188c2164a084c6c1003a009cb2086cb2316564a06ec0dd19860c7cbbf801d004e5904063963f0ca2042400d95f12f4d0426013801d0b020374428831f0d86031ca23834d04765d6cae240dda5c60c7c361801d004e1a74063841701ba001c7149447287202441a68f0510a208ec08487eb18c5037636180c7003a445c7368027082e03d406e80fbac7e1eb2013c01d004e036e88b89ca81272b8ca9e40278126007434e80c710a2009c30d85812f7a45ecbf9904320ae1a6455095af15c6454438240bb8afe02ec8ae85a6804f036c79180c70126007434e885101f64334382802681f70074bbf8851018e212c43640db818e00744288171004d024e4e5801d304e0074063885102e2565c038c6f70d861b0436580fa804f42ec550401d80e200740d083230125007600e802b004e5542055c16125ee059201acd4d12525502013c0270069020636083450101024e00e8ce4810f50ec380403580e2031c30f8035049e0d3430b95810c9e0f5c37f89b10e0500d600e86cb05de01c40d3861f06920a2406d805f22ea145c04980a2804f08a401a801d005601c43658335004e069c93183410c3e3c9c8ca956b22fa152c3c8840101265d8c26d815902a23e1474e8ed32e063f2c055816f04b20a1a013c071049e021c0138093811e545c8be86850d0e05f2013c071026201cc03c824f010e031c3718093004d05f637e8415167d009e0798026826301c406387310a2e04c40ae805f197a00ec0be42a1991e0bec5e9402787ae009a098c071018e1cc428b954f0127237402f4087ab021b2cac94035803a01c406386cb10d606ac01a80871d3214f4ac0974b0699021e19197a4806b01c443580c713e200d4043832127123a64037904a810f1b2c038801d2f4900d60d5851110d60c8c41e8f332f39007603880c70d865dfc18f92e31986007443581ab21de5d34a9c824d2b0204c44f8401d80e2021c04982a1003a003401a92aa8543024c03892e30542068466181a71e6e55b4bba92c503d6017a150c093010e01c466192e3063e5dfc36180c7102a0d3412694d92be2) (ReplayFast.packedGroup 6 0x3644a708cf8831718fc0b880c30d3a079c0428d970c7e05c4061869d0d3e2b840c5819b135244620cdc18b010a0ad40b886850d16068c16e8f4f0686066a0d1c63f010a0ad4146817124f236740cdc63f0d3a240426289f1066a082c0cd881f205e146c0bb825f0ff23d9c3b284410f1e0c6c51e419b8c5a43a20c5c63f0d3a240434f8469098a1a8c04281e702e21a14345818b067e0b94086984f0d3a18fc4f8887d14d241ec9b983cf1595062e042869d0d0a1a2c16e82e11e9e36bc186848f04160cb46d585b915b5030e34d869d03ce0bbc6c78f4f15be082c01580c282fb51943b683b91b7905c613382010022009434e869b0d3e1b7c57283911b7a19bc1d78dc082c308848d89136827709d4757412da6c2039457d41118b3624c2079d0551e62161caf540e78e521a7406386c310a2078480f955d2edd0366aea83b7056d035e478826c818f022406380e707c6007468e80d7144604b206bc13b01ce04b466480f301b207fcac6801d0d960bac7a780c702c204fc66886cb01ae550463a8c5106021b445368a2102222f2a06bc85103a61b2c0b886a90da2203438684f501ae29b4510873305f20aba06bc6a90da2203c3e9880d0e1a201c3bf82a506020acc06b92fd020a0394026417182e21b44406979b01ae0414696870d09ea2eac61141718d4a30b45cc413b818e039c1f1801d1a3903660738057011a0284328817102fa1a742c095971ea6089438282310a2e4b2c09d809708861a6406c816320b6446c2d7417d803a19440b881610e1505c6050861f2dea08848169741106e44c4b94416181ce007402b863d2c4e1bf40c592472e3d039e06380e7025a4a1c23b801d02b1039e00e80e711ca007499e80e70d9600740b08a21144e031c49884bd0c3a14ec403801d00f224a48e981712d2a386a0b8d2d917f9058607380c7003a0bec19484bd010a347451397352695039e00e810501ce007406384f5097a015c29d880f0fa620343868085003a51ec97e415992763474042933d0cee041619c83011f25031e0828089018e04b40ac85112a2e0074365870882b3144400e8f892c8235a2082c089025a041428892aa820b5d3409a82ed04a50376a2d83071669031e0448057018e04b4192974d00ae213479a85110e5e103c915863f0346028ca24806d2d19031e4268511026a007440d863d2c4e186490386fd2e8214fc917915303525c9c3384089803a444a02bc68500ae041400e80892a26444a044c105003a015c34280890c3654244e64089820a022406380dd0d7e1b040ac845317aa127c6084159820a0074063808901ba1b042f4909127c62ba4a2d413186062bc2082c089018e037435b8bd9020a1adc35f8c1b0d822fdc3568c14820b1adc02b982713d9031e08280c7003a015c36186850262544c22795228263031c096c01d144d041602b86850c365424063801d2309037635b80dd16b6037400e93c081bb0374073c01d2679037602b80dd2a2a1adc9da40dd80ae04d435b86c30d7e1b0406e8c1b1a4e2fa46298d2f10ce2af206ec0dd00ae1b0c00e844f0a221a14a8b93c081bb007466f408980ae1a14187405781ba015c0828c750602022406e80570d6e041435086d10d8631d4aa083e30d7e1b045ee8be317ca11dc51085e302222f2c0738bdf0a3a1e32088c80d0e1a2eac53041058d8603741f186bf0d8204140888659025a04c4a098437182104c606e80570d860f8c096979901ba1b0c1f1812d05f61b0465480dd0d860f8c096830902221a8404486d1020a04c417d86590e1e056435f882e82b30c0457d413180ae0c0466c412d8d421afc04480dd00ae044436881050d8204b4498815902620ce20acc65914d904c640787d31df6596c0b68425101a1c3440387b10f525994b6d862d2b7a096405a833b1ea62eec1e386132436470c4e4948e825b041406e86a10d7e022402b81110da2201c3d886c1025a21440e9842f08a64d842f1844d19d60c043f28cd482231b0c06e83e30222015c51284772d9d044606e86c307c60c0402b952300ae11dc64041058d8603741f1805701121b043508105022210c40ac86d1100e1ec43e2845106da5e64218861d0261056604480dd0d860f8c082811108621a8436888070f6204b65d884508223015c07386b7022211dc6788a208223015c07386bf0d824ea46a68d511a7233bc1cc91df05f23152082c6c301ba015c30e80e707c6022436086a1020a1b4440387b10f8a04449d4845106da04b4098cced13724f3a096c6c301ba0f8c02b822682231a8435f808901ba015c368880d0e1a201c3d8810501ce1b048bc836d2216418c5f68d3b19d20c242f1901d145633245af410581ba015c27a40e78d1a1a3c41c86f523cd037635b80c717d2037451080e708ee3052073c6b714de1b0c35f8c1b0d822fdc2af8b9c81bb1adc36186bf1836031c25a8a6f17d21b045fb893101121a342f380dd160209ec0738bd9020a1f1c3fa86630c5a187441c860f2032300a082ca6f04f6306c2f387d50ed2284410d86111829039e13d85e729a62be460a87f30fea1ec43b4906304360db40e985ae81bb1adc0638a6f0d7e306c4988be90d822fdc3618b9d01121a845d980dd182a04145ec842501ce288c601851d23ca3bec17a87d10f163d2a082c6b7018e1a8404486bf183624c43618b9d0d82)) (q (ReplayFast.packedGroup 6 0x264c21081c30bf24b5c1bc81d91b5208dc3e7830701d2477404c856082e3019c054817104da0c1ca89892083170124559417182e20bec0248a8882e30124532414b829602e4b9780a882d702e4756840482470e041c48f0c82332c3449080ff16bd02e608680b918f1043617c8301175102e60338cb7021a02e405488b5021a04642be8cb70056021400e82370d46562402f411980ce05ac08c80a9024605c428b920d08f905c665b810d005614ec40380850b2202a402f83bb03a6302497382fb3055048e0338119196e0434015808501522ffc60081cf17be048cb9897e3179d05ae0338119196e04342c880a913e2145c9069432823332dc08680b9003a08dc35180a90232074c92e836d06e620dc0a5411980ce187c81e805e8173019c2c880a913e21874a848233305202e2062c6a3111a20148158633101e1f4c3c3880d0e1a201c3bf8427098e17f49ba93791ade1e342b386350dd6148c52280c502321aca0a1d0bb0273160430d8195002a499441a90ea821b04341218139196e02a46648229003a08dc351813f304e05ac87b8807101a201440787a90e1a40ac3e9814302e20bec64583292cca1094b6d87e50c6618b431a82811ea60f1c1f289cf06ea018c293817d8e42184a0b8c0a9199224c45e787e506e24c7c5ef416b827217ec65b414394ca0bec5444139abee129a086ccb305f62ff205ac0b50b9d042e03391768187317c0148c60817f019c363850f010a187463583d122de5fac6b283a30c5a193440f832d0a360c3497d8727053606945b582d90ae6063410497e709b902e657b823317f902b60148aca815302a417d936a815328041848ba8810302e40cb856680d30724b11406780ce01a4bc0406780d21a7434d80812e12019c4148da480cf1a6c04097090d3a019c93988291b89020604080a900d202046cc82111b4902a610c820d1b39019e04080ad2e12019c6cd865f1b39019e054869b010202b4b8480bf0b621a74b1587610e4220a4a328dc500ce0ee439a8dbc817f364c32f8d96815b02b4109820d1b1502b60348d8d04163662054c08100d21a7434d87571b4a37146ce820d2e1219740858dcc810301a434e869b0dbe07bc0568757250636946e280810152365c125821315be294c5288a4f0cba374a054c0690d3a1b7c0e080a881031a7411481e7010102b605f80ad28c902fe05f80ad0b9637146e6865d2e12084c9398d96817f01a46d280ad80d202b41e08da0815b02b432d865f1b8e172c39240ad84325c22033cd9700d2369434e869b0dbe09446bb892315be27c41ef80668157046c48240a9a766079a034c0690152415437086df015a02ac92640ad8d3a1a7c1c580ac815302a46df83c11b8102a6034869b0d3e0ecc05440ad80d21a6c34f8d1f09ba36ec1de8dc881571cd41fa40a9876a13746e140819b3e08bc6cb4069810202a434580ad0d0a030c16e8345017e043403486e10d0e1a6c34f85d50742123c24b85731a5622446e4907b0155030e0408343067e030c6c3869b1b5e04943ad40c381020d0c05f848b11f102fe05680a9010201a4342868b05c20cfcb1440ad8152020434d80ad068a0b3405f8d891afe04743ad40bf815202b41668081068a1a7434d80850eb602ac31f81e715be361408e8d7a815b02a434e869b1b660214056863f033d02b634e869b03ce243a054c0a90d3a1a6c0cf8cc481571a7434d819e815301a434283f0810302a4055863f010102ae055869b05d61a7434f81e71b1e2b7c01681db018e0cc457083131b4d02ae90a829e81531a14345869b015209a41338cf28153020431f90850d3a079c370869b05e61d346c3802d02e22402040c69b0d3a067c0404069817e1a7434d8757015a36cc1a28d89067e36d40b5869b00d2306c05f86870dbe05f411482890156027caf890452fbe5a946e69283289a062c6ce8d771b2e16e401880a91b820d8406186310c6e35d2061c263013e11cc400864507be1e4c1ee84e30a8a14c46e540ab815a01a40be8289045236cc1a28d89067e36d40b580bf01861b8434386850dbe560420080872fbe1504941944d031636746bb80ab1b2e097c01880a90272184c6c187210286018a0bec69d0d362dea056c0bf0d3a1a6c3ab808185e636ca034c0bf02fa068c0d686870d3e031c370869b0b76201c3d88069144234cc1588d17236e17746ab4069817e05f40d1869f018e16ec406870d100e1a1c36f91b12fbe06b4a268d772506367413c935f0cd2020403480ad15fa29ac0eb819a815b1a7c063817d017e068c34386df23625f7c941823b309e29aa034c0ad080e09841838309056201a4391871f0ec61e8c31c86a3254e076498440818d3e02045f241eb97aa0bec64841ad82fa1a7460882fb197d068e34e80bf0d361d5a0bec0bf0d3a1a6c3ab86870d3e031c05f86df23625f7c0be860b1b9a4a0c6ce85b90ef637020cdcd9703171a74869417d8d3e031c05f86870dbe5a94307841b28c9030e34386df00b6017430a40bf818602fa085c17d1b8902fe34d863f0dc21a740f3874d05e62404016810b017e361c0b8c11d024a06646be8daf15a6122c2ba410b8d0e1b7c8d8829681871a1c14a80c322c2381a061c69b0d3a18fc0f3828d02e21b84342868b0d3e030c0c5875b15be363c93c833f1b0a0b940908125021635e46ca8f55296a) (q (ReplayFast.packedGroup 6 0x8be0339598844f019c8b3422580ce34da110c06705c50806033929c83df019ca3f409780ce025a0f6c0672a110776033941083b7019c9cf41d780ce10a20e6c0670399000e0338002839f019c8c641c380ce48da0e0c06724dd06b60338246834b019c89141a380ce415a0cdc0670d3102de05b89fd01ca2762081c4e9283e158a074c2c310a5035e03386931451031608880e900aa0114365819b0c020bbc0d280c501ae012408184e1034616947d441a380ce180418486cb05de54240d188e90b6221d490541a380ce0c24063950911f623fc36986a3100e1ea43d8800b034623ba06bc933033503160cd8933022201540cd80e903a6011402480c712fe260c4a180c5060e035caa09515123906960ca8111094a133426089792106035a0cdc19b099a24120cdc0552896044407481d300aa0114365819b034a07040d688208383332400582ef120a03d448590fe835b031c0d686a30d522e220d6c2fb09290696b8480c703a61b4c403877f034a06b4351890505b62a9a0d6cc4b1a064ddc4b941a583a61b4c403877f05f6203438687b10f52031c48281a514fe4ddc55f41a58d463fd454281a388460dc4b5c9481035a0f346f3419b808a01540748111032a066c3658a21018e29c453086d3101a1c3440387a9034618b47a983c7035a069452f41ad86e252da0d2cfb500160264b55893083474adc3308a5f084e002c42e419b8d96288436988052056031c52c8a7103361abc52d419b818e29c42c08a590d960bbc136862d0c5e3d4c18a8a6b24ce072452d90af25220bfc28d8a6313664e5c86d849b1992410a0cac11101d2074c02a944b0336065448291250da6201c99f819f81ca4efc9b0419b8222257a0cac6cb00921d6a088c0453016065408884cd086a23d2088c0552896066c0ca80550da6203c3e981110612067c4e1804911f5044602a826d022224c4bd880491365067e36582ef0612286c7e2419bafb601120cbc0670dc9065654f80448263130499197fc81d3214402240ad8a12026202ac0450d960154afb89e305d602b202ac0450d9601540638d5480ab011402a95f70b7903762c091111eb60262022c04501d2052c0ca8067078a113ca898a130d520df406e93c10bea5bb206ec301026101160a5837d01d2065402294c102964c7c2274045829617d406e819721ee201c3ec88050f0e203438687a90d4603a40ca844f078a14441b980451c4216742bd867f00ce0c0490684cb307a108c30f8d6f07d2284c19b81dd05790376033814b06fa03a40ca83c50bea113c09a8e632a260264181830101ba284cb3f93e3123e10cc07f8373008a4aec4bd8b3c832f03a42e3419580ce052c2278195078a066c074813506fa065c0cf9513297e368c81b419fa63e067a0cdc14b01d24cf41bb84c1078a065409a81970bea1b2c1be838b24f6336c09a82f1065630d47cb41978d461aa461f4195829617d40748099032a031c99e84c10bba1edc40792db24ae30fa0cac14b078a17d422780e90d96065c07880ef05e20df40cd819f034652fc1b98c390d9a201c3ec819483475dac26785c32a7645fc8ad93ef0b1a1b14a6d96f0833f133448c419b80ce052c22795130789065e074814b00ce0f143e48c39089e17d4a89896106fa1b3440387d9297e0dcc0cacda30b39063631e86fc82973474074c02b0296217c074414b82960c2a0c5c0672115052e0a5802b0d9605c41779391263e1b2c1c584e11f5505c603388b482d73becb2d808102da173a0a5c0672a260c2a08cc0672a25043603382910c4a2ddc990809881d300ac3cd40b9817200a459b80c38bca259205cc0b90bd217b455140b99836180469640ad8b0245e430d97e91a8501a630d91c900d102a68ae8d42813310140a583df0172195405484d1015a108406180990b220dcc567892c8133090c05c86550152134404c814b01d20dc40c540e9818602b405c86550152134435d809902960f7c252816b01d218a47c7810d15665c245328acd1cd617943da87b10e1a529c7fa8236821b012404c40e982960f7c06180ad084202e432a80a909a20e2c6a98acb0bfe3fca061c14b015a108405c86550152134404c84a502d6196401480e91a46030c5fe83710a6e39ac18381d30f6a2d9caa587ab189d03a605c8655015213440a583df00520e2c1b995f703ce38f479d85f9096d02b60b8893a815305c405c80e9038602a4498810d1a9902a60a58421015a02e4074809907be05c401380a902d6195426c8515142a0e74232811d265d02b605c80e9013202b4253814b07be05c401380a902d6195426c8515142a13ac1ce83bd08ca3a9a056c0b90386012405640e982d602640b8823701d22e4c4988bed0e722ea2074c17101d224da086c171015202e432a84d90a2a59045b240e9813201245608099009208dc0b8854f02d6148c53b814b084202a40b58099017219540b884d90a2a285407f8eb4813302640b8814b01721954252826d12ee2644268890501d2264c0e185f906e6076445f95790f9e5032074c0b90caa134448280a90a2a05ac50a814b02e209b41ef8029132e17fc2758fe1060e046204cc0e901322412074c16b128902660a5844b02e20f7c05c816b013200a44b6826d132e17fc18389210c523e3c2b294cd132902660a5837102e202e432a84a5021a02a409f826d1322) (ReplayFast.packedGroup 6 0x86c03c85171262007429d88070c561b2c04c825117d6006c6dc854f17f6137c926900484a312f44944243843608fc28b825f144a01b449886a30486086c377823f86fa086c0368931003a14ec406870d047e2894517827716f20944b71862d084e17ba128c6a3048743f404c423f86fa086c03689310a762014815862b05222684420809916ee24c400e853b100e1ec45f581731d8908ce4f78bb52b1e2fe210dca270b2227c406089ca841b0a8c04c41cf9eea2c9404c41c18a2e065a0d6c2fb1449063627d809882d71fbc04c4135856a30d4bd640c18a2e0a5a051d055284e47449e58d488137048c2c4407b804e40ea03acecb041a3b32037c623032d01ae03c862b05be094403a88dd273500ce12c82610435007e7d68fa709ca3b3a006c06f2c92007c037806b0caa00cc2b6853d0a7e134c26a800d2462457c8b4802500260d8c9b793170d6e0794a3b807b11c608c4844407b8856012c482897d06be0c7200fc06f00661954269964900f6007c8af407b888a00cc29f853d014602f403786550ada134c26a800d2c9248c48af80250046004c9b780c102ba06340f2947680df195426a806b0716003403790bb10a101be1c5916b10a101ae32a80330ada14f426984d5001a3ff4035808d088a01bc03d8f0301da04d4826862720e22ab40fb809a826b070403dc06f00d6195426a80330ad215b429e84d3026a023435b8e6d02d603d403d801307465922037c06b011a195426a8ffd006615a4037831882d74154b24406f8caa00cc2b4856d00a209ba035c65509aa3ff401985690ada14f429f81350d6e028c035806f035a0144952835b039e05740b5923d043a16040cd41cfafb25c4c2c08096835b1874855406b80d6195426a80f5006600340f3818d1e06036444c86c9309606a62fc8454831b079c07a832511321b24c2585f91e820ee479d409b81ea036414989d104da0c0c418406b80d60e1c32a84d509a6003409a86b710a20b740f2406b8c4e1954019809b24625922019c65500661adc26a818d03520e2c28785751852063432a84d503520e2c287806b0ae906a632a818d09a600ccb4093cb0c5a1adc38084d5035206b474c823301ea002c013916b20c215d458f931708920cfc17641ad8d6e00cca7f41a98caa134c26a891511cd063632a84d300664f2c35b9649026f106c16c4033a7961adc380865509a604dcb2486b70e024c5c163865500661a5426993cb026e5d34abe84d5001a57240c68e8507162ab411380d90a1e28cc01c85750486012c0b186c8831b1604019c65509a61adc38084d5001a04d40c693170582066c157803320c25f24556418d8caa134c35b87012796592409bc6b7284e4c5c16081ce818304d425581370e75003673084d301825f5c93f91b50f66003426980c12fae49fc65e83a281830304006856f035a04d426986b709aa0b74b2081a88183135400680c10a2206b402040c1801a135406081ad047e143c86581352eb65922060c00d026a134c35b84d505ba0304b24970f03190306006813509a61adc26a82dd018206a6b24818d871600fc556850f0c562a4a060c4d501ea003409a84d30d6e0b74114802905ee59242d18e8301b22ae41f085e50182387422488f31dee3ac48d98e0c8183134c35b96812e9a09d2006c00d00db143c132400d9cc2134c036800d051e023c35b80c12fae098c32483228183398426a98472c910036730806d001a15a47fb86e322ea111435b8ebf0146063414f400d801a025429e80c0801b134c26a81a9001a007c1d18265071a59220d4c4450d6e028c23f9572818355f49e586b70e0203040518f2b2ae503069e586b70e0209ec20e406d8d6e01b412496072e5a03040d48ff7140e01b4b0386b704925cb406081a90e020c9c96f9572835304d429f857681831954036926b09aa023c03696072e5a092435b80c1004e15b40d48701262e03d435b936505d2012c16089051216098c06c40c1818201b60368e60864f028c92194ca80db01b4286850f0dc60c9c26986b719ea592401c908f07150c9e03685692be50c96b2a87ae8643004c143d15f2c9101b61328a071cc201b426a972d0d6e11d419085750a7a0a1c01c838b0c52423a143c6b72c9245a4beb82872dc20b62143d6492fae1adc13182872d8e0a52191c6b72d8e53fa143c0f50d6e0a1cc1088e3009610ac4be890512160d7c7164321804e2602036c4d52a2a01b4820838b06335cb435b8475050e49fc6ac80a31b9e0ba416c8598850f33d4b24416b82ba569c10e9671155902c618c80b1050d04f677d96652db6104412c816a80cf019c09e431f80ce508a18dc0671e390c56033898a861f019cba2430b80ce1e92182c0670f750bd603396a085e7019c7a342f180ce3e52176c0671e590b8e03389628413019c10442e180ce155216ec06721990b6603390e485ab019c92c42d180ce3dea167c0671e1504060338100859b019c52b42c580ce545a15bc06706a50ac60339792855f019c38b42a380ce4c8214bc06722650a560339408851b019c7cf427b80ce103213ac0671be909be033903284d3019c207426580ce4122131c0672cf9097e033920c84a7019c789424f80ce1732125c0670921091e0338dd88487019c422424180ce123211ec0672a8508de03382ce8467019c40e41d180ce0742118c0672c01))))) (q (q (q (ReplayFast.packedGroup 6 0x26402285810222031c30f8007009a24c405a89e913de277c8eb96d6816b24c400389cb008a2b6408880c7009a1b2c05a8b9f183a2fac0fa96d7097a3d3c40382eb0f6257dc06e40b5813202d403bc007009a2e3c5d2871117c9019ebfe8451013210b46ea405facca0ca201ac5eb03ea441cb6b401999825b4464740078056001c0a580350032001c02f806703ce02ec51d86191555019e015800700ee00d202fc03500da001c0a04035800e00acaa88035000e05c410d4035800e00acaa88007005606ec30f801905560aa434b853b100e1b1c04280070b0e00ac49d80350f9a04fc033833500be074c08081e9007e00dcaf280bf05f6323c6608c9f097a067c57d40bf901e1f4c0158be3182e2f4c60984bd23ae596ca81809880cf001c0864035800e04f200cc007006a019c00c80bb8d9627c44914019806a00643638dac80cf161c01a80190d8e066c29d88070f8a0214003802b0d9602ec4c480bf2f0a019c0818923003a153c26f90148207026421694e519fd02fe00c80bb0d96135c00385870c9600d40ac80c7005626240f386c704c618740cd842d0a76201481588070f8a0214bf5858b1e8609c40e78ae08177192c00c86c704c600d42c380bf0176162c68940bf8d8e3aaa05dc61d006a006429d880d0e1a1b1c0428007009a00ac3658923003a07b4bf580bf0c5a2df4a4f8d70806b00ac003803500ef04643e64035800e00d403b80bb12760064003802b0206148cb624103818e001c0e340bb806a001c29d85870d8e066c21680190c3e01dc063802b0f220414223810309f213c405d81bb8c76471c68e40bb927600ac30f880f0fa620148158563031e02ec42a862d2dea1284b3b87cc8207203c3e98805205600ac0814105901e1f4c402902b100e1f1401580991a92139c1e3810399fe46ac31688551aba02ee68a8efb1ae101de2c386c7033600ac08287cc806b593c00c85870d8e066c216853b100e1f14003864b006a10f4bc2851304c602642c583150b7e019c03b94e52349019e003802b0bae352201ac61f0b0e1b1c0cd842d0a76203c3e988070f8a00ac06387910436145c03c8067017602646a48035209e040a05dc61f00ce0f540e04019803202ec30e858704020264a5580c7044a1b1c0cd842d0a76201c3d88007005606ec0fd851700f20b2c06f893b1d8a434469841fb818e201481588070f8a00acc2a8b25127506ee00c80bb0b0e1b1c81a819a8177006430e8587000e52ac01582010d8e066c21680bb02b207b44e9415980564aba05dc61d0b0e0264063853b000e00ac86894d48033006400383d2803300642c3820129561b1c0cd85870c3e001c06386cb00560264216853b100e02ec02f81d31276434464186e9182e067c4d540bb800e056200cc0190232001c10d40198b0e0804363819b000e161c36589f1124633fc00c9326800f001c02680490009001e005861b2c7e0314003853b100e1f14ad884730d8e021415a85870b6221448bc8f51307225e405485830f5a23ac1bf82cd03de3ddc88d81bb03fa0c6c216849301320f1c75d8f7f1eda13b412d81fa81531b1c0548221058602ea132c2ad0335090ebfa8b52800b1b2c2ed8004835b06b4660421b80561f320e3c02b2ef505060159550827b0074086c02b1a3902d625e909d101e1f4c40387c50f620502026c02b021a5a2408683e70436013406381c70ab61b2c00a89792e12512c06381c7021a1b4c406880f0e1a1f4c17d8a83152a0c1cb3296db2cb63bec29285270c6a0c0405a404d843604fc08681c70222131c042853b101a203c38687d305f62a0c98a9709060e0c0409e804c821b0434c09931f2c8904360158a693022031c0e3855b189a29c44d9909d101e1f4c121885114be0434b8484251df65914834851b03c2078c1c98098821b031c53881c70ab6313484e8805205660444d98d2d021a5912121d8111366086e6649644838f071c498964514b6046429a41c785f659141f3818b82320ca2082c43908761a4c30f81c7093900ae2c88045043600ac0c58a3b263e090a015c02b010a14ec40387d903a636da015c105043609940158243003a062c30f83cb093a09bc0ee805f03a643140f5426f8486099410d818b020a007430f83cb093a14542c8807d00bd09960c58bef0316291a12ccee9013109461b3819a8487090c227821b02320f12121c08504ca0944121973101a1090e121810583160412128c2650a76201c3ec80850316086c128867713aa074c51d81191275094610d861f04b20cd412880c707fe099429d818b0b221b2c13782fb05fe2774510811904ee24ec5ea977d0b0e2f348eb809900be32f428581ef0a8201ccb3a944902c246b2137c0c703160bec5ed425984ca021412c9731106509660c5984084a3090c99e8251010a14ec40387d904b2074c121818b043627541348a0e84cb090c99e42598436062c51d826904a3062c121859102b1090e29d8807010a062c02f81d32af213bc17d97c0847f094486e807703d1070631583fb0ffe0fd20c5c21b0c56070410d806d0c56466411f86cb03160bec121418b847e0df429d8807010a4b9c0ec89bd047e0df429d8807010a4b9c0ec97b906fa14ec40387b1043618ac762818b0131090e05b8004847f090c11f911284a3088cb34424382e2086a11fc37d043601b411f82430dde) (ReplayFast.packedGroup 6 0x2e9403b853b100a40ac00382692bee2efc06b8bb92d222f72003c0090032005400e800500662fac03b853b101a1c340038be50056006c6648bcb17ce18bc97696650a364cf474c8930802b0054019c0090c3e465400d40158032006c17d801500660074003802b0b76203438680050036002400c8cc905f6321c65080352da2328a01ac009000a57dc99e402b800a0024003804d010a17ac2fe86472bee00aa019c0050012006c00e931f0dd10056c138328800b01140028009003200d429d88070036332442881d3008a24ec25e8015101e1f4c402902b101a1c343b587b10f5202140f0872904520074003804d009e015402f8bdb2cca5b6c77d965b0c5a56f401982810a3605b47a983930bc20f1c04c871f238621dc762405f8012006401a853b00362144022893b002a07842c087290c3e475c9768aff0131013e05f8bab2cca2f0c3178bc8808b006c08c8008802b006400d98270032006c00e86cb000a00545104005806a14ec40380090032006c664885103a624ec25e819f000900d600c801b0012001c0ca8335304e57dc0228a250112002400c8a25000e0074a31885103a608a4026929505f6331c6678329185e013c0fa946d006a095c058404580120064003861f0b0221440c086cb0176001c00e9463009a2234406870d0bfa002400c81950036609c19a8cc910a2074c09f804503d6015417d8329097a04b202ac009003257dc00d98270896160430f801d000e3074911893123ae11c404c404583ea011417d8b9f00aa2e32022cc3306525b44612402b8012187c00c8581000e006c42881810d960bac7a7801d160e08ec195804d13324f2200cc009021a57dc00c802b035900ee28b80791a0e011446e81e9007e00ec11f82ca8033006c0048119003a001c02685fd0b76203438686590056017cbbd806d01020bec65f80190651020649896d1182101b601582a080bf006c0b88008808b187c2c796f504460584881400980565544365801b003a0054c13800700125bfc2dd88070f8a21448d180990a2e43ac1e3804528c6013402f91bf025259d488d95970c5a01b4772808105f621749a88b0281030ca49a88b2e80db1b2c00d801d002a572c510405f808a04444104009808a044400486cb0036007400a9827000e01b42dd880d0e1a21440e9804501022d645ae805f16ad0206003804d05fa309c651817b1941002600d801d304e001c03685bb101a1c340229463009a002417e832901022be47728c910c5e325a040c01b0d96007400a93f880131b2c00d801d002a0114003804d00122c545c28b7f1655002600d8a27304e1b2c00e8015000e01b42dd880f0fa620143c3880d0e1a201c3d4885121d60f1c19a804528c604fc026800916a62dd45c08b2f16322e1c3f296db1df6470c57d96651e9607cc1bd808102ee018c318817c8013006c00e8a27304e001c03685bb101e1f4c4028787205620343868335008a518c09f804d00be2c4c5948b6f169a0a9c0f98317097a18cc3f296db15f60af494b837b06de02040f8800880bf18bc05a805f163902d6022801d009a090cb3290f080db1b2c00d801d002a5152022c01d00361b2c0228015003601141e980678a2e097a022c02b2aa2006c060801d10a2006c3658143003a001c42890eb0b02019cb1f83db03de56fc00d86cb008a609c26d916b06ad019e428801d0c36006c3658013054604e2022c01d00361b2c02280130282160442897b52f4604e2022c01b0a2a097c0a0801b003a58fc42890bb2376446cbe595970c5a609c49d80450e263a02022c53b0b02006cc13893b000e5e8c406870d010a013422980451fb22892022c2832cca2d1a00ec01d144e006c98f80c68037086c2c0963f1396187c05a811101ce03140228067016a044429d82fb101e1f4c406870d1396006c10d806d141a27ec7fa8b6d1e6a57dc19483b113f10316022800709ed02d60228007018a13dc026860100ce086c02289cb000e03ec05a80dd22f214cc1b680990262468207dc53b05f6203c3e9880d0f3e031c79a95f7065245e45f0847b06da035c80b83b1138103764e5861f000e031c02282fb091213dc184921f05625ad497640b580ce28ec0e98045000e013406391a1016a16ec406870d05f60ca423d8309097a1a8c4fd8a0905b62eac57d40b5800e1262044c2fb20bd019e10d800b043645e442889cb154a1ca4b1f80c511d60134300821b2fb6031c00385bb100e1ec44bc89cb0c3e16048bc97e906da0114365806709ae2874803406d8612011601587cd008a272c00386cb222657dc510806d2b6203ec05a8a470a7620343868ff516f101b6044848900da444c4e5861f008a0224afb80dd056224c400386cb144214ec40787d3100a40acb548523291612c477d8bd481bb14ec402902b100e1f1404c848920465aa2036c6cb1396444cafb8a21008a1604044853b100e1f1430f80072f464444036809917f624c411991d725da2f9206bc85122f22a9479a87292c7e021436595b10036035c47595a122ba49142fb9452817f2f545ed8ba324ea2eda022c045016b02242444045800e011451d8875009a1b2c05a878101770bbc7a740b5800e0134593871115d90156b688930808b001c026802b0222031c022805518222e5c60b87111759015608880c71396001c2c0805514150116022800b1396)) (q (ReplayFast.packedGroup 6 0xebc800401f800a00444098655002e1b5475681ab003d05667f983b3003e3fa209bc0050022145400c8ead142a06ac1de83c1008503c60e697dc80873a9c77e811d120a084410b82191ec23ce485f8f8a803f006482a813705ea0b648af83a70142041405b8295195e0942008c005002e3ab40d5801910b20044bac97d72c91004600280171d5a21640d386550daa06ac2818019003e44a400880f12966094434985d526aa010c65780b681e300142818019003e44a40d59055016e06ac28a814d195e11ba05bc0b701c20f041de8feb09ca3b62070c3c1077a3fc205bcedb0772038203fc22f0095007e00281ab0a06056412c4011800a005c7568655018206ac28a8859068a1b5400880ef01e2117c0a6822f0792007c0f38f08803f57fcb3381a3016d00460d5851508de32bc0028515002e3ab40d383450792058ca37807f0022080c7844017800a3ab40d58019262e1b64959868f003e073c5ca80172b7e16620e7c00503564acc00c809f0752166200fc0050a2a06ac36c868f08de03c4938801f03420d2c1a781830c85007e00293171d5a2e54002851503561b64347846f262e1954281801902b244a400c859920aa053400f8142838b07141dc83b31fcd07167f883af1ffd06ae002851522b2001432a846508ba145400c8ead038a1b540d581cf0c5215fc88b8cfd0262521c0cd81cd04a60ab20e7c0c1000a06ac32a81c50daa3ab422e95c722b6161c13241c7884e244a0d5c61b000a19540e286d508ba3ab411781ab0a2a006450a8503008a012c9088132835700140e2865508ca14541a281aa82675c2448295012cde05dc099842714f1071600281bb80324acc0d6d5011a8506ae0b280512eb9067e00286b501fe0a9432a84a501ca2d2c3a48789024e470415f4195915a4b720c6d3bf0f9d0616959800482ff54040bf8f96830326744d7852308a505fe1dc8f9a82db05b443989a282db14a40b6417d88a631942918c6e82f73cbc1098f8082ef3ac41d98eb682eb05340d9416d8a3e261a02ecfff076a403202cc05900b9058682a810482b300240448019029a069c0b580bb02b2380a002c75b00920012082c0090209056604e90a2829712b47e39074810f1cf404391288287117c0a6808d0209050600c905d095d007e1dc801e827b0e2c82a8359038102d604280b5013104ee34a86910ba2106c429401b8b0258fc16740198f7a006c00c41339d0a024a085c1792ba10386770901109ca402a066ce6f078639c200dc7bd263e006a063c74b024d02de2d585a703ca1b8cb3a405d80ba02ea046c1331f79015e06695d0805725ac45440158056050400a86c90caa015c2b7808d018e2ae479a88993096079c2fc9419016d031e015814100ae005432a856f22b2186c0a0802b002a1b242ff8057011a612c0f38c0b016d02360a0802b002a19542b783c880af015cafb808c816f22641c58f3b06ee13bc4b5837301c22862046c0571e6a079c015814130962264364810b071617e479d804912d5015e01581411572015c13c808d018e187c0158141002a195426986c90e8e00340b980b705760f8435c83170bfe456404282ff1d1218b437982fb13c102de05b80d0818f00ac0a0808d1572015c36485ff002a195426989d12f3a045406f8e1d095102360a0802b1d5a005202bc34f0056050436485ff002a195426980df069a5cec70e896e806f18a409d402b8a2206ac2ba80df035646a4015808d017a50d41a78037001a0b9cac2403781be06ac288815f21061fdc09e402b81be052c0158159035646a428881430a22420c0d5815f0fee134c4359051023246a419f82e70daa07b401b80570096112202bd36d046209cc14a869305c24d5201bc1e7006e189c03f402b81be052c84181ab0a22057c0c2811910d605048f4834d0fee510414d826704d607b402b815905ce1b542699537018e48c410e802b089205840ba805502da030c2ff89ac82eb16840f3416d89a6115448091d50b3e0c820b0c0df0356066c15681c500aa165a0acc1190035015e02b95688297144412f4143869e065c05e8245200505060a08503035600620a0c50d0aea037c281875b0f9205040fb802322be0484741414181be140c09ec2930eb504e67388e510cba39e2099cfc309ca3b42019c03314a101de099943107020e2409887bd0d7201da099c8912862048c91a40778afe22441d18cfd014201da098c6b90afe52cca18819a80670edc019412d876e3f52088c8f70be21762086c3b7107d0416044818c82071ef42f685f908a600a46ad961d1ada269439c8cbe82030024044846a81f703ec2ef85ed14f503ee53e85f918d9039e26e89bb0db103760bf873c81af138c28c40c789c61562062c4e32061026627e8098817f13fc04c40bb8a02026205ac539013102c628580988113141c04c40858a0a0262040c43f0131016e02d832680d301a456c407785e60b42036c7db056d017ebd890932b6500ce019805f1bf608ac700405f82ea3dca00ec029003901560e58e1d0242085c708404f83ce072c721852f042238e2026c1cd040d01160d1807c806b150c04c401d803a57dc00d40339e4237c41168f28805704cc04c4005800a2ada00ec0050ef9006e0028b2c803300144f64015800a25d2004c4390131001e2878296800b006c00e80090032001400a803317d6) (q (ReplayFast.packedGroup 6 0x1c2001c005000200444998a610caa122c1bb801f14d615f400197092d4652c49dd8a7080070014008893314c20ddc001865509a624c413684a50c32017c4d994d1041a199c52f401f800a000432a848f090a1aec2c394b30335000e00286550002123c2428ead000617e42f685ff003e00a44f18c10803f008460994b3147d000e0028ead0caa0004247848500060084b8494b3147e009a001c0051d5a00a453485df13c629aa000c0050002000c01495f72c8a17e4aa840038002000c008801f009a17e42ff8c1317ce445c1b88bd6803f001432a84d31262007c0c784a50002000c2b387cf0f6209b402480050caa00442528a612e12442c01380b12c825e3201bc049077a1164530401f800a1aec000826d00220e7400f8029004215fc04b8aba803f00140008ead000609b41ce80372fba1954269893100223a14296801f0086121c0df804c807b00f4b85400184da012400040378022524a000c26d000200da026c01114c20ddc1b88a69222e297a01bcf07023a3ada000c037000605340aa80050006069c09f86bb1d5a1b6475b8e0f1dc2296442483451fba3e4415c80011ed207247be4037812609b2001c26d00920014136865509a6013401b81d52d860b9c00880f50d761b2452c8e5f265a386415c84830006391a027c005136617e42ff89e7005227aa026c01101ea56aa01bc01101ea00ce1ce826c804f17c42ff8a688043030c60c85ff14d5004600280330caa01ec36a82e7004e117400885030032008405096c3236a093407885d280430014026865500f60b9c00c8033004200dc01397a92b8e044c23086d508ba0114afb84650006019422480550bfe17e44d3404d800a195403d82e7003200cc0108037004e5ea4ae3811308c21b5422e804522b257dc11484650a060cd4026800300ca10ac122804e80cb001432a807b00661b5401384610022140c0a09162809f3874482896d0396206472181091d6d0136002865500f60b9c00c8033004200dc01397a92b8e044c23086d508ba011423280110a060a24b6180f108550086002804d0066195403d86d505ce009c230845d002200640278a2d02260454010800f23760274045809f03fe299c8da819b0ba60c3caf186070c464192027c005009a00cc013865500f61b54173846108ca11740088503009e0d1482e96c302822164a59808f0006066c2e9804b2bc618244829663010604aa027c005009a00cc013865500f61b5417384650022140c224800508ca117400c804f20aa46d41ac8f03020a0254050806502da38742fc80770145019604780031e31013e00281311d06079c297804904da06a49cc404d800a00cc013865500f60b9c22e8dcf05e25632019c005004e195422e807b0daa00cc03280af05ce013400c97d508ca013c025844920e601fa057c03f063d013e00280650caa009c03d86d505ce00cc00c97d508c211941a2819708921bb4428861d009d019600280650ca900ce0028655006601960138461079100ce00280190caa009ca80807b0daa0b9c232845d0022140c0328091011e00cc1a2979d2cc63a0c01495c70a5e044c22a80af089100ce0028655004e117403d86d500ca024400c950105ce0274102808f0022022c076809f08ca012c8a097090cae0744482812b2ec63a0c05e85e5006502f60908138815f040c07d407f800a01ec173865500320454013850300964504428813280cb001403d82e70caa006408a80270daa1184232845d0022140c42c8065010608bc03f808f00962414224812b2d860742047d1bb03460d1a03fc00500f60b9c32a86d5004e117400c811500ca08bc00884610106119428181b5032e112402780290b4a167c02a819b105625b40578144809f0014013865500f60064a808e8305ce1b5422e822f0022118404184650a06079c297804f103211540a3825f035d019600286550022009c22e846500f60b9c36a80192a0204541c2838303ce01fc2308503045e01940d88e83089214bc0278819028e1154a0c81ae80cb001403d82e70caa1b54013845d00325404117801108ca04541c2838303ce01fc1ef8503066a52bc04781b51d06112402a81bf009e019440c408f800a01ec17386550daa009c22e8019045e0e0c08a850300965db4099407f81da4fac05e807f089101ee00281bb004f001432a80270daa3ea2013c0050db20064281865500223ab407c86e308b60224289808f068a4174b61976300f6009c33a800301e6209c09b81c481e741541d180b70046042a047c0f9000a144c04486d900321954756808f01e6007c7ce9683060a02dc1b492e081e7001404780191d5a0b62047c0050dc63ab400c8095011e027c08a80f3003d04deaf185d300e206040be845301fe3adc7498e8b041e3ae207cc0050a06004409b905d013e3ab40d0801902b211bc07c801f20aa106405b810482b3001432a85030022417404f80190876002422f8d6b050e001405b905528c2209c0e2839d02d904de00286551d5a068400c801102b204dc03d81ab04b211bc21d843d25c2042c05b41ab970646740b592e1016d068600c95b5295211ba0acc00500224ab44e540179e820ef479c4011800a195400c851503563ab450a80170daa004404f81a1026f0b6400fc8270e3a0ef40214011800a195400b86d51d5a06ac0088813026e056400f83b902c7) (ReplayFast.packedGroup 6 0x4a1f4111a7960012087d1f30009042e00084788213000438c41078002075a081d317000903fe730800481f71b6c00240f9a1120012079d147000903c6269800481db1b7400240eb8dae001206ec6bd0009035635c8004819b000463940cb80022702064c0010365031e0008bc4818700045e440bd80020a6205ac4d50009029e0008c7c8133000463f406d860200da019c0011a5900c60008110805305c40b2819700e648b2007ce712ca60014000932d0062393c01480cd00da003c01f8e41042e02641c5959b006655ec2478905073a06dc0d988bb05164212019c00106b200ca04cc0050002006426a91b50b6e24143a8839c80db00041ac838f2256566c00c8033a84e46d43368f44805300140148032806300c410c80a6806300040188e41077a399401f83591122020c20d876d236a17040668483047a0ba2018d653042a029c0e9876d0132172c01c8e471ba209540de803100d9029e13c86730f0639ca04cc3590eda509c00c970a80db0004041914d03f100c601882350ec21d8c3ae877903be17c41424033800a39c401986b90afe01b42e893131c8e09ac06683bd0422399467e848f000242f41ce890480db0004019857f11220a647a280cd265a18a455295c51e0646d47a890fb091e08940364033800239c499683bd1cca3d142a9402780024cf41368033006e009c25f80991cbe12cc7ed80b5014e3f4c08d848f1d4502d60008e1a815b00047ac409984da01bc1368311011f012452d40338002020c01986e705920caa019c037004e00042ad86e7065e00ca01bc26d0002009c01b830d0ab612cc26480f501be1b9c04c89c117ba476483e87cf016202f43d893bd011d0266000933d004e00dc18684c901ea037c83e80b1017a020404c851b0ac2063499b4037804e09b4264800101be009c01b907d267900de05682b504da03d409f80df004e02f401b80b5018e000429185610f9e1ec406140c780de0c440cc91d91d861f4438380c680df000403740b5800202d477c4037817a03d415a813f01be009c0c785670f9e1f443d8874b024e00dc0b780c9025e032c3a782d70e82041a01bc18f004e159c3e787b1006e3b82065c001056a0324097874f0e824bfc061cec9267902f607a80b1004e156c0a980af0082000405e8ee71e0e085c69640bd800202d60cc806e815f00040ba40698002414a027c20b042e3da2013c001000a24c413680af016a19644998a61009e009c03489b32b8602f2027c005000224cc05a80af04da030cabd80cb01ea013c3648191077a4cb47328e312ebe46d2065c0050002148452140c3800200141368a610cb201a44d98521017b0a6451e827d1f2102d6136801f04da02bc024967b000209a45214069827e038c03440af800224cc52e40ad80020ba404140a7876e3f72051c0010655024e2f883771ce23a147f9408f813202ec20a91808107020c2cb408d87520e9400c936e8107024c04190551a85020e00280831de6023cad5811f02ae028c26a856d0826023405f40a38002024c0418ef3011e56ac08f815709b206cc3a8845f0286053406e80ba8127001436d80192929023e002808f00321b6c0498fc109861324aa04093811e123c6a1408f81063bccbb18085a4260012041c125024255fc7e08e591eaa032c2cc9121091e41547ce971b011a027c0b5936f074501fe0008a8b04d901ee00c8fb302c101de00085c680e30004408406f80922972021c0012225008600082e880234cf4000c04300920004b8495f72c89000600082fb01a2012401080112f3e0002034c0f51ce1017e07285948043000401080e50085008600082fb0612017c0218069009200840c589b680430084314806f041a26da037c00111721ee43c2861126e90086002802105ce29ca034c05f00d204640b8800105f6010c0248a8d00220e2c0e3897d072d01a600280010caa1294021805f00d24fdc3da87dd06120084173806f054a26d40ca89f480d3000417d868100d201be002800106120bec32a84a507ce4b745024069800a19f432a84a502e201245418a8d0be24eda032c0492c89017e0218001060e0bec0248a40809b540472a83b91cb1011e6f18e24804300147568020808716540004021800a1b6435d8001014e008417d83071641008600280a70022208400280a700020bec00080d1033e2c1200ac04707723bbc7d38e971f623eb4205816904c215743674007874a1662000c26d009200140088007009a0e2c32a804305ce008400084d9002a00341368a6314c229c452c814b010a590463d404d800a010c1738011004203d4000865509b20054006826d1266298c5308a71009a29640a580ff1c2a3e7408a94a90169010e0028011004203d4000865509b2005413680431caa0124026c00700225482021c0050022008407a80010caa136400a826d25660124535950114c60e6472b4021800a0004008865509b2046413680492f19001e00280010022195400384d88003001432a84d312620004210826d0042012452f4021800a0084a688021008609b402480050042587432a84d3126209b40088a6114e228e44d94043815a01ba010c0050caa134c4988001084e09b400fc0492e11000e1d98e568003001475680051266000c53480290caa000424784850d7601a430d858101d6066c53580d5021e027404f81870cae)))) (q (q (ReplayFast.packedGroup 6 0x128cb1b8e91001a00ac0648029089100ae0128019005e00141c58aad006a00ac7488f83001a145c0894007805e009400c8005155a0e2c040835d090a00ac01c80c1004a006401780052c6e3a4400d800d019200a400387a0805f592400dc003004a121c1b282410582043a002c025003245e40028aa501b651a2002c003033e00940d08581017245e4ad897131f06092c428803f2a8e443430d92bd00620064239800d056a079400d95a111d608a4162915122ca00d488e8005018a035c052813f008e0a740598075005e018c3918741260e05da023c00d2c3a2414554892b001d00c642880250032587405e81ab00d2062c0f18aa522f2160430a88eb24110096006802509b100a600680c901ea58740148ab9113217cc70e807e805300c471b82171c4d009602e805700660034b0e845d08ca1184012807b009e012c05e81910052072c09c81930bfe11540ec885102890096001805708c2119422e805d0066587406e8025023603e402391b5041205d4025402580060034b0e82c70592012c05e81910052072c02a802480bb000c02b80dd00ba117423080450136162404880590582011a02ec00d09b1016e072801080630034b0e819300624b440a24057800659240ac805701ba098c1608fec80af194c20c8110808f0034023405381ba45e4428963f0135013e00182c7041203e2026c0210005011e043810e805706cc06240258b2a064a001c0850005001e0868046800703b400181851a86123c003402387660f047fd900909ca3b7a00ac0b7017d001e1d383a90046027c08b4003830a013400180530056001cb22801d027e03b41149145051a0e2c4be801502ae056c46d873f1c09005674b80ab1ca9001e001804d00a600ac00e80071e9e00940f38cbd11ba451400e8fbb027e03b404185990ef648c43b783a5023e44247098014804b000c029802b003a107c003c20504060284012915b000d00ae041804f1e9e05bc9b689bf217221d402b970902f600ac0b240538006017402981430206016a02ec0670099014e081805300b7013428b80a300b6406c4df820510ea080c96280a102f600941d281310b3201841f9819680b705c405e825c80a7014cb8440578106109c0b28fa2809f015c02d804f084e0fe4686405bae12345c0fa8c4680af108421183ad2e1101360c280ed009a006402b8b8308ca0e9c2cc4057800603247098596809b000c026804912dd013607a80c90d9204bc715400381da03ec05a80e7009a03ec00680030752437c0bf400381da02d402b80030e8e0f8402680fb00b623cc7cc86f91269016e07680b500ae03d4006894725d6430c0d7400381da02d402b80f5009a394c00680fb21be0ea4001404d81da02d402b80f501f6003402d804d001a03b405a805700b603d4001c0030105016e0b987470626055400084bb0021015e02b805b01da02d407d80e70359016e04180ed016a03ec77580e7075248c429580a1013e4b94083825c80af020c02b800d02fa0f047d04057801a028a029c4270105013e0e3808280571084015402d81d60674076402b826a0584625401780ba0efc73d40138a3a14a47df400f8106016c041800b00320084009819d001e119422f84630056077401b80170d2a033c09d9429095e0234029807c802f006482a81c304c6066c8af8095013e0414b048057016d002e009800f037600f400581bb09b2020c01584870906008400b8365021e0b040ed402b80da00b200bc0830042002c0dd84d90026003c241848f006e024c00b9477009e00aa049c52d2212033c91a40378586093a015c00f120a01c401b8011005606341bb87c08057003c07a813f0106008415a800b037613642398ea7023a3bf405782fb0e0e3b62009c083033a03ac00780932462004c0158083001e024c9188013074e120c1d280a1046e027c3b7848f033a008404b869502120b9204bc08300260e9c00c83a5014208dc0ce80972212023600b804f0065004e3bd802300260d6407b808d020a027c06280b6812701b4016846526de01b4016802b88ca55d474891172ded002e00781bb016a03c49b7802b074e01b4016969d00163a42036c3bd02c500b67f983b71fc500ae0dd800f016a03d4288800d007a00ac00e828d0a5a005c570806d005900f69b7969d061600f2015c00f037602d4a4980f5005651dca8a87e8805706ec00780b501ea14b400b80930056085c7f9402b809200ac41b8900812706ec05a97090022024c0dd80b5001a01c40079689006d06ee041805b833a03aa000c0010f39001602d80048077000401d400d801a001209ac001026902e600080b8836f140c00241b5800223920d9c4ab000906c600090b6835f00048c741ab80024a6a0d4c0011175069e0008ac2832700040c941a3924e00120d0c6410009067eb878004833b00045e0419580020cba0c8c001036d06360008a968317000453a4187800242f20c0c0011edd05f6000876682eb000414f416fa14a00120b4c0011a0d059e000953282cb00040ce4161800230d20acd7d70009055600088308297000497e41478002289a0a2c00111ed050e0008a9a82830004b7d41398002176209bd6b7000904ce00093d0826300044b4412f8002059a016c001005904ae6f28004824f00048424125800a0004a7f411f80021d4208dd4c70009045600094448227) (ReplayFast.packedGroup 5 0x1c00d8015025644a408f83a9001d0056001851b026e24ea003c031000d003e00783b707823ffa007d01107664022003c93b0007010c026802d0a2a00642ad80172252001c0148023004a037c232845f01de003c00a84211f3a03140a9809d0116027c0c1819707ee0ea40858021000603843a240258046013428a8019002e001ca6283a70746027c0d8815f1f3a031412982ab2c51008e026802d0a2a156c06e964908ca11740b380230246066c2cf8196804700b4026964908ba11940038e830052145400c855b002e44a406e804501b2008c7ce8449037e00940d2968f00720e3c0288196804744a4011812102d900a6026802d000e006482a964908ca00ac7ce8028805711940ae80530735005e01680070032005c0b581051f3a4154b24846500530a4c2cb4017808600b400c855b01120024009964908ca001c00b871502bd005e01680190ab6022400480132c92119400380bb1f3a0a4c01540138832583c2ab40078ab6006400d811f06a20ea40148007002e004c28f8cb08053156c026803500e2032428a801b0032047c1d481a901ba5924232845d02ce00a401e81910096026c022403da28245140934035894a006c00c855b009a047c1d48351032a063c01a8523006e10cc93e87c302520f1c01140378192145400d8019023e0ea40d480dd001201640b581050052034c0a6814f05ca09640d3819722821a5409182e307da012c06c89052e1259bc554892a806b156c0ca80350032032c18880d100922a1a01ac55b0192145400d8019023e0ea41a881a9006a148c28f8453001205ac014814d029e0b4c0d39141030100d60968fde8063143405a8578805f066419e91d8800b0014026402180423412015c5950371000e01b8002805308dc00140258586000a009c1370026005a00dc147004a032498f801a8043147c684401b804a03240b88ab500360e2c00180f3004a06440108005032a032408a80d500525924241848f090e0e7c01b82e51e1a01cc89b82c51d0e02c40a880b6805303cc26c8025803603cc0db80f10ada15bc0129055028e04f400a81790232087a012c01b036e59240148025028d00a600180d501e606dcb24803d0036049407482d501b2089c01c838b034a15bc099846d13a2070430682490346061a012c1710715008e0119011076e3ffa00dc00301e60084029800301e60084012801b0afe136401486292b8a33247a880a88053000c079802509b2008406a963f0c3621448bc95b101fa091c2014025b04e006e07980c90ade3bb2006ccc900d5001e08080af02d5001607f80050006009424582c9021d00160128019005e001406e801b000e)) (q (ReplayFast.packedGroup 3 0x347408427004d00360018005000e002449880df00162fac0618071097e09fc017842517b6145c03c81a70019002e00180270292002603280030022001c07181190281001e003806f05f2023c003c007001204640a34009809219ea003c14b0006051c49b8301000a001c02181b5007601e428b816900360102003c00305f60334212800a80070014001804d01ba006400380890012003c018832901d6004cb248465002a005c14995f8802f1fdc0c48d1b0175005606e80eb2c921194018801902d63e74149960a80270024044801920aa004c082400f800e013406e8019025603ac0ca80ad006d001e02680dd0032) (q (ReplayFast.packedGroup 2 0x1a001c0030022001c02f80070066076411c87df0fc21edc3c282b30d020ddc22b4007926600ca002c01d0003165c001800100b6001a000c00500020024005800c80130024610400d800a01da004ca31018d000600f8003000e0024498800d00221b2407184bf000209fc213802e801b000c00280091262) (ReplayFast.packedGroup 1 0x3830100062ad400040038006001c17d80988007001c0018009000a0bec05340098602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33146 : (runProg 6 (evenMask 217) (s33146,get4 s33146 0) p33146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h36 h64 h68 h76 h84 h90 h93 h100 h104 h116 h117 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33146 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R (R Z7825 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z4971 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z5394 u90 90),Z1977,Z1977⟩,⟨(R u36 Z2686 36),Z6985,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨Z297,(R Z4191 u90 90),Z297,Z297⟩,⟨Z1201,(R (R Z5102 u84 84) u93 93),Z1201,Z1201⟩,⟨Z2216,(R Z5518 u93 93),Z2216,Z2216⟩,⟨(R u57 Z2947 57),Z7198,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4751 u76 76) u84 84),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5206 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2346 u125 125),Z5715,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7470,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4866 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5306,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6266,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,(R Z7688 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z5015,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u36 Z2041 36),(R Z5416 u90 90),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z2809 126),Z7061,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4280 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1234 u84 84),(R Z5124 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2240,(R Z5546 u93 93),Z2240,Z2240⟩,⟨Z3018,(R Z7256 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u4 Z557 4),(R Z4776 u76 76),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1588,(R Z5226 u93 93),Z1588,Z1588⟩,⟨Z2406,Z5760,Z2406,Z2406⟩,⟨Z3373,Z7505,Z3373,Z3373⟩⟩,⟨⟨Z787,(R Z4887 u76 76),Z787,Z787⟩,⟨Z1808,(R (R Z5327 u90 90) u93 93),Z1808,Z1808⟩,⟨Z2593,(R Z6514 u104 104),Z2593,Z2593⟩,⟨Z3658,(R (R Z7739 u28 28) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5059 u84 84) u93 93),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z5454,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2855 117),(R Z7090 u104 104),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4371 u93 93),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1368,(R Z5157 u84 84),Z1368,Z1368⟩,⟨(R u36 Z2256 36),(R Z5574 u93 93),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u121 Z3056 121),Z7300,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z653,(R Z4800 u76 76),Z653,Z653⟩,⟨Z1638,Z5245,Z1638,Z1638⟩,⟨Z2438,Z5797,Z2438,Z2438⟩,⟨Z3425,(R (R Z7559 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),(R Z4916 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 (R u4 Z1837 4) 36),(R Z5346 u90 90),(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨Z2651,(R Z6646 u116 116),Z2651,Z2651⟩,⟨Z3722,(R (R Z7759 u28 28) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z267,Z4083,Z267,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z5485,Z2173,Z2173⟩,⟨(R (R Z2899 u54 54) u64 64),Z7142,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z452,Z4671,Z452,Z452⟩,⟨Z1391,(R Z5182 u84 84),Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u100 100),Z5612,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 Z3205 126),(R (R Z7390 u104 104) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4829 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1698 65),Z5280,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5845,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,(R Z7607 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z897,(R Z4943 u90 90),Z897,Z897⟩,⟨Z1928,(R Z5375 u90 90),Z1928,Z1928⟩,⟨Z2670,(R Z6927 u104 104),Z2670,Z2670⟩,⟨Z3783,(R Z7796 u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3860,(R Z7830 u116 116),(R (R u1 Z18 1) u3 3)⟩,⟨Z971,(R Z4976 u93 93),Z971,Z971⟩,⟨(R u7 Z1990 7),(R Z5398 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2758 117),(R Z6997 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4231,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R (R Z5107 u84 84) u93 93),Z1210,Z1210⟩,⟨Z2221,(R Z5533 u93 93),Z2221,Z2221⟩,⟨(R u121 Z2952 121),Z7220,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z531,(R (R Z4757 u76 76) u84 84),Z531,Z531⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5211,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2382 126),Z5724,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z7483,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),(R Z4870 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R (R Z5313 u90 90) u93 93),Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z6342 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z7705,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3915,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z5020,Z1076,Z1076⟩,⟨(R u36 Z2048 36),(R Z5424 u93 93),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 Z2816 126),Z7069,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4292 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5141 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2244 36),(R Z5553 u93 93),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u57 Z3022 57),(R Z7270 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R (R Z4786 u76 76) u90 90),Z599,Z599⟩,⟨(R Z1600 u93 93),(R Z5230 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2413,Z5768,Z2413,Z2413⟩,⟨Z3382,Z7515,Z3382,Z3382⟩⟩,⟨⟨Z799,(R Z4892 u76 76),Z799,Z799⟩,⟨(R Z1816 u100 100),(R (R Z5332 u90 90) u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2608 u116 116),(R Z6538 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3672,(R (R Z7743 u28 28) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),(R Z4022 u76 76),(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨(R Z1123 u94 94),(R Z5064 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2131,Z5462,Z2131,Z2131⟩,⟨(R u117 Z2862 117),Z7104,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4384 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R Z5165 u84 84),Z1373,Z1373⟩,⟨(R u36 Z2260 36),(R Z5579 u93 93),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u121 Z3060 121),Z7309,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4813 u76 76) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5261,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2443,Z5806,Z2443,Z2443⟩,⟨Z3433,(R Z7578 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z849 65),(R Z4921 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1894 u53 53),(R Z5351 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2657,(R Z6694 u116 116),Z2657,Z2657⟩,⟨Z3756,(R (R Z7764 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4127 u84 84) u90 90),Z271,Z271⟩,⟨(R u71 Z1163 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,Z5492,Z2183,Z2183⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7153 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z460,(R Z4736 u76 76),Z460,Z460⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5190 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5617,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3230,(R Z7409 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z710 7),(R Z4837 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5287,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2481,Z5854,Z2481,Z2481⟩,⟨Z3510,(R (R Z7625 u104 104) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4947 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5380 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u36 Z2674 36),(R Z6941 u104 104),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3818,(R Z7801 u116 116),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R (R Z7846 u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4981,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u7 Z1997 7),(R Z5403 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7039,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4260 u90 90) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,(R (R Z5112 u84 84) u93 93),Z1223,Z1223⟩,⟨Z2225,(R Z5537 u93 93),Z2225,Z2225⟩,⟨(R u121 Z2957 121),Z7227,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4765 u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1557,Z5216,Z1557,Z1557⟩,⟨(R u126 Z2390 126),Z5737,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3339,Z7490,Z3339,Z3339⟩⟩,⟨⟨Z770,(R Z4876 u76 76),Z770,Z770⟩,⟨(R Z1762 u100 100),(R Z5318 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2560,Z6370,Z2560,Z2560⟩,⟨Z3611,(R (R Z7725 u104 104) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3982 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z5040,Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z5429 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2831,(R Z7077 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4311 u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u30 Z1305 30),(R Z5148 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2248,(R Z5558 u93 93),Z2248,Z2248⟩,⟨(R u57 Z3032 57),(R Z7276 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z629,(R (R Z4791 u76 76) u90 90),Z629,Z629⟩,⟨Z1604,Z5236,Z1604,Z1604⟩,⟨Z2427,Z5778,Z2427,Z2427⟩,⟨Z3388,(R Z7524 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z806 u76 76),(R Z4904 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1824 36),(R (R Z5337 u90 90) u93 93),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2613,(R Z6558 u28 28),Z2613,Z2613⟩,⟨Z3708,(R Z7747 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5068 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5468,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 Z2866 117),(R Z7126 u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4403 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R Z5170 u84 84),Z1377,Z1377⟩,⟨Z2271,(R Z5586 u93 93),Z2271,Z2271⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7357 u28 28) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z682,(R (R Z4818 u76 76) u93 93),Z682,Z682⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨Z2449,Z5823,Z2449,Z2449⟩,⟨Z3446,(R Z7593 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),Z4927,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1900 117),(R Z5366 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2661 u116 116),(R Z6896 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3760,Z7769,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4135 u84 84) u93 93),Z289,Z289⟩,⟨(R u71 Z1171 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z5506,Z2188,Z2188⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7165 u104 104) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z484,(R Z4741 u76 76),Z484,Z484⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5197 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2326,Z5629,Z2326,Z2326⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7446 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4856 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1723 36),Z5295,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5861,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3528,(R Z7633 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z919,(R Z4952 u93 93),Z919,Z919⟩,⟨Z1968,(R Z5384 u90 90),Z1968,Z1968⟩,⟨(R u36 Z2678 36),Z6952,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3826,(R Z7809 u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z5002,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u71 Z2021 71),(R Z5409 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7048 u104 104),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4274 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1230 u84 84),(R Z5119 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2236,(R Z5542 u93 93),Z2236,Z2236⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7250 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z547,(R Z4771 u76 76),Z547,Z547⟩,⟨Z1572,Z5221,Z1572,Z1572⟩,⟨Z2396,Z5750,Z2396,Z2396⟩,⟨Z3353,Z7498,Z3353,Z3353⟩⟩,⟨⟨Z777,(R Z4882 u76 76),Z777,Z777⟩,⟨(R u36 Z1773 36),(R Z5322 u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2584 u58 58),Z6406,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3644,(R Z7734 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3994 u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1099 u54 54),Z5048,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2115 121),Z5434,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2851 u53 53),Z7082,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4316 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z5152 u84 84),Z1358,Z1358⟩,⟨Z2252,(R Z5565 u93 93),Z2252,Z2252⟩,⟨(R u121 Z3046 121),(R Z7286 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4796 u76 76) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u30 Z1609 30),Z5240,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2431,Z5790,Z2431,Z2431⟩,⟨Z3415,(R Z7541 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R Z810 u76 76),(R Z4908 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 (R u4 Z1831 4) 36),(R Z5342 u90 90),(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨Z2632,(R Z6610 u104 104),Z2632,Z2632⟩,⟨Z3715,(R (R Z7752 u28 28) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5476,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2878,(R (R Z7132 u28 28) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R Z4419 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R Z5176 u84 84),Z1384,Z1384⟩,⟨(R (R Z2290 u76 76) u100 100),Z5602,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7372 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z693,(R (R Z4823 u76 76) u93 93),Z693,Z693⟩,⟨(R u65 Z1689 65),Z5274,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2453,Z5830,Z2453,Z2453⟩,⟨Z3471,Z7598,Z3471,Z3471⟩⟩,⟨⟨Z879,(R (R Z4938 u90 90) u93 93),Z879,Z879⟩,⟨(R u117 Z1911 117),(R Z5371 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2665,Z6906,Z2665,Z2665⟩,⟨Z3776,Z7781,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z293,(R Z4160 u84 84),Z293,Z293⟩,⟨Z1182,(R Z5095 u84 84),Z1182,Z1182⟩,⟨Z2209,(R Z5513 u93 93),Z2209,Z2209⟩,⟨(R u57 Z2940 57),(R Z7172 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4746 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5201 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2339,Z5636,Z2339,Z2339⟩,⟨Z3256,(R Z7456 u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z733 71),(R Z4861 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z5300,Z1729,Z1729⟩,⟨(R (R Z2506 u104 104) u128 128),Z6114,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3547,(R (R Z7650 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z940 u3 3),(R Z4966 u93 93),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1973 u104 104),(R Z5389 u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u36 Z2682 36),(R Z6972 u28 28),(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3830,Z7819,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7826 u104 104),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z4972 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5395 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2748 117),(R Z6990 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z298,(R Z4192 u90 90),Z298,Z298⟩,⟨Z1203,(R (R Z5104 u84 84) u93 93),Z1203,Z1203⟩,⟨Z2217,(R Z5519 u93 93),Z2217,Z2217⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7200 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z515 u3 3),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5207 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2347 u125 125),Z5716,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7471,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4867 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5310,Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z6286 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R (R Z7692 u28 28) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z5016,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u36 Z2042 36),(R Z5418 u93 93),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z2812 126),(R Z7063 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4283 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z5125 u84 84),Z1235,Z1235⟩,⟨Z2241,(R Z5548 u93 93),Z2241,Z2241⟩,⟨(R u57 Z3019 57),(R Z7260 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4778 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1589,(R Z5227 u93 93),Z1589,Z1589⟩,⟨Z2407,Z5762,Z2407,Z2407⟩,⟨Z3375,(R Z7510 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z788,(R Z4888 u76 76),Z788,Z788⟩,⟨(R Z1813 u100 100),(R (R Z5329 u90 90) u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2596,Z6518,Z2596,Z2596⟩,⟨Z3661,(R Z7740 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z5060 u84 84),Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z5455,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2856,(R Z7093 u116 116),Z2856,Z2856⟩⟩,⟨⟨Z387,(R Z4379 u93 93),Z387,Z387⟩,⟨Z1369,(R Z5158 u84 84),Z1369,Z1369⟩,⟨(R u36 Z2257 36),(R Z5575 u93 93),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u121 Z3057 121),(R Z7302 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z654,(R Z4803 u76 76),Z654,Z654⟩,⟨Z1640,Z5246,Z1640,Z1640⟩,⟨Z2439,Z5800,Z2439,Z2439⟩,⟨Z3427,(R Z7562 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R Z4918 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 (R u4 Z1838 4) 36),(R Z5347 u90 90),(R u36 (R u4 Z1838 4) 36),(R u36 (R u4 Z1838 4) 36)⟩,⟨Z2652,(R Z6674 u104 104),Z2652,Z2652⟩,⟨Z3733,(R (R Z7760 u28 28) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z268,Z4091,Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5079 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,Z5486,Z2175,Z2175⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7143 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4733 u76 76) u84 84),Z453,Z453⟩,⟨Z1392,(R Z5184 u84 84),Z1392,Z1392⟩,⟨Z2295,Z5614,Z2295,Z2295⟩,⟨(R u126 Z3207 126),(R Z7393 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4832 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1700 65),Z5284,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5846,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3501,(R Z7613 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z909,(R Z4944 u90 90),Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5376 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2671,(R Z6930 u116 116),Z2671,Z2671⟩,⟨Z3784,(R Z7798 u104 104),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R (R Z7835 u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R u4 Z973 4),(R Z4977 u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u7 Z1993 7),(R Z5400 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2761 117),(R (R Z6999 u28 28) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4255 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,(R (R Z5108 u84 84) u93 93),Z1212,Z1212⟩,⟨Z2222,(R Z5534 u93 93),Z2222,Z2222⟩,⟨(R u121 Z2953 121),(R Z7222 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z535,(R (R Z4758 u76 76) u84 84),Z535,Z535⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5213,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2384 126),Z5725,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3333,(R Z7484 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),(R Z4871 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1759 u100 100),(R Z5314 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2548 121),Z6350,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z7707 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3974 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1077,Z5021,Z1077,Z1077⟩,⟨(R u36 Z2049 36),(R Z5425 u93 93),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u126 Z2818 126),(R Z7072 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4295 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5142 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z5554 u93 93),Z2245,Z2245⟩,⟨(R u57 Z3029 57),(R Z7273 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z609,(R (R Z4788 u76 76) u90 90),Z609,Z609⟩,⟨(R Z1601 u93 93),(R Z5232 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2418,Z5772,Z2418,Z2418⟩,⟨Z3384,(R Z7520 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z800,(R Z4893 u76 76),Z800,Z800⟩,⟨Z1817,(R (R Z5333 u90 90) u93 93),Z1817,Z1817⟩,⟨(R Z2610 u116 116),(R Z6542 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3675,(R Z7744 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4026 u76 76),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1124 u94 94),(R Z5065 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z5463,Z2136,Z2136⟩,⟨(R u117 Z2863 117),(R Z7105 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4387 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R Z5166 u84 84),Z1374,Z1374⟩,⟨Z2261,(R Z5580 u93 93),Z2261,Z2261⟩,⟨Z3071,(R Z7330 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4815 u76 76) u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5262,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2444,Z5808,Z2444,Z2444⟩,⟨Z3434,(R Z7586 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z851 65),(R Z4923 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u53 53),(R Z5363 u90 90),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2658,(R Z6702 u116 116),Z2658,Z2658⟩,⟨Z3757,(R Z7765 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z285,(R (R Z4128 u84 84) u90 90),Z285,Z285⟩,⟨(R u71 Z1165 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,Z5493,Z2185,Z2185⟩,⟨Z2908,Z7155,Z2908,Z2908⟩⟩,⟨⟨Z461,(R (R Z4737 u76 76) u93 93),Z461,Z461⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5193 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5618,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3231,(R Z7418 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z713 7),(R Z4849 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5289,Z1706,Z1706⟩,⟨Z2484,Z5855,Z2484,Z2484⟩,⟨Z3512,(R Z7626 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R Z915 u90 90),(R Z4949 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1955,(R Z5381 u90 90),Z1955,Z1955⟩,⟨Z2675,(R Z6944 u116 116),Z2675,Z2675⟩,⟨Z3820,(R Z7803 u104 104),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R (R Z7848 u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4985,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2016 71),(R Z5405 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7043 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4263 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R (R Z5113 u84 84) u93 93),Z1224,Z1224⟩,⟨Z2230,(R Z5539 u93 93),Z2230,Z2230⟩,⟨(R u121 Z2961 121),(R Z7243 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4766 u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1560,Z5217,Z1560,Z1560⟩,⟨(R u126 Z2391 126),Z5741,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z771,(R Z4877 u76 76),Z771,Z771⟩,⟨Z1763,(R Z5319 u90 90),Z1763,Z1763⟩,⟨Z2570,(R Z6382 u104 104),Z2570,Z2570⟩,⟨Z3613,(R Z7730 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3986 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1087 30),Z5042,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2095 57),(R Z5430 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2833,Z7078,Z2833,Z2833⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4312 u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5149 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2249,(R Z5560 u93 93),Z2249,Z2249⟩,⟨(R u57 Z3033 57),Z7279,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,(R (R Z4792 u76 76) u90 90),Z632,Z632⟩,⟨(R Z1605 u93 93),Z5237,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2428,Z5780,Z2428,Z2428⟩,⟨Z3390,(R Z7527 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4905 u84 84) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 (R u4 Z1825 4) 36),(R (R Z5338 u90 90) u93 93),(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨Z2619,(R (R Z6562 u28 28) u116 116),Z2619,Z2619⟩,⟨Z3710,(R (R Z7749 u28 28) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4046 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5070 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5471,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2868,(R Z7128 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z424 65),(R Z4411 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R Z5172 u84 84),Z1378,Z1378⟩,⟨Z2274,Z5598,Z2274,Z2274⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7358 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4819 u76 76) u93 93),Z683,Z683⟩,⟨(R u1 Z1672 1),Z5267,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2450,Z5825,Z2450,Z2450⟩,⟨Z3447,(R Z7594 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z864,Z4931,Z864,Z864⟩,⟨(R u117 Z1903 117),(R Z5367 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2662 u116 116),(R Z6899 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3762,(R Z7777 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z290,(R Z4138 u84 84),Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R Z5088 u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z5510 u93 93),Z2189,Z2189⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7166 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4742 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5198 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2332,Z5630,Z2332,Z2332⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7448 u28 28) u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4858 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1724 36),Z5296,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2503 u128 128),Z5866,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3530,Z7636,Z3530,Z3530⟩⟩,⟨⟨Z922,Z4956,Z922,Z922⟩,⟨Z1969,(R Z5385 u90 90),Z1969,Z1969⟩,⟨Z2679,(R Z6957 u116 116),Z2679,Z2679⟩,⟨Z3827,(R (R Z7810 u104 104) u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z992 u28 28),Z5005,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2022 71),(R Z5410 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7049,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4275 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1231 u84 84),(R Z5120 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2237,(R Z5543 u93 93),Z2237,Z2237⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7252 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4773 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1574,(R Z5222 u93 93),Z1574,Z1574⟩,⟨Z2401,Z5754,Z2401,Z2401⟩,⟨Z3355,(R Z7499 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z779,(R Z4883 u76 76),Z779,Z779⟩,⟨(R Z1791 u3 3),(R Z5324 u90 90),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6430 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,(R (R Z7736 u28 28) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3995 u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5049,Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z5436,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2852 117),Z7083,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4318,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1361,(R Z5154 u84 84),Z1361,Z1361⟩,⟨(R u36 Z2253 36),(R Z5566 u93 93),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u121 Z3047 121),(R Z7288 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4797 u76 76) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u30 Z1620 30),Z5241,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2433,Z5791,Z2433,Z2433⟩,⟨Z3417,(R Z7544 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z811,(R Z4911 u84 84),Z811,Z811⟩,⟨(R u36 (R u4 Z1833 4) 36),(R Z5343 u90 90),(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,⟨Z2634,Z6614,Z2634,Z2634⟩,⟨Z3716,(R Z7753 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4067 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2163,Z5479,Z2163,Z2163⟩,⟨Z2885,(R Z7133 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z431 65),Z4542,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z5178 u84 84),Z1388,Z1388⟩,⟨(R Z2291 u76 76),Z5607,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3120 u128 128),(R Z7375 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z696,(R (R Z4824 u76 76) u93 93),Z696,Z696⟩,⟨(R u65 Z1692 65),Z5275,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5838,Z2454,Z2454⟩,⟨Z3472,(R Z7603 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z882,(R Z4939 u90 90),Z882,Z882⟩,⟨(R u117 Z1914 117),(R Z5372 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,Z6918,Z2667,Z2667⟩,⟨Z3778,(R Z7787 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z294,(R Z4163 u84 84),Z294,Z294⟩,⟨Z1195,(R Z5096 u84 84),Z1195,Z1195⟩,⟨Z2210,(R Z5514 u93 93),Z2210,Z2210⟩,⟨(R u57 Z2941 57),(R Z7192 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z496,(R Z4748 u76 76),Z496,Z496⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5202 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2342 u125 125),Z5637,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3257,Z7461,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z736 71),(R Z4862 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1730,Z5301,Z1730,Z1730⟩,⟨Z2507,Z6178,Z2507,Z2507⟩,⟨Z3550,(R Z7671 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z943 u3 3),(R Z4968 u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1974 u104 104),(R Z5390 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u36 Z2683 36),Z6975,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3831,(R Z7821 u116 116),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7827,(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R Z4973 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5396 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2749 117),(R Z6993 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4199 u93 93),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1205,(R (R Z5105 u84 84) u93 93),Z1205,Z1205⟩,⟨Z2219,(R Z5520 u93 93),Z2219,Z2219⟩,⟨(R u121 Z2949 121),Z7203,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z518 u3 3),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5208 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2377 126),Z5718,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3263 u125 125),(R Z7472 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4868 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5311,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6294,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z7693 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3895 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z5018,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2044,(R Z5420 u93 93),Z2044,Z2044⟩,⟨(R u126 Z2813 126),(R Z7066 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,(R Z4284 u90 90),Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5126 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z5549 u93 93),Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z7265,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4784 u76 76) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1597,(R Z5228 u93 93),Z1597,Z1597⟩,⟨Z2409,Z5765,Z2409,Z2409⟩,⟨Z3376,(R Z7512 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z794,(R Z4889 u76 76),Z794,Z794⟩,⟨(R Z1814 u100 100),(R (R Z5330 u90 90) u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2605,(R Z6526 u116 116),Z2605,Z2605⟩,⟨Z3663,(R Z7741 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4014 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5062 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z5457,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2859,Z7096,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R Z5160 u84 84),Z1370,Z1370⟩,⟨Z2258,(R Z5576 u93 93),Z2258,Z2258⟩,⟨(R u121 Z3058 121),(R Z7305 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z657,(R Z4805 u76 76),Z657,Z657⟩,⟨Z1649,Z5258,Z1649,Z1649⟩,⟨Z2440,Z5801,Z2440,Z2440⟩,⟨Z3428,(R Z7564 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z845 65),(R Z4919 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1839 36),(R Z5349 u90 90),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2655,(R (R Z6682 u104 104) u116 116),Z2655,Z2655⟩,⟨Z3735,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z269,Z4099,Z269,Z269⟩,⟨(R u71 Z1158 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z5489,Z2177,Z2177⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7147 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z456,(R Z4734 u76 76),Z456,Z456⟩,⟨Z1393,(R Z5185 u84 84),Z1393,Z1393⟩,⟨Z2310,Z5615,Z2310,Z2310⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7398,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4835 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1701 65),Z5285,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5850,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3503,Z7614,Z3503,Z3503⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4945 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5377 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u36 Z2672 36),Z6938,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3787,Z7799,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7843 u104 104),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4978 u93 93),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u7 Z1995 7),(R Z5401 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2764 117),(R Z7020 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4256 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,(R (R Z5109 u84 84) u93 93),Z1217,Z1217⟩,⟨Z2223,(R Z5535 u93 93),Z2223,Z2223⟩,⟨(R u121 Z2955 121),Z7223,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z538,(R (R Z4761 u76 76) u84 84),Z538,Z538⟩,⟨Z1553,Z5214,Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z5733,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3335,(R Z7486 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z754,(R Z4874 u76 76),Z754,Z754⟩,⟨(R Z1760 u100 100),(R Z5316 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6358,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,(R Z7713 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3975 u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,Z5036,Z1079,Z1079⟩,⟨Z2083,(R Z5426 u93 93),Z2083,Z2083⟩,⟨Z2825,Z7074,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R Z4303 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5145 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2246,(R Z5556 u93 93),Z2246,Z2246⟩,⟨(R u57 Z3030 57),Z7274,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z620,(R (R Z4789 u76 76) u90 90),Z620,Z620⟩,⟨(R Z1602 u93 93),(R Z5233 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2420,Z5773,Z2420,Z2420⟩,⟨Z3385,Z7521,Z3385,Z3385⟩⟩,⟨⟨Z804,(R Z4895 u76 76),Z804,Z804⟩,⟨(R u36 Z1819 36),(R (R Z5334 u90 90) u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2611,(R (R Z6550 u28 28) u104 104),Z2611,Z2611⟩,⟨Z3677,(R Z7745 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z194,(R Z4030 u76 76),Z194,Z194⟩,⟨(R Z1126 u94 94),(R Z5066 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,Z5464,Z2145,Z2145⟩,⟨(R u117 Z2864 117),Z7107,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4391 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5167 u84 84),Z1375,Z1375⟩,⟨(R u36 Z2262 36),(R Z5584 u93 93),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7351 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z679,(R (R Z4816 u76 76) u93 93),Z679,Z679⟩,⟨(R (R Z1656 u94 94) u128 128),Z5263,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2446,Z5817,Z2446,Z2446⟩,⟨Z3441,(R Z7590 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),Z4924,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u53 53),(R Z5364 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2659,(R Z6710 u116 116),Z2659,Z2659⟩,⟨Z3758,(R (R Z7766 u28 28) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z287,(R Z4130 u84 84),Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R Z5085 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z5494,Z2186,Z2186⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7156 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z462,(R Z4738 u76 76),Z462,Z462⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5194 u90 90) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5619,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7421 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4852 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5292,Z1712,Z1712⟩,⟨Z2487,Z5856,Z2487,Z2487⟩,⟨Z3521,(R Z7628 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4950 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1956,(R Z5382 u90 90),Z1956,Z1956⟩,⟨(R u36 Z2676 36),Z6946,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3823,(R Z7806 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7849 u116 116),(R u65 Z25 65)⟩,⟨Z983,Z4988,Z983,Z983⟩,⟨(R u71 Z2018 71),(R Z5406 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7045,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4271 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,(R (R Z5114 u84 84) u93 93),Z1228,Z1228⟩,⟨Z2232,(R Z5540 u93 93),Z2232,Z2232⟩,⟨(R u121 Z2962 121),(R Z7248 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4768 u76 76) u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1564,Z5219,Z1564,Z1564⟩,⟨(R u126 Z2393 126),Z5742,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3351,Z7492,Z3351,Z3351⟩⟩,⟨⟨Z774,(R Z4878 u76 76),Z774,Z774⟩,⟨(R Z1764 u100 100),(R Z5320 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6386,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3618,(R Z7732 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3988 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z5044,Z1088,Z1088⟩,⟨(R u57 Z2099 57),Z5432,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2834,Z7079,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z342 7),(R Z4314 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R Z5150 u84 84),Z1341,Z1341⟩,⟨(R u36 Z2250 36),(R Z5563 u93 93),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u57 Z3034 57),(R Z7284 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4793 u76 76) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,Z5238,Z1606,Z1606⟩,⟨Z2429,Z5782,Z2429,Z2429⟩,⟨Z3412,(R (R Z7529 u28 28) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z808,(R Z4906 u84 84),Z808,Z808⟩,⟨(R u36 (R u4 Z1827 4) 36),(R (R Z5339 u90 90) u93 93),(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,⟨Z2620,(R Z6594 u116 116),Z2620,Z2620⟩,⟨Z3712,(R Z7750 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5071 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u58 58),Z5474,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2869,(R Z7129 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z427 65),(R Z4412 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5173 u84 84),Z1379,Z1379⟩,⟨Z2280,Z5599,Z2280,Z2280⟩,⟨Z3107,(R (R Z7360 u28 28) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z689,(R (R Z4820 u76 76) u93 93),Z689,Z689⟩,⟨(R u1 Z1674 1),Z5271,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2451,Z5827,Z2451,Z2451⟩,⟨Z3469,(R (R Z7595 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z875,Z4932,Z875,Z875⟩,⟨(R u117 Z1905 117),(R Z5368 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2663 u116 116),Z6903,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3763,Z7779,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z291,(R Z4150 u84 84),Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z5089 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z5511 u93 93),Z2196,Z2196⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7168 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4744 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R Z5199 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2334,Z5632,Z2334,Z2334⟩,⟨Z3254,(R (R Z7451 u28 28) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z723 7),(R Z4859 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1725 36),Z5297,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5872,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3545,(R Z7641 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z926,Z4960,Z926,Z926⟩,⟨(R Z1971 u104 104),(R Z5387 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u36 Z2680 36),Z6960,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3828,(R Z7813 u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,Z5012,Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z5411 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7051 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4276 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,(R Z5121 u84 84),Z1232,Z1232⟩,⟨Z2238,(R Z5544 u93 93),Z2238,Z2238⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7253 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4774 u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1585,(R Z5224 u93 93),Z1585,Z1585⟩,⟨Z2402,Z5755,Z2402,Z2402⟩,⟨Z3357,(R Z7502 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z780,(R Z4884 u76 76),Z780,Z780⟩,⟨Z1802,(R Z5325 u90 90),Z1802,Z1802⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6442 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3653,(R Z7737 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3996 u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5057 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z5438,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2853 117),Z7084,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z5155 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R Z5571 u93 93),Z2254,Z2254⟩,⟨(R u121 Z3048 121),(R Z7290 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4798 u76 76) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5242,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2435,Z5794,Z2435,Z2435⟩,⟨Z3422,(R Z7547 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R Z4914 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 (R u4 Z1834 4) 36),(R Z5344 u90 90),(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨Z2635,(R Z6622 u116 116),Z2635,Z2635⟩,⟨Z3718,(R (R Z7754 u28 28) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4068 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z5481,Z2164,Z2164⟩,⟨Z2888,(R (R Z7135 u28 28) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z436,Z4562,Z436,Z436⟩,⟨Z1389,(R Z5180 u84 84),Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u100 100),Z5610,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7378 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4825 u76 76) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),Z5276,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z5842,Z2463,Z2463⟩,⟨Z3489,Z7604,Z3489,Z3489⟩⟩,⟨⟨Z885,(R Z4941 u90 90),Z885,Z885⟩,⟨Z1919,(R Z5373 u90 90),Z1919,Z1919⟩,⟨Z2668,Z6924,Z2668,Z2668⟩,⟨Z3780,(R (R Z7789 u104 104) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z295,(R Z4168 u84 84),Z295,Z295⟩,⟨Z1197,(R Z5097 u84 84),Z1197,Z1197⟩,⟨Z2212,(R Z5515 u93 93),Z2212,Z2212⟩,⟨(R u57 Z2945 57),Z7194,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,(R Z4749 u76 76),Z499,Z499⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5203 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2344 u125 125),Z5644,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7463 u104 104),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4863 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z5302,Z1743,Z1743⟩,⟨(R u57 Z2509 57),(R Z6194 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R (R Z7680 u104 104) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z958,(R Z4969 u93 93),Z958,Z958⟩,⟨Z1975,(R Z5391 u90 90),Z1975,Z1975⟩,⟨Z2684,(R Z6980 u116 116),Z2684,Z2684⟩,⟨Z3833,(R Z7823 u104 104),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7828 u116 116),(R u1 Z16 1)⟩,⟨Z969,(R Z4974 u93 93),Z969,Z969⟩,⟨(R u7 Z1987 7),(R Z5397 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2757 117),(R (R Z6996 u28 28) u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4200 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,(R (R Z5106 u84 84) u93 93),Z1206,Z1206⟩,⟨Z2220,(R Z5532 u93 93),Z2220,Z2220⟩,⟨(R u121 Z2951 121),Z7204,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4755 u76 76) u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5209,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2380 126),Z5720,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,(R (R Z7481 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),(R Z4869 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z5312,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6310 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3572,(R (R Z7695 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3903 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),Z5019,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u36 Z2047 36),(R Z5421 u93 93),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z2815 126),Z7068,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4291 u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u57 Z1248 57),(R Z5138 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z5550 u93 93),Z2243,Z2243⟩,⟨(R u57 Z3021 57),(R Z7267 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4785 u76 76) u90 90) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1598,(R Z5229 u93 93),Z1598,Z1598⟩,⟨Z2411,Z5766,Z2411,Z2411⟩,⟨Z3378,Z7513,Z3378,Z3378⟩⟩,⟨⟨Z798,(R Z4891 u76 76),Z798,Z798⟩,⟨(R Z1815 u100 100),(R (R Z5331 u90 90) u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2607 u116 116),(R Z6534 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3665,(R Z7742 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),(R Z4019 u76 76),(R u36 (R u4 Z160 4) 36),(R u36 (R u4 Z160 4) 36)⟩,⟨Z1121,(R Z5063 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z5461,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2860,(R Z7102 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z392 1),(R Z4383 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5163 u84 84),Z1372,Z1372⟩,⟨(R u36 Z2259 36),(R Z5578 u93 93),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u121 Z3059 121),Z7308,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,(R Z4812 u76 76),Z663,Z663⟩,⟨(R Z1653 u94 94),Z5259,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2441,Z5802,Z2441,Z2441⟩,⟨Z3430,(R Z7566 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z847 65),(R Z4920 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5350 u90 90),Z1871,Z1871⟩,⟨Z2656,(R Z6686 u104 104),Z2656,Z2656⟩,⟨Z3737,(R Z7763 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4126 u84 84) u90 90),Z270,Z270⟩,⟨(R u71 Z1161 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,Z5491,Z2180,Z2180⟩,⟨(R Z2903 u64 64),(R Z7150 u116 116),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4735 u76 76) u90 90),Z459,Z459⟩,⟨Z1427,(R Z5186 u84 84),Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z5616,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3211,(R Z7406 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z705,(R Z4836 u76 76),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5286,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5852,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,(R Z7616 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4946 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5379 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2673,Z6939,Z2673,Z2673⟩,⟨Z3789,Z7800,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R (R Z7844 u104 104) u116 116),(R u65 Z21 65)⟩,⟨Z977,Z4980,Z977,Z977⟩,⟨(R u7 Z1996 7),(R Z5402 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7029 u104 104) u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4259 u90 90) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5110 u84 84) u93 93),Z1222,Z1222⟩,⟨Z2224,(R Z5536 u93 93),Z2224,Z2224⟩,⟨(R u121 Z2956 121),Z7224,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4762 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1554,Z5215,Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z5736,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3337,Z7489,Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z4875 u76 76),Z758,Z758⟩,⟨(R Z1761 u100 100),(R Z5317 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6362 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3610,(R Z7716 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3978 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1081 30),Z5039,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2086 57),(R Z5428 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2830,Z7075,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4307 u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u30 Z1294 30),(R Z5146 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u36 Z2247 36),(R Z5557 u93 93),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u57 Z3031 57),Z7275,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z621,(R (R Z4790 u76 76) u90 90),Z621,Z621⟩,⟨(R Z1603 u93 93),(R Z5234 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2423,Z5777,Z2423,Z2423⟩,⟨Z3386,(R Z7522 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z805 u76 76),(R Z4897 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 (R u4 Z1822 4) 36),(R (R Z5335 u90 90) u93 93),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R Z2612 u116 116),(R Z6554 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3707,(R (R Z7746 u28 28) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4038 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5067 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,Z5466,Z2151,Z2151⟩,⟨(R u117 Z2865 117),(R Z7123 u104 104),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4399 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z5169 u84 84),Z1376,Z1376⟩,⟨Z2269,(R Z5585 u93 93),Z2269,Z2269⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7354 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4817 u76 76) u93 93),Z680,Z680⟩,⟨(R (R Z1658 u94 94) u128 128),Z5265,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2448,Z5818,Z2448,Z2448⟩,⟨Z3445,(R (R Z7592 u28 28) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R Z5365 u90 90),Z1899,Z1899⟩,⟨(R Z2660 u116 116),Z6894,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3759,(R (R Z7768 u28 28) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z288,(R Z4131 u84 84),Z288,Z288⟩,⟨(R u71 Z1169 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z5502,Z2187,Z2187⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7163 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R Z4740 u76 76),Z473,Z473⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5195 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2323,Z5626,Z2323,Z2323⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7445 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4853 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,Z5293,Z1717,Z1717⟩,⟨Z2493,Z5860,Z2493,Z2493⟩,⟨Z3524,(R Z7630 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z917,(R Z4951 u90 90),Z917,Z917⟩,⟨Z1957,(R Z5383 u90 90),Z1957,Z1957⟩,⟨Z2677,(R Z6949 u28 28),Z2677,Z2677⟩,⟨Z3824,(R Z7808 u104 104),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z4989,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u71 Z2019 71),(R Z5407 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7046,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4272 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5117 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2233,(R Z5541 u93 93),Z2233,Z2233⟩,⟨(R u121 Z2963 121),(R Z7249 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z545,(R (R Z4770 u76 76) u93 93),Z545,Z545⟩,⟨Z1566,Z5220,Z1566,Z1566⟩,⟨(R u126 Z2394 126),Z5744,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3352,(R Z7496 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z776,(R Z4880 u76 76),Z776,Z776⟩,⟨Z1765,(R Z5321 u90 90),Z1765,Z1765⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6394 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3620,(R Z7733 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1093 30),Z5046,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2112 121),Z5433,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2842,(R Z7080 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z343 7),(R Z4315 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R Z5151 u84 84),Z1355,Z1355⟩,⟨(R u36 Z2251 36),(R Z5564 u93 93),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u121 Z3045 121),(R (R Z7285 u104 104) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z647,(R (R Z4794 u76 76) u90 90),Z647,Z647⟩,⟨(R u30 Z1608 30),Z5239,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2430,Z5788,Z2430,Z2430⟩,⟨Z3413,Z7532,Z3413,Z3413⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4907 u84 84) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 (R u4 Z1828 4) 36),(R Z5341 u90 90),(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨Z2623,Z6602,Z2623,Z2623⟩,⟨Z3713,(R Z7751 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5072 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5475,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2876,(R Z7130 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z428 65),(R Z4415 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5175 u84 84),Z1381,Z1381⟩,⟨(R Z2289 u100 100),Z5601,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7370,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z691,(R (R Z4821 u76 76) u93 93),Z691,Z691⟩,⟨(R u1 Z1675 1),Z5272,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2452,Z5829,Z2452,Z2452⟩,⟨Z3470,(R Z7596 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z877,(R Z4937 u90 90),Z877,Z877⟩,⟨(R u117 Z1909 117),(R Z5370 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2664 u116 116),Z6905,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3775,(R Z7780 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z292,(R Z4154 u84 84),Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z5094 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z5512 u93 93),Z2207,Z2207⟩,⟨(R u57 Z2939 57),(R Z7170 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4745 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R Z5200 u90 90),Z1461,Z1461⟩,⟨Z2336,Z5635,Z2336,Z2336⟩,⟨Z3255,(R Z7452 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z725 7),(R Z4860 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1726 36),Z5298,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6094 u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3546,(R Z7648 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z938 u3 3),Z4964,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1972 u104 104),(R Z5388 u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2681,(R Z6969 u116 116),Z2681,Z2681⟩,⟨Z3829,(R Z7815 u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u53 53),Z5014,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u36 Z2035 36),(R Z5415 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7060,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4279 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1233 u84 84),(R Z5122 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2239,(R Z5545 u93 93),Z2239,Z2239⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4775 u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1586,(R Z5225 u93 93),Z1586,Z1586⟩,⟨Z2404,Z5759,Z2404,Z2404⟩,⟨Z3372,Z7503,Z3372,Z3372⟩⟩,⟨⟨Z784,(R Z4886 u76 76),Z784,Z784⟩,⟨Z1805,(R Z5326 u90 90),Z1805,Z1805⟩,⟨Z2592,(R Z6486 u116 116),Z2592,Z2592⟩,⟨Z3656,(R Z7738 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5058 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z5442,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2854 117),(R Z7085 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4366,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R Z5156 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2255,(R Z5572 u93 93),Z2255,Z2255⟩,⟨(R u121 Z3055 121),Z7299,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z652,(R (R Z4799 u76 76) u93 93),Z652,Z652⟩,⟨Z1637,Z5244,Z1637,Z1637⟩,⟨Z2437,Z5796,Z2437,Z2437⟩,⟨Z3424,(R Z7550 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),(R Z4915 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 (R u4 Z1836 4) 36),(R Z5345 u90 90),(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,⟨Z2637,(R Z6634 u104 104),Z2637,Z2637⟩,⟨Z3719,(R (R Z7757 u28 28) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z247,Z4082,Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,Z5482,Z2166,Z2166⟩,⟨Z2897,(R Z7140 u104 104),Z2897,Z2897⟩⟩,⟨⟨Z440,Z4594,Z440,Z440⟩,⟨Z1390,(R Z5181 u84 84),Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u100 100),Z5611,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u126 Z3204 126),(R Z7381 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4828 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1695 65),Z5277,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z5844,Z2472,Z2472⟩,⟨Z3498,Z7605,Z3498,Z3498⟩⟩,⟨⟨Z887,(R Z4942 u90 90),Z887,Z887⟩,⟨Z1924,(R Z5374 u90 90),Z1924,Z1924⟩,⟨(R u36 Z2669 36),Z6925,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3782,(R Z7794 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z296,(R Z4187 u84 84),Z296,Z296⟩,⟨Z1200,(R Z5101 u84 84),Z1200,Z1200⟩,⟨Z2213,(R Z5516 u93 93),Z2213,Z2213⟩,⟨(R u57 Z2946 57),(R Z7197 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R Z4750 u76 76),Z503,Z503⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5205 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2345 u125 125),Z5646,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7469 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4865 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z5304,Z1744,Z1744⟩,⟨(R u121 Z2535 121),(R Z6226 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7683 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z964 u84 84),(R Z4970 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1976 u104 104),(R Z5392 u90 90),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u36 Z2685 36),(R Z6982 u28 28),(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3835,(R Z7824 u104 104),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33146 ok33146)
