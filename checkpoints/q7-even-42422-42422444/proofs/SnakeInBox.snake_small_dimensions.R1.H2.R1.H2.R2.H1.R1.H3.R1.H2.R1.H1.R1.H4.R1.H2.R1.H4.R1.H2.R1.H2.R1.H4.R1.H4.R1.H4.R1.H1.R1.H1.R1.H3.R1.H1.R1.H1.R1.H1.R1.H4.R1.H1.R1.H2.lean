import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s19179 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144014369366474806) (lf 90117) (lf 90117)) (node (lf 172627486793770) (lf 675614717875765256) (lf 172627486793770) (lf 172627486793770)) (node (lf 9076870067985174806694) (lf 7453376409769309945894) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918844280247222283)) (node (node (lf 5435957261) (lf 125359358738496) (lf 5435957261) (lf 5435957261)) (node (lf 13423403202) (lf 7674521151578461880332) (lf 13423403202) (lf 13423403202)) (node (lf 16711884985) (lf 7969876249829001691198) (lf 16711884985) (lf 16711884985)) (lf 900819985864507416)) (node (node (lf 1279039888305635340) (lf 131955623329878) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 114912724033677) (lf 7969930269934786052116) (lf 114912724033677) (lf 114912724033677)) (lf 3359035) (lf 1117002669220233244)) (node (node (lf 129204227498147) (lf 1144046262049292400) (lf 129204227498147) (lf 129204227498147)) (node (lf 1558297154224209946) (lf 8781650062872800903194) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506559) (lf 1008916279774150728))) (node (node (node (lf 106663500726404) (lf 9371954895824997842998) (lf 106663500726404) (lf 106663500726404)) (node (lf 139650796044470) (lf 765686706262540296) (lf 139650796044470) (lf 139650796044470)) (node (lf 130857656139978) (lf 855777394668585002) (lf 130857656139978) (lf 130857656139978)) (lf 128649974693899)) (node (node (lf 1220629) (lf 954875284610973768) (lf 1220629) (lf 1220629)) (node (lf 48933703852101) (lf 76972793561100) (lf 48933703852101) (lf 48933703852101)) (node (lf 3318163) (lf 8781650082664010203198) (lf 3318163) (lf 3318163)) (lf 918844280247222296)) (node (node (lf 1564827) (lf 1144042962440667242) (lf 1564827) (lf 1564827)) (node (lf 62128917192777) (lf 7010528442413815775254) (lf 62128917192777) (lf 62128917192777)) (lf 3293511) (lf 1008905284121002028)) (node (node (lf 96768634470540) (lf 87970996813846) (lf 96768634470540) (lf 96768634470540)) (node (lf 53332690018337) (lf 999900283084193824) (lf 53332690018337) (lf 53332690018337)) (lf 1035913683047514123) (lf 139652205281406))) (node (node (node (lf 581639) (lf 125356808339514) (lf 581639) (lf 581639)) (node (lf 15235375299) (lf 7305766411889671651336) (lf 15235375299) (lf 15235375299)) (node (lf 139654084813034) (lf 999895881279586352) (lf 139654084813034) (lf 139654084813034)) (lf 1053968763756265483)) (node (node (lf 1237015) (lf 1117012567777820744) (lf 1237015) (lf 1237015)) (node (lf 114912455598217) (lf 792710507210866700) (lf 114912455598217) (lf 114912455598217)) (node (lf 3260687) (lf 8781560015069509140550) (lf 3260687) (lf 3260687)) (lf 123151745466392)) (node (node (lf 11476983971) (lf 1144040757645852758) (lf 11476983971) (lf 11476983971)) (node (lf 117112149942421) (lf 891795196571336726) (lf 117112149942421) (lf 117112149942421)) (lf 3408225) (lf 125358554054700)) (node (node (lf 12550840499) (lf 15973417070) (lf 12550840499) (lf 12550840499)) (node (lf 15369789635) (lf 936836690403262496) (lf 15369789635) (lf 15369789635)) (lf 119858847760395) (lf 1053965470187470944))) (node (node (node (lf 95118293049477) (lf 9371981919621785370682) (lf 95118293049477) (lf 95118293049477)) (node (lf 125908377247941) (lf 7674755336560062316552) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023651) (lf 108864000032838) (lf 2023651) (lf 2023651)) (lf 116559775629336)) (node (node (lf 10330573015638421454868) (lf 1008922878454530124) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 119860459299010) (lf 8191327223218675843084) (lf 119860459299010) (lf 119860459299010)) (node (lf 3244321) (lf 972891875701358672) (lf 3244321) (lf 3244321)) (lf 1080990361923141656)) (node (node (lf 15503646887) (lf 1080989269927788640) (lf 15503646887) (lf 15503646887)) (node (lf 53332287234073) (lf 765696606027989018) (lf 53332287234073) (lf 53332287234073)) (lf 3285391) (lf 136351657132086)) (node (node (lf 170428463505446) (lf 6493884492663606050824) (lf 170428463505446) (lf 170428463505446)) (node (lf 57731273252903) (lf 104465953177636) (lf 57731273252903) (lf 57731273252903)) (lf 102260353220619) (lf 139654621200510)))) (node (node (node (node (lf 155659) (lf 1117004869988352054) (lf 155659) (lf 155659)) (node (lf 104466155454634) (lf 693629116385280008) (lf 104466155454634) (lf 104466155454634)) (node (lf 1621357445551800392) (lf 8191327237512327004198) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 1008918473160097803)) (node (node (lf 1204243) (lf 136354475016256) (lf 1204243) (lf 1204243)) (node (lf 15436669122) (lf 6493947545257412608012) (lf 15436669122) (lf 15436669122)) (node (lf 210015244632158) (lf 7969885257028256448574) (lf 210015244632158) (lf 210015244632158)) (lf 102258876825624)) (node (node (lf 86322065875085) (lf 1035947775290556506) (lf 86322065875085) (lf 86322065875085)) (node (lf 114362968211596) (lf 6493974572352735019030) (lf 114362968211596) (lf 114362968211596)) (lf 3522875) (lf 8486511165991677591580)) (node (node (lf 128654404575394) (lf 9372026979807314968678) (lf 128654404575394) (lf 128654404575394)) (node (lf 122060489244826) (lf 8191120068630932701216) (lf 122060489244826) (lf 122060489244826)) (lf 4295163915) (lf 1144024268595511368))) (node (node (node (lf 4630585349) (lf 1144039661892517942) (lf 4630585349) (lf 4630585349)) (node (lf 175926222913568) (lf 7969759126551875895304) (lf 175926222913568) (lf 175926222913568)) (node (lf 1957999) (lf 855785096081817648) (lf 1957999) (lf 1957999)) (lf 1035947767908483083)) (node (node (lf 117108525670547) (lf 981901280421822536) (lf 117108525670547) (lf 117108525670547)) (node (lf 48933166948361) (lf 8191102043237306908684) (lf 48933166948361) (lf 48933166948361)) (node (lf 3178761) (lf 891820485338775620) (lf 3178761) (lf 3178761)) (lf 125357747929112)) (node (node (lf 1827007) (lf 125358956036182) (lf 1827007) (lf 1827007)) (node (lf 123159329734856) (lf 936849887629803542) (lf 123159329734856) (lf 123159329734856)) (lf 3490125) (lf 819749694476828716)) (node (node (lf 3288719399) (lf 111061009776666) (lf 3288719399) (lf 3288719399)) (node (lf 1585320401457315872) (lf 7453340377673756033056) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 98967589584907) (lf 128654940913750))) (node (node (node (lf 9740205138888510980100) (lf 8855337977568157040698) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 112713432342723) (lf 855758702970912776) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129856913489) (lf 999903583229689918) (lf 62129856913489) (lf 62129856913489)) (lf 1080992560946429963)) (node (node (lf 10256777027746147745798) (lf 136354744303688) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7969930299079227113608) (lf 972878683977744396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 3162391) (lf 8781587036667273412678) (lf 3162391) (lf 3162391)) (lf 125358956036120)) (node (node (lf 15235113123) (lf 1026943874973302874) (lf 15235113123) (lf 15235113123)) (node (lf 117112082825364) (lf 8191291199919214952470) (lf 117112082825364) (lf 117112082825364)) (lf 3359079) (lf 1026943871886295084)) (node (node (lf 12282388643) (lf 12751536190) (lf 12282388643) (lf 12282388643)) (node (lf 15504007331) (lf 8781623044573571514400) (lf 15504007331) (lf 15504007331)) (lf 131953475846155) (lf 128658162745450))) (node (node (node (lf 94568470126724) (lf 136352864206912) (lf 94568470126724) (lf 94568470126724)) (node (lf 8412670172896167502018) (lf 936823496263729160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859763) (lf 972891881070067792) (lf 1859763) (lf 1859763)) (lf 112162266251288)) (node (node (lf 10404224881745549475850) (lf 8265123241897275113548) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 128657491845314) (lf 828744804740546580) (lf 128657491845314) (lf 128657491845314)) (node (lf 3211559) (lf 8781650096957661364312) (lf 3211559) (lf 3211559)) (lf 1144046255204073496)) (node (node (lf 11879637129) (lf 9371981940512506298464) (lf 11879637129) (lf 11879637129)) (node (lf 1117015867454554312) (lf 936849887898239002) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3457393) (lf 136351925567546)) (node (node (lf 7010591510958326464662) (lf 5534689829625983565832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 131407143526599) (lf 972881979022753828) (lf 131407143526599) (lf 131407143526599)) (lf 1053944574500093963) (lf 8264979114614571089974)))) (node (node (node (node (lf 548883) (lf 1080980471016194102) (lf 548883) (lf 548883)) (node (lf 1564735) (lf 828750301493461000) (lf 1564735) (lf 1564735)) (node (lf 199018987479082) (lf 7969786166841337839658) (lf 199018987479082) (lf 199018987479082)) (lf 1080976068271767563)) (node (node (lf 10403094675) (lf 139653278580800) (lf 10403094675) (lf 10403094675)) (node (lf 57729259987013) (lf 7674539165976971395084) (lf 57729259987013) (lf 57729259987013)) (node (lf 2089209) (lf 7969903271426765963326) (lf 2089209) (lf 2089209)) (lf 5771886616)) (node (node (lf 87971467575436) (lf 1144037464882528352) (lf 87971467575436) (lf 87971467575436)) (node (lf 6375989323) (lf 720658410730946582) (lf 6375989323) (lf 6375989323)) (lf 3473729) (lf 9371954881531346681884)) (node (node (lf 1417261) (lf 1144050660901109872) (lf 1417261) (lf 1417261)) (node (lf 53332690034775) (lf 792721502327144480) (lf 53332690034775) (lf 53332690034775)) (lf 139646432641035) (lf 136353133527116))) (node (node (node (lf 10000343173) (lf 1117021362663014454) (lf 10000343173) (lf 10000343173)) (node (lf 13356277955) (lf 855785093397463048) (lf 13356277955) (lf 13356277955)) (node (lf 62129856897071) (lf 7453340386469849055280) (lf 62129856897071) (lf 62129856897071)) (lf 125359358738443)) (node (node (lf 117110136348821) (lf 1080980472224153672) (lf 117110136348821) (lf 117110136348821)) (node (lf 57729796874249) (lf 7010528436916257636364) (lf 57729796874249) (lf 57729796874249)) (node (lf 3326217) (lf 8191291225207982391364) (lf 3326217) (lf 3326217)) (lf 1008918473160097816)) (node (node (lf 53328528777241) (lf 125359358738518) (lf 53328528777241) (lf 53328528777241)) (node (lf 14698586323) (lf 1071957876451164182) (lf 14698586323) (lf 14698586323)) (lf 3359067) (lf 837764092986343468)) (node (node (lf 4228243495) (lf 111061412429856) (lf 4228243495) (lf 4228243495)) (node (lf 123710025179297) (lf 855771897110446112) (lf 123710025179297) (lf 123710025179297)) (lf 94563771711499) (lf 1008926175378800730))) (node (node (node (lf 221195) (lf 136353670447162) (lf 221195) (lf 221195)) (node (lf 125907840311491) (lf 7674728314962298044424) (lf 125907840311491) (lf 125907840311491)) (node (lf 1657386792662138960) (lf 936856486981271620) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 900805692213133336)) (node (node (lf 48929945346069) (lf 9371981927318366765128) (lf 48929945346069) (lf 48929945346069)) (node (lf 972891882211803272) (lf 7969849200743446724620) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 3195163) (lf 999907975907491910) (lf 3195163) (lf 3195163)) (lf 1035951066443415576)) (node (node (lf 160531650748420) (lf 1053967671760863322) (lf 160531650748420) (lf 160531650748420)) (node (lf 48934106488855) (lf 1071939182069088278) (lf 48934106488855) (lf 48934106488855)) (lf 3211625) (lf 1117019162968637484)) (node (node (lf 6863008549520194945170) (lf 122059750096976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15369781444) (lf 855775192826560548) (lf 15369781444) (lf 15369781444)) (lf 100059853537291) (lf 1053968768722354278))) (node (node (node (lf 918828892453707908) (lf 119860995244096) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8412670172895966150788) (lf 999873891047030792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712130743) (lf 999917876880851032) (lf 16712130743) (lf 16712130743)) (lf 15302295576)) (node (node (lf 14698127515) (lf 136354744336460) (lf 14698127515) (lf 14698127515)) (node (lf 42336231399437) (lf 7969714097152671875092) (lf 42336231399437) (lf 42336231399437)) (lf 3375405) (lf 1116992773615435804)) (node (node (lf 12349472934) (lf 1053968771943579750) (lf 12349472934) (lf 12349472934)) (node (lf 136354476007624) (lf 882790196339834906) (lf 136354476007624) (lf 136354476007624)) (lf 3187075) (lf 119858847760448)) (node (node (lf 9076653869361651826838) (lf 7969660047360073564168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135805726941351) (lf 130849266532388) (lf 135805726941351) (lf 135805726941351)) (lf 5771886603) (lf 900819985864589366)))) (node (node (node (node (lf 1597573) (lf 1144014369366655030) (lf 1597573) (lf 1597573)) (node (lf 69823216705591) (lf 7674566185375712411656) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407411962059) (lf 999900283755282474) (lf 131407411962059) (lf 131407411962059)) (lf 119852807929867)) (node (node (lf 14161207443) (lf 136355146186816) (lf 14161207443) (lf 14161207443)) (node (lf 44535120453641) (lf 828750301761896460) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040033) (lf 8191327250706466537534) (lf 2040033) (lf 2040033)) (lf 128649974513688)) (node (node (lf 1319063) (lf 1080990368634110054) (lf 1319063) (lf 1319063)) (node (lf 1712209) (lf 101165136379926) (lf 1712209) (lf 1712209)) (lf 3342661) (lf 1117021360918183964)) (node (node (lf 26941055082509) (lf 111060070252556) (lf 26941055082509) (lf 26941055082509)) (node (lf 17114587355) (lf 891813892027105312) (lf 17114587355) (lf 17114587355)) (lf 918820090991050763) (lf 15302557876))) (node (node (node (lf 13221666949) (lf 900822184887844922) (lf 13221666949) (lf 13221666949)) (node (lf 13624729795) (lf 972878683709308936) (lf 13624729795) (lf 13624729795)) (node (lf 110620845065368920025317422) (lf 8191291214212866113584) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1144037459110920203)) (node (node (lf 954862087519248530) (lf 1008916274136924232) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 110514274869385) (lf 765688909446594572) (lf 110514274869385) (lf 110514274869385)) (node (lf 3260685) (lf 7674755370644922777670) (lf 3260685) (lf 3260685)) (lf 119860995244056)) (node (node (lf 10625756950164750401552) (lf 1144037459110920278) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14698569875) (lf 8191210135125922136086) (lf 14698569875) (lf 14698569875)) (lf 3490139) (lf 1117002670293975084)) (node (node (lf 11216124826914795126800) (lf 104465013653546) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272225) (lf 891800694129475616) (lf 15101272225) (lf 15101272225)) (lf 1144008871808172043) (lf 136354073051226))) (node (node (node (lf 42334217805837) (lf 9371954898024021098554) (lf 42334217805837) (lf 42334217805837)) (node (lf 112713432342661) (lf 7674737322161552801800) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175194289) (lf 1071964475802632260) (lf 16175194289) (lf 16175194289)) (lf 1053928081825431576)) (node (node (lf 18143619751945) (lf 1117024662405906504) (lf 18143619751945) (lf 18143619751945)) (node (lf 120410282221763) (lf 8191246158425383026700) (lf 120410282221763) (lf 120410282221763)) (node (lf 3473693) (lf 936859780147445834) (lf 3473693) (lf 3473693)) (lf 1144037459110920216)) (node (node (lf 10847144912192639614982) (lf 9371981937213971415130) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1777753) (lf 6494019610548032061466) (lf 1777753) (lf 1777753)) (lf 3441003) (lf 981884786405228598)) (node (node (lf 12148162708) (lf 130856782774366) (lf 12148162708) (lf 12148162708)) (node (lf 1876164) (lf 101166881308708) (lf 1876164) (lf 1876164)) (lf 1080963973643681803) (lf 136355146793066))) (node (node (node (lf 647179) (lf 16643702848) (lf 647179) (lf 647179)) (node (lf 98530627489893313900199942) (lf 6493929530858903093260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144050661371723958) (lf 1071978769453793374) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 16644472856)) (node (node (lf 14698373275) (lf 1144050658485190732) (lf 14698373275) (lf 14698373275)) (node (lf 1495237412451287052) (lf 972878684514615316) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3211569) (lf 1053928081825726492)) (node (node (lf 1400875) (lf 1080992568731107434) (lf 1400875) (lf 1400875)) (node (lf 190221820584010) (lf 8191291202118238208026) (lf 190221820584010) (lf 190221820584010)) (lf 3383707) (lf 16644472896)) (node (node (lf 16711622837) (lf 6493929528659879837704) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720846502) (lf 7969849215037097885734) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 126450682822667) (lf 125356539904054))))) (node (node (node (node (node (lf 155653) (lf 1117002670965063734) (lf 155653) (lf 155653)) (node (lf 172627486793754) (lf 8781325793804024987656) (lf 172627486793754) (lf 172627486793754)) (node (lf 62129454243913) (lf 7969885243834116915238) (lf 62129454243913) (lf 62129454243913)) (lf 1035937872303685643)) (node (node (lf 2214731785) (lf 1035951066443415616) (lf 2214731785) (lf 2214731785)) (node (lf 126457260597442) (lf 8781325796003048243212) (lf 126457260597442) (lf 126457260597442)) (node (lf 136905708208312) (lf 8191237178713918963774) (lf 136905708208312) (lf 136905708208312)) (lf 1008906378532012056)) (node (node (lf 1279038238836817932) (lf 16644735062) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 114362968260804) (lf 8191327227616722354196) (lf 114362968260804) (lf 114362968260804)) (lf 3391803) (lf 136353670201372)) (node (node (lf 129205167038635) (lf 139654621593726) (lf 129205167038635) (lf 129205167038635)) (node (lf 122610245066955) (lf 972865486348124192) (lf 122610245066955) (lf 122610245066955)) (lf 3539327) (lf 1053952276047937608))) (node (node (node (lf 872488965) (lf 1053967669344944182) (lf 872488965) (lf 872488965)) (node (lf 35738356162593) (lf 792708304429416456) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857656139946) (lf 7969876238833885413418) (lf 130857656139946) (lf 130857656139946)) (lf 131948912230411)) (node (node (lf 10182728842672787832836) (lf 1026932878648901704) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 57729796874309) (lf 6272640659568023879692) (lf 57729796874309) (lf 57729796874309)) (node (lf 3449251) (lf 1071961172301643838) (lf 3449251) (lf 3449251)) (lf 116561654906904)) (node (node (lf 1826971) (lf 136355549708400) (lf 1826971) (lf 1826971)) (node (lf 123709085556937) (lf 7010555464011580047382) (lf 123709085556937) (lf 123709085556937)) (lf 3162443) (lf 125356406571052)) (node (node (lf 11611226252) (lf 111060741341206) (lf 11611226252) (lf 11611226252)) (node (lf 53332689952801) (lf 101165808025632) (lf 53332689952801) (lf 53332689952801)) (lf 1053928081825431563) (lf 119858847760470))) (node (node (node (lf 1122313) (lf 1035930175722225722) (lf 1122313) (lf 1122313)) (node (lf 8338874188302428700867) (lf 7674701293364533772296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139654084813030) (lf 909831590682116158) (lf 139654084813030) (lf 139654084813030)) (lf 1080990361923141643)) (node (node (lf 47830433718291) (lf 9371927884122838220872) (lf 47830433718291) (lf 47830433718291)) (node (lf 119310502109321) (lf 855785093665898508) (lf 119310502109321) (lf 119310502109321)) (node (lf 3293455) (lf 7969930297422576746566) (lf 3293455) (lf 3293455)) (lf 16643702808)) (node (node (lf 12013854883) (lf 136355548889174) (lf 12013854883) (lf 12013854883)) (node (lf 119311307415701) (lf 8781541974282720559126) (lf 119311307415701) (lf 119311307415701)) (lf 3490145) (lf 1080980470345105452)) (node (node (lf 12148170915) (lf 111063425695806) (lf 12148170915) (lf 12148170915)) (node (lf 15369789603) (lf 8781587015776552484896) (lf 15369789603) (lf 15369789603)) (lf 126455917625355) (lf 1080987067951743072))) (node (node (node (lf 112710479093893) (lf 1117024661466382394) (lf 112710479093893) (lf 112710479093893)) (node (lf 117111747289221) (lf 909801898499457032) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635)) (lf 136350984929304)) (node (node (lf 10330573011789929414664) (lf 1144030867275890764) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 128656552321218) (lf 8781650055176219508748) (lf 128656552321218) (lf 128656552321218)) (node (lf 3178789) (lf 8781623070961850581072) (lf 3178789) (lf 3178789)) (lf 136354877718552)) (node (node (lf 127005875298467) (lf 136354744500320) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709622493385) (lf 7674638252865355120666) (lf 123709622493385) (lf 123709622493385)) (lf 3342703) (lf 900822192135667770)) (node (node (lf 170428463505430) (lf 7231754255613330292744) (lf 170428463505430) (lf 170428463505430)) (node (lf 61029808136231) (lf 114361557975076) (lf 61029808136231) (lf 61029808136231)) (lf 981886979388424203) (lf 7379535399074901999670)))) (node (node (node (node (lf 286731) (lf 116560447062070) (lf 286731) (lf 286731)) (node (lf 104466155454618) (lf 720650709586149384) (lf 104466155454618) (lf 104466155454618)) (node (lf 197919610052680) (lf 999890383721447462) (lf 197919610052680) (lf 197919610052680)) (lf 125358016397323)) (node (node (lf 1543675923) (lf 1144037459110920256) (lf 1543675923) (lf 1543675923)) (node (lf 1646665) (lf 828747003226963980) (lf 1646665) (lf 1646665)) (node (lf 210015244632126) (lf 8191246185913173721150) (lf 210015244632126) (lf 210015244632126)) (lf 136351924568088)) (node (node (lf 88521223348365) (lf 1053962173800071258) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436465223) (lf 828750302432985110) (lf 5436465223) (lf 5436465223)) (lf 3350935) (lf 8634085118581622439964)) (node (node (lf 128655344107691) (lf 1144050660230021222) (lf 128655344107691) (lf 128655344107691)) (node (lf 122060489179290) (lf 7010555469509138186272) (lf 122060489179290) (lf 122060489179290)) (lf 123151744958475) (lf 116561924227148))) (node (node (node (lf 2483134469) (lf 8855473083357955145782) (lf 2483134469) (lf 2483134469)) (node (lf 1597507) (lf 7674638242969750470664) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 909828291610361904) (lf 62129856929895) (lf 62129856929895)) (lf 1053962166686400523)) (node (node (lf 117110136283283) (lf 1008922878186094664) (lf 117110136283283) (lf 117110136283283)) (node (lf 57729259970569) (lf 747674510937079820) (lf 57729259970569) (lf 57729259970569)) (node (lf 3211529) (lf 7674755369545411149892) (lf 3211529) (lf 3211529)) (lf 1080973869248479256)) (node (node (lf 999903581619568790) (lf 1035947767908483158) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 131955422757064) (lf 972878684648833046) (lf 131955422757064) (lf 131955422757064)) (lf 3539277) (lf 954863188103839788)) (node (node (lf 4228259887) (lf 114359544709146) (lf 4228259887) (lf 4228259887)) (node (lf 1585320401457250336) (lf 7674701306558673305632) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 837764092583575563) (lf 131953475846230))) (node (node (node (lf 13490004101) (lf 9371846811632964010042) (lf 13490004101) (lf 13490004101)) (node (lf 117111478853827) (lf 8781505937789120135176) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856913457) (lf 104465953521726) (lf 62129856913457) (lf 62129856913457)) (lf 1144042956669141003)) (node (node (lf 12215050386) (lf 8634112164368642523208) (lf 12215050386) (lf 12215050386)) (node (lf 936859236700815496) (lf 999900281742016524) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3277079) (lf 8191327255104513048646) (lf 3277079) (lf 3277079)) (lf 136354072313880)) (node (node (lf 1017911383730471075) (lf 8486511200076538052698) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 118761551593620) (lf 8191327228716233981974) (lf 118761551593620) (lf 118761551593620)) (lf 3424615) (lf 9371954890327439704108)) (node (node (lf 12282388627) (lf 130854635290686) (lf 12282388627) (lf 12282388627)) (node (lf 15772442819) (lf 999887085186564128) (lf 15772442819) (lf 15772442819)) (lf 16644472843) (lf 131956697628784))) (node (node (node (lf 112160656171140) (lf 1144024264971190336) (lf 112160656171140) (lf 112160656171140)) (node (lf 7822338331541218279556) (lf 8191327221019652587528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1728691) (lf 999913478834339920) (lf 1728691) (lf 1728691)) (lf 14228553752)) (node (node (lf 10404368996933625331722) (lf 8634085144969901506636) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1679437) (lf 7969669061156398088212) (lf 1679437) (lf 1679437)) (node (lf 3309863) (lf 1071978764487688286) (lf 3309863) (lf 3309863)) (lf 139654620758040)) (node (node (lf 12416508041) (lf 1117024664016519264) (lf 12416508041) (lf 12416508041)) (node (lf 123159866671304) (lf 7453340374375221149722) (lf 123159866671304) (lf 123159866671304)) (lf 3482023) (lf 109963242963008)) (node (node (lf 9076653869361651925158) (lf 5903624711100845686792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131407143526567) (lf 999903577189629988) (lf 131407143526567) (lf 131407143526567)) (lf 1080966172666970123) (lf 1026922981836144694)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136353670414390) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35738356244535) (lf 7010483398720960593928) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545428901930) (lf 792726999885283370) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1144026463994478603)) (node (node (lf 12013707411) (lf 1080990361923141696) (lf 12013707411) (lf 12013707411)) (node (lf 40136939708425) (lf 8191048000041778364428) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089201) (lf 7969930293024530235454) (lf 2089201) (lf 2089201)) (lf 123151745286168)) (node (node (lf 86321998758028) (lf 128658163007594) (lf 86321998758028) (lf 86321998758028)) (node (lf 7449731147) (lf 8781370837496880168982) (lf 7449731147) (lf 7449731147)) (lf 3506497) (lf 1080989265364385820)) (node (node (lf 26941055131685) (lf 84671790792716) (lf 26941055131685) (lf 26941055131685)) (node (lf 69825498701915) (lf 8781442900588476366880) (lf 69825498701915) (lf 69825498701915)) (lf 98966515712011) (lf 14228553814))) (node (node (node (lf 13221568645) (lf 1117024661197946934) (lf 13221568645) (lf 13221568645)) (node (lf 13624713411) (lf 882806691161735176) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574799) (lf 7969849220534656024624) (lf 69826572574799) (lf 69826572574799)) (lf 1035951066443415563)) (node (node (lf 117110136283269) (lf 136353670561864) (lf 117110136283269) (lf 117110136283269)) (node (lf 57730333745161) (lf 7305676342096147333132) (lf 57730333745161) (lf 57730333745161)) (node (lf 3178765) (lf 936856481612562500) (lf 3178765) (lf 3178765)) (lf 1080976068271767576)) (node (node (lf 53330676293661) (lf 1035951066443415638) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295916739) (lf 7305766419586253045782) (lf 14295916739) (lf 14295916739)) (lf 3391835) (lf 9371783753541599313964)) (node (node (lf 7449468967) (lf 118757993938976) (lf 7449468967) (lf 7449468967)) (node (lf 123710025113761) (lf 7305793446681575456800) (lf 123710025113761) (lf 123710025113761)) (lf 981879282806915083) (lf 125358956773466))) (node (node (node (lf 352267) (lf 1144030866067931194) (lf 352267) (lf 352267)) (node (lf 125908377182403) (lf 7969876220142187741192) (lf 125908377182403) (lf 125908377182403)) (node (lf 1657386792662138928) (lf 972885284000301124) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 85767678558232)) (node (node (lf 18143619768329) (lf 8855491107652069310536) (lf 18143619768329) (lf 18143619768329)) (node (lf 1663051) (lf 8191210129628363997196) (lf 1663051) (lf 1663051)) (node (lf 3277083) (lf 8781650087062056714310) (lf 3277083) (lf 3277083)) (lf 1053965465221333016)) (node (node (lf 1368103) (lf 1080989269525135450) (lf 1368103) (lf 1368103)) (node (lf 52232641372183) (lf 6272613645666841002010) (lf 52232641372183) (lf 52232641372183)) (lf 3342697) (lf 1117024660526858284)) (node (node (lf 101716973740181) (lf 130855843250256) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876194) (lf 101166478606372) (lf 1876194) (lf 1876194)) (lf 918834384642424843) (lf 1080990366486626406))) (node (node (node (lf 139275) (lf 16644735040) (lf 139275) (lf 139275)) (node (lf 8412670172896167501956) (lf 1071931485487693832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17114783975) (lf 118759604682840) (lf 17114783975) (lf 17114783975)) (lf 126455917625368)) (node (node (lf 102814874558611) (lf 8855473095452583051340) (lf 102814874558611) (lf 102814874558611)) (node (lf 44535388872717) (lf 720657311219318804) (lf 44535388872717) (lf 44535388872717)) (lf 3391789) (lf 85767678853148)) (node (node (lf 11812520072) (lf 1080990369707851878) (lf 11812520072) (lf 11812520072)) (node (lf 1117015867454554312) (lf 891797395594592282) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3219847) (lf 123157382692928)) (node (node (lf 12416639157) (lf 666607518621007880) (lf 12416639157) (lf 12416639157)) (node (lf 131407143297191) (lf 972878685722574886) (lf 131407143297191) (lf 131407143297191)) (lf 119852807749643) (lf 116560446881846)))) (node (node (node (node (lf 1335443) (lf 1026943872557383734) (lf 1335443) (lf 1335443)) (node (lf 12819325111) (lf 7969714090555602108424) (lf 12819325111) (lf 12819325111)) (node (lf 131407411962027) (lf 1071957877793341482) (lf 131407411962027) (lf 131407411962027)) (lf 123151745466379)) (node (node (lf 12013756563) (lf 136355548889152) (lf 12013756563) (lf 12013756563)) (node (lf 57730333745223) (lf 101164465291276) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974497) (lf 972881980096708670) (lf 1974497) (lf 1974497)) (lf 131948912050200)) (node (node (lf 1564833) (lf 136354878619750) (lf 1564833) (lf 1564833)) (node (lf 53331750395977) (lf 972859988789985302) (lf 53331750395977) (lf 53331750395977)) (lf 3162439) (lf 1144050655263965212)) (node (node (lf 1351106279510458380) (lf 114358605185036) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 139653010940122) (lf 909828290536620064) (lf 139653010940122) (lf 139653010940122)) (lf 85767678558219) (lf 128657089003626))) (node (node (node (lf 73735) (lf 116560715317306) (lf 73735) (lf 73735)) (node (lf 14161600707) (lf 999900281473581064) (lf 14161600707) (lf 14161600707)) (node (lf 132507192090855) (lf 936845486496284720) (lf 132507192090855) (lf 132507192090855)) (lf 126459138850827)) (node (node (lf 954862087049461892) (lf 136352864321608) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 119311039013063) (lf 828759097855049740) (lf 119311039013063) (lf 119311039013063)) (node (lf 3293453) (lf 7969903275824812474438) (lf 3293453) (lf 3293453)) (lf 123159530176536)) (node (node (lf 15100813469) (lf 131956697071702) (lf 15100813469) (lf 15100813469)) (node (lf 981901281160872082) (lf 855766399552307222) (lf 981901281160872082) (lf 981901281160872082)) (lf 3539291) (lf 1026932876769853484)) (node (node (lf 16174686381) (lf 104465416306736) (lf 16174686381) (lf 16174686381)) (node (lf 15101206689) (lf 7674755349754201849888) (lf 15101206689) (lf 15101206689)) (lf 100067638165515) (lf 1144034164200161370))) (node (node (node (lf 80999653353768227677749252) (lf 136354744188986) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125908377215173) (lf 7969885227341442498568) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507191877809) (lf 936857586492899398) (lf 132507191877809) (lf 132507191877809)) (lf 1080949679992307736)) (node (node (lf 48930482233365) (lf 9372026963314640552008) (lf 48930482233365) (lf 48930482233365)) (node (lf 129206375243971) (lf 891789699013197836) (lf 129206375243971) (lf 129206375243971)) (node (lf 3490077) (lf 8191327257303536304202) (lf 3490077) (lf 3490077)) (lf 131956697071640)) (node (node (lf 10847144912193109417990) (lf 9372026973210245202010) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 53332287348809) (lf 7010528444612839030810) (lf 53332287348809) (lf 53332287348809)) (lf 3457387) (lf 1008906384169500726)) (node (node (lf 12349513876) (lf 15972810856) (lf 12349513876) (lf 12349513876)) (node (lf 1892455) (lf 855780690384781348) (lf 1892455) (lf 1892455)) (lf 1144014369366392843) (lf 1144042960293183594))) (node (node (node (lf 9961593105863934033926) (lf 139646433148992) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 98531217785703672605851654) (lf 7010438364923710062604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130777) (lf 130854232637544) (lf 16712130777) (lf 16712130777)) (lf 139650057355288)) (node (node (lf 120409073868947) (lf 119860995244118) (lf 120409073868947) (lf 120409073868947)) (node (lf 114912724082885) (lf 999900282278887444) (lf 114912724082885) (lf 114912724082885)) (lf 3359031) (lf 1080949679992602652)) (node (node (lf 58827831877675) (lf 136355147186282) (lf 58827831877675) (lf 58827831877675)) (node (lf 190221820583962) (lf 936833391868379162) (lf 190221820583962) (lf 190221820583962)) (lf 3408255) (lf 918844287226576968)) (node (node (lf 136351858475188) (lf 828744803935240200) (lf 136351858475188) (lf 136351858475188)) (node (lf 1071983720075411622) (lf 8191210143922015158310) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 128649974513675) (lf 1035927976698970166))))) (node (node (node (node (node (lf 286725) (lf 9371846809433940754486) (lf 286725) (lf 286725)) (node (lf 1414164371814563866) (lf 7231817306008113594376) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1621357445551800392) (lf 8191246172719034187814) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 112155958018059)) (node (node (lf 5435957257) (lf 1053965465221333056) (lf 5435957257) (lf 5435957257)) (node (lf 126457260597442) (lf 6125012663782550487052) (lf 126457260597442) (lf 126457260597442)) (node (lf 2089087) (lf 882809987549134910) (lf 2089087) (lf 2089087)) (lf 136351656099864)) (node (node (lf 88521223397525) (lf 139652204838998) (lf 88521223397525) (lf 88521223397525)) (node (lf 114362968260748) (lf 720658406167543830) (lf 114362968260748) (lf 114362968260748)) (lf 3473723) (lf 1008892084881113116)) (node (node (lf 129205167022243) (lf 1117021365884239974) (lf 129205167022243) (lf 129205167022243)) (node (lf 122610245001371) (lf 7969741125347505913888) (lf 122610245001371) (lf 122610245001371)) (lf 94560952975371) (lf 1080973873812209736))) (node (node (node (lf 1409359877) (lf 1080989267109216310) (lf 1409359877) (lf 1409359877)) (node (lf 175926223028272) (lf 972852292208590856) (lf 175926223028272) (lf 175926223028272)) (node (lf 129207784521898) (lf 7969885246033140170794) (lf 129207784521898) (lf 129207784521898)) (lf 139646433148939)) (node (node (lf 1243006692703223812) (lf 1117004871196311624) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 44535120437257) (lf 7305658327697637818380) (lf 44535120437257) (lf 44535120437257)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023)) (lf 109956934729752)) (node (node (lf 1564823) (lf 1144046260975550576) (lf 1564823) (lf 1564823)) (node (lf 132505178579145) (lf 7969786155846221561878) (lf 132505178579145) (lf 132505178579145)) (lf 3375437) (lf 136351522848812)) (node (node (lf 11812577420) (lf 118757322850326) (lf 11812577420) (lf 11812577420)) (node (lf 53332287299617) (lf 1071957877122252832) (lf 53332287299617) (lf 53332287299617)) (lf 1080949679992307723) (lf 123157382692950))) (node (node (node (lf 9739988966106397196292) (lf 136351924617274) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1613893) (lf 7969849198544423469064) (lf 1613893) (lf 1613893)) (node (lf 139654017663206) (lf 936853188446388286) (lf 139654017663206) (lf 139654017663206)) (lf 136354877718539)) (node (node (lf 47832447000599) (lf 1117015866312753224) (lf 47832447000599) (lf 47832447000599)) (node (lf 119311039013001) (lf 909828289194442764) (lf 119311039013001) (lf 119311039013001)) (node (lf 3195157) (lf 8191291226307494019142) (lf 3195157) (lf 3195157)) (lf 139646433148952)) (node (node (lf 15235080355) (lf 1144046255204073558) (lf 15235080355) (lf 15235080355)) (node (lf 118761551708356) (lf 7674755344256643710998) (lf 118761551708356) (lf 118761551708356)) (lf 3514795) (lf 1144008871808516140)) (node (node (lf 12148170899) (lf 118760007204926) (lf 12148170899) (lf 12148170899)) (node (lf 15772475619) (lf 8191327234213792120864) (lf 15772475619) (lf 15772475619)) (lf 128654940913671) (lf 136354475704416))) (node (node (node (lf 112711552835717) (lf 9372026955618059157562) (lf 112711552835717) (lf 112711552835717)) (node (lf 125907840311429) (lf 7969930263337716285448) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023603) (lf 936859785516154954) (lf 2023603) (lf 2023603)) (lf 1144008871808172056)) (node (node (lf 1269787) (lf 1008918473160179788) (lf 1269787) (lf 1269787)) (node (lf 128657491853515) (lf 1071933684510949388) (lf 128657491853515) (lf 128657491853515)) (node (lf 3227941) (lf 999913473465630800) (lf 3227941) (lf 3227941)) (lf 136355146186776)) (node (node (lf 126456052375714) (lf 1144039664711090272) (lf 126456052375714) (lf 126456052375714)) (node (lf 136904298930389) (lf 8191147086930162090010) (lf 136904298930389) (lf 136904298930389)) (lf 3375473) (lf 102266661683258)) (node (node (lf 105015777091763) (lf 7453115184498247565320) (lf 105015777091763) (lf 105015777091763)) (node (lf 1612349146718330950) (lf 118759604551716) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 125356808290315) (lf 954865387798216758)))) (node (node (node (node (lf 548875) (lf 981901279213862966) (lf 548875) (lf 548875)) (node (lf 104466155389082) (lf 6125039683181291503624) (lf 104466155389082) (lf 104466155389082)) (node (lf 1925227) (lf 8781650069469870669862) (lf 1925227) (lf 1925227)) (lf 1035940071326973963)) (node (node (lf 1812127763) (lf 131956697071680) (lf 1812127763) (lf 1812127763)) (node (lf 44535120453701) (lf 7010456379322219577356) (lf 44535120453701) (lf 44535120453701)) (node (lf 210015244501054) (lf 891817186803892286) (lf 210015244501054) (lf 210015244501054)) (lf 1144016568389681176)) (node (node (lf 720662262378037388) (lf 1144034166347645018) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6376005711) (lf 7010483406417541988374) (lf 6376005711) (lf 6376005711)) (lf 3375425) (lf 8855446047466539712540)) (node (node (lf 1053944578930204834) (lf 1117024664687607914) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 120410617757850) (lf 7674638256163890004000) (lf 120410617757850) (lf 120410617757850)) (lf 126450682494987) (lf 1008918478797406284))) (node (node (node (lf 4630618117) (lf 1117019163639726134) (lf 4630618117) (lf 4630618117)) (node (lf 4765294659) (lf 7969786148149640167432) (lf 4765294659) (lf 4765294659)) (node (lf 69826572574827) (lf 936849889374634032) (lf 69826572574827) (lf 69826572574827)) (lf 1080983764853276683)) (node (node (lf 99516339626117) (lf 125358554284104) (lf 99516339626117) (lf 99516339626117)) (node (lf 57730333810761) (lf 8781397853597086302220) (lf 57730333810761) (lf 57730333810761)) (node (lf 3227913) (lf 909834883848290372) (lf 3227913) (lf 3227913)) (lf 136352864206872)) (node (node (lf 1318945) (lf 1080983764853276758) (lf 1318945) (lf 1318945)) (node (lf 131956429430988) (lf 999900282413105174) (lf 131956429430988) (lf 131956429430988)) (lf 3424599) (lf 1116992774689177644)) (node (node (lf 7449485359) (lf 130852219371546) (lf 7449485359) (lf 7449485359)) (node (lf 1585320401054597152) (lf 7969849211738563002400) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 94562295316491) (lf 16644472918))) (node (node (node (lf 13422895236) (lf 8855355991966666555450) (lf 13422895236) (lf 13422895236)) (node (lf 125907571876035) (lf 7305793433487435923464) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856716849) (lf 1071961177267748926) (lf 62129856716849) (lf 62129856716849)) (lf 1144046255204073483)) (node (node (lf 18143619768341) (lf 8855473093253559795784) (lf 18143619768341) (lf 18143619768341)) (node (lf 972888033719779464) (lf 7305766414088694906892) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3424537) (lf 972886378143219782) (lf 3424537) (lf 3424537)) (lf 1144034160575987736)) (node (node (lf 160531650748450) (lf 8855446081551400173658) (lf 160531650748450) (lf 160531650748450)) (node (lf 52232775721031) (lf 972859989864153110) (lf 52232775721031) (lf 52232775721031)) (lf 3457383) (lf 136354744074284)) (node (node (lf 12550824099) (lf 122059079008326) (lf 12550824099) (lf 12550824099)) (node (lf 15772442787) (lf 1071944679627227168) (lf 15772442787) (lf 15772442787)) (lf 139650057355275) (lf 16644866228))) (node (node (node (lf 112161729912964) (lf 1080976068271767616) (lf 112161729912964) (lf 112161729912964)) (node (lf 8412634141899923931268) (lf 972852293282758664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255098540210) (lf 114361558171728) (lf 135255098540210) (lf 135255098540210)) (lf 12080300056)) (node (node (lf 10537361555) (lf 1117015866581188684) (lf 10537361555) (lf 10537361555)) (node (lf 44535388921925) (lf 675621314945531924) (lf 44535388921925) (lf 44535388921925)) (lf 3326247) (lf 1008905283047260188)) (node (node (lf 12416589961) (lf 9372026976508780085344) (lf 12416589961) (lf 12416589961)) (node (lf 136354476007636) (lf 7674701303260138422298) (lf 136354476007636) (lf 136354476007636)) (lf 3252619) (lf 14228553792)) (node (node (lf 9076653869361651925142) (lf 828743704423596040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 127008828350631) (lf 104460584468516) (lf 127008828350631) (lf 127008828350631)) (lf 1144016568389681163) (lf 8486340043499488362550)))) (node (node (node (node (lf 1204357) (lf 1144030865799495734) (lf 1204357) (lf 1204357)) (node (lf 69823350956091) (lf 7231844327605877866504) (lf 69823350956091) (lf 69823350956091)) (node (lf 199018785882154) (lf 909828291207708714) (lf 199018785882154) (lf 199018785882154)) (lf 15302557707)) (node (node (lf 14161191059) (lf 136354877718592) (lf 14161191059) (lf 14161191059)) (node (lf 48933703852103) (lf 693631315408535564) (lf 48933703852103) (lf 48933703852103)) (node (lf 2089185) (lf 8191291221909447508030) (lf 2089185) (lf 2089185)) (lf 15301345304)) (node (node (lf 87971467526284) (lf 16644866260) (lf 87971467526284) (lf 87971467526284)) (node (lf 6375989319) (lf 765694402843934742) (lf 6375989319) (lf 6375989319)) (lf 3522881) (lf 136354743943196)) (node (node (lf 26941055131661) (lf 87970325725196) (lf 26941055131661) (lf 26941055131661)) (node (lf 69825498701911) (lf 855785095008075808) (lf 69825498701911) (lf 69825498701911)) (lf 837755296490422283) (lf 119860995981402))) (node (node (node (lf 10000375941) (lf 9372026953419035902006) (lf 10000375941) (lf 10000375941)) (node (lf 14161584323) (lf 891813890416492552) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574767) (lf 855780693203468336) (lf 69826572574767) (lf 69826572574767)) (lf 1053965465221333003)) (node (node (lf 810733704834072708) (lf 1144030867007455304) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 114912455614661) (lf 7969759128750899150860) (lf 114912455614661) (lf 114912455614661)) (node (lf 3195149) (lf 972885278631592004) (lf 3195149) (lf 3195149)) (lf 136353132675096)) (node (node (lf 53328528744465) (lf 1080987063388209238) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295916691) (lf 7674701301061115166742) (lf 14295916691) (lf 14295916691)) (lf 3440987) (lf 136350985093164)) (node (node (lf 1450033) (lf 10738270240) (lf 1450033) (lf 1450033)) (node (lf 15101272273) (lf 7674728328156437577760) (lf 15101272273) (lf 15101272273)) (lf 1008900880973791243) (lf 1035947773143072858))) (node (node (node (lf 614411) (lf 1144016568389910586) (lf 614411) (lf 614411)) (node (lf 117111747322053) (lf 8191237149027105013768) (lf 117111747322053) (lf 117111747322053)) (node (lf 1657386792661942320) (lf 999906881764573252) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 125354794778648)) (node (node (lf 48930482233367) (lf 1117021363870974024) (lf 48930482233367) (lf 48930482233367)) (node (lf 58829979623499) (lf 855760901994168332) (lf 58829979623499) (lf 58829979623499)) (node (lf 3293467) (lf 7969930299621600002122) (lf 3293467) (lf 3293467)) (lf 1080987063388209176)) (node (node (lf 10846928735012479320070) (lf 136354744451162) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1540282755513507910) (lf 7453205266386399789082) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3359083) (lf 900819993112412214)) (node (node (lf 12349513906) (lf 122060286967896) (lf 12349513906) (lf 12349513906)) (node (lf 15369781444) (lf 972870983906312228) (lf 15369781444) (lf 15369781444)) (lf 1008906378532012043) (lf 136354878357606))) (node (node (node (lf 647185) (lf 139652204838976) (lf 647185) (lf 647185)) (node (lf 1630279) (lf 675616912335618060) (lf 1630279) (lf 1630279)) (node (lf 17114783927) (lf 1071975470918910040) (lf 17114783927) (lf 17114783927)) (lf 128654940913688)) (node (node (lf 120407060603027) (lf 1117024662674341964) (lf 120407060603027) (lf 120407060603027)) (node (lf 12248998395249496195084) (lf 7010528441314304147476) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3457325) (lf 125354795073564)) (node (node (lf 12349390984) (lf 136354878750822) (lf 12349390984) (lf 12349390984)) (node (lf 1794139) (lf 7674755346455666966554) (lf 1794139) (lf 1794139)) (lf 3416479) (lf 15302295616)) (node (node (lf 136901614297269) (lf 5903633718300100444168) (lf 136901614297269) (lf 136901614297269)) (node (lf 135805189808295) (lf 1071957877524906022) (lf 135805189808295) (lf 135805189808295)) (lf 123151745286155) (lf 100061330014262)))) (node (node (node (node (lf 1597587) (lf 8486511180285328752694) (lf 1597587) (lf 1597587)) (node (lf 140200551866551) (lf 720650714149552136) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407411765419) (lf 7305766430581369323562) (lf 131407411765419) (lf 131407411765419)) (lf 15301525515)) (node (node (lf 14161240211) (lf 1144046255204073536) (lf 14161240211) (lf 14161240211)) (node (lf 48933166964745) (lf 855760899175383052) (lf 48933166964745) (lf 48933166964745)) (node (lf 139654621692128) (lf 8781623061066245931070) (lf 139654621692128) (lf 139654621692128)) (lf 16643522584)) (node (node (lf 1826977) (lf 1144040763417411686) (lf 1826977) (lf 1826977)) (node (lf 62127843418185) (lf 7305658333195195957270) (lf 62127843418185) (lf 62127843418185)) (lf 3211591) (lf 918833291573428268)) (node (node (lf 97318390292621) (lf 122055186694156) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843297) (lf 936849888300892192) (lf 1843297) (lf 1843297)) (lf 1008892084880637963) (lf 131955623886960))) (node (node (node (lf 188423) (lf 102260353269818) (lf 188423) (lf 188423)) (node (lf 15235342531) (lf 101164197412872) (lf 15235342531) (lf 15235342531)) (node (lf 1144046262788374758) (lf 8191327243009885143088) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 131956697071627)) (node (node (lf 7822230220957683957892) (lf 1144024264971305032) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 114912455614601) (lf 7010555458514021908492) (lf 114912455614601) (lf 114912455614601)) (node (lf 3162383) (lf 8191264204709729747014) (lf 3162383) (lf 3162383)) (lf 16644735000)) (node (node (lf 15033704604) (lf 16644866134) (lf 15033704604) (lf 15033704604)) (node (lf 119311307530437) (lf 7453367393773962166294) (lf 119311307530437) (lf 119311307530437)) (lf 3318163) (lf 1117004869317263404)) (node (node (lf 16107577516) (lf 13960151120) (lf 16107577516) (lf 16107577516)) (node (lf 15504023779) (lf 7969930276531855818784) (lf 15504023779) (lf 15504023779)) (lf 12080119819) (lf 125359359426656))) (node (node (node (lf 81000833945388945089052676) (lf 1144039662160953402) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 117111478853765) (lf 8191246156226359771144) (lf 117111478853765) (lf 117111478853765)) (node (lf 16174948529) (lf 972886383511928902) (lf 16174948529) (lf 16174948529)) (lf 136349911056408)) (node (node (lf 48929945329673) (lf 1144050658216755272) (lf 48929945329673) (lf 48929945329673)) (node (lf 129207314784459) (lf 8781541968785162420236) (lf 129207314784459) (lf 129207314784459)) (node (lf 3522845) (lf 972888577166475338) (lf 3522845) (lf 3522845)) (lf 16644866072)) (node (node (lf 12282290339) (lf 1144050659424714842) (lf 12282290339) (lf 12282290339)) (node (lf 53332287348761) (lf 7674611231267590848538) (lf 53332287348761) (lf 53332287348761)) (lf 3506539) (lf 125356540854326)) (node (node (lf 1499191) (lf 630578717038575624) (lf 1499191) (lf 1499191)) (node (lf 61029942616135) (lf 972874282441244708) (lf 61029942616135) (lf 61029942616135)) (lf 102258876825611) (lf 136355549446256))) (node (node (node (lf 1140957193) (lf 125358956036160) (lf 1140957193) (lf 1140957193)) (node (lf 98531217821735768159698950) (lf 7231799293808627335180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712130745) (lf 7305793463174249873470) (lf 16712130745) (lf 16712130745)) (lf 837769590141796376)) (node (node (lf 1286173) (lf 123159530176598) (lf 1286173) (lf 1286173)) (node (lf 114912724082829) (lf 7305766418486741418004) (lf 114912724082829) (lf 114912724082829)) (lf 3408183) (lf 136349911351324)) (node (node (lf 90067113590792198824411146) (lf 1144042963514409066) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1558297154224209946) (lf 8781587012478017601562) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3441023) (lf 116561655791688)) (node (node (lf 1531963) (lf 7010438362724686807048) (lf 1531963) (lf 1531963)) (node (lf 1108012517094375590) (lf 855775195645329446) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 131948912050187) (lf 1053942375476887606))))) (node (node (node (node (node (lf 548869) (lf 954875283403014198) (lf 548869) (lf 548869)) (node (lf 105015911211163) (lf 7674539163777948139528) (lf 105015911211163) (lf 105015911211163)) (node (lf 197919140266056) (lf 8781559997477323096102) (lf 197919140266056) (lf 197919140266056)) (lf 981896874993221643)) (node (node (lf 5436219409) (lf 1080987063388209216) (lf 5436219409) (lf 5436219409)) (node (lf 15436677319) (lf 6272586616372495335436) (lf 15436677319) (lf 15436677319)) (node (lf 69826438225983) (lf 7674737351848366751806) (lf 69826438225983) (lf 69826438225983)) (lf 1144014369366392856)) (node (node (lf 88521223397517) (lf 1008926177526284378) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713499443340) (lf 6125039690877872898070) (lf 112713499443340) (lf 112713499443340)) (lf 3506491) (lf 1026943870812553244)) (node (node (lf 102266125508770) (lf 1117024664419172454) (lf 102266125508770) (lf 102266125508770)) (node (lf 122060489244874) (lf 7010528447911373914144) (lf 122060489244874) (lf 122060489244874)) (lf 102258473893899) (lf 136352865091656))) (node (node (node (lf 2483101701) (lf 136354744156214) (lf 2483101701) (lf 2483101701)) (node (lf 175926223028256) (lf 6494019600652427411464) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071985919098699946) (lf 8191327239711350259754) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1008926169741606923)) (node (node (lf 99516339626131) (lf 116561655021640) (lf 99516339626131) (lf 99516339626131)) (node (lf 57730333745221) (lf 7453232280287582666764) (lf 57730333745221) (lf 57730333745221)) (node (lf 3383707) (lf 7969885260326791331908) (lf 3383707) (lf 3383707)) (lf 1008916274136809496)) (node (node (lf 1826967) (lf 139654621462654) (lf 1826967) (lf 1826967)) (node (lf 1080987069898653896) (lf 855785094336987158) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3457357) (lf 6863008545114027376684)) (node (node (lf 3288719403) (lf 93468823470106) (lf 3288719403) (lf 3288719403)) (node (lf 1585320401457315920) (lf 7231979448788838760480) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1144000075715018763) (lf 126455917625430))) (node (node (node (lf 79791760533807327459983364) (lf 7527172404258653405242) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1459205866317692932) (lf 8191210127429340741640) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1974385) (lf 972881985465417790) (lf 1974385) (lf 1974385)) (lf 1144040757645852683)) (node (node (lf 10256632912558071889926) (lf 9371954905720602493000) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 972891882211819716) (lf 936849886958714892) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 3326229) (lf 936857581124190278) (lf 3326229) (lf 3326229)) (lf 1008926169741606936)) (node (node (lf 12013887651) (lf 139654620758102) (lf 12013887651) (lf 12013887651)) (node (lf 118761551708308) (lf 7969930271034297679894) (lf 118761551708308) (lf 118761551708308)) (lf 3539297) (lf 1026940573351362604)) (node (node (lf 12550856883) (lf 122058542137406) (lf 12550856883) (lf 12550856883)) (node (lf 15504007363) (lf 972865487422292000) (lf 15504007363) (lf 15504007363)) (lf 128654940913675) (lf 1144037462735044704))) (node (node (node (lf 112711552966797) (lf 1144050657277231162) (lf 112711552966797) (lf 112711552966797)) (node (lf 125908377182341) (lf 8191291192222633558024) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859795) (lf 111063023288394) (lf 1859795) (lf 1859795)) (lf 109963242962968)) (node (node (lf 50031738724379) (lf 136353132757068) (lf 50031738724379) (lf 50031738724379)) (node (lf 1053962173263995074) (lf 5903633724897170210836) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 3326245) (lf 999917871512141912) (lf 3326245) (lf 3326245)) (lf 136355548889112)) (node (node (lf 12416589991) (lf 8855473106447699329120) (lf 12416589991) (lf 12416589991)) (node (lf 136903762026697) (lf 909828290133966874) (lf 136903762026697) (lf 136903762026697)) (lf 3408241) (lf 1008908583192756282)) (node (node (lf 100617327796375) (lf 7674476113383164837896) (lf 100617327796375) (lf 100617327796375)) (node (lf 1612349146718330918) (lf 891817184522125348) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 1035930175722176523) (lf 837769592020877366)))) (node (node (node (node (lf 286739) (lf 1008922876978135094) (lf 286739) (lf 286739)) (node (lf 102816283967642) (lf 6493974564656153624584) (lf 102816283967642) (lf 102816283967642)) (node (lf 199018987479114) (lf 828759099868315690) (lf 199018987479114) (lf 199018987479114)) (lf 1053954470104891403)) (node (node (lf 10134659219) (lf 16644866112) (lf 10134659219) (lf 10134659219)) (node (lf 48933166964805) (lf 7453178237092054122508) (lf 48933166964805) (lf 48933166964805)) (node (lf 1720444884026638398) (lf 8781541996272953114686) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 109955995140120)) (node (node (lf 87971467575444) (lf 136354475966560) (lf 87971467575444) (lf 87971467575444)) (node (lf 5302214727) (lf 7969714098252183502870) (lf 5302214727) (lf 5302214727)) (lf 3408193) (lf 1117015863359963164)) (node (node (lf 128655344099490) (lf 1144050660498456682) (lf 128655344099490) (lf 128655344099490)) (node (lf 1826911) (lf 7969786161343779700768) (lf 1826911) (lf 1826911)) (lf 131948911722507) (lf 1080976072835465292))) (node (node (node (lf 9463472261) (lf 9371981917422762115126) (lf 9463472261) (lf 9463472261)) (node (lf 5033730115) (lf 792708308187611144) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574823) (lf 1071957878195994672) (lf 69826572574823) (lf 69826572574823)) (lf 1144034160575987723)) (node (node (lf 117108525670533) (lf 1053958874459881544) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933703852041) (lf 828755799320117260) (lf 48933703852041) (lf 48933703852041)) (node (lf 3260681) (lf 7969930296323065118788) (lf 3260681) (lf 3260681)) (lf 1144024264971190296)) (node (node (lf 35736342732825) (lf 136354072313942) (lf 35736342732825) (lf 35736342732825)) (node (lf 131956429430984) (lf 101165136936982) (lf 131956429430984) (lf 131956429430984)) (lf 3490135) (lf 9371765739143089799212)) (node (node (lf 4228243499) (lf 104464342564896) (lf 4228243499) (lf 4228243499)) (node (lf 15101321433) (lf 8191210140623480274976) (lf 15101321433) (lf 15101321433)) (lf 918828887084204043) (lf 139650057355350))) (node (node (node (lf 106507) (lf 125358554169402) (lf 106507) (lf 106507)) (node (lf 117111747289283) (lf 7453367386077380771848) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454063665) (lf 891820490707484740) (lf 62129454063665) (lf 62129454063665)) (lf 98966515712024)) (node (node (lf 13745439023113) (lf 1117019164847685704) (lf 13745439023113) (lf 13745439023113)) (node (lf 972891882211819656) (lf 7453340366678639755276) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 3162395) (lf 8781623065464292442182) (lf 3162395) (lf 3162395)) (lf 125359358738456)) (node (node (lf 1315075282931302404) (lf 1117015867520712794) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 52232775720983) (lf 8781623039076013375510) (lf 52232775720983) (lf 52232775720983)) (lf 3178857) (lf 1144039661221429292)) (node (node (lf 12550824083) (lf 118761215164496) (lf 12550824083) (lf 12550824083)) (node (lf 8634112179769926238370) (lf 101166210138148) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 837769590141796363) (lf 139653279023230))) (node (node (node (lf 112161730035853) (lf 136353132675136) (lf 112161730035853) (lf 112161730035853)) (node (lf 8412670170696942895236) (lf 8781623031379431981064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712130791) (lf 1071971072872398928) (lf 16712130791) (lf 16712130791)) (lf 123157382692888)) (node (node (lf 12550643867) (lf 9371954907919625748556) (lf 12550643867) (lf 12550643867)) (node (lf 44535388921869) (lf 828750302298767380) (lf 44535388921869) (lf 44535388921869)) (lf 3309867) (lf 136351522717724)) (node (node (lf 101166882275464) (lf 1144050659827368032) (lf 101166882275464) (lf 101166882275464)) (node (lf 136354006204616) (lf 7674728324857902694426) (lf 136354006204616) (lf 136354006204616)) (lf 3449251) (lf 12080300096)) (node (node (lf 9076626847213796245654) (lf 7010429355525432049672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135805726941383) (lf 999917870841004068) (lf 135805726941383) (lf 135805726941383)) (lf 112155286831115) (lf 1116994974383554614)))) (node (node (node (node (lf 1335429) (lf 1080963973643943990) (lf 1335429) (lf 1335429)) (node (lf 69823350956087) (lf 7305631303900850290696) (lf 69823350956087) (lf 69823350956087)) (node (lf 1630363545428901930) (lf 936849888971980842) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 126458065109003)) (node (node (lf 12013723795) (lf 1144040757645852736) (lf 12013723795) (lf 12013723795)) (node (lf 57729796874311) (lf 8781343810401557757964) (lf 57729796874311) (lf 57729796874311)) (node (lf 2040049) (lf 936853183077679166) (lf 2040049) (lf 2040049)) (lf 126450682822680)) (node (node (lf 1319067) (lf 1053968770869837926) (lf 1319067) (lf 1319067)) (node (lf 7449731143) (lf 792716001010810902) (lf 7449731143) (lf 7449731143)) (lf 3547567) (lf 1117019161894895644)) (node (node (lf 24741897609229) (lf 96766418878476) (lf 24741897609229) (lf 24741897609229)) (node (lf 69825364451415) (lf 882806692772347936) (lf 69825364451415) (lf 69825364451415)) (lf 85766202163211) (lf 123159530864736))) (node (node (node (lf 13221601413) (lf 1144050657008795702) (lf 13221601413) (lf 13221601413)) (node (lf 15235326147) (lf 936849886690279432) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324327) (lf 7969930285327948841008) (lf 69826438324327) (lf 69826438324327)) (lf 1080987063388209163)) (node (node (lf 954848892909928580) (lf 981894675970048072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 119310502125765) (lf 8191120057635816423436) (lf 119310502125765) (lf 119310502125765)) (node (lf 3244301) (lf 999906876395864132) (lf 3244301) (lf 3244301)) (lf 14227783704)) (node (node (lf 53330676293657) (lf 136354475016278) (lf 53330676293657) (lf 53330676293657)) (node (lf 14698569923) (lf 7969849206241004863510) (lf 14698569923) (lf 14698569923)) (lf 3473755) (lf 1144008871808335916)) (node (node (lf 62126769446957) (lf 12349390886) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622460577) (lf 7674737335355692335136) (lf 123709622460577) (lf 123709622460577)) (lf 1035922479140667403) (lf 1080983769416859738))) (node (node (node (lf 1155085) (lf 1117015865373229114) (lf 1155085) (lf 1155085)) (node (lf 125907840344261) (lf 882780300735184904) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175194321) (lf 107764488405060) (lf 16175194321) (lf 16175194321)) (lf 1035913683047514136)) (node (node (lf 48929945346057) (lf 9371999941716876279880) (lf 48929945346057) (lf 48929945346057)) (node (lf 99739700883462732043010058) (lf 7453376395475658784780) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3375389) (lf 8191291228506517274698) (lf 3375389) (lf 3375389)) (lf 136354475016216)) (node (node (lf 10847144907794593103878) (lf 1144039664308437082) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1540282755513507862) (lf 7674566195271317061658) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3391851) (lf 116560447832118)) (node (node (lf 101167217918100) (lf 14899019870) (lf 101167217918100) (lf 101167217918100)) (node (lf 15369781444) (lf 93465468026916) (lf 15369781444) (lf 15369781444)) (lf 1053942375476805643) (lf 1080992565509881962))) (node (node (node (lf 385035) (lf 15301525568) (lf 385035) (lf 385035)) (node (lf 56630687899719) (lf 6272568601973985820684) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781943) (lf 122058139566174) (lf 16577781943) (lf 16577781943)) (lf 131953475846168)) (node (node (lf 120409073885339) (lf 9372026965513663807564) (lf 120409073885339) (lf 120409073885339)) (node (lf 1495239061920104460) (lf 936849887495585812) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3506477) (lf 1035913683047809052)) (node (node (lf 12349472904) (lf 1144040764491153510) (lf 12349472904) (lf 12349472904)) (node (lf 52232909840411) (lf 7969930273233320935450) (lf 52232909840411) (lf 52232909840411)) (lf 3359103) (lf 131953475846208)) (node (node (lf 16711622839) (lf 675614713312362504) (lf 16711622839) (lf 16711622839)) (node (lf 1108016365720846534) (lf 7305766428382346068006) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 15301345291) (lf 1008906378532094006)))) (node (node (node (node (lf 1597603) (lf 1117015865104793654) (lf 1597603) (lf 1597603)) (node (lf 17114325175) (lf 8781370829800298774536) (lf 17114325175) (lf 17114325175)) (node (lf 129207851638955) (lf 8191210146121038413866) (lf 129207851638955) (lf 129207851638955)) (lf 126450683002891)) (node (node (lf 7748434236364146507923) (lf 139654620758080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729259986953) (lf 972854491231846412) (lf 57729259986953) (lf 57729259986953)) (node (lf 3293443) (lf 999903577860980798) (lf 3293443) (lf 3293443)) (lf 139646432968728)) (node (node (lf 1269911) (lf 1080992567657365610) (lf 1269911) (lf 1269911)) (node (lf 62128917192781) (lf 6494019608349008805910) (lf 62128917192781) (lf 62128917192781)) (lf 3260743) (lf 116560313548844)) (node (node (lf 11812577450) (lf 111060607123476) (lf 11812577450) (lf 11812577450)) (node (lf 53332690018385) (lf 972878685319921696) (lf 53332690018385) (lf 53332690018385)) (lf 125354794778635) (lf 16644735156))) (node (node (node (lf 319495) (lf 1008908577555349562) (lf 319495) (lf 319495)) (node (lf 14161633475) (lf 1071957875511640072) (lf 14161633475) (lf 14161633475)) (node (lf 131957436268774) (lf 972874283515314224) (lf 131957436268774) (lf 131957436268774)) (lf 139653278580747)) (node (node (lf 954862087519248516) (lf 8265123239698251857992) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 119310502125705) (lf 7969786150348663422988) (lf 119310502125705) (lf 119310502125705)) (node (lf 3211535) (lf 909835983359918150) (lf 3211535) (lf 3211535)) (lf 119852807929880)) (node (node (lf 2617548835) (lf 139653278580822) (lf 2617548835) (lf 2617548835)) (node (lf 119311307530389) (lf 7674728322658879438870) (lf 119311307530389) (lf 119311307530389)) (lf 3375457) (lf 116559775973420)) (node (node (lf 12282405043) (lf 14497022040) (lf 12282405043) (lf 12282405043)) (node (lf 15772459235) (lf 8191291205416773091360) (lf 15772459235) (lf 15772459235)) (lf 112162266251275) (lf 1035951071677956192))) (node (node (node (lf 81000834017446539126980612) (lf 8855473085556978401338) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125907571875973) (lf 891787499989942280) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507124760752) (lf 999907981276201030) (lf 132507124760752) (lf 132507124760752)) (lf 1144000075715018776)) (node (node (lf 48930482233353) (lf 981901280690257996) (lf 48930482233353) (lf 48930482233353)) (node (lf 129207314768067) (lf 909804097522712588) (lf 129207314768067) (lf 129207314768067)) (node (lf 3211553) (lf 8191327260602071187536) (lf 3211553) (lf 3211553)) (lf 139653278580760)) (node (node (lf 15503515811) (lf 1053967672163516512) (lf 15503515811) (lf 15503515811)) (node (lf 48934106505241) (lf 8191120065332397817882) (lf 48934106505241) (lf 48934106505241)) (lf 3539307) (lf 1080963978207559734)) (node (node (lf 34638307581975) (lf 6272523563778688778248) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029942616103) (lf 96764002959396) (lf 61029942616103) (lf 61029942616103)) (lf 918836583665713163) (lf 1144046258828066928))) (node (node (node (lf 3288473613) (lf 136354072313920) (lf 3288473613) (lf 3288473613)) (node (lf 127007083520195) (lf 7453160222693544607756) (lf 127007083520195) (lf 127007083520195)) (node (lf 136905775325369) (lf 7674728344649111994430) (lf 136905775325369) (lf 136905775325369)) (lf 100059853537304)) (node (node (lf 1279039888305635348) (lf 128657088397398) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 112713566560397) (lf 7674701299961603538964) (lf 112713566560397) (lf 112713566560397)) (lf 3424567) (lf 1144000075715313692)) (node (node (lf 102815948431523) (lf 136355549839472) (lf 102815948431523) (lf 102815948431523)) (node (lf 190221619118106) (lf 972862188887408666) (lf 190221619118106) (lf 190221619118106)) (lf 3473791) (lf 109963243077704)) (node (node (lf 34638576050203) (lf 7969669054559328321544) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720617126) (lf 8781505954281794551846) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 139646432968715) (lf 136351656181814))))))
set_option maxRecDepth 524288 in
private def p19179 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ea0cdc19b1b1e18ca0cdc61700aa01446b38647033618a46b785370a4e0bd413982448bcf0d14295c46707a109162958055009e0d2c122825505f2183217ac19b0c5217e432282f50c6616361b2861685eb359c323835900a201541c98d6f0a0215042c683a8833719142fc84990c66359c323805100a6066c17a458d826e16320cdc645093218cc0cd864300a2013c07b89928b6f0cc45a144f186620d120cdc6451b2619146b3864700a2014c24c819b0c6617e408980f705eb179c10a82050a12160c694861e833719146b3864700a2015402984990c6617e40cd85b700ce18346a985251a4a155420986411b1a03dc6c3419b8c8a17e424c8633009e014c0db819b09e213dc68c85290c760bd430b46439ace191c02881091b1a19046cb8643085a10f44d64d97892e19126c6c645092e359c6c682dd071a119c6cac44308413636321839d00a2183418f832d1355358e098858c8a5714ac30b460384720a0a295c6030c8a126431984970c860c842958d670c8e0d141988d630c52187c280839306b635d2295c52b0c2e098431d45c380ce0692295c245009e01543068d8d0c2e0be429584dd0142014402781030b4209ce05885c284d309a400c82729b1b180c6c686169b27125c3214d9188d20f5a6c6cd8b0c52359c3238055009e0d2c1a38d630c3e14041cb85411b1a363c319839b074e336c570831b05fe18326c7c4990c8936361af858c9b170cc41a34381872e0e026c4c3310691361e2f38d85842a081217ac055009e358c1a4824504b60984301860d06360bd26c1c261069135de6bb84129b03119c1e94d7f84c20f5a6bec183041d104e21684129af70efc2104d7985ba0e1a6bbc5550a4935d62a083a69ae703dc1c44d71878600826b7c39306f9358e02880550662358a6b6c4150c8135ae05783489ad30f0c1e080209acf12443224d6586620e1a6b1c37f0c51358605881d89abf06dc0cd4d5d89d614126adcd2509ad35661df83d29aaf060c1044d558a4e14da6a9c055009e354618f82f69a9f014402781330201353629384d89a9708c415b82809a9300dc0354d37896a147265ec3c5084132e669b804695bf00bc035405f810200b4179805e8adb110c56f844087df0f342b6430d87de0c3418a8cb887df335c1858cbc87d30fa41f7846c9a8f08f411d846c9a8b15ac1354d43837e0752256c4ad00b935061df83d09a7f116c0de4d3d87760ca269ac0b7017e024c0ea4d33845a09e2285c50b09d910e60d483df089610e256fc3c507f91386270813895af0bcc02e44b795ae0f8456f414f829e12da682c231050115e600f826c8aeb08c41444571860201b22b7c515044d15ae11b823508d907c62a183a683d307a423281f082b7056c290c52104f5128601f84a082fb014c0be4563809e34ca2a5c2af1a09012601d8048808b00ec02240478076011a074c05101d1055601f815480bf013c02f40eb80a203aa13dc04104f5016e027805a84f3010413c427d808209f20acc03f02b1056e01f815a818f00f406342d780aa0b5a02ec04f00b915162b7854a8a5b15bc29644ff8ade13fa266c56f099913ce2ba84f28a4715c469a45178ae2148a28ac5170a29142628b850889bb145c26e45438a8a150a29cc5450a7114a62a2852889b7151426d455b8ad6156a2a6c56b0a99149e2b585268aab15e42aa45498af21522285c50b0ac5154e28585528a33142c28c4d3b84720a0267ec03319f915b61e5802089eb023c06544eb8ad613d2272c3250605133e2b884ce893f013c03f81990056016a0a7c56d09ca053a009c013093e13aa69cc01d04e123ae17688ea82af00fc0ab4d3789be12a225ec5170a2a08a203dc07b097a15c42548048819300ec06980c89a6b12f403d44a18942055a29ec03b00520aac02344ef8a7a13ba699c03b00fa016c02384ad895a12da0bec1ff02f934c61c8837a9a5f014c0be4d2d842a0892695c57b0a0715d428144bb89de14f425d449f8a7a127a299c57b0a0315d429944a7894e1402297c52f0a8a1602694c3950919349e10c820289c31384256c56d095934962bc85008ae700c402644b58ae612d22b4c02f00d11586017803102251486275853d0a4113e625a857309f1130603d84c10996031a28dc03d004e020c069804500f615a425444d38ac2134a268c57309a1137e2b8851a897f01ec2688573097d132626485710951131626f85730989155e2bd84c38aea155a250c4eb00f6128426145698ae212f2252c4a50ad12d0e12a8344828b050c0a2846c96832d0c58e83df1681348e07380fe9a4309dc1aa4d1f837e075a286c137044d129e253850d044d078e0f184fb8a1a15e427d4cc9885e09dc6644d1d818a078a298c5310af2135a68dc5390a8a141a68cc5790a61128e25184ff03c5345e105820d039a06221e7c46d003600741e74d15829206221abc35d018a0d5a689c2610605344600a801d04d5343e11c82e09a1b08e41744d0b811e02d2684cd0914ca0a5c52d4d099a0a29a414d8a589a0f11b41f682889a0b0ab414a8a5e899715842654d0383820752680c095067533fe237848299fb0b0c0264cf7846633da67dc2b519f308c41414cf785f60b8267ac141030d027604a809d021d15de2bc857699e70ccc19a802099e3084c1004cef82820592676c39106f123b618e832111d9) (ReplayFast.packedGroup 6 0x28c26281389cbf098472ec23305c5396e0e683c308d939661c8850119d9163621b858d0915335e18d8cd69caf0b547184e5585020ff268bc1291a2d394e1088e4c9ca30e5c2a183789c9f11046f74e4d838e03bc1054e2184c2358a6e9cdd11c42374a725c23305cd0d561aa852d0a69392609983a881ff125c07f87d89c8f0dc41a240ff892e03fa494c3931251391610b8d2881ff126c24980fe9c87019c0d140ff8f8a03fc3dc87e107260b4c71887d507fe1f32720c3c908d938fe01a80689c7b0e5c1c989369c77018c13183089c730624107429b855a0a9c14d8ca49c0311a41044dd78466375601c826c81ff377c198838901ca373416987cd01fe126c3bc86ef0f8a0ffc2498dd50faa1f8470084d881ff1f346ef8331071203946e682d304c20d246b180a10ef21bbc3ea849b0f8a03fc26c855b1bae124c3f04dd581fe02846ea4e3787860f4a71ac1c708e211b2718cdd70aae38c2719c3c307ad38c621b84889c5f0e5c4984e2d872224fa715c72f0e8a03143324e2988ca11a41fb4e27872a1222712c43711a535c61ec83d304ca35c2711c4fb1b65388607b838908ce11ac10583d705fe046c0884e1f88ee07ba70ec4970f89386e24b87d89c3304cc097866e9b2708fc6c94e018ab6375e21b840e9ba738646e98dd701ee380270cc01b0311385e0da819e9c2b06ec0cf4e1382ee384656f81a49c1f08e4171456f8ade160a406c80d042e2432706c47908d91b3e099812f0d9d382e05480209c1309841ec4e0788e207dc24146958d2a1bd232cc1330cb124a61ca89289ad7098c6b54e05812202d26bac4970f9914062808d749c0706ec0d24e018176044a6ffc01d003202ea6fec4150a6e0dfa6fdc2411be537e60a483d29bef063c00f82e89beb156c1088de09be708cc1e8491f8f36247c3d04df184ae0f626f7c3bd1bd537b62178488923f1e543ce8bdb0f2d245e48b891e9bd711bc1fb4917885e245a466c42d086e23326f4c42d086e259a48cc42d086e246247dc393072a23ea2a5c42d086e1f4a0d8c1b10a9524ce1cb89329bcf15dc6ec4de59a3214fa48ec42b1239234e13b83e4882f10dc20b48cb9196234a6f1c413085a156c6f0c57f0915377e24b879e9bbb09941eb4ddb885e122a6d7c50319e11a56098869495df2bdc57783a315f503fe09980fe8c9f04dc3274b038282063a580cd2b0915190e5788b0107462c0a007c1ab001d011e04280468c83190c3204d0986323422270c29f09c1369e6d78da695af020456b45638046158a6ecc217091934560e082088837106c68a4dd79ba601b26eac2e505c60cc411983489ba7005c0c44dd181ee373e1c4846b041d35366a98d4d1a9d18ae02a862119da18aa6e6c0f71b8d372e23483fc9b5b0704105443f883a10fa6d2c40312e9342614c8bb491a3232c468842b11ad232e217842d119506c60d88d088a9706c4534854b14d906c66d68da482ab04fc0d881549b9306040d14dc786620e226e2c46d0ad6370e1e480209b830f2c16d84209b7f060c0cf4dbd86ba243a0ffc3e303fd36ee0db8228976b2ed415282ab198d011604180449b73119c1a44da38a560d2250aca1514320a3450b44e1852e368a022c0d309c201125dacbb5194936de21783e49b6b10bc6d9c217091536c614d82a71499369e6d38ca7056632a26d3c2a91b4d36be149829f053a32d26d6c29d053e0a646704dab94be0a3c52b4da994b6294c1488a6c93cf298417889e6976b0ac46544bb397660a645da4da7855633326d2cda5055e0ac46664da599860acc6634da3852229421ffc3bd07a50fee1ff846107f5368616e84209b3f019c1844d9d85320a5c5384d9b8532317a6ccca3901aa27ea6cbc0cd13f533ae67580d301b22ba2675caef019e2c2a669c497065d30360698ba0981728ec59680cf15f530166698c0b180a0f746064cd399d633441ef8cd299d70f841f18cea9b23091429f41f183e2160228fc217091a13ee11284ef8a2a160a257cd9103a9011e257851f053209e40038046894306a425044d589f6089a269c46708d6052a25dc1c7041512e609f81ff8366055a0d3c02f009905f617f80e984660b82007c1ff032a05f40748003001e069a0bec4d509a613bc25c817d000a016a0d3c1a70975364e120846c9b1f00e4136827106860b3a20cc4191b1b090417145378ab614da298c5310201361e14482cc9adb0d9c5a14d678aae12225edc54317b5358e1de83d09a730c24697c3b5068932e60e280ab03b12f6e1c98378967f093412f8020957b005469c4a9d842e089a540c03700e129f60cc8aae935b0c74228499393262a041768a7c93270bbc1788b3e8c8f15dc245464586c60d12321c19703262af2320ca9d032a2f6a31dc2d506f114f61c88b4a8993156c28244a3894615f2063c53d0992031a319c147029211b2314c5010a820ea230fccb904f1185e299837a85af0ddc16b44bb832a016c25d8d2e8c1b0fcc0b245f9811a03a22d0c47708d913e618b83dd04f506e627c81b88b1b104410881790411150e29b855b085a103a139c067022909162bb8488817f150c2c040b9817e005405c419b84e615742c682730aba157c26e8051009e066c2d08103014214a412286168b1b136c027819b0b420144080858d1ac618ca2c6c58d0c890bd612a834a84e701540298d6d1ab2)) (q (ReplayFast.packedGroup 6 0xc3247dc8fb0e4928d611f82e093ab07bc09281ea925f38f44978395129d257e076810f0232027a433c867042620da4a9c215044d25465e28c99044630f2496cc4718e2121c63a491f867203d4486c2e30719242e0788388921302a4483c0f31cd122a623b88b108d91fbe3f788a88fc708543f148ff846222d247dc76902f61f6247bc297056228d2471c3d308d20752470c1870849237e1e9846907820f0c0ec88d3814e008245ac1c3038a0082457c253115d22c60e488b08ae300dc2b848b183960082457c0b110f922a642282190ffd229e62283a517291b1e47d86c6914308542468d2b040921f665c81d90386008243bcc6f090e3112438c0b103b520ee6fc818e904733cc01080a9068d206e0338304901b085458082048fcf085410b87e68d1b084c34646c791fa0e5c48346b78d6e1b1c1cb86c08d9b1b343fec3910d891fce41d82190fe51fbe10b82150fdd1f4e46d831b11ed1f2e049809508d91e7610a8dda8f1f0ce41c4477583061dd407b8dcf0efb04a410647758efa1dd23c5c78f06361e123bec1831c851dd60c183bf084a37cc170475d866e0b8a3a7c46b06891d2648186bd06be22ca3a3c42b11a51c8e24d821c8c2f085c2b78db28a2f126410e4245872e185c244421d848a087428b87cc8e3f0e4c30b8dd88a2f07046b085168dbf119c1998e548d930f1c6e144e584aa139235fc3c91d0d191e07b820a8c53093c1a4456589e6143a28bc21d048a24521abc517096508761ab82451102125c4b0871f129218a410e881a891f191c2b2421d86ae09144af821d12ca10b43a481b7126239341cb821109f6123a314c357048a22043a4849712c206dc4af849112ca085c2168e228a830e5c30b848c8a7706dc27d4535872e0e042998dd88a3f37a4745896c897b0d743148cec86f707e424143578a3e039424b84910e3e091429a892906ae22344a9893b1a6214e42c08dd9091a394c4124357848a1c7c248851f01ca125c29a892906ae12f41bd85390b023764244848d085a08447268822897b24a43a386c912a206dc09b842d097a12221abc92910ee0d5c43e4535912226043a7893f12ae34c429d85151b7604dc36f43a99b220ea2296c393072a24b21abcd310a6a14e429685811a521224108842d1c9a1ff41ab86988a3f0914248871f0a82071c24b81c10a3d1ade1c983950d7d150624b84910e3e09142a084710d6e147a2a0ce690416124438f8497048a1504058821b0a3f1dd439187cf0f961d7473781b70a3d1c7e35b871f0662397a38fc0f71a2e35ca35cc1bd02e514de29b840e8a8338e4107801b0a811a8e6a382888a83007c19d863288ff043c0888035017511562a088a706ba1a8a122c455048a03dc23f8d171ba5115612280f7038239fa122c24509221152280c4a50a21026604c80ca875b14041bc4245848a37c422a847f0d6e125c1d646b7838207e40ea4245848a11563e981c11d2e39941e943ad8f161e543cd82d5123d091623f83ad1cf639f412886b70f2e0eb473d84971cfa094435b847f0e3e1e6c3be879d0f421e543b68321085a06dc1c9824508a91ade66a853f83823454090820e875b0eb423f88e108fe0eb447188df11420e4c2a0839b06d627521d6c47f07360dac1d688fd1222241c35d88ab072e0d7c4ea43ad85d611fc74a81c11cda03941d6853f0636150435b8e7905aa23fa35bc5411cea39e447d89048a830d6c1b086b68a7f22bc45a82d517b6125c45843ad88fe3a540e08871121622a448686b9026e0c6c1b083ad0a8214fc2a384c30aee14542c689091b0220341134e97815a076274ac7950f360b5424b891e9d27005c00d80ba9cbf03dc72f4e919d063a3e01b81129d1b10b46d94e7d9cf639f26c0c3bd1b0238d2229c1b708a5397e23583391c72005c72f421d843a39322a4c5490ac912f625e85829d1710ac4b448e5872e2392122c2450ac9374e07b8dd307153a260bc84109d0f057c1fe4e85826e08a2736ce6d1c72005c00f826b07a93a0e03681129d03005c00f826a8b430ef42d04e7d87a239961e183c11cc939ee00c806304ca04e2736c469078638e272fc0bb1cd1396e6708bc70746339a72cc1cf041136f635e8dbd120533566fc8e648fa71e7c23fce4f19aa12441ec826104b6335424b83271cbe099c129839b1cda1f4c737877b19ae337c19e8e651cb611fc6354cd59c9e0f64130825b1cbe39f4249832704a60b9c3e283711cf639643bd8cd50fb21e4416a87b89cbf0cc407b8e5f07191dee18f83210ef539f61ec825304ce073c1ec825b04c21f1473e80e51cff38e46fc820e9cfb39ec73787910f0e0c6c73e87a30f520b5473a4e7d9cf21ee273dc78706b61eb272cc7ab0f1e1edc3eb878505aa0c6c72c4e799a620e442804e778856104273ac3a71bca0df2739c4030fa939c622083f69c9f07046b04cd799ae199c1ae877e99af0d841ad866c8bcf0d9c2f347d39cde1f4c66b8d0d1c9d335e3c787b70fae1e1416a8cd69cdf39bc3dd83910f5d1f4e3d5878f0f6e1f5c3ef87d30722395a737c39507261e8a736c7b10f4a1e343e087c70f86394616a8e509cd70cb41654e698416046c0874e67839e082a732c1cf1cc700840798e38975f398c64a83a5175d398e1d0839f175539861d18c36898b2eb464983a31931073e0e681cf004104e617483068147) (ReplayFast.packedGroup 6 0xb5a757c03500d537960e280ca9a3f07d468f4da59a8e0a126c8c65f027a2e7a3fac7e70fe90ea61c983a886f337941bc417d884a05f40d14c41919236944bf4c39803e061a574cd6907a92b9e0c181a2958302b44484aa19c6e2cfc1ec4a5b84c60d22512c01d003202d225ec391097927ee5738ac11542064c55c49ed96522bdc0678a3692bb2574672844b18712576224844d1881252e1c88944925f27b4497895c925724ac1ca894a93db24bc4adc947072225ba4a6c94d0a5a256a063c083018d03766c889ed15d203744fd49ed81ae03444f645438fda0a9452d437d85aa150c1be4867944a219a72ec1c5014e0762711c42b08061142699c1c7182530f66ac8e22840305ec1004c13956a35ca5efc18308492f5e0598890962f0b74212468981660762343c069060d19f633e8687042e08643444ae795ce304c0cb8bde95cf06640ca8bd68023020c008489183820762430c23b0691217620e818e90830e2417443f58416063a1f6c3ed07ea11b21f5c3eb187920be1468d3288b7116c19744078516101a414c633031d1fee1e2841d07f11fe624b8370887f10742228493087d142e17d8e5c82af142c0ab47ed8fda294c14c8cae8fdb0a341498a648fd71fec4308213105d1cc6414889104262172394c7290ff208644204729842e08543f547278ff6085c10a87ec8d1b1a34394873104321cda346c7270e5e084c39946878cfa1a3434f467d8cfa1a1a433cb9f1422035c585483f8fde219a3fbc7f7043220fa53cc0d701ba037c5734a7594ea065c0c98a7894eb29d40ca8b16817b00d405e467f841e0484104467d8cfa19fa3f4c215042e1fa23f1c2170fc521ee40a8853042621d242ac8551032084c43d4ead825e185a755c03300993aa614c828d14ad3a9e1518cc29d4b299c14f8cc49d4714546964dcb83e6347a5dac363068d2c965928dd88a6f0b5429b8378944f346c1bf4a23892e06f20d0c167034127865ca80d3164d277e14f8bb493bb277c51189dd03262782511c195032e288a510c4651b9513b62a984ec93bf277c5108199144d3a861b382f49d3f007c00e81d09d3b05cc74dc1a7034936e61308db91afd39062398e409d3335b412a833302713a5e7458e9582fe3962745c02101f6399a743c26707ad3a0e0c18e7f80d6068a112c3c31afd078e062821703c608920acc13f02b106a609f81a902ad385e348830286030c046a446cd896a017235bc6b70d9a1b626d7cdaf0a1d33c61098cf1044a05e470b4e7d857e0a0273dc7cb004139e61c68123070d37860bf820e8af3005c2bc4d99806a01c2660c26106891d1e2018746980f007c00b8e588147022c051402f805e01b2600c0390689080610c820096c310b42084abf878a2afa44bc1f31a85210e029805116c11fee44b884304321fea207cde10ab6103a592c4ef15392c6e58d8c0107ba301a58dc3e107be3302512cd9901be034c59549f993f2037c0698b2493f328944fc49f793ee037c58d4a2581aa28b24fbca2501aa27da73ac01b016939b604680ea9ccb18cc0c34e61870a03a2576c0d315d9397e22083f89ca709b400e80b49c9b0ad4682470980a6014454346f7803e00740e8856a8caf1c2432b81370ded13165d784c49a17046408747118062342a37fc03101751bce065801500991a4611c8288880b0f7c25c84ed0aa61012329c691026e04cc32946918d2204c4379465f8cbe222c34f81310dfd197e32f8711025e1b6232fc1370266197a711cd8d071a39741ea473b85ba0e3238ec71d0e7a1cec471c1f911c537ee23483d29b1b119c6c6838c9bf333cc1a2454d8a9a15fa6f9c2df070d37a61f982cc9ba733bc0b842fd85fa0cb2251c3e307be318203dc4a3091900ee01d807a99a712646694dcf883a110258dc0d31635370e5f981df188d36a62518d289a0f13bc4a94c0d965a303451d4047862e04fc023461f852632ca290c0cf019a2872008c3530021055612d8d62802704fc0098154861b0e3c18644cb80ce0c1a260c41d1bed07fe6a38d06819300f4260404787c614840ff401181a6011c14c84cb01920044001861e9b2f06ec0bb4d118072344405b426b807209aa2fcc4d10bf1364657c8a39019e2caa6c0c393091920ee41d8d4587a611a446fce9711bd345e0338e02907720ec6088e370f3e098467583d108ce382c1a44d159b4e36a2608c26507b120ee71b8c11037638541ec83d3034a11a423083c1077e00dc6a28909107533ae1e0825307a1003e03f800e960308545804c1187fe0f646758c111ab2062c3cf825304ce345405488b11a2e0082695c46908c207b268ac2671a29345e1e1815d029534560368e8319db045c08a4ceb8f3e0f641e98267078605940fd8cd5809a05d261ec3f108d919f610a867c9823126c6ac821c9213073c48448af84ce22ba607c11b02420442484c909004110ee21d818e97bb00e405d486790ce227a5eac02101e6399a5e9cceb1422365c4f64b0f84a60ccc1a44abf8876108a53ecc0f14fa2f4a55ac1230252082a54fca9f18222afc0cb8bdc953f2a7c0c9819915692a7e54f819517a92b865f78ae1033230f2393c217042a1c9a3c7c0f50f1d2c062b7848a95e339845c74ad7805a2b5a575c233004127fe6fd82e693e327fc57889f101a62baa4ffca1b13fe03645874a1b819a033c50d430d8622))) (q (q (ReplayFast.packedGroup 6 0x97416880310695386e6c782ca907302cc41c4da982460e322e2c4670b8a0d1a68ecb2901a628da65bc1c7196e082a600c8d302292e0e60083469187084445cca31044d20e60558020905307cc4ea4805812202da051c0cd0145191e323812911851f8e33a8393072e22e227ec067022101ee062821900f63472101c0c51b5101ee27e807b0a060e3c3f182028fe303141cb807a8fc703946e34311836e3a8a022c7e306221fc2013c02700890c463f1831110711f8e41482130fc6201259bcb37148a034c5d64b05823e36b24cac059132912f616a84bc8a6314c41bf4a0b99e60d1a4fbc12f1b75279e24888c889ab04bc26a49e594b600824f1c9f713c62e0c06b8b0493c727dc50542ed93c6279c17682f313c933b6676811284db0d1c1a5833304da386c01b8cec9c8b1bdc1364e2f842604dc26ac4d51a39386e3e4826c83df22c40f74e0b9d5605d2685c11f1a15372e0588dca9c033a7c758440188ce11ac2004df39d02076265bc11f03d932b60338273022e044a5b8ccb7195a0ddc5b84dc381f21cea6bdc1291af135ce0c18e0117bd01c60388a81006a0d226b5ca811a812c7e07b88911ae602b458f4d37867237cc0104d1b87de11b2461cac119c514066dd850108a5221646188849a13049c08f8dc699c737446b9817f067102f605e802119e63326127834496871ea408580b5017202545a1405f86a6017a469c0ad11a52cf60c18bdf08d219fa4f1cb3d13c52f2e5e581d897ff02c45ff4b0981622c246b04ca5961207625c7c293176d2c262358346941f283c58480d7171d31de1ba82e097ff35845e5c46b06912f26036810c9787328c5ff83e1191d2ace5598b389657370c59546478382191a5dec0b1069211ac0eb4b9384b60f625c6c42b08a12e1612d8d4096ef36842338d78968b0d4c5a74b3395662cda58fc46b0672297e0c2820e8f9300e4747477d83061df230fc7c914d2187c663484d917e328a424ce6508491f2668487c914bd211e4268847063e2122426c31b064221324c2cd3b1af5179e12d85e6802331dc630831518c22e8c6368b2f002228f23d8cb03033d021e73789850f6101fe03f8ac7010e2aea03fc07f010230b254dcbcb074a33920c9c19315352bce1488ea6951f32d4666828d19c121d63638874946b013c02a8a8e87070e0c51a454181ce1502207c42d081d032667983488117022c066858f01912ace5598353069e3222559cc8b06a2326253fc27f1c51286e236833986720cdc010499393262c7c53f82f3168927a6215853693c312541b849d9879a0604211498781ae2f223e0c0d71709017e3e08d3700bd26163e383970f4925967178964917b0e4c1c888bc91fb03fc6b2439f91fa2f041cf8e5a92a700c473d48fd8742396a474c36d058d230e462835d0d5922fe4c288fc9177014c0278ab2916f11ac6b0456f8ade376a442c6c311760d8449b4861869a0d3c599484b88ca11a41fc482f8302052a200ceb10801129e07384a68e63346c6b744a78426129c39848298fc6212a3f6c0d513d11f6e6208c728fb30a2c02447318426080a385c13312a51b4e579852116211a6e34d8b8d08962f0a34dc44f08922e4a2dbc5b7110a1c2c09786d28cb71b5434d81330cb507960f282208e531ca439847d788ca11ac414463b843234a2246c21909190d561aa863a8fa30c8418e88e88f930a5c75447c1861620ba3d4c10b1d5d1e6e16285728e13013c384478388de0fe237cc0d114351a6611888608ceb22dc4618395117d196615e857285ff00dc11982ff04d9171e1c282e8837301fc0dc805a82b706cc0ad45438a861fb414e8295051e29422a1c5430b8e0aa41508a588b8f32941578a4c8a87150c65345c5815e02a436445b78b6e04c409b86f88b6f196434c40c38fb21ea424887db092e1f5c4c387c1072a030c3e485b71ac627843c183210f36098419389d08b6f1f6c4c387c1072a030c3eb87d1087a10bc4ec44ff84c233ac1e8846707860d246b58e0a83c313fc0f044bf872a3aca21ac3951c8a02fc7244229889a08a2219c2d10aea0b3a09ac3670b6d030e0618e1b0fad030e75a87a90fb2261c1cd80c306d60cc43c189870f820c84223839b0fb6048c220832f071a34ec66440c38f06261c3e08321088e19d41ae839b06ea1f6c2e285c7023a049c0918441065e2ef45a38b7719c604d409880c301d610cc21a84be999333243e88def0f913ad64c3839b1d6a1e6c278825b0f913ad63cd83670fb13ace0998b249a5b058c0a54cc3842a34b4518c4ef091927860aa879a930f12643ec45438a86330a4c2c985130e10dc4c64985885a10bc4c248fd93162644215898e91572784518415b862e0f8c0ad4475886e0f9a10fc475043e07aa35dc3c50792063a247c48f08a1115622a88ab0d760d7c47e4a7586862c5202bc05714ea29da453c8a7188d351e74f8d469acf06140a54d5b81ee38e20fac1f51a85348e073812f0426348c6ad8202934303144d04bcf885a359a58cc2151a510fae1f7842483a32f3c5f081df163105160b083f107d605140e848a38546228a59eca5105de293a58fc99316792c5601c8dff04dd015e02b8a75162a066458f419580ae065453e4eb19a8e0a02740c017003602da451c2f3114521ae00d801f1d0235c4137427d862a0d4c13e43118426086443542d78622) (ReplayFast.packedGroup 6 0x34f40d8468f895e076c0ea8ec910ce1a0436e45b798822924646829d193512be0ed8343016602ac574804506860d9446483b50d9d01160ea846503820114352836b008b16dc0ea846b0382070c0ed8935016620e40228cc900d701ac76d40458b6e076c0ea81c3107207045288221038a0d0c06580450d1e3a6411c8e81073612bc35b867d192a320c1528a46895f12bc0ea81c1038a032c328468f94a2365c1974651827a36aa2dbcd030ca224d434785b703ae1194352c4830d4916de2db80311a6916de2db84970d4b36f41108c470fde36422dbc221027a13d4433867d0d4a33fc21e8455175a327432f85b7085a196a352cdbd13891a3e1b586519a06076c05980690ca21a3c2b9845c8d1f19443478a5101660284110813d03aa11ac45a8681092e332436e864110ce047c0938dc7098a215c4a7881f1112348c387468f8ff21942340c46b12ae0d12328ca511b61190609e868d0fde236a21ac641183d01161ac8221027a011445586a50d1e1a0435386af086a19426d8c1bd02ed36ae1108729115534560e088b5187234526d3c045188d2eae08f812504151a5e75a8696926b24d446b8d4103b634d40188d03044204f427a836b08aa219c33e8655175924d60ea81db126a255c6a04b8b9716113c5d5493583aa076c68181c31072369c11089350cfa0e6c35b8c48926b24d40ea81db038620e46d3813d09ea0e6c1e88c0c9b4f0b7c7404d1588d225dc45a4cb5930610b44bd4b2b9d3a0d224bbc2db08492566215897692932cac4094941873624bc63848db8e36236c4ca88f8925328f45d180d3165d0f464a4892907a124ae495895907222502576c92b12d129b66658c09008e2fba534c69114cb08cc531c32d058d295e13f8cb494a3013401881da919b13840d883431a211b4e1bb8a6285531b4c06c8aec854f0aa446682b3054e0ab45284a339a2a369c6d88a328553233452b82a9054229a252bca57055e32ca457c0b1115d23965848268829f00ac0cc814f093d233646688e505460a9453648e594ca0aac67048c591b2229418f88c488bb11740bb45218a422802355c44107f51a8635586a1063e1a9a359c46b066620e40ec46b18d661b5418e86b091971b0c36583970dd51f6e3ed88859d72221230fc61f11951ace18d83210d651f4629687d10642239265ac16914412f1e2318242924723b449144238886108a582c1251609294e1f7842291a32f1c53680d31699233665a8caf0562294a137c03904dd02de00e8019016d22f669a81da8fc707044488e390072201233ac7e30cea22f4463461f91a22332270c4e10c3d28ce6d38daa8d9f1b3c77082b1054628ca770ca3d054a315a75dc93d12aa0e5c4c14935809a02cc0ed48f791ee24d2457c24f115d3ae675c836106b61b0a75cc6d706be24da75bc35318c524d651e8c6d05323182296c52d12693a9e234824292db240c0628812909f3a9c6294741909e05ec3a047038e061af448781311365236e375896f02621c6a466c8cd11b5253636b80c5103d252e18d88f4926b24d44b68397129914b6296894b1299366e6cd8c6a97eb318c5fa83e118f53a9e51c829318b93a6647b8ee28d9f31b451b82ab18a112be25783430d9d2c3e25788d79dc2076a465c8cb11ad1b3e36781d9161e099c45a48af915e075a486c3311219397631b8d4f0b49386609786fa9ad302bc0548d689b73367c575881a9103220452c4bc986422e3252dceb70f8d257e08f84f502322f22440cd6510fb3974550464f9c32193a269ccf302fe134a04bc0cb012e257a386cd7f1d7236e237dc6fb026e1c32367ccb915d20f5c23486888d2b33ac71b83d904ce21f232ac6550d9e1a544404a35850a08ec1a2491f826a3a62457c46b14b521ae4578bfe8e0f0d0475d46f5803a247a314c3c11d4d06d60288a34807f0ccc3144013807e004a0cac1b503291bb600b886a8cab1bd432a81370e0d193e32786ec9dc7315c630828d18d93b8601c8d349dbf0ed41844a9d825e2a7276ecc8d14920a4c6424edb831e068a76cc18f1c8539ee2398e7a976b2ed43224e7b8d9239ea76bc03903b53b56235862914b53b4e41c81da94b7070c41c8a5b116920a623b88289da305844ea4ecf88c619125dac25d049620e46798bb4905305844144ec782be3b1a766cd611d3a2ffa765c6c91cdd3b2606584f5066a0d1a763c17f029525de21689769d8b118c2338e709c2309541844e0380c2380a499c1bb126638526b2cdf1149924ce6778e108fd703e43f5838b08d62ad23f5c0f907191ec63d881728e4f1c9c3f5439987323592495c92b072624ca75ec4690386071475e4ec381622ef40eb8e9d84ba092c45a4e6583aa076c05688b49c5b05ec5c34df3838637ca52cce15037633bc74e4a4d83760f646a481a493bf0dc4660495784a6070c41c44e193be138452682a314b123de47b8a37053e316a1e8ce2d12ad058e1de8ceb07a239540b18e649c2338440b94ec188961eaa732c2531cc93afe19c83869d7b2cfc1ea4ebb812a2f7275cc3c1078620e2732c3bd04ce399243ec83910f93ade3b382150ee53ad632b812f02661b42759c3d907a63aa61338d688a5709842958cc09d4f09441e84d7187b209446b84ea3872225a2747c24b104525264b289489d030cc473c4e7b99e611b2737c33108d9399667988a89c93)) (q (ReplayFast.packedGroup 6 0x53600e801f167e3b0c48a4047803a007c0178005167e08dc0228ec3009637ac48a404187be0f745fb402f84420114017804b000a08dc023814d10d6238c41f88bf0081053602281e10009011e6f5849c800b00140ea846b1d4d01061b98040800b08ac00e801f00960884120823302a6238c6f58291051639ac0658a65058a0c5c0c8872902ca011c626815b064a05340028150864b138c27384df0aa613e42058449190d011e6518c8d17da011c5fe43178442054c471801f005e06340228233177a0746394874082b72f445f381d102b50a460a988e3008a08cc5de829085e729444044291864e0a420a9c04504662ef412086ae808336f464e402f80960f2c21083cb0096054c6f5832514d2011402583cb02a637ac19283c705be0e6c14582331a822ef400c801d044203f4162802f14a633bc0b8819d0e5201041e88c9519422fac5fd8449080900be1cd822101fa00bc3f2804107a2322c64a8c8319422b4c1ee844905e623ca020c39b1946323464b8c8515aa327c0208317009e020456b88e70a5a12cc2188522878f007c4044325808a08cc5de83271a820a461108729115a09c613884af18fa0a8c6434271991a1a0464b415384663504022815314c601141198bbd06d9092656a8c9705e632120a9cbbd064e23241b4829a809701147328045009608c45de8153092e08f411886ae82a7012c0228153088208f402f8857050e08ee1188bbd06d633fa0a9c045009608c45de823b00be08840a9843d107e09fc73c884882a7012c11e8153048709fc43d41538096007c306801919a9017e11c8e6480970114025805f02a6125c22b8305060622bc73282490c5223240d383730361054e022804b00be12740a9843d08de10f473283c71ce1054e0a98ed71cca007c00e8237049223846dc845b0b85054e2658e65079630e44bb405f8096017c24b8045009639941198bbd107e017c0a9832511d1054e11083731b7a20ec4648c8119120a341488457192d017e0228e6505b60b6421e849d08de207a025c04b092e012c0a988e3008a3b0c02f8243157a032c76b8271046e08d414581db03aa119424182c302ee06f42208191044210940ce87e5086a041408e838d18921adc363890510ea20544298e2f122110d607e8111115603c409186b7148e158c56942ef90b2222c109882082a7012c471805f008a054c0f0c87104d1054e732801d0032078467f848302a62f1a0f0cbbd06d5054e1f7843c8097012c0ea81c3093a06ec70a843b1ba5012e2be804502a610d4110805f03c21984160802f00962c24177816912be36f44a44661808a017c121c1d508d611a41218e648afb01140a9843503c2115c16741e1961236f441d81e104d22944519443582a6017c21a857d005e298c16081bd05df01145848dbd05de05c467a8a9e85df08843468c9119262b44177871c8afb0b3c69f8176886b01140a98b091b7a0c9c0f08a510361054e02283711d860db202fc1d508ca10d41bd805f03b60114732801f10ba08cc5de822109ea054c0d1812b82160424095443580be0114732801f10ba385424e405f80be075220cc7f510a9017e02f8419086a115c1964435808a399411982c688330114732805f04662ef422a81e106520a6a0f0c2211b4d017e0228e6504662ef402f815386da0e6c24b82df0881017e0228e6504662ef402f8d3f06d60b140bb405f808a39941198bbd083210a41b5836d092e373c22180451cca08cc165802f0032257c2328bbd044228847388a5702a60b7c02f874303c219f435b84350cc107860f08905018a20520f0c1e1018a201c363880f10220c7c4e841e18fea202c24581e10af91fd63fa82190fce20f23a1c22100ae1a343a18b23089e2cd202fc22113f61a3459d8c97191a321464f805f15a9244e492891d1241239e4958aec91b73a941588d9d14b90a6e473829b11b632cc14a8ca891cf2a3c5798caf052e329a46dc2a1051e331a46bc2df0485231610b8812917b292464b8299191922d65238c8b0532325243dc2391b29219e11c8e2890af09fc6ca484d98822132424c3691b7a0e6c4978c988fe7216c4bf888f13061e744ba47e590f61fcc10a82170fc91d064dc87411225207e1e38d0d1ce120260b281748ff30f2c69d823b10911d3e45f898b112a36cc41644e591da2312022c04509321392347c43d0d1d139627281d508d2235c357c3d512291946098812f1111011609e84e5008a076c0ea8d0311ae22f4234822107aa012c27a86510cfa1aba353ccf31769139602281d509ca3a743a74641873624dc497894d167113960ea81c308d2340c0ed804506c60d9c1a183d50c8212740dd8e1502e2384c41c8b0305b61392320c0450c820b1422e8db08c83340c0ed804506c60d9c1a182210d4e15a418486410fdf04f4357c655135d1a9e0ed8343008a07540e182cb02ea059413f8ed2808b29440224681851a3212257c297052231fa0f1c833018a250a0ebc8f511ce202439e88f910de06dc0f140459a06011206ec8691006085c46e4045808a126435381d70d0212bc1108de501ba1aba353c4af161e12bc05b804504de126446484af016e1a0435346af8cfa1d2462346a7850228ca340c68109320112352c83f0d1f22fc626468186de12be02281d503b611ac0e180b3107212bc3408345199223fc24c88c90d1e) (q (ReplayFast.packedGroup 6 0xed41dd827311c9043e11088bd036219f41dc8291023e043a06ec221188220fc67c88bd0b6e15c41db8114819f01a45ff800503f20064464828706de28ca036c069000a07e400c80b1119201b41378269046e0b6c6ca406d80d2029c05680b1000a07e400c824d07de0da41da806d146501a600281f900323104034843d117e276a065c34302b501a600281f9003231040348891044220fc4e4406d8c063652034c573000a07e400c824d0196059c677806d006a067c034406d99de033c036815b007232e41a18cf9036203742bc816481bb0bec1f5406d80da0a1c06e40cb800a074c0fc8019188205cc0658e3f033a19fc21188c907960f3441c815b0506054a065c00503f200640b981d3049a06f40d181810196056c01c8cb907de2bac6ca40cb919201b406583b509c211e435140dd86562332067c6ad01ba236443488dd119e1c04097856e81970cac153406d9dbe0c1c3018a328033001400c816d02d601b406581d90882212a065c573003101b60d381a50ae622440ec846514420f143fc8e5480af075c35a4019800a015c067806d03a222440ec846508d2032c3eb801911fe39c200cc01900c2068472a40cb80da015c0e881d9038a070c00281f91122232412680cf051e09a413683b9076a0ebc0658d4b022a0c0446d80611a6e3aea147c13b04e501b61268057000a07e40e88401161201b41628221107e0a3a036c05703a2033c03681d88603088445e82910cf90b160e88890847702c420041d1800a07e4025805682a30f140af882e819f00140fc805717fe245202bc05703a20b1418080cf0346054444887d703b105460e882c50602033c0d1805702a2393458186aa82a310041628343016600140e980cf197207443648ec702a1033e0e880570802093411d83d5058a07440678400858b074402b824d080208ec6974275911e209c10b898284770ccc1408ec483a300140fc8057058a10040e88275047622440ec846508d21f5c19e8a2102ce067a19ec2311caa059c3d842758802001402b81f9054e13841ac82751a763a04181897b1d76255449e835511e1074620081d1000a09340fc8057058a08ec4488221107e3294147c3b91972076406587d7051e1b7211dc3431a0a06c20e8c4011796093400281f900ae0b142708d3b03a2088441f82a709ea38fc18183b90475074600281f900ae0b140e88890858b1ab446c870110d2237440188d5085a3ab20e8c40100ae074419f81c109c20fb435c4057880209341bd805706020b140d183b50302054465242c586f6015c1268401000a0b1419e83c708d60f561da8346878f0dec02b8401000a0b140ec833d878a074c05980ab06820f541f8846c858b2244200837b00ae033e1a180ce82a30b1419540cf865606f4162815f02e5015e1bd83c5049a100400281f900ae092411088c9107e0f1c65281d9067a0ebc2328d0507ee0ff445a81671d76067c6e78e7880af0dec1e28401000a07e44648405044220fc1e3840b08ca071468280cb07fa05440b38cf50dba1d3476a8a8100ae033c4ee440b88020dec00281f9119207641e3c1d3078d101620081c106f622441e3c34306820f540d8437b849a100400281f911922f2c0e9837b076a0f1a176c15f1acd09260e081830cfd08ee36e81d70492264c17680d30475100600281f912290fc61f8840102e50fc61e2815f19ea0fc45758426880334fc1fd43d59a760fa465e43c794660d142318eb086f70f1415384e1067e34ec1f4842086d30dbc1534325996a25fa0f1c1e30dcd0c5e375865d0d161a7436588cb01ce2282162c6b3199220e2154c34708c61b7a148c2a90a4227ca036c06d006e33b2147c97b10b61d340bd8af5170e0334590427192c6255444788270e3e260a120c8391121074644881d102be0902126c00503f21272120c34508c61104200423d86e22c2211dcba70556284a0f0c2c31011076e05986a683a302cc6fc4045887a0884022415b816e09ba0a9c2210e52321464682711dba0a3c3cd8c9a82a32bf457f829913dd011641f884c800b001424d8044829b0ce41c440459a06011202fcc73174603545974045800a126402f8045087a0884352404583aa001424c804500be11a4732814d1a8208cc6ca414d808a21c448a406d99da3454036405f83b60ffc02280050932012e0588914800b340c002404781ee0cdc16f838c800b0114732804b000a011c02f814d037638545818170829b011c0a6824d07b1053602282210096011c002805f003e06340a68ec30e8105360028497107d017e00c801d003e294c0c381d5037629fc0b28170808f01140028497107623240258047107e0064110814d04620544026805f1946323c14f8a4a82a338a40ea414d977a0f6424b8914808f0f2c023842103aa219c52c405f930625d421b897a808f006400e801f030e294a002c01f0096088402280051b823b6461c8629008e22bc0e84047809600146e08045003e3b643148c3904422ef43a080050c521ca2017c9131232245a002c01f00960884022800500be08c411e802f008e10840a8868f029a07520a8c045177a1f920a6c46510120afc1bd4047805e007c179402f800a08f411883d5008a2ef4110827f064e011c4648dbd06d200ba023c27f047500be41f89231925001600f8045005e0014023814d03aa119440482c306f5) (ReplayFast.packedGroup 6 0x140fc802700d3258c44786dd104e216c717893c806709545ff4027803202840138881004e092405080191c2a33bc0dd8891029e00140e081f90066126c3238d6111a608ac55a844500d20a2c0b9845f0f360af46de892f14da33a2034c0270032028452c40278382009c46f8019004e1c8c0138005038200640fc8069093610040588e6901ca09c2013c0a1004e11146ac8019093600140fc80cf1122366409e865511e21d344ca8714819f006401381c10cfe10740508cef08b2115c0b985690609009e013803307b235645c98df30fc500ce00c80a1000a07e4019849b12f619544ba88271306223c21b8616806700140fc8891122a028400281f90065009e0e080271ab238dc0404027804e126c00c4027800a07e406780a1038202046f980dd0cfe052400f8017004e11e473740dd99de19fa067c01901ba126c06740dd8ae62242067c00503f202840e08891019e32e40598a5307de0614210883908f2364a067c891000a07e4050815b016e0dcc1428a331165009e1748026815b1a7432886fc814f28545d982a5171d028600281c103f20ffc0508d611229028600c83ff093600140fc865512c6209c4c1888f127a0e545924081831219fa013c371110a04f45d5839b125e302466d8ce9178a2fbc5a5804d03660154189851b14d5006600281f900320204013898d113620cc4c880a110c60ffc45f8db30af6160c2818515040233c43a940a1815a00140fc8081004e226c4c88833131a22fc6d9857b09863a2429f406b9be221f41ec8e3704be01aa02bc4fb1bb5009e00281f90102009c41f8221015a10f445f89ca804f015c013887d0031009e00c805710d600140fc8927000a07e402b80ad003222440e083d9004e053c08788d2804f00140fc80190102009c02b886b015a0f6445f843d014223145608891014e21ac0e081f91ae21bb413580dd02ca356c575823108062c6c46a88a505aa2302050c82d0e9e1d4410b853a80af006402b80a1172600140fc89268143009c00281f90102015c375871b025e263c41b8891014202b446e88bf1316100c29f8179082215642af84c3099a151428a856707ce0f941138e2303be0a5407040578032015c5c98057015a006401388910382020400281f901c6097c0674057804e006444881c1010200140fc80ad117e033c01c80e304a60984120814f027e052c10b88030de2100c02b414b891603742c184030a2a052a09fc74f09de04fa0a7c17f0a7d052e3568803153a1c0209fc6e3105a2a7438b40e3900a082c107821102f2246c6ed857b0b06130c28a8e7710621b9454e871881bb376c247857f094a114c39c831d0e79033e1ec8018804f020400281f91132227c00c802710d210b444881c10a7e2a840bc809116c237d41054027810200140fc8899015a225444f87ff085a1a7400c8891014207042018027042208240bc8b610ab2130c26685450ace36dc23a8b8d05320a540ef80e2815b0ffc00c40819ab20062013c48f063a21bc3868872803300140fc8027003210f445f8081044220fc4e54081800a07e44bf800503f2260c00281f9003214fc0bc888f12f6209c746855716c1015e040868500ae1cb2040c2171b6a15bc2bf812f094a114c3314057825e140200cc027003200140fc80570442100441f80ad1d9a02043f740ad92fe260c3f9885b0e9a223c188858281030d8c65281db08862762036c38f08522dda034c1c1156a2c7a02bc005004e07e420088910067070405580b307de19fc0c28cf31c19009e00c800503f200cc00281f9004e20fc02b89470dd61c6c44f84d5106d015e00281f90802009c42d86dd104e24f403d883f01021b72013c0270382015c0028891003207e420081db0939015e1e48ec6804f009c00281f9064a09d44bf874d104e260c447853b1b65011602280df01aa27f2022ca1301ae2c32019cecd1229009e013801903b211ac5958400804f08ec002801903f21004036800503f200640e98027080200cc0b583c5008a196416083fd1d9e298a022c019000a074c013816b080207e4019804502da2b7c0d283c500ae20fc03482b907f602b4740804b1b9e052a056c83f01d202b4212406989e208841e284f500d2076c0a580ad82f20c5c4c1808192aa209c3f8893c80d304f4320839b175d015e1108adf00ae0ae441f83db1912324c5688be918662fe4185804f010204fc250405789e20b1c6878056808b011402581db048209fc531403384aa01a4181830905b603742b44027800a074c1e280190066009c20080ab0166033c056824b06820ad423683f101bb054441c40cf800a07e400c806d080102b6166827f107205440af86b880af088441f8057190232441788ad0804f00140e98019080202ac0598027049609541a08d8f07da0fa40b9802113b206f2036c363093901a6191849c8097092c41c4045878a0bb2019c019049a001412481f9037a05cc0af81db1229009e00c824d000a07e416883631229006600281f9003200cc0228891003200140fc8033008a070403488bf087a03f4620824d073a02b409d8bab17e22f345a88027009a29ca019c06901fa00140fc8019188201b40d3816d02d6012c4488221009a00cc5ff87e517da30d45fe8ad5027e053a036c24d00d200140fc801900da0374067410f88f215aa06ec8c91882224406e8cf9021e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f41824089827a0c9c0448d0903f32f4c0e5c0e513790226193832305e60222034c327073608044f68c0b0cea14b41608068811304f4193839b04020c5c33a8a3b15f603645d0401182c20bd40ae8e0701120044063c1691d3502261b58cad015e02a41978db88023058417a8e0706d60c94065833f065e097c142813d05ea11c40ee88f7061200d405a8089011e1f2c0e58d2b03f204a41808675002228ec62a8b2d181a031a192c16105ea381c1b5825f027a05741928304864704f4191432585ea11c40fc833103962792191c39b060219d451d8afb01b21aa218bc39b010e366c51d431182c20bd41888e0706d636c40d3831719da02bc026431786d615cc09e8eab1b120c161cd83048627195454c8b9711462e72188c16109220bd2182c65506030f445d042f586e21f6a100c39b064e039435b8c6a8397072c1e740198402006211bc463046d0bce67c86ce85df0e6c21e861f0cea31e2176c69b17822f342268b90858b38cc15a8644816705fc05942c18a5a0c743e840ab84b602aa15ac4671d0e33ca148c52f1bd90a3e1df842285070efc6bf421f8806087a13ac395017f0e9c05f8dec84e33aa4050426d825e1c12128c25104ca22c2135c42f12f909a6512869881cf039c3dc425f944a00fa126cd9305cd08ee23b81c902c20dc40ad823b19e600840f98346849302bc3e48348848311c411b40ad9b1202bc05483ef015907e619881f8847b056c4118263015e0d2a0f9c1cb011e07ca11dcb83046f11ac4ea4231838e355a10fc21f1791089e69d8d05060d087e2a48746840313944b5894b11b107e66bc81230e7507ce0b08e1e821f071c08741e38a96030a0edc18103a507660bf8c06816f018405b41c9839205744ea41d79d1e37e20eace3b037e093c16d830283a71e3c69b41d199e6346a0e2c2dd0fd506fe0df8bd483872aac1f18ada838332341f18bfc80db36cc0368dd8837f061472c41b385ba2f7c6b984671af505ee0e6817a83430e5c29b418d86ea343a0c4cadf1a920b220bec3471706394c1a2417b879a359a0bcc2611bf102ce1e480b282c70f2c4bb415b866633220aac15502c505160028144817b00d405e4153806a2d0a0a8c38f073d053e2618410829710bc4d6414995d63afa087c15d1acd02de0578cec8167072469640ab87ae02866b48da280df0c743bd878080d30c84463831d11dd012e16e8d948067060c0be40279d0600dc5734019864e31a2002c005004e0704414801909220014034804b016200ca025c005003211cc034806f014212541b684f50095028601381c1000a2f5c0558eca80df01a4002801908e6009c0e0806f016e340423683bd122901be00280270382006403480b3015639ec72083411ac6052a034c891004f001401381f908de124400c81bf1da100ce1ff8914804f01a40028027003206fc23b8ed0804f00140348027037e058410f40278066009c0028477037e01a4768404b9b7a012a034c1f3014200ce03483ff000b00140fc8d43006501ae1b38e06806700142488018800b225c0358005122a393c019406b800a009c0ad8032800b00cc0e08005003212543868df11b7a0dcc5d5804b934a25b435e403380de225c24a803310e601ac35e4033800a012c6e58019016222dc01989e1068d012e025806f912e0062025c897029200143868df100960dbc3a489be8097012c48a8493009607cc002806f021e0bd40a5c4f502f1043e1b1806880df012c620849502a5012e0028df10e1a1d241b78495027a1c0a002c04b1a06012c0028491112e1254034804b03aa3af4025806f03a9038e481891b04ee22ca070c49906d5001644b8004815b0384010406f83860bca035c81312062144717890e809707e4025806b01622454025806b03a6237a035c1f9009602840ec846900d60f4c48a406b83f23b3411e404b83e600640fc806f02a2053c27a80ad0142043c03580e302f624540e9868902a207cc00c8e7f02fe012c75781a502da0e647078e6a81c70f4c34a83d908ce00e44028c3c80d701bc0fc810f014207cc0a784f502961a540358d1107b102b60f9814f09ea01bc0a881f9021e02840c4814b015a038c09e86951b7a0db44d941898dce1ad437186c30d961b5c372839113d105ee6208371110a05ec0f18b4c821f07cc0a7806f003207e46ac810f029105ee4f3832706e222144768ce082a307cc499414f83f222440f981d908d20f4c00c8149892a01a2037c14f03f201bc35e81f9014236f41b6813d0292038c4d9414f83e607e400c814f09ea05440bcc495029505460a780ab1d65052609e8148829f07cc00c849502a207e40f9814f1a12052a0a7c1f903e6053c0adcb050295053e4478655029d054e09e8655136905466fd81d8815b22644378879015a222425e887e829f255438a885b094e209a0a4c1490e69052e09e893d0caa1b744d0882682931bf443780ad132904fe0b381a4821f3a0c01a8ae681cb1ac435040e18672235a06ec12102520e22050c1f3004f125400cc0dd014200646ac83ff004e01ac52c40dd803202841e9846911be126c00281f9014238dc0138d59031a20fc110813d01ba03844d780e3826e04bc38740e1827a1cd444c8845015a38b206ec68b0cc61bac34e86d701ba05ec37240a18032126c05040dd8cba1a146d7870a819f0bbc3f487f68143) (ReplayFast.packedGroup 6 0xd246c4833305cd0ede5548ae307c62b621d9cd5f0aca36ea1d3c4c908250e7e28485831a52188a0e1c19b009e014c0e183a715462a9421f83dd1559070e0cd839f009e014c55c843f03850e9e02783df07c22b7420e88ba873f015402784b7154d0e6602a804f00a635dc6a84375800a172a124c33506620ccc1ba80b70041011e198804701ee304c12481ce86f70fbc1bd836c870b0cbc6cf437b84662f7a073c0e70ed10dd600f82a7879a0604153436d8042073c6f042a785c210920acc8d102b20a9a0ecc1d9043900c61a5803101290a9e50080df162106c60d88cf9054d0da600287a684d309a41404357800a1f72049c0050031020600d809301010c4e1ab8b0685b7287c4c38b1285af00143e642c5800a1daa0b1c16302423962149c499049d0a460fb800500d6004204ac095069509d61cb829105ad090e09b823a83f712640fd423184b60b12087c3cd021d078e16d8a6882ab11dc0aa418f8796090a0a5c2eb046e0c9c18f8c6a80df38dc0c78e1480af20744b482171105006600c87bf07fe1ef200cc0190f8a0f6c24b87c30f7a12442018d590f8e1e040f18df100dd00663e2836304ea1f1c24b87c30ee600643ad8db500ae1e042f387bc80af15fc252814b0f7a38243c64019892e1f0c13a87c707b61dcc02b87bd0bce1e04118857f094a052c3c68273003108c63de85e70f02125c3e182750f8e1dcc3ce8ddb049e08c40e380c30b1a15642a28e250f4908c602b82110462296a00cc7a504ee006202bc7bd1ab21ef41ff87bf0f8a38743e1836903ee1d6c3b9829300ae0c4a1b4c7bf1c3a1f0c061842b0f8a124421e89c0862712443e342d9970a20ea13ac4910f8901be1b1878d088e1f143de85e7064e01bc4e983ff0879093e002876683f7124406741c383862b920fcc005039107c637b8dd4839319e424880fb83e219e40e4867301f619c20e4c67b03e2199c0e4867703f219bc190866d19ae09d20fcc4990cf107c633c866b0bce19c20e4c4970cf1006600c813d0c9e2ee20bfc1f7196d03ee24c836d0cce03ec334866f0636335c336836903e210a421681f9018503ee1de8d7f0cd5019607d890c806b00143c34015839200140fd81c702fe0cc46e18d89002a23f40328017006a38e41c2830683f700140bf8d89092e019401a8031061207ec22e4065893605fc1988dc3002a0c4c032868682ff072412783311b86098c0e78005156a23f2032c0ff05ba0b642e381291ccd00563f581bb002a0b640d2819f00ca05fc010401586ea0b6400d801502523a2a1bac7eb0366001407f409989ea02641a4409789ea026404b43739bb615343a3436f806a024408480b486db125c33b4369892219ea1b1c0050f2d0d5e3e08a0c82a3054454d8e5a86ab26dc2518bf4867b0ecc194432b8a32131a192cda90735062e20e818a835b06640d6844b03710c8e1ba8cf6812b02e405a809506890bd604782f4862f001405c40e986ea03a202bc21700ad0c2e07b818306150c4e0e2821c84cb1f241eb41db834a067c03081da84a311c46b183bd04ca094471b8a1a862305bc32d413182621a5a139c31109fa09cc0488d708623356409d8d17062218a46b882e9023a1e3a188c81b0996095c197430b8efa3742182c2d5081d02ae055883a860300143ea42f198f23adc5984085810a2cca16bc35f1a4107c61ca81f11c4d08be00280c280bb08bc17882d706ae017204fc46708d2027a17ac34317b90bce00287988287050c33f42ef800a2e4c3e642c189261f72149c7730f8606dc3904285802e39d212fc375073509060578cf280670e541004027877e1dd40c18d4100662c5c013423b9a0e2c6211bc0050f090806002877e83f326146f741f3869a0d4c5a641ef893233b409e41e7800a1e7a0e4c0051bbd06be601834f163904c632b8eb50262220a0b7c6fb02623864443415d843a062a0acc0d501ae28720a4cd7d08d22f7a071c5831631032e7008280818f118c24140ad93e229e405686f901b627d2056ca790fda27aa044c6d90d06085c3494045808a2cda042c8611565016e32986c0807728a46128293184500a608d820a804b364c170401984d20a12008c0110052279c01d83db092612441b888850032021411d802503e62c546ff86ff0502213a012c05b14722fcc00c802500ce02b2012caf9004a03f417581dd1592031c5f24085827a19545cf403b8052124424982f48053004401d808908ee33fc0e48885128208dc01481f3010a2452063c15900fa1b34274408597060214723402999fe221401440ad837a05ba044c03b002202244428941046e0a1c62e80e31a1203740f440898076381a042cd09029204a40f44049850e317201dc03b009201a62b9805b834e33b2024c03b06e211c400880490e2200c451281ee80930dc41b582411c160d2201dc01102e900a64a08d8b0f3d00466ba816105ea0c4424880c702c20bd4703836b08e20044193819102ba022407e806914ea0cfc05780a90d9e012414380ad1a6610f40c7861f01ba28fc60d8c6318de313462c8029010a014c0d7830b00750126193839b04020bbc33a8d1b1476315463581e7005202140248c0d09561ea425a805b159501a60b082f51c0e0dac685806906620c9c0fc811d1215022617a8e0706d60c9c04480cb0d9e1aa412f8d09027a24a4757831284bf)) (q (ReplayFast.packedGroup 6 0x17bc1c98da10be502fe2d785b91b420e4c2d940b7809e014c1d9409d80a2013c02985f50c72093c2da86371b0a35746af409b80a2014c5af87090922009424b82fd16ba125c028805300e606f41d18b5916a6046c4218b5b089e0272039c051009e014c2fa8639049e16d46c2850509d6125c6af8636807707dc557402580aa0094027803b1331009606e809b00e600ec01284910e12013c02981211562390c029804f0e12047c53b8ab71a1e22ec1a980a2804b037404d80730076013c2608491004a11c4237822103361a4467780b7076e047c08840b781ba124404d8073007601440278a93152e03c4546402581ba026c03984c1092200ec028804f1bee276420f80251b82303c05b8a93152e044c546848711a6173205bc4971b82276406e8491013601cc01d811f022e03b408a8c010042254c05b80390b9a367c1c283630632074c05f82bb1c0e07243f28044817f12446f582cd03360d6405f8111828a048a012c0dd0922026c039803b009e343c0128111023e0484091899d028b028c02780f115ba0d4c5414123809e2b4c5668a7b06a6186c31283930c31044606e8491013601cc01d8051009e2a4c54b80f1151a079454540f1890e028c31c83910c5d037603984910735026e039803b0136125c06e8051009e014c0778a8709fa044c0c1811b05d236b46ff8233123e0e1204dc03b0136037607781b4819307dc562409b80e600ec172818301de1c22039c03b00e603dc088811d01ee04441c4846b005101ce24b8073092209cc01d80f100a2013c02981b5150e0b746e78c0f152e2a3431f8487013610b404ec09d0bf9026e02880530bd222842fd4073892201cc24b803b00a2013c0a683630136303c546809d03ba0144027831f065a2a4204dc07301360d8a04ec64d042a17aa04dc497013a026a051c5f10c4a08542f0409d80e600146ac879880e700ec0788111023a371a01dc491092e00ec033805100aa014c03980dd0192027405185f50c4e093c5138d848147014402a804f00a6028c2928d51028a17ba064c6390192184a04ec03b00e60374033809d0c4e048c0a583970c35048e3ba8630813b0144029809d0292060c17e8b5d041a046c0948b5307462d7a04ec055013a181c5ed860e81bb014402a86370bfa193431681d31ade0e4c29c85811bb2176425d82111b01022e1ff819a80e700ec0338073065a03742fe86110c9a022c11b831b0246084410b82150bb212ec2f5408b807601cc033832d01ba19342fe805100a6022c01d807300ce0cb406e864d00c201541858ce30dea3634324838f06da38c40cd846f04fe39c2091c067065a0184028805316ba2db40ce81230252338a091c3c90252076a06ec06100ce014402a8053024605340c081e316ea2d745b6819d025203740ed875c83c70144029831f0c26177c6c285090b062c64302418180ce060418f81dd8c2608542ef418180a201540298b7516ba06746e78b6316fa112c5bd414d800a16f2091c30b19c61bd46c6838f06da0cdc71a8647024617bc2fd83990bfd048e2e6805500a6048c30785d3042e378a091cd53073214946f385d680e700ec030806700aa014c2fa86370c7201cc091830b19c6363431a8383085a104c71a855b0baa15fc6d941238c7201cc2fa805100aa014c1278d850a0a14242ad858308261e7431a819b05be0f14091814d06720e3c454848d0ba9048e02880530302269a039c05100aa26a201dc0f10076125c24881070212019c07e805100aa013c0298123023e01cc051852503a635442f78613028b177c0a2860683a7014402a80530bfa19342f5862d028b1cc46c240a380a2014c69280a30be618bc6c285e281473464028805506fd01ce039800100aa26c44d180a3133d048e01d806101e60514091414b80a2182431a86370c720df4313414587de2f7a091c4970922014409186350c6e18e4313842d048a186a091c0670692014402a8053019202743248dfd0c5903260288055009e193431786251aa23554698409d80aa013c6a883990a4a3464315409b8692014402980f7078e17f4326808b8bd6361410a839e807709346ac80ef0c6209346ac8123020e042403080670076022c04e81d305c1022e2488123092e0bf400e83cb031e08fc08f809b033a125c2488dcf031e0b7c1e5807300f201dc6f581e3090218740b88cef03ba2bbc17883d1165a2e844ae808a807709346ac8491092e0184033803b003a0f2c11f8239013606746e78deb019211c417340c9800a066c16f801d047208fc0918d1b0c3a3a7c0fb80c904ee0f4462f40c98c0219d40a5409b892e1244529842308de05142b6403b849a356417f812302120184033809b013a074c68780c90922014c01d409d80ce03c4153409b820e01840c0819d083e008404e809b08da11c423782e788fa374a126c491092e0424033824d06920b9c1e385c91a8a18f2173c0f71122392c4ff82e70f310936028805500a617d431a86370c72104c2af855b0a1215fc6c28e8d049e175407b8471038e09321e4c05100aa013c02983c70bfa19342f58d8505ee14a428343c780a2015402780531aa2149469283c70bd217ec6c2864a878f01540278d510a4a15541ddc05308290d26028805500a617bc30886130c1e104c5ed855f0c0e142407b8d850bbd00ee22a81a706d600ec33a8c2685cf) (q (ReplayFast.packedGroup 6 0x1440298001004a00342f485fb1b0a141c26d8d4f00110036000800d06ea00ec24b805100a617ac6c285fc80770004006802500aa014c28285070ab6136c20b819b07fe17dc31e8d4f093618c2012c00b00aa014c2d180370a0a156c20b808b0b3d0036000800b00aa014c00680250b460e9c01b402580a2015402980251a9e136426b855b1a4a104c6c285e8804b0dd402a85dd0bf6103c10c809d03ea16f2006c001004a003201bc00b00a2014c2ca8d850b2d0096012803706e9009602a80530826157c284837500a23614149400d80120dd2000c3750016009401d8063008e0004004c4990c6900061ba800b00aa014c209855f0aba13742948073000212642ce4001801a0024000805100aa013c17c82f70206040418e812f048e0cac052407386ea1264304404780e60e64023859880e7168c6a6860e80c700ec1ba8063092e1922031c06306ea125c24c863680c70dd400584970b4a011e02a80531a9e13642ad8414807700941ba85fb0bde00ec24b85fc80770dd41cc8037893217d2012c14d06ea002c24c84970076119c19b8331004a011c31a8621072a00da023c055081e084474b8ddd0c2900ee01d838f06ea126424b800b004a00de02a8053006e2f3c209403b81f20e2201bc5a30c6a04cc6a784d709ba136c2bb85470a26122411483aa804b002c02a80530c92397426c855b0c7a105c045400b86ea1264248800b000a00ec0a685c1006e053401d8005001617042dd85cd042e009201bc05100aa18e42ea85350c35009602880551ade14cc6c0400b80760094005821d08e2071c023803700c601dc6c9807280ef015402780c9008e002c03b8207029a009402a8107092e06f40fb8c431736088c615407780a2015403b80630016071c2388d93006e00ec012821d008e01ce20f833b1c69018e031800b038e241a01bc025001608740238185038e11c401b8909003a074201bc0730016009410e80371a820a42039c00b00c6011c2388113040e05fa031c00b00c607dc028805501de2d9a031c025001608740238185038e11c401d8d93083e38d43e582410675011e0058025007607dc0e3820f01e611c410e8055009e014c60a8aaf1b26011c03182e0808f014c0e3847100aa30546c9810f004100ee002800b004a08740e2814d008e0d8c2d48055009e014c24b85c91abe13dc2948d510b7d002e01d81f700e600ec005805100aa013c5628b670212347c2de40738076002c248807303ee014402a804f158a2d9c0908c43042a02da039c03b08e2002c012805500a6093c039821103ee305467a81eb028e061a03bc1f716cd01ce028805500ee2dac08d807316a901de0908055009e2b3c0838ba900e704dc0fc403b801612440128055044201cc01d85ab0bda173c10b84970bd606dc0de8c3080770094248807300a2013c0298077007616e203bc491001601cc1108055042a270a039c0510bba17fc2fa85d11a4e14242c1863b0be1002e248800b071e009400285bd01361244012807300ee01e4287857b092e028c2f581b71d0a161a051c2151632044203cc051009e014c27985031abe361424b85ea80ef0094248807703ea173203bc5ed0b7217fc028804f00a600ee2ed821300f1002e248802500e6014c03b803b0016013c55b81071712124405180dd0bfd028e02980770076002c0278ab7020e2e2405185dd026e161a051c4910076014c03b80511142028c0fb8c188147014c11085d10432307a04dc05100a616b42d588a10b7100ee03b8491004a026c0cd803b014602fc2da83950b6102fe012849100ee026c0cd803b014602fc12783950bc102fe04d819b017e0ffc31840bf804a124403b809b033600ec05183950726014402982050a0a156c29384eb01da02fc07881110be617f416e8d530bdd04460288053040a1414275804f1abe188a078c04f00a619246af85fa81db2afc31080bf80aa0eea051c05100aa013c02985ff0b7217b4102850509d6156c6af864d157e1054325403b80ee002c2488025014602fc01d80b7821202da05fc39500e502762e882150b9d00ee2f685ff009e014c0908ab1042600ec2ed409b87b601dc0058491004a013c0298691013601cc05f862501da027445d40ed8bda16e42ff8051009e014c08480b700f3081428284eb1abe01e206ec1370b2102fe0288053072a178440685f0816f17fc2f6821301da176a04dc3db0d2201dc0058491016e042405f80dd090e026c076cd1f0b9903760298c1d07ba308205fc121001502de0278053117602dc0908ab0816f013c02980a3013b0d4c08f8a7680ef009403b815c8137121c2ff85ed0426176a03bc025031633d420f80770f06066c3488c0480ef009403b841f031633d43c18cf50d22070a03bc0250316002c2488109020e01dc24b809d037a026c08382ed017d026e0c58497037a33d41d183a1023e02dc5788643168e033404d40b7890211ec3fd819b0d220d5204dc5850b1206dc2c7400b804a026c0c580250136002c0ae4079892e1932005c491004a0144027805300162a4c5c0807716f2125c0de8b65089a19342fe88a10bd5002e04d802519ea02dc511840d001601de24b82fc8017002c03c807700a2013c5428a97152a2a2421c83df02ad02de02889ab0136107c0128491092e027405b80bf8c9a0e5431140b787460c7c05f80b70bfe) (ReplayFast.packedGroup 6 0x33cc0108a0b0122250c6ac80c7015608bc2858cbb05aa01ea099c10f18d904be71e895a82570a2c13d4123851609e2090c28b081100ce1468032822b0a5c0194111852a00ca087c2990065042614e803282070a940194101856200ca07fc29f006503e6156803281ef0a8c01940f5855600ca079c3210065039e1578032819f0acc01940c786be00ca055c2770065029e1ad8032808f0e2402340a58716011a03dc38d008d019607c804680c703dc023405d866e011a016c1410285009e01581ac803b08d40534015892e02aa009c02d00b900363e680c70f3e002424987dd001a08bc24a87ad0032087c5c98032801b009c3e640098f9a00343ee83ff0011003600a8d590019002600a80130fc2111c0048301045e10bc3c887ad0342011c3cf801d1d6500563cf801500321da43f08779019e1bbc099823b0f59005600a87690fc2126c11887dd00661de410a87ad03f201ec3b08d59045e0dcc0aa8300802b1da402380150fba1f8400987910ef208541828d59045d00563cf80470ed21f8424d801505b21de400c86ef042a0e4c09988b880271f8413986ef01e603d43ee80a500ca018c023801301ce09143d640138ef208bc0098761042e103c3cf82d3044a0ad466083b51a25004e023801306021e7c01880330f5a09d40fc401380261e7a031c79f0ef209cc377803104c20cc4660803303f209a409783b50772018c69c406581ea1f743f08065003103d6079801481e303c43e680f385061e7a078c0f10fba08bc21583010f3e388416b40f1832223ec11787dd00321e7c16b803100660c840788e211ce503c6228814f0acd01961ce8485088e127200ec01d00c901b603680f301e22d02079c3dd03e501b60368b41069e333a078c1af069e0f7c66640ef858e0a6c01940ed836200ca071c31b0065003600682d681bb03d402340cf81561272064cdcd008d031e1ff8300814b1f8405287dc80ef1e3c0234035806a01da061c331008d02fe6c48046817b0e1c02340b39b8e011a009c1c700261682053c34104dd02665028377149d021e2a182c9006501ce270803280a700143b74031800a02cc02984910061014e24c80b2806302cc1b38d6d08c6029c12a803100e6014c1108099026a0e6c75085e7047a02f435f80bf057a021c183810b0185021e18c804705a6030c0968019010e0de41d540c3844207243948044817f029c12a80b301323a840958e10817b02cc1b38d6d00a6029c12a8099026a0e6c1998047092e361c0b58443016e0af470b40b78442010420c80cf0e4e0e44602407381660d9c0638d6c80a702cc75080af1ada0ccc09a8073121100c60598ea11ada118c19a8367050a02f412a8031014e026424b8333026a247c708830706320b4c6c38cff016e37a40b381c9027a011c0ac80530032021c1d6835d1d82002a05bc7fb02e6068c0de4073815e095400f80b7027206140b18072816f019c0848073043902ce70482d6814f0954035800507b21f3204dce990065011e0028771000a026c05980a70eb2072404d8491008d02ce24c8018814f026c24b800501661ecc3db840d013607dc1ff84910f6a10f42158c7b014e028a059c005018635643d940a7813601ac3ca4047808e085c10187a2814b10b406140a3880600ca050c3610065027618e8032813700143dc408b877e02841e083c304ce398a042c3dd06d101e61508032806b00d421b842b130101de4b8895912e500d61358978806700d424c8201012600cc002876b006a11c42488789072a07e409b823b0ec601dc24088c3196d01de0198e07006900ce1628005006601dc3c44033812601e40fc813700662c9203cc0050ea901de248803480e7073452f403b94fa00ec0c98aba80df3374673837716fd01b61a68b44808302141b4804117850056037800d9bf62ad41e980731aca01cc234800d092638dc24d8497149a06ec6088e09002a01b41b8802910e624bc4a84073801a0f0471b8e0317a9003623483bd08c2119c07f84931c6e126c3518497070e111410d8165001901b61ac81791b7900a608b802880c7069c05340418082070202cc0050ed9004e05982b48003000400940558002148a029c9f9141d01463bd878a809f125400c404b83b22f52023c0050f7500ee53e8195032e2f6201bc037185e113c63740378892112c61640258f221bbc02c8724801b24bc602830080170b6c06a80df140500260c1828e800305340008009000a16a2004c009000a002c1ba4009801a002402780531abe13dc27584db0a22353c4fb858a8017125c2e4400980160092000c3750922002400585a70bfe0004317805100aa013c298812f0b210026004800100a201540068627006e135c68c83810c3500de004800d006e17d4028804f020204bc2c5403780160024006859c8013002c012800100a2015402780090c5e17fc099853080130014000805100aa16f46a784d71a3235bc2e0400180020022006c49906e900261ba8491000a1732000c14d001200041ba805100a600346a784d71a4a361401b84970bd6009c31e403780a2014c004800d1a9e135c6928d850aee1364293848500020dd402a804f088e354401b81b300da17942e783bf04a2012a01bc5df004e182a006c00100160034013859e804b00142c9400d801600242ca80370b361424071400986ea1264049400186ea)))) (q (q (ReplayFast.packedGroup 6 0x34746348af705ea026c0938d3b023e052c0598dff0501000e0048001146e1264001800f027a047407e800718d6046459489ed01ae04140858c6916d22b1c15b808d0046314409080130952319426780eb06120632007c009000a000451b8b9d01b234740218af7023e01ac047847f0171000e0048c5b18da000c1ee8c6f07b6124424b8442800f000451b807d01062b1c5ce8119021627b2001c009093200041678367006e316c1658c6d146e003c12b84070a9e154c26f84b1000604ac00381210fb22b1c0418b9d15420f4c08c87a9020e027a001c00918da126400082cf06ce00dc00784070aa612c42a884d10596095c07e8c5b092228dc03a8315061e1f646358c650006097c73080eb16d100de0028001146e04f405c8b9d01b22bda007c001059e0b2c0028a37001e2ca417a8af701b200ae08c8b9c801f002407e8001059e0d9c0028a370182034c4f68b9d021637fc70d8ac705d601f401184ad0241000600480050002003c0158b29019a2bdc01b82c306ce0afc18b8c510dfe316c048849700122da411680fd18da124424c803d07b60f742218c6e807b101c2a8854f09a2137c736827d030d00de000802b019a15cc57b402b801200140008b9d0056126400c813700b100ae004811f000a003c0158001173a0d941b381a70de60a44086849707fe0c4409880a318d900ae004808f0dfe0d9c2b9400f801200045ce8c6901aa036c5948af71c0e13d2000c009000211c424884970316046408e811b18d607a40f6816102d237ec2218c6d052221dc01b89248003002424c8009092204f408c80fd022e047408d8b2916d231ac62280010216069c57b80d118d233f415f8c5118b608b41a983150246106428e81fd0bf10006563800100562f8a000c009158e0464594803d0236311408e8c6b022e2da409e80fd092200044db816918da2f8c616807f029a127c01381ab001e06e42598c6f182e111c02a844307e6373c18640018012046c622811d18d60464594849103be000424b8c6919fe0d3c22188771031000608c8b290236311408b8b69011a33f46288be303be0004115822d1cfa316a021c04301b2347427a8af681bb03cc3e940c781ba2512053ccf91469028605086c5014e1b62050c0c7014224e20c5c499001105ce0fb800882bb125c004412180fa1f62081c3df097203de276812081eb12440044099820605cc04c80f701ea057450340f799560ddc5b74099820203dc04c417382e6040407b8a5482e7299c07a8cb0820705545b8810302e503fe19782870135018e031807a813b03fc04e8c6082ff051c40841798f561ddc3ef81470ebd051600484911312224c1b483950486051c42f882b08e232dc1088a310a1904d65988c79069e31d2097cc75074231e2012c0250ffa1b62012c397004903767178864813b040462d408b820a04f2038c35d06c5013e21e818f051100961c986c0802b00242f38144801b331466f810914cd0026002800d002a1214004401585ae079c00a802512de013c018808a804b001424a80090019005600681e7004a00c400a4025873a0b5c0f3802500e2022e11282b513bd01c602788f8804b00341758015809e05e2006c0050ef2005404580250e4a027424d800d036e0d5a006c015013a126c0f3800d0186022c0388194813b003400a808b013a079c06180710f22006401280e30652266a04ec2ef03cd022e16b8d5903ce003416b808b01ba09c41e9408b801a00540f382d7018633ac0bf4015801a0b5c0f382610186360c660818b1a720ebc1b780b2801b0b5c0f38191001a005402782d7093604bc12f87ad0f221f840128197133a2a046b1400d83260644027808b05ae079c3d687910fc21f74728822f001a35ac6a08025026a096c04e4197809e126c097825f0602065c72b822e832f0b5c18081e7170a0a1c05589cc83270644392804f01160b5c3d687910fc2064c3ee81b71ca208bc00680251ad606560de899683271eb43f083970936097c4eb419185ae38240f3408b8322022c3f041918e4a1da43d682150a821bbc16b81e70f5a0e5c00a8cc3036e1f720c5c1e700620dc2045c04f09260014045418784be31aa0c2c0c30179013e0f382ef009e00141ce8187030a1eb40538493064e0c7c1b889ce830f0014160404f800a013a0c2c0050f21060e19f8105029602f20c0cd3b065e0c0a099c369072e3a8a07fc13301fe045451b4133826628f20bfc2e300f505e6002800882e72dec672837719b1058e5948c6901ae15cc51b415d94c20ddc53340f1977e2eec1bb8b5681171c9424a80f0801b079c16b800d07a611a404540778036007c1e68021030a31dc212405d80ee011c02e836c801b0014006414b829631920abc06302ae01dc0238467047e09941b6415780c6029204ec99b0fba02743c8415594e21b4c504414f829e2edc5e080ff1431053e0a7810f022a28720a7ca1702022ee20a6cac7185a06645f140cd965203345ce414b98d60ddc5b44149829204d424b84990271052609a8499065e125c09a4145892e0c9a09ac13507fe0b5a09ac145026a096c16b4135828a0b5c13081350651051e10b8202828b125c09a832f026a04e20a1c0c3068d04e6018832c8017002c16d8b4f01a629ba09ac13504b6126416b413589320ed467d830105ae028c24d852b11ea07e412982671c6e) (ReplayFast.packedGroup 6 0x46c19780150052005c0088007015e37e4682800d07260062014c0cb0075009e0ae800f0022062c08d811d037a04f40968031065a001c724815303ae00a40e4801307262b841ae80530fce22e2008c0f50316003c08c811d027a009c5848010804f1cdc3a58e2b0e5e1d143328e2f06ba00bc399401182ba003c0de80270232062c07a811d027a024c050832f002a004401980530d3e200444e80c501e62d1a019c1b70dd220d40638945018a00be29e80c8804f03d40078b930f9d003e0ae80f50006046c0de8027000a07243d08059005e003c39581470e7d00be02c817f1201003e02c81b7001e26ea013c18b06c500560c580690279004600880151876033c515401581ce03e45174011945a30dc0808c3e800f0d2c74881070119000e0b9800181ea062c000800700060ffc013400980a6016c329826c80070004001800507fe0042000c15d012600bc00080f300bd0006003802f06d6024c004804902ba00cc000889d1312013409b80ab050e2e6427f813c800300bc004815d000202ac02140018012024c1ca8033000e00bc1b5804902ba000c035804b002a0004071886d048604dc42381c71b4a317c08e8b98809705740254033800e00bc1b58093001201240ae86e10dd200cc055839500970a1c1308c5f04be02fc2b980fe805f015c0ae8007009600ba02bcd59009100260248093000a1ebc00281c900a604dc1b4805302ba001c1ac80050f5610bc1d48b011ab21d9421e8ba5027a04740ab80088093012400180050021014665f8cd106ee2dca027c05112c100be21e802f1381000e00183ff009e38dc1ec81651c15013e00183ff000e38dc0f083d8809b024c19380dd0001000e0018049800e009e002804b0f31000e024818b02ba013c0c58007004e000c026806700fe367c1a18cec809b0574197815d1c7601346d84027809205740c58057004d017e197800080af03cc09e8311174604540808b991422069c113405180a22232001c003000d01463898825127612fc4c0404f800a0c9c02880008093062c0494033800e012c19381ca800f02e400287990066062c0038001008f057409c4033800e009e03f8000800f00140c5801901ea05740418319000e00cc023802700fa05442628443009226dc1ef812f17490126110802d02c9011e18c812701ea057403e818b088604a40038027188e2e544538c4b164e313406a84490da900ce003815d01ea062c041802700fa010c02380330252110c62584491899011e04b812502622e52019c15d00fa062c07a804306d200cc22181348067062c013807d02ba00cc224805e808701b44b3403386321b84368844902a1001e041818b004e01f407a800704be00cc02b813318e20e945d0403381ea020c05c872900660124108804308ca020c03e820919de011c15c8174808f020c03e8cef02ba03d40328355087a2cf40de8170800f01240198319000e0ae4027804680cb33bc6e78354808f010c2318047010602e407a80650e51013e021846502ba03d40c5808300fa110c038804f18ba31cc63a83dd089201b2027c083024e03d40ae807d0316110c0218465004e013c03883a517322e945858351010901c6108808f00ae08246778354809f03d45d1805f074a0222024c04308c6062c18c807d01ea03bc3488049064a02f2024c15d0066020c18c807d01de1a44181804308c203d4027842108c60d14108818b004e02e412f804900e201e462b8c7b18ce054428f88ea80e300143ef86db00e2014c10b881680f3097c2248ba518f20e944b24049800a03d44968c7318ea11243ef403380fa00cc67c804901f20444630404980fa00cc67c8c5d022a31ca019c07d00f2314c019804880f301f403c8111050e313a020c4d3043900ee015800d014a1062014c13b002d009e03e815d01ea0014021818b0106118c013803b0886046409e811d018200a4197832d022e00c403381131d2637fc0b28289016d00a603e802901da0a1c01aceab01dd00a603e818b0086118c07a811d018204f4041811902ba110c01d8465004e00a423080b9086601046ca803501ea313409a84188083020c34880ef008203a40b485c28183045c023403b81ea020c02184650052045c105402980520882013c18b00fa020c0ae81bd000a03d405c84430086119409e81770236045c105817102ca05042318561009a03f40138153068e1e62013c02700761a34614402780761a345f08c4b189a009c56140b9808611841e9406d828a1b82020c221008100ae036802b01ce0444520406d9486321c0848c92805729140878c88802f007c00b802a80830104393841900da3012006c00d017229740888a6a8173039c0878cca814b0e4404940a3810e0d142358eb0813f0a242ba83330689027666f80d51691002628b800881371e0c004408f83f60022046c1ef0011020e703800880ff334c004407d99fe002203ac47d001101ae238800880ab11bc004404b86ce0022021c483001100f62408008806f24fc1c98930805706fc0ec4023837e012a009c18b0031003e02c82170ead000600280010391001e0048cff0865000e07080088003000451b8003000e34ec04e4007800e2e74001800f000227b40b180130762045c0a580a48027001c5ce8003001e00044f6816306d604f408e8182801f00ac003c003000a000451b80df01b2)) (q (ReplayFast.packedGroup 5 0x5407a80c304be11ac0018b930066088435180070e52131400c40178316011c00640158316007c006803102ba0cb4077400d83160574006832f002900360068001003e029c2b982a8802b003400f8034801b000c00f8ec9002a001407a818b0066005c1ff807f005e00ec0a78073004a02b40f88dd7003a195419280f50316007c00680c9004e00da012c03b00e603d40c5815d003e0394015800d007200946eb8142805700ec0398005000603d40c5801f0252097c01580c3028619f40be8dd700c500ee00f80331a0a028a01cc0f50316007c0c2802519ca337c0678a66805f01fc0178d0500fe062c00f801707fe0054019814f0d7e08f432a402f8316057400f8181010d005e00f818b02ba0cbc07640158316057400f8007065e0054076401197f2324c64d8be9186632241f081a9089e03da007c00f02ba097412580070022062c00b80f50885005e0a1813d00620574196811b0232008c08e80f5000e000c2198001016d004612580070511003e12580070512092c08c825d000e003c00080f50006045c0178011015200e40c580210236005c05b815d088500e60c5825e800305ac000403380ea0002014c16d0001007e01e8000801f003c018824b1726363c0ae818b0659003e01c80050052003c1308573000e00bc076833d0646007a017c11d016500a60828e04801f001c2b9800f01d9009e0c580a5001900460c5813c801f003c2b9834105f6052408e8117002201ea007c573000a0d046eb817d020a01ec007833d003f0524008c06f02aa0424028400f8ae603b4003c001007a01540c5813d000e057407a80110b8a003c1a3808d0666018403388230492057c72f400f8022062c09e8007021602bc0548027001e3724010400f804e004402a818b027a02a4057808b023a001c1ff80050006007c0ad800f03ae0dec7224027831604f4008810b01ea1714003815d0882000402a813f07f100461ff82f2801f003c02a818b027a000c00380ef04fe351c11c801501320172007c00100aa062c09e80f50236001c0ae832f065a00c403381170226001474981a51c86059c00782590996373c3fd884b07e9003e6ff818b00aa02ec01186bb0f95001e0008173001e062c09e8007016202bc08d811d0052004400b81d7047a00ba008c027001e062c09e80070162004407a811b023a00a434680130726271a013c00f031604f400380b1023a009c014400781ea062c007811b023a00a409e834b000e00fc046803104c60a0401181a70ae200ea014c143011602ca013c0f500aa062c0ae800f0236047409e8027065e0054014821d03aa00be02a800f02ba062c09e80f5023a) (q (ReplayFast.packedGroup 4 0x4001875700021e4c00381470025001e07a87a10003062c0028019000603d40048221002e003400f8007001e3b24002815d001603ec02280010052014c09b8bb1171605e2000c04506ba00a400082b90021002e07a8003001a00245c98728801300240008029001a001c125825d003e00cc00a8dbf02f6073c505802103ae33cc2368091041e106c0054015801a001c00482b9000200a4125825d000a03d40c5803302ba007c00a801b068e119c1fe843d0082002e00b800d003e001c0078b93000603d40c5815d0015006e0c580330e0e008405a8633033e087200ac00d000e002415c8029002e0974018801f0036282c0eb808103120692004c017001a001c125825d003e003c0018ec901ea062c019815d059e0054094809f003a0d1c0e78dc508da07fc1f480a901220f1405988410011002e027865505d9002600280fb02b2278c0058025089203c4011865f072e0022012c16f02060c4a011c09d01e1007600f8017001a0b3c07a809f000e092c12e803102ba119c19a80c3004201dc016844101350056006800704960974002818b02ba007c0118e671c0a282c74a802d0d71001e00f800d0062062c0ae8007065a3922003c01f068a0ccc19a8005001a062c04a8021002e0b44000800702f60102003c01f000a003400b83450316) (ReplayFast.packedGroup 0 0x400180050cd5000e002800100b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19179 : (runProg 6 (evenMask 217) (s19179,get4 s19179 0) p19179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h79 h82 h84 h96 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s19179 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5442 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z6762 u116 116),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2665,Z7612,Z2665,Z2665⟩,Z4471⟩,⟨⟨(R u7 Z338 7),(R (R Z5632 u50 50) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6912,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u128 Z3116 128),Z7772,(R u128 Z3116 128),(R u128 Z3116 128)⟩,(R Z4801 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5758 u42 42) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1963,Z7163,Z1963,Z1963⟩,Z3589,(R Z5000 u60 60)⟩,⟨⟨Z1056,(R Z5861 u50 50),Z1056,Z1056⟩,⟨(R (R Z2321 u41 41) u61 61),Z7396,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3885,(R Z5356 u26 26)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5493,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6794 u82 82),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7658 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4607 u107 107)⟩,⟨⟨Z440,(R Z5653 u42 42),Z440,Z440⟩,⟨Z1829,(R (R Z6957 u82 82) u116 116),Z1829,Z1829⟩,⟨Z3326,Z7795,Z3326,Z3326⟩,(R Z4838 u76 76)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5785 u42 42),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z2047,Z7229,Z2047,Z2047⟩,Z3649,(R Z5201 u26 26)⟩,⟨⟨(R (R Z1125 u82 82) u118 118),(R u58 Z6173 58),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2461,(R Z7450 u28 28),Z2461,Z2461⟩,Z4103,(R (R Z5381 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5515 u50 50) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1704 65),Z6849,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7730 u116 116),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,Z4695⟩,⟨⟨Z493,(R Z5685 u60 60),Z493,Z493⟩,⟨Z1857,(R Z6990 u116 116),Z1857,Z1857⟩,⟨Z3386,Z7822,Z3386,Z3386⟩,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5810 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2171,(R Z7276 u116 116),Z2171,Z2171⟩,Z3759,(R (R Z5271 u42 42) u50 50)⟩,⟨⟨(R u121 Z1268 121),(R u58 (R Z6565 u28 28) 58),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2541 121),(R Z7481 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4283 u26 26),(R Z5399 u26 26)⟩⟩,⟨⟨⟨Z290,Z5580,Z290,Z290⟩,⟨Z1755,Z6869,Z1755,Z1755⟩,⟨(R u121 Z2955 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4774 u42 42) u76 76)⟩,⟨⟨(R Z569 u28 28),(R Z5710 u42 42),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1919 u69 69) u103 103),Z7031,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3471,(R Z7844 u116 116),Z3471,Z3471⟩,(R Z4895 u76 76)⟩,⟨⟨(R u84 Z952 84),(R Z5840 u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2260,(R Z7341 u116 116),Z2260,Z2260⟩,Z3823,(R (R Z5325 u26 26) u60 60)⟩,⟨⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6720,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2623,(R (R Z7522 u28 28) u82 82),Z2623,Z2623⟩,(R Z4387 u107 107),(R (R Z5417 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5462 u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6777 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2691 u20 20) u60 60),Z7627,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,Z4527⟩,⟨⟨Z387,(R (R Z5636 u60 60) u96 96),Z387,Z387⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6921,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z7778,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,(R (R Z4813 u76 76) u96 96)⟩,⟨⟨Z683,(R Z5763 u42 42),Z683,Z683⟩,⟨(R (R Z1976 u110 110) u118 118),Z7191,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3596,Z5037⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5867,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7431,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R (R Z3999 u76 76) u96 96),(R Z5362 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5498 u50 50),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6825,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z7688 u28 28),Z2825,Z2825⟩,Z4631⟩,⟨⟨Z473,(R Z5664 u42 42),Z473,Z473⟩,⟨Z1833,Z6968,Z1833,Z1833⟩,⟨Z3351,(R Z7801 u116 116),Z3351,Z3351⟩,(R (R Z4843 u50 50) u76 76)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5790 u50 50) u107 107),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7252 u28 28),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3677,(R Z5209 u96 96)⟩,⟨⟨(R u7 Z1135 7),(R u58 Z6269 58),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7455,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z4191 u26 26),(R (R Z5386 u26 26) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5529,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1739,(R Z6854 u116 116),Z1739,Z1739⟩,⟨Z2884,(R Z7738 u28 28),Z2884,Z2884⟩,Z4711⟩,⟨⟨(R Z515 u15 15),(R (R Z5696 u50 50) u60 60),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1866,(R Z6997 u28 28),Z1866,Z1866⟩,⟨Z3422,Z7826,Z3422,Z3422⟩,(R (R Z4877 u50 50) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5817 u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7284,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3784,(R Z5292 u50 50)⟩,⟨⟨(R u121 Z1276 121),(R (R u58 Z6593 58) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2548 121),Z7485,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4303 u26 26),(R (R Z5404 u26 26) u50 50)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5596 u60 60) u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1759,(R Z6876 u116 116),Z1759,Z1759⟩,⟨(R u121 Z2962 121),(R Z7759 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4788 u26 26) u76 76)⟩,⟨⟨(R Z620 u15 15),Z5725,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7043 u28 28),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z3500,Z7850,Z3500,Z3500⟩,(R Z4902 u76 76)⟩,⟨⟨(R u84 Z1002 84),Z5846,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2289 u107 107),(R Z7357 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3829,(R (R Z5338 u26 26) u60 60)⟩,⟨⟨Z1388,Z6731,Z1388,Z1388⟩,⟨Z2651,(R Z7535 u82 82),Z2651,Z2651⟩,Z4407,Z5424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5470 u42 42),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1553,(R Z6783 u28 28),Z1553,Z1553⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z7639,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,Z4543⟩,⟨⟨(R u65 Z418 65),(R (R Z5642 u50 50) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1821,Z6927,Z1821,Z1821⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7783,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5773 u42 42),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u7 Z1992 7),(R Z7200 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3617,Z5041⟩,⟨⟨Z1076,(R Z5872 u60 60),Z1076,Z1076⟩,⟨Z2402,(R Z7442 u116 116),Z2402,Z2402⟩,(R Z4047 u76 76),(R (R Z5371 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5504 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z1689 65),(R Z6839 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2832,Z7699,Z2832,Z2832⟩,(R Z4651 u50 50)⟩,⟨⟨Z485,(R Z5669 u42 42),Z485,Z485⟩,⟨Z1837,Z6973,Z1837,Z1837⟩,⟨Z3359,Z7809,Z3359,Z3359⟩,(R Z4852 u76 76)⟩,⟨⟨Z771,(R (R Z5796 u50 50) u107 107),Z771,Z771⟩,⟨(R u121 Z2115 121),(R Z7256 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3733,(R Z5222 u96 96)⟩,⟨⟨(R u7 Z1146 7),(R u58 Z6325 58),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2487,(R Z7459 u116 116),Z2487,Z2487⟩,(R Z4219 u107 107),(R Z5390 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5549 u42 42) u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1744,Z6858,Z1744,Z1744⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7743 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4739 u76 76)⟩,⟨⟨Z550,Z5701,Z550,Z550⟩,⟨(R Z1870 u116 116),Z7005,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3443,(R Z7830 u116 116),Z3443,Z3443⟩,(R Z4884 u76 76)⟩,⟨⟨(R (R (R Z890 u20 20) u26 26) u50 50),(R Z5824 u50 50),(R (R (R Z890 u20 20) u26 26) u50 50),(R (R (R Z890 u20 20) u26 26) u50 50)⟩,⟨Z2198,(R Z7292 u116 116),Z2198,Z2198⟩,Z3794,(R Z5305 u60 60)⟩,⟨⟨Z1282,(R u58 Z6677 58),Z1282,Z1282⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7492 u82 82),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4319 u96 96),(R Z5408 u26 26)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5609 u42 42) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1763,(R Z6881 u116 116),Z1763,Z1763⟩,⟨(R u121 Z3048 121),(R Z7763 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4793 u26 26) u50 50) u76 76)⟩,⟨⟨(R u79 Z629 79),(R (R Z5741 u50 50) u60 60),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1931,Z7078,Z1931,Z1931⟩,Z3527,(R Z4964 u60 60)⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R Z5853 u50 50),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7375 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3866,(R (R Z5344 u26 26) u96 96)⟩,⟨⟨Z1392,Z6744,Z1392,Z1392⟩,⟨Z2657,(R (R Z7566 u82 82) u116 116),Z2657,Z2657⟩,(R (R Z4435 u96 96) u107 107),(R Z5431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5480 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1566,Z6788,Z1566,Z1566⟩,⟨Z2757,(R Z7649 u28 28),Z2757,Z2757⟩,(R Z4591 u107 107)⟩,⟨⟨(R u65 Z428 65),(R (R Z5648 u60 60) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1825,(R Z6936 u28 28),Z1825,Z1825⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7791,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩,(R (R Z4834 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5780 u42 42),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z2030,(R (R Z7205 u28 28) u82 82),Z2030,Z2030⟩,Z3641,(R Z5052 u60 60)⟩,⟨⟨Z1088,(R u58 Z6077 58),Z1088,Z1088⟩,⟨(R u79 Z2443 79),(R Z7446 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z4079,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5509 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z1698 65),(R Z6844 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2848,Z7724,Z2848,Z2848⟩,Z4671⟩,⟨⟨(R Z489 u76 76),(R Z5673 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1848,(R Z6980 u116 116),Z1848,Z1848⟩,⟨Z3376,Z7818,Z3376,Z3376⟩,(R (R Z4860 u42 42) u76 76)⟩,⟨⟨(R Z780 u15 15),(R Z5801 u107 107),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u121 Z2128 121),Z7262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3739,(R Z5256 u60 60)⟩,⟨⟨(R Z1205 u20 20),(R u58 Z6457 58),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u128 Z2499 128),(R Z7472 u116 116),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z4251,(R (R Z5395 u26 26) u60 60)⟩⟩,⟨⟨⟨Z267,Z5571,Z267,Z267⟩,⟨Z1751,Z6864,Z1751,Z1751⟩,⟨(R u128 Z2913 128),(R Z7747 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4747 u76 76)⟩,⟨⟨Z557,(R Z5705 u60 60),Z557,Z557⟩,⟨Z1902,Z7019,Z1902,Z1902⟩,⟨Z3455,(R Z7835 u116 116),Z3455,Z3455⟩,(R Z4888 u76 76)⟩,⟨⟨(R Z941 u20 20),Z5831,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2242,Z7332,Z2242,Z2242⟩,Z3805,(R Z5319 u26 26)⟩,⟨⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R u58 Z6705 58),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R Z7512 u28 28) u82 82),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,Z4359,(R (R Z5413 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R (R Z5623 u60 60) u96 96) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1787,Z6906,Z1787,Z1787⟩,⟨(R Z3069 u107 107),(R Z7767 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R (R Z4797 u26 26) u60 60) u76 76)⟩,⟨⟨(R u79 Z641 79),(R Z5752 u60 60),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7133 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3546,(R Z4987 u96 96)⟩,⟨⟨Z1023,(R Z5857 u50 50),Z1023,Z1023⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z7389,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3881,(R (R (R Z5350 u26 26) u60 60) u96 96)⟩,⟨⟨(R u84 Z1435 84),Z6753,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2661 u116 116),Z7601,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4451 u96 96),(R (R Z5437 u50 50) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5452 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6763,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2672,Z7614,Z2672,Z2672⟩,Z4495⟩,⟨⟨(R u7 Z339 7),(R Z5633 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6916,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7773,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z4806 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5759 u42 42) u60 60) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7167,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3591,(R (R Z5019 u42 42) u60 60)⟩,⟨⟨Z1058,(R (R Z5862 u50 50) u60 60),Z1058,Z1058⟩,⟨Z2332,(R Z7407 u82 82),Z2332,Z2332⟩,Z3886,(R Z5359 u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5495 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1614,(R Z6795 u82 82),Z1614,Z1614⟩,⟨(R (R Z2767 u118 118) u125 125),Z7663,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4611 u107 107)⟩,⟨⟨(R Z462 u42 42),(R Z5657 u50 50),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1830,Z6959,Z1830,Z1830⟩,⟨Z3333,(R Z7796 u116 116),Z3333,Z3333⟩,(R (R Z4839 u42 42) u76 76)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5786 u42 42) u60 60),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z2067,Z7239,Z2067,Z2067⟩,Z3661,(R (R Z5202 u26 26) u50 50)⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R u58 Z6209 58),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2463,(R (R Z7451 u28 28) u116 116),Z2463,Z2463⟩,Z4107,(R (R Z5382 u26 26) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5516 u96 96),Z141,Z141⟩,⟨Z1706,Z6851,Z1706,Z1706⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7735 u28 28),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z4699⟩,⟨⟨Z497,Z5686,Z497,Z497⟩,⟨Z1859,(R Z6992 u28 28),Z1859,Z1859⟩,⟨Z3388,Z7823,Z3388,Z3388⟩,(R (R (R Z4874 u60 60) u76 76) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R Z5814 u60 60) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2177,Z7277,Z2177,Z2177⟩,Z3762,(R Z5274 u42 42)⟩,⟨⟨(R u121 Z1270 121),(R u58 Z6577 58),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2542 121),Z7482,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4295 u26 26),(R Z5400 u26 26)⟩⟩,⟨⟨⟨Z291,(R Z5584 u60 60),Z291,Z291⟩,⟨Z1756,(R Z6872 u116 116),Z1756,Z1756⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R Z570 u28 28),(R Z5716 u42 42),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7035,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z3488,Z7845,Z3488,Z3488⟩,(R (R Z4896 u60 60) u76 76)⟩,⟨⟨Z958,(R (R Z5841 u50 50) u60 60),Z958,Z958⟩,⟨Z2279,Z7348,Z2279,Z2279⟩,Z3825,(R Z5328 u26 26)⟩,⟨⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6723,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2632,(R (R Z7526 u28 28) u82 82),Z2632,Z2632⟩,Z4391,Z5419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5464 u42 42) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6779 u82 82),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),(R Z7630 u116 116),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩,(R Z4531 u50 50)⟩,⟨⟨(R u1 Z389 1),(R Z5637 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1818,(R Z6922 u28 28),Z1818,Z1818⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7779,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,(R (R Z4824 u60 60) u76 76)⟩,⟨⟨Z689,(R Z5764 u42 42),Z689,Z689⟩,⟨(R u7 Z1984 7),(R Z7192 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3613,Z5038⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5868 u60 60),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7435,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z4023 u76 76),(R (R Z5363 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1659,Z6834,Z1659,Z1659⟩,⟨Z2826,(R Z7691 u28 28),Z2826,Z2826⟩,Z4635⟩,⟨⟨Z476,(R Z5665 u42 42),Z476,Z476⟩,⟨Z1834,(R Z6969 u116 116),Z1834,Z1834⟩,⟨Z3352,Z7803,Z3352,Z3352⟩,(R Z4846 u76 76)⟩,⟨⟨(R u79 Z754 79),(R Z5791 u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z7253 u28 28),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z3679,(R Z5212 u42 42)⟩,⟨⟨(R u7 Z1137 7),(R u58 Z6273 58),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7456,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z4199,(R (R Z5387 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5531,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1740,Z6855,Z1740,Z1740⟩,⟨Z2885,(R (R Z7739 u28 28) u116 116),Z2885,Z2885⟩,Z4719⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5698,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R Z1867 u116 116),(R Z6998 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3427,Z7827,Z3427,Z3427⟩,(R (R Z4881 u60 60) u76 76)⟩,⟨⟨(R Z859 u82 82),Z5818,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7287,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3787,Z5297⟩,⟨⟨(R u121 Z1277 121),(R u58 Z6597 58),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2550 121),(R Z7486 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4307 u26 26) u60 60),(R (R Z5405 u26 26) u50 50)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5597 u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1760,Z6878,Z1760,Z1760⟩,⟨(R u121 Z2963 121),(R Z7760 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4789 u26 26) u42 42) u76 76)⟩,⟨⟨(R Z621 u15 15),Z5734,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1924,Z7049,Z1924,Z1924⟩,⟨Z3505,(R Z7852 u116 116),Z3505,Z3505⟩,(R (R Z4903 u60 60) u76 76)⟩,⟨⟨(R u84 Z1004 84),(R Z5850 u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7364,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3830,(R (R Z5340 u26 26) u96 96)⟩,⟨⟨Z1389,Z6733,Z1389,Z1389⟩,⟨Z2652,(R Z7536 u82 82),Z2652,Z2652⟩,Z4411,(R Z5425 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5471 u42 42) u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1554,Z6784,Z1554,Z1554⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7641 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4551⟩,⟨⟨(R u65 Z421 65),(R Z5644 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1822,Z6929,Z1822,Z1822⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7787,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩,(R (R Z4831 u76 76) u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5775 u42 42) u50 50),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u7 Z1993 7),Z7201,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3618,(R Z5044 u50 50)⟩,⟨⟨Z1077,(R u58 Z6037 58),Z1077,Z1077⟩,⟨Z2404,Z7443,Z2404,Z2404⟩,(R Z4059 u26 26),(R (R (R Z5373 u26 26) u42 42) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5506 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z1692 65),(R Z6840 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2833,Z7701,Z2833,Z2833⟩,Z4655⟩,⟨⟨Z486,(R (R Z5670 u42 42) u60 60),Z486,Z486⟩,⟨Z1838,Z6975,Z1838,Z1838⟩,⟨Z3372,(R Z7810 u116 116),Z3372,Z3372⟩,(R Z4856 u76 76)⟩,⟨⟨Z774,(R Z5797 u107 107),Z774,Z774⟩,⟨(R u121 Z2117 121),Z7258,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3735,Z5234⟩,⟨⟨(R u7 Z1148 7),(R u58 Z6333 58),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2489,Z7461,Z2489,Z2489⟩,Z4223,(R (R Z5391 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5550 u42 42),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1746,Z6859,Z1746,Z1746⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7744 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z551,Z5702,Z551,Z551⟩,⟨Z1871,Z7006,Z1871,Z1871⟩,⟨Z3446,Z7831,Z3446,Z3446⟩,(R Z4885 u76 76)⟩,⟨⟨Z917,(R Z5825 u50 50),Z917,Z917⟩,⟨Z2207,Z7295,Z2207,Z2207⟩,Z3800,(R Z5310 u60 60)⟩,⟨⟨Z1317,(R u58 Z6685 58),Z1317,Z1317⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R Z7502 u28 28) u82 82),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,Z4327,(R Z5409 u26 26)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R (R Z5615 u42 42) u60 60) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1764,(R Z6883 u116 116),Z1764,Z1764⟩,⟨(R u121 Z3055 121),(R (R Z7764 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4794 u26 26) u76 76)⟩,⟨⟨Z631,Z5744,Z631,Z631⟩,⟨Z1937,(R Z7080 u116 116),Z1937,Z1937⟩,Z3528,(R (R Z4982 u96 96) u107 107)⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R Z5854 u50 50),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R Z2294 u76 76),(R Z7381 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3868,(R (R Z5345 u26 26) u96 96)⟩,⟨⟨(R u84 Z1422 84),(R Z6746 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2658,(R Z7593 u28 28),Z2658,Z2658⟩,(R Z4439 u96 96),(R (R Z5433 u42 42) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5488 u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z1591 79),Z6789,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2758,(R Z7651 u28 28),Z2758,Z2758⟩,(R Z4595 u107 107)⟩,⟨⟨(R u65 Z430 65),(R (R Z5650 u60 60) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1826,(R (R Z6949 u28 28) u82 82),Z1826,Z1826⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7792 u116 116),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩,(R (R Z4835 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5781 u42 42) u60 60),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z2041,(R Z7211 u82 82),Z2041,Z2041⟩,Z3642,(R Z5056 u60 60)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R u58 Z6081 58),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z7447 u28 28),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,(R Z4087 u107 107),(R (R Z5378 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5511 u42 42) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1700 65),(R Z6845 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2852,(R Z7725 u116 116),Z2852,Z2852⟩,(R Z4675 u50 50)⟩,⟨⟨(R Z490 u76 76),(R (R Z5678 u60 60) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1849,(R Z6982 u28 28),Z1849,Z1849⟩,⟨Z3378,Z7819,Z3378,Z3378⟩,(R (R Z4861 u42 42) u76 76)⟩,⟨⟨(R u79 Z788 79),(R (R Z5804 u50 50) u107 107),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2131 u107 107),(R Z7263 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3741,(R Z5262 u50 50)⟩,⟨⟨(R u84 Z1221 84),(R u58 Z6497 58),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u128 Z2500 128),Z7474,(R u128 Z2500 128),(R u128 Z2500 128)⟩,(R Z4255 u26 26),(R Z5396 u26 26)⟩⟩,⟨⟨⟨Z268,(R (R Z5575 u50 50) u60 60),Z268,Z268⟩,⟨Z1752,Z6865,Z1752,Z1752⟩,⟨Z2914,(R Z7749 u28 28),Z2914,Z2914⟩,(R Z4748 u76 76)⟩,⟨⟨Z559,Z5706,Z559,Z559⟩,⟨Z1903,(R Z7020 u116 116),Z1903,Z1903⟩,⟨Z3456,Z7837,Z3456,Z3456⟩,(R (R Z4891 u50 50) u76 76)⟩,⟨⟨(R Z942 u20 20),Z5836,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2247,Z7334,Z2247,Z2247⟩,Z3806,(R Z5320 u26 26)⟩,⟨⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R u58 Z6709 58) u116 116),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2613,(R Z7513 u82 82),Z2613,Z2613⟩,Z4367,(R Z5414 u26 26)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5624 u96 96) u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1788,Z6908,Z1788,Z1788⟩,⟨(R u128 Z3103 128),(R (R Z7768 u28 28) u116 116),(R u128 Z3103 128),(R u128 Z3103 128)⟩,(R (R Z4798 u26 26) u76 76)⟩,⟨⟨Z644,(R (R Z5753 u42 42) u107 107),Z644,Z644⟩,⟨Z1951,(R Z7134 u28 28),Z1951,Z1951⟩,Z3572,(R Z4988 u96 96)⟩,⟨⟨Z1032,(R (R Z5858 u50 50) u60 60),Z1032,Z1032⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z7390 u116 116),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3882,(R Z5352 u26 26)⟩,⟨⟨(R (R Z1443 u76 76) u96 96),(R Z6754 u28 28),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2662 u116 116),Z7602,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4455 u96 96),(R Z5438 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5453,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6771,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2689 u20 20) u50 50),Z7615,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,(R Z4519 u107 107)⟩,⟨⟨(R u7 Z341 7),(R Z5634 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6919,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z3211,(R Z7774 u116 116),Z3211,Z3211⟩,(R (R Z4811 u60 60) u76 76)⟩,⟨⟨Z679,(R (R Z5760 u42 42) u107 107),Z679,Z679⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7188 u82 82),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3594,(R Z5022 u107 107)⟩,⟨⟨Z1067,(R Z5864 u60 60),Z1067,Z1067⟩,⟨Z2336,Z7419,Z2336,Z2336⟩,(R Z3983 u76 76),(R Z5360 u26 26)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5496 u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6802 u82 82),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7669,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4619 u107 107)⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z5661 u60 60),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1831,Z6964,Z1831,Z1831⟩,⟨Z3335,Z7798,Z3335,Z3335⟩,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5787 u42 42),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z2068,Z7244,Z2068,Z2068⟩,Z3671,(R (R Z5206 u26 26) u60 60)⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R u58 Z6217 58),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2472,(R Z7452 u28 28),Z2472,Z2472⟩,Z4111,(R (R Z5383 u26 26) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5519 u60 60) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1712,Z6852,Z1712,Z1712⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7736 u28 28),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R Z4703 u60 60)⟩,⟨⟨Z503,(R Z5691 u60 60),Z503,Z503⟩,⟨Z1862,(R Z6995 u28 28),Z1862,Z1862⟩,⟨Z3413,Z7824,Z3413,Z3413⟩,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z5815 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7278,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3763,(R Z5284 u107 107)⟩,⟨⟨(R u121 Z1271 121),(R u58 Z6585 58),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2544 121),Z7483,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4297 u26 26),(R (R Z5401 u26 26) u60 60)⟩⟩,⟨⟨⟨Z292,Z5585,Z292,Z292⟩,⟨Z1757,Z6874,Z1757,Z1757⟩,⟨(R u121 Z2957 121),(R Z7754 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4783 u76 76)⟩,⟨⟨Z599,(R Z5718 u107 107),Z599,Z599⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7036 u116 116),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z3491,(R Z7846 u116 116),Z3491,Z3491⟩,(R (R Z4899 u60 60) u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5842 u50 50),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2280,Z7350,Z2280,Z2280⟩,Z3826,(R (R Z5331 u26 26) u107 107)⟩,⟨⟨Z1368,Z6725,Z1368,Z1368⟩,⟨(R (R Z2634 u49 49) u59 59),(R (R Z7527 u28 28) u82 82),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,(R Z4399 u50 50),(R Z5421 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5465 u42 42),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6780,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2719,Z7631,Z2719,Z2719⟩,Z4535⟩,⟨⟨(R u1 Z398 1),(R (R Z5640 u50 50) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1819,Z6923,Z1819,Z1819⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z7780 u116 116),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,(R Z4825 u76 76)⟩,⟨⟨(R Z700 u110 110),(R Z5767 u42 42),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u7 Z1986 7),Z7193,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3614,Z5039⟩,⟨⟨(R Z1074 u69 69),(R Z5869 u60 60),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7439,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4031 u76 76),(R Z5366 u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5501 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z1663 1),Z6835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2827,(R Z7692 u28 28),Z2827,Z2827⟩,Z4639⟩,⟨⟨Z483,(R (R Z5666 u42 42) u50 50),Z483,Z483⟩,⟨Z1835,Z6970,Z1835,Z1835⟩,⟨Z3353,(R Z7806 u116 116),Z3353,Z3353⟩,(R (R Z4847 u60 60) u76 76)⟩,⟨⟨Z758,(R Z5793 u107 107),Z758,Z758⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7254 u28 28),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3719,(R Z5220 u60 60)⟩,⟨⟨(R u7 Z1139 7),(R u58 Z6289 58),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7457,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z4203 u96 96),(R (R (R Z5388 u26 26) u60 60) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5539,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1741,Z6856,Z1741,Z1741⟩,⟨Z2888,(R Z7740 u28 28),Z2888,Z2888⟩,Z4727⟩,⟨⟨Z547,Z5699,Z547,Z547⟩,⟨(R Z1868 u116 116),Z7002,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3434,(R Z7828 u116 116),Z3434,Z3434⟩,(R Z4882 u76 76)⟩,⟨⟨(R (R (R Z886 u20 20) u26 26) u50 50),Z5820,(R (R (R Z886 u20 20) u26 26) u50 50),(R (R (R Z886 u20 20) u26 26) u50 50)⟩,⟨Z2194,(R Z7288 u116 116),Z2194,Z2194⟩,Z3789,(R (R Z5301 u50 50) u60 60)⟩,⟨⟨(R u121 Z1279 121),(R u58 Z6641 58),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2551 121),(R Z7488 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4311 u26 26),(R (R (R Z5406 u26 26) u50 50) u60 60)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5605 u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1761,(R Z6879 u116 116),Z1761,Z1761⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7761 u28 28) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R (R Z4790 u26 26) u76 76) u107 107)⟩,⟨⟨(R u79 Z626 79),(R Z5736 u60 60),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1925,(R Z7051 u116 116),Z1925,Z1925⟩,Z3506,(R Z4945 u26 26)⟩,⟨⟨(R u84 Z1013 84),Z5851,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7365,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3854,(R (R (R Z5342 u26 26) u42 42) u96 96)⟩,⟨⟨Z1390,(R Z6738 u28 28),Z1390,Z1390⟩,⟨Z2655,(R (R Z7537 u82 82) u116 116),Z2655,Z2655⟩,Z4419,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5472 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1557,Z6785,Z1557,Z1557⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z7646 u28 28),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,(R (R Z4567 u42 42) u50 50)⟩,⟨⟨(R u65 Z422 65),(R (R Z5645 u60 60) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1823,(R Z6930 u116 116),Z1823,Z1823⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7788,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩,(R (R (R Z4832 u50 50) u76 76) u96 96)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5777 u42 42) u50 50) u60 60),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u7 Z1995 7),(R Z7203 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3619,(R (R Z5045 u50 50) u60 60)⟩,⟨⟨Z1079,(R u58 Z6041 58),Z1079,Z1079⟩,⟨Z2407,(R Z7444 u28 28),Z2407,Z2407⟩,Z4067,(R (R Z5374 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5507,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z1694 65),(R Z6841 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2834,(R Z7703 u116 116),Z2834,Z2834⟩,Z4659⟩,⟨⟨(R Z487 u76 76),(R Z5671 u42 42),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1845,Z6978,Z1845,Z1845⟩,⟨Z3373,(R Z7813 u116 116),Z3373,Z3373⟩,(R (R Z4857 u60 60) u76 76)⟩,⟨⟨Z776,(R Z5799 u107 107),Z776,Z776⟩,⟨(R u121 Z2119 121),Z7260,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3737,(R (R Z5245 u60 60) u96 96)⟩,⟨⟨Z1182,(R (R u58 Z6341 58) u116 116),Z1182,Z1182⟩,⟨(R u128 Z2497 128),Z7463,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z4227,(R Z5392 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5558 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1749,Z6860,Z1749,Z1749⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7745 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4745 u50 50) u76 76)⟩,⟨⟨Z553,(R Z5703 u60 60),Z553,Z553⟩,⟨Z1879,(R Z7007 u116 116),Z1879,Z1879⟩,⟨Z3447,Z7833,Z3447,Z3447⟩,(R Z4886 u76 76)⟩,⟨⟨(R Z938 u20 20),(R (R Z5826 u50 50) u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2210 u41 41) u59 59),Z7301,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3801,(R Z5315 u26 26)⟩,⟨⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R u58 Z6689 58),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R Z7508 u82 82),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z4343,(R (R Z5410 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5616 u42 42) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1765,(R Z6903 u82 82),Z1765,Z1765⟩,⟨(R u121 Z3057 121),(R Z7765 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4795 u26 26) u76 76)⟩,⟨⟨Z632,(R Z5750 u60 60),Z632,Z632⟩,⟨(R Z1946 u46 46),Z7109,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3531,(R (R Z4985 u50 50) u96 96)⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5855 u50 50) u60 60),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z2295,Z7383,Z2295,Z2295⟩,Z3875,(R (R (R Z5346 u26 26) u50 50) u96 96)⟩,⟨⟨Z1424,Z6749,Z1424,Z1424⟩,⟨Z2659,(R Z7596 u28 28),Z2659,Z2659⟩,(R Z4443 u96 96),(R (R Z5434 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1592,(R Z6791 u116 116),Z1592,Z1592⟩,⟨Z2761,Z7653,Z2761,Z2761⟩,(R (R Z4599 u50 50) u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z5651 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1827,(R Z6950 u82 82),Z1827,Z1827⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7793,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩,(R (R (R Z4836 u60 60) u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5782 u42 42),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z2042,Z7220,Z2042,Z2042⟩,Z3644,(R Z5197 u26 26)⟩,⟨⟨Z1105,(R u58 Z6089 58),Z1105,Z1105⟩,⟨Z2454,(R Z7448 u28 28),Z2454,Z2454⟩,Z4095,(R (R Z5379 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5512 u96 96) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1701 65),(R (R Z6846 u28 28) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2872 u103 103),Z7727,(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R Z4683 u50 50)⟩,⟨⟨Z491,(R Z5679 u107 107),Z491,Z491⟩,⟨Z1851,Z6983,Z1851,Z1851⟩,⟨Z3382,Z7820,Z3382,Z3382⟩,(R (R (R Z4866 u42 42) u60 60) u76 76)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z5805 u50 50) u60 60) u107 107),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z2164,Z7266,Z2164,Z2164⟩,Z3756,(R Z5266 u60 60)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R u58 (R Z6549 u28 28) 58),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u121 Z2535 121),Z7479,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4263 u26 26) u96 96),(R (R Z5397 u26 26) u50 50)⟩⟩,⟨⟨⟨Z269,(R Z5576 u50 50),Z269,Z269⟩,⟨Z1753,Z6866,Z1753,Z1753⟩,⟨(R u128 Z2924 128),(R Z7750 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R (R Z4749 u60 60) u76 76)⟩,⟨⟨Z561,(R Z5707 u60 60),Z561,Z561⟩,⟨Z1905,Z7021,Z1905,Z1905⟩,⟨Z3458,(R Z7838 u116 116),Z3458,Z3458⟩,(R (R (R Z4892 u50 50) u60 60) u76 76)⟩,⟨⟨(R u84 Z945 84),(R Z5837 u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2249,Z7338,Z2249,Z2249⟩,Z3808,(R (R Z5321 u26 26) u50 50)⟩,⟨⟨Z1341,(R Z6717 u82 82),Z1341,Z1341⟩,⟨Z2619,(R Z7518 u82 82),Z2619,Z2619⟩,(R Z4371 u96 96),(R (R Z5415 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5626 u50 50) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1791,Z6909,Z1791,Z1791⟩,⟨(R u128 Z3104 128),Z7769,(R u128 Z3104 128),(R u128 Z3104 128)⟩,(R Z4799 u76 76)⟩,⟨⟨Z652,(R (R Z5754 u42 42) u107 107),Z652,Z652⟩,⟨Z1954,Z7138,Z1954,Z1954⟩,Z3574,(R (R Z4989 u60 60) u96 96)⟩,⟨⟨Z1044,(R Z5859 u50 50),Z1044,Z1044⟩,⟨(R (R Z2319 u46 46) u61 61),Z7391,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3883,(R (R Z5353 u26 26) u42 42)⟩,⟨⟨Z1447,Z6755,Z1447,Z1447⟩,⟨(R Z2663 u116 116),(R Z7603 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4459 u96 96),(R Z5439 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5454 u42 42),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1487,Z6774,Z1487,Z1487⟩,⟨(R (R (R Z2690 u20 20) u50 50) u60 60),Z7622,(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R (R Z2690 u20 20) u50 50) u60 60)⟩,Z4523⟩,⟨⟨(R u7 Z344 7),(R Z5635 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6920,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z3231,Z7777,Z3231,Z3231⟩,(R Z4812 u76 76)⟩,⟨⟨Z680,(R Z5761 u42 42),Z680,Z680⟩,⟨(R (R Z1975 u110 110) u118 118),Z7189,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3595,(R Z5036 u50 50)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5866 u60 60),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7425,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z3995 u76 76),(R (R Z5361 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5497 u50 50) u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6818,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2771 u125 125),Z7682,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4623⟩,⟨⟨Z472,(R (R Z5663 u42 42) u107 107),Z472,Z472⟩,⟨Z1832,Z6965,Z1832,Z1832⟩,⟨Z3341,Z7799,Z3341,Z3341⟩,(R Z4842 u76 76)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5788 u42 42) u60 60),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z2077 u103 103),(R Z7248 u28 28),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z3675,Z5208⟩,⟨⟨(R u7 Z1132 7),(R u58 Z6245 58),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7453,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4119,(R (R Z5385 u26 26) u107 107)⟩⟩,⟨⟨⟨Z163,Z5521,Z163,Z163⟩,⟨(R (R Z1736 u42 42) u50 50),Z6853,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2878,(R Z7737 u28 28),Z2878,Z2878⟩,Z4707⟩,⟨⟨(R Z514 u15 15),Z5692,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1865 u116 116),(R Z6996 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z3420,(R Z7825 u116 116),Z3420,Z3420⟩,(R Z4876 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5816 u60 60) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7283,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3764,(R Z5286 u50 50)⟩,⟨⟨(R u121 Z1274 121),(R u58 Z6589 58),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2547 121),(R Z7484 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4299 u26 26),(R Z5402 u26 26)⟩⟩,⟨⟨⟨Z293,(R Z5586 u60 60),Z293,Z293⟩,⟨Z1758,Z6875,Z1758,Z1758⟩,⟨(R u121 Z2961 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4787 u26 26) u76 76)⟩,⟨⟨Z609,(R (R Z5723 u60 60) u107 107),Z609,Z609⟩,⟨(R Z1922 u69 69),Z7038,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3496,(R Z7849 u116 116),Z3496,Z3496⟩,(R (R Z4901 u60 60) u76 76)⟩,⟨⟨(R u84 Z1001 84),Z5844,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2282,(R Z7356 u28 28),Z2282,Z2282⟩,Z3827,(R Z5333 u26 26)⟩,⟨⟨Z1381,Z6726,Z1381,Z1381⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z7532 u82 82),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,Z4403,(R Z5422 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5466 u42 42),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6782,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z7633 u28 28),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,Z4539⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5641 u50 50) u60 60) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1820,Z6926,Z1820,Z1820⟩,⟨(R (R Z3237 u59 59) u61 61),Z7781,(R (R Z3237 u59 59) u61 61),(R (R Z3237 u59 59) u61 61)⟩,(R (R Z4826 u76 76) u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5772 u42 42) u60 60),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u7 Z1990 7),Z7198,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3615,(R Z5040 u60 60)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5871 u60 60),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2401,Z7440,Z2401,Z2401⟩,(R Z4039 u76 76),(R Z5370 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5502,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z1666 1),(R Z6837 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2830,(R Z7696 u28 28),Z2830,Z2830⟩,Z4647⟩,⟨⟨Z484,(R Z5668 u42 42),Z484,Z484⟩,⟨Z1836,(R Z6972 u28 28),Z1836,Z1836⟩,⟨Z3355,Z7808,Z3355,Z3355⟩,(R Z4848 u76 76)⟩,⟨⟨Z770,(R (R Z5794 u60 60) u107 107),Z770,Z770⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z7255 u28 28) u116 116),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3722,Z5221⟩,⟨⟨(R u7 Z1143 7),(R u58 Z6313 58),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u128 Z2486 128),Z7458,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z4211,(R (R Z5389 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5545 u42 42) u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1743,Z6857,Z1743,Z1743⟩,⟨Z2897,(R Z7741 u28 28),Z2897,Z2897⟩,(R (R Z4735 u26 26) u76 76)⟩,⟨⟨Z548,(R Z5700 u60 60),Z548,Z548⟩,⟨(R Z1869 u116 116),Z7003,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3441,Z7829,Z3441,Z3441⟩,(R (R Z4883 u50 50) u76 76)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z5821 u60 60),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z2196,Z7289,Z2196,Z2196⟩,Z3793,(R Z5302 u50 50)⟩,⟨⟨(R u121 Z1280 121),(R u58 Z6673 58),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2556,(R (R Z7491 u28 28) u82 82),Z2556,Z2556⟩,Z4315,(R (R Z5407 u26 26) u50 50)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5606 u60 60) u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1762,Z6880,Z1762,Z1762⟩,⟨(R u121 Z3046 121),(R Z7762 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4792 u26 26) u76 76)⟩,⟨⟨(R u79 Z628 79),Z5737,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1928,(R Z7072 u28 28),Z1928,Z1928⟩,Z3524,(R (R Z4950 u26 26) u60 60)⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),(R Z5852 u60 60),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7372,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3861,(R (R (R Z5343 u26 26) u96 96) u107 107)⟩,⟨⟨Z1391,Z6739,Z1391,Z1391⟩,⟨Z2656,(R Z7561 u82 82),Z2656,Z2656⟩,(R Z4427 u96 96),(R Z5429 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5478 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1560,Z6786,Z1560,Z1560⟩,⟨(R (R Z2745 u49 49) u61 61),(R Z7647 u28 28),(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩,(R Z4571 u42 42)⟩,⟨⟨(R u65 Z427 65),(R Z5646 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1824,Z6931,Z1824,Z1824⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7789 u116 116),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩,(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5779 u42 42),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u7 Z1996 7),(R Z7204 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3620,(R Z5049 u60 60)⟩,⟨⟨Z1082,(R u58 Z6057 58),Z1082,Z1082⟩,⟨Z2413,(R Z7445 u28 28),Z2413,Z2413⟩,(R Z4071 u96 96),(R (R Z5375 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5508 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1695 65),(R Z6843 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2836,Z7723,Z2836,Z2836⟩,Z4663⟩,⟨⟨(R Z488 u76 76),(R Z5672 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1846,Z6979,Z1846,Z1846⟩,⟨Z3375,(R Z7815 u116 116),Z3375,Z3375⟩,(R (R (R Z4859 u42 42) u76 76) u107 107)⟩,⟨⟨Z777,(R (R Z5800 u60 60) u107 107),Z777,Z777⟩,⟨(R u121 Z2126 121),Z7261,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3738,(R Z5246 u96 96)⟩,⟨⟨Z1197,(R u58 (R Z6409 u28 28) 58),Z1197,Z1197⟩,⟨Z2498,Z7469,Z2498,Z2498⟩,Z4235,(R Z5394 u26 26)⟩⟩,⟨⟨⟨Z247,(R Z5570 u60 60),Z247,Z247⟩,⟨Z1750,(R Z6861 u116 116),Z1750,Z1750⟩,⟨(R u128 Z2912 128),(R (R Z7746 u28 28) u116 116),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z4746 u76 76)⟩,⟨⟨Z555,Z5704,Z555,Z555⟩,⟨Z1893,Z7016,Z1893,Z1893⟩,⟨Z3451,Z7834,Z3451,Z3451⟩,(R (R Z4887 u60 60) u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z5827 u50 50),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2212 u41 41) u59 59),Z7302,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3803,(R (R Z5317 u26 26) u42 42)⟩,⟨⟨(R (R Z1337 u94 94) u122 122),(R (R u58 Z6701 58) u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z7510 u82 82) u116 116),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z4355,(R Z5412 u26 26)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R (R Z5619 u50 50) u96 96) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1773,Z6905,Z1773,Z1773⟩,⟨(R u121 Z3059 121),(R (R Z7766 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4796 u26 26) u76 76)⟩,⟨⟨Z635,Z5751,Z635,Z635⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7132 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3533,(R Z4986 u96 96)⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z5856 u50 50),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z2310,Z7388,Z2310,Z2310⟩,Z3880,(R (R Z5349 u26 26) u96 96)⟩,⟨⟨(R u84 Z1429 84),(R Z6750 u82 82),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2660 u116 116),Z7598,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4447 u50 50) u96 96),(R Z5436 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5492 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u79 Z1598 79),Z6792,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2764,Z7657,Z2764,Z2764⟩,(R Z4603 u107 107)⟩,⟨⟨Z436,(R (R Z5652 u60 60) u96 96),Z436,Z436⟩,⟨Z1828,(R Z6955 u82 82),Z1828,Z1828⟩,⟨Z3325,(R Z7794 u116 116),Z3325,Z3325⟩,(R (R Z4837 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5783 u42 42),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z2044,Z7227,Z2044,Z2044⟩,Z3647,(R (R Z5198 u26 26) u42 42)⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R u58 Z6145 58),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2459,(R Z7449 u28 28),Z2459,Z2459⟩,(R Z4099 u50 50),(R (R (R Z5380 u26 26) u42 42) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5514 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1703 65),(R Z6847 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7728 u116 116),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R Z4691 u50 50)⟩,⟨⟨(R Z492 u76 76),Z5680,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1853,Z6988,Z1853,Z1853⟩,⟨Z3384,(R Z7821 u116 116),Z3384,Z3384⟩,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5806 u50 50) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2166,Z7267,Z2166,Z2166⟩,Z3758,(R (R Z5268 u42 42) u107 107)⟩,⟨⟨(R u121 Z1265 121),(R u58 (R Z6553 u28 28) 58),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2538 121),Z7480,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4271 u26 26),(R Z5398 u26 26)⟩⟩,⟨⟨⟨Z270,Z5578,Z270,Z270⟩,⟨Z1754,(R Z6867 u116 116),Z1754,Z1754⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7751 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R Z4750 u76 76)⟩,⟨⟨Z564,(R Z5709 u42 42),Z564,Z564⟩,⟨Z1914,(R Z7025 u116 116),Z1914,Z1914⟩,⟨Z3470,Z7843,Z3470,Z3470⟩,(R (R Z4893 u50 50) u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z5839 u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2251,Z7340,Z2251,Z2251⟩,Z3809,(R Z5324 u26 26)⟩,⟨⟨Z1358,Z6719,Z1358,Z1358⟩,⟨Z2620,(R (R Z7520 u82 82) u116 116),Z2620,Z2620⟩,Z4379,(R Z5416 u26 26)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5630 u60 60) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1794,Z6911,Z1794,Z1794⟩,⟨Z3107,Z7771,Z3107,Z3107⟩,(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5757 u42 42) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1957,Z7140,Z1957,Z1957⟩,Z3575,(R Z4990 u96 96)⟩,⟨⟨Z1054,(R (R Z5860 u50 50) u60 60),Z1054,Z1054⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z7393 u116 116),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3884,(R (R Z5354 u26 26) u107 107)⟩,⟨⟨Z1461,Z6760,Z1461,Z1461⟩,⟨(R Z2664 u116 116),Z7604,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4467 u96 96),(R (R Z5441 u60 60) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19179 ok19179)
