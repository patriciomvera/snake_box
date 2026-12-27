import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28346 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116557293158484) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 7379562420672666271798) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1103463281961631756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 693631314334793740) (lf 8121147447) (lf 8121147447))) (node (node (lf 1207006484530044932) (lf 963870386016665654) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015642841255) (lf 123152819290170) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106587159) (lf 1130534359360454692) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227925) (lf 999883785980035094) (lf 3227925) (lf 3227925))) (node (node (lf 152837888065559) (lf 774704904928591900) (lf 152837888065559) (lf 152837888065559)) (node (lf 35738356162593) (lf 963880278936961096) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195735) (lf 1130534361105285182) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244369) (lf 891803990382395424) (lf 3244369) (lf 3244369))) (node (node (lf 55528894341157) (lf 1008900882047959084) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1008926170815397978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 6789149491433807593480) (lf 1892581) (lf 1892581)) (node (lf 109961364430920) (lf 7305766438277950718008) (lf 109961364430920) (lf 109961364430920)))) (node (node (node (lf 1335435) (lf 123154631360608) (lf 1335435) (lf 1335435)) (node (lf 516139) (lf 954863184077553718) (lf 516139) (lf 516139)) (node (lf 53331750395977) (lf 1103483073708097556) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905708437688) (lf 7305703363693911605260) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302667) (lf 954868684320047168) (lf 1302667) (lf 1302667)) (node (lf 106115288719541) (lf 9150485886046581620800) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603593) (lf 137999850078246) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522845) (lf 101160975794198) (lf 3522845) (lf 3522845))) (node (node (lf 8043492070650799079562) (lf 9150539909450900865052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 1117002666804641864) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 134706147213400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440987) (lf 792723700276658212) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565637) (lf 819754095341912116) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101424440460528091144) (lf 1117015861346893920) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1957999) (lf 828737104132898824) (lf 1957999) (lf 1957999)) (node (lf 819749699509993516) (lf 936849883469054008) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 9463472261) (lf 136348502573176) (lf 9463472261) (lf 9463472261)) (node (lf 3959857203) (lf 100063075188790) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 137999044313114) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040497) (lf 7231817312605183361044) (lf 1040497) (lf 1040497))) (node (node (lf 1812127763) (lf 1008922874964869204) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184537) (lf 981890279399964736) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909840411) (lf 1103486374122078256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 130849266401302) (lf 3391797) (lf 3391797))) (node (node (lf 846763051944411276) (lf 85770363600924) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926090784102505085681668) (lf 963886876946251860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 7305577260705321746440) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 7231979452087373643814) (lf 3359079) (lf 3359079))) (node (node (lf 1515687) (lf 900818889976905780) (lf 1515687) (lf 1515687)) (node (lf 1486237360156401730) (lf 8456634474) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 62129856716849) (lf 8781541966586139164680) (lf 62129856716849) (lf 62129856716849)) (node (lf 963870384875814966) (lf 1071961172301512766) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 145140366778372) (lf 94568201011244) (lf 145140366778372) (lf 145140366778372)) (node (lf 99517816152213) (lf 105561572507706) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 134701985955872) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 792714904183635988) (lf 3293443) (lf 3293443))) (node (node (lf 117108525703317) (lf 1035951069798908000) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362592315) (lf 1116998268758081600) (lf 4362592315) (lf 4362592315)) (node (lf 14832853197) (lf 1103490772705525816) (lf 14832853197) (lf 14832853197)) (node (lf 3195205) (lf 7305676349792728727578) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 1117009264277127252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012121219110) (lf 6272586614173472079880) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3252619) (lf 792726998811541546) (lf 3252619) (lf 3252619))) (node (node (lf 58827831877675) (lf 9150620987438333214772) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104460) (lf 1130500272620437512) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 7305577262904345001996) (lf 2023603) (lf 2023603)) (node (lf 1008911878707740736) (lf 1071971067906162768) (lf 1008911878707740736) (lf 1008911878707740736))))) (node (node (node (node (lf 548883) (lf 116557293273172) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 8412580088802280210486) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1130494775330652172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798679) (lf 882782497342226444) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293049477) (lf 1116992773347541046) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287311026) (lf 126450951569466) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 52232641372183) (lf 1103483074916057126) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 891803990382395414) (lf 3227927) (lf 3227927))) (node (node (lf 12349284500) (lf 85770363158556) (lf 12349284500) (lf 12349284500)) (node (lf 106115691421881) (lf 981894678385999944) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025162911) (lf 1130514570432561222) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391829) (lf 891813885987192864) (lf 3391829) (lf 3391829))) (node (node (lf 11611185315) (lf 1026915281496997932) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 1035947769519194202) (lf 1646665) (lf 1646665)) (node (lf 2040037) (lf 747672310840082440) (lf 2040037) (lf 2040037)) (node (lf 126454038847590) (lf 8781505964177399201848) (lf 126454038847590) (lf 126454038847590)))) (node (node (node (lf 1597603) (lf 123154631475296) (lf 1597603) (lf 1597603)) (node (lf 909375) (lf 9150548930943806783542) (lf 909375) (lf 909375)) (node (lf 1513262256791060552) (lf 137999044263958) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2056381) (lf 7453313345080875483148) (lf 2056381) (lf 2056381))) (node (node (lf 1695903) (lf 918844285347528776) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 7896161332227578953792) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 1130500274902138922) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 999903577189629974) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 9150548916650155622428) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 9150539935839179931724) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095056) (lf 5682227753418909384712) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211615) (lf 7010528451209908797478) (lf 3211615) (lf 3211615))) (node (node (lf 6912663591) (lf 98963160514612) (lf 6912663591) (lf 6912663591)) (node (lf 110514274869385) (lf 125351842627684) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211047) (lf 7674701293364533772296) (lf 7584211047) (lf 7584211047)) (node (lf 1035922481624170540) (lf 1071957873766629432) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 10000375941) (lf 85772107989020) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 100064014762038) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1103478676064174106) (lf 1728595) (lf 1728595)) (node (lf 991329) (lf 738671705165398036) (lf 991329) (lf 991329))) (node (node (lf 12013756563) (lf 1117009266021957716) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 8486511185782886891584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 121510733373595) (lf 1130512369932877872) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522869) (lf 828746997589868570) (lf 3522869) (lf 3522869))) (node (node (lf 8117414155484147122316) (lf 7084369473998944649260) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311491) (lf 1008922873220038740) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542244) (lf 74768938352648) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359083) (lf 8191210143922015158310) (lf 3359083) (lf 3359083))) (node (node (lf 1450149) (lf 954862084565925940) (lf 1450149) (lf 1450149)) (node (lf 120410282221763) (lf 1103463281693196296) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 999873890375893000) (lf 811091) (lf 811091)) (node (lf 1035927978913873974) (lf 8781541999571487998020) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 13490004101) (lf 1026915283241828396) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 112157300195386) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531272257522515988) (lf 138003608223776) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 1035953268822163556) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705591) (lf 1116998269160849472) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 138001058037816) (lf 15101304989) (lf 15101304989)) (node (lf 3211591) (lf 792718202718519322) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 900814491930394668) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 981902374967394390) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040911047) (lf 7305604282303086018568) (lf 16040911047) (lf 16040911047)) (node (lf 3473785) (lf 8781505956480817807402) (lf 3473785) (lf 3473785))) (node (node (lf 94569476931722) (lf 1116991671688364084) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323595) (lf 1130507969201946632) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795)) (lf 1116998270033264704)))) (node (node (node (node (lf 1204357) (lf 1117010364392734806) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 9150449851752004452406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 1103490769752735756) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 6789149493632830849036) (lf 16712130775) (lf 16712130775))) (node (node (lf 7526974222789667537028) (lf 117657945423930) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515577) (lf 8456585274) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1103489671985922086) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162395) (lf 828759092217905174) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 869299194305118384) (lf 1026930673720262728) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1008928926708908190) (lf 1103512763877933126) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539285) (lf 108857557303328) (lf 3539285) (lf 3539285))) (node (node (lf 12148121765) (lf 94565517049900) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852103) (lf 1117012562812010586) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 7010555456314998652936) (lf 61030076604459) (lf 61030076604459)) (node (lf 136349643530360) (lf 882806687940509752) (lf 136349643530360) (lf 136349643530360)))) (node (node (node (lf 1409359877) (lf 9060614250) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 9150593966940080570422) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 134701985955862) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941725) (lf 855760900920426508) (lf 1941725) (lf 1941725))) (node (node (lf 14026940557) (lf 1026930676404617288) (lf 14026940557) (lf 14026940557)) (node (lf 12953526453) (lf 9150539929242110165056) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769417) (lf 1130512369530224682) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 936857579513495574) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 9150593952646429409308) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 7231754255613330292744) (lf 6913040483) (lf 6913040483)) (node (lf 3342687) (lf 7010591501604692099110) (lf 3342687) (lf 3342687))) (node (node (lf 1035927981061849222) (lf 8486367063997741006900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399365) (lf 1117018060370149476) (lf 14027399365) (lf 14027399365)) (node (lf 8523735147) (lf 7453367386077380771848) (lf 8523735147) (lf 8523735147)) (node (lf 94567329038380) (lf 8781532989073698357310) (lf 94567329038380) (lf 94567329038380)))) (node (node (node (lf 13221666949) (lf 981870490875019292) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 963875879145439290) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1130512368456482842) (lf 14430150867) (lf 14430150867)) (node (lf 794689) (lf 891794094777696276) (lf 794689) (lf 794689))) (node (node (lf 46732801187861) (lf 1035945572240769110) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 1008911878103760960) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 134701986283568) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391803) (lf 738675007189975066) (lf 3391803) (lf 3391803))) (node (node (lf 14966841503) (lf 864785690750566444) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 1035944469642133588) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789637) (lf 882780298318888968) (lf 15369789637) (lf 15369789637)) (node (lf 3285391) (lf 882796792335859750) (lf 3285391) (lf 3285391))) (node (node (lf 1515697) (lf 963869284760207412) (lf 1515697) (lf 1515697)) (node (lf 981897982156300426) (lf 137997836353544) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023669) (lf 666609712812425228) (lf 2023669) (lf 2023669)) (node (lf 100064887291958) (lf 1071964470836396100) (lf 100064887291958) (lf 100064887291958)))) (node (node (node (lf 1155211) (lf 963869286505037876) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 981902372551442490) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 1130500274499485732) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 891794095985967124) (lf 3326217) (lf 3326217))) (node (node (lf 7822122132367603810436) (lf 126454038659174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105565935550622) (lf 918844283602698312) (lf 105565935550622) (lf 105565935550622)) (node (lf 1826911) (lf 1103489673596534846) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 7305766421785276301338) (lf 3457353) (lf 3457353))) (node (node (lf 15235080355) (lf 8043744281021662281772) (lf 15235080355) (lf 15235080355)) (node (lf 1468229559387750471) (lf 1026938370301657174) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131407143526599) (lf 882780298318970888) (lf 131407143526599) (lf 131407143526599)) (node (lf 3383707) (lf 828759094365454384) (lf 3383707) (lf 3383707))) (node (node (lf 26941055131661) (lf 954863182198292534) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 1130514566271811592) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040053) (lf 792710503452557324) (lf 2040053) (lf 2040053)) (lf 1008916276754251848)))) (node (node (node (node (lf 1204359) (lf 119856096428122) (lf 1204359) (lf 1204359)) (node (lf 401447) (lf 7822338321638029361206) (lf 401447) (lf 401447)) (node (lf 14966972615) (lf 1103473178103300116) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 7231889365801174908940) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187979) (lf 10201415738) (lf 1187979) (lf 1187979)) (node (lf 66524816023605) (lf 7822320312737077985344) (lf 66524816023605) (lf 66524816023605)) (node (lf 135254360342726) (lf 1130514568285077542) (lf 135254360342726) (lf 135254360342726)) (node (lf 3326235) (lf 855785088431357974) (lf 3326235) (lf 3326235))) (node (node (lf 1270046982634954770) (lf 9150485866255372320796) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 106115490054320) (lf 1035937872975020104) (lf 106115490054320) (lf 106115490054320)) (node (lf 53332690018385) (lf 1130525565817438282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227993) (lf 6789167521225479897124) (lf 3227993) (lf 3227993))) (node (node (lf 15369412773) (lf 1116987274044571692) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 1035951067114553440) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 792708307113869320) (lf 15906676941) (lf 15906676941)) (node (lf 85771235967004) (lf 8191246182614638837816) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 2483134469) (lf 136348502524016) (lf 2483134469) (lf 2483134469)) (node (lf 12953460881) (lf 1026920779055136822) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 138002265882646) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800671) (lf 891794094777614356) (lf 8523800671) (lf 8523800671))) (node (node (lf 936845489248239752) (lf 954875281389813836) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16711622837) (lf 963875881829974080) (lf 16711622837) (lf 16711622837)) (node (lf 12691900407449987498056) (lf 1130525563669954602) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3457325) (lf 114355115524118) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186389) (lf 1035913683719208988) (lf 103914386186389) (lf 103914386186389)) (node (lf 55530505183301) (lf 1117004866230616140) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 6124985639985762959368) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 7674674288259443916838) (lf 3391845) (lf 3391845))) (node (node (lf 1368229) (lf 7822320306140008218676) (lf 1368229) (lf 1368229)) (node (lf 1663051) (lf 1117019159479058534) (lf 1663051) (lf 1663051)) (node (lf 1958094) (lf 8781532959386884407304) (lf 1958094) (lf 1958094)) (node (lf 94567329153068) (lf 8781541996272953114686) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 1368199) (lf 85772108431388) (lf 1368199) (lf 1368199)) (node (lf 1387139475112869924) (lf 1035933474257109050) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698602707) (lf 1130534358689366042) (lf 14698602707) (lf 14698602707)) (node (lf 3219847) (lf 6789149498030877360148) (lf 3219847) (lf 3219847))) (node (node (lf 117108257235091) (lf 117657945751638) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992669) (lf 1035933474928508992) (lf 12684992669) (lf 12684992669)) (node (lf 9224362949183415074970) (lf 1130534360165761072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522875) (lf 747682206444732442) (lf 3522875) (lf 3522875))) (node (node (lf 158336117121052) (lf 94566456180780) (lf 158336117121052) (lf 158336117121052)) (node (lf 125907840311429) (lf 116555749605460) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 999873890375352328) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 936839987864404006) (lf 3424627) (lf 3424627))) (node (node (lf 1400875) (lf 1008905281033994292) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1130494775062216712) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 6493920523659648335884) (lf 2007219) (lf 2007219)) (node (lf 9329049658) (lf 1071965570348023878) (lf 9329049658) (lf 9329049658)))) (node (node (node (lf 1155085) (lf 1116991673835913268) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 117656200593466) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 1103490771363348516) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260685) (lf 738675003700232214) (lf 3260685) (lf 3260685))) (node (node (lf 7822230220957885309060) (lf 136349643374704) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819284126) (lf 9150539933640156676168) (lf 12819284126) (lf 12819284126)) (node (lf 69825364451415) (lf 1130517868430622782) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391821) (lf 7674737332057157451802) (lf 3391821) (lf 3391821))) (node (node (lf 1351717) (lf 9150548925446248644652) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 117656200757334) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 6272631650169745866760) (lf 135805189808295) (lf 135805189808295)) (node (lf 94568201674796) (lf 7305793455477668479024) (lf 94568201674796) (lf 94568201674796))) (node (node (lf 1351106279510458380) (lf 100062672142390) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323533) (lf 137997836812296) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 6789095450437302304780) (lf 2023543) (lf 2023543)) (lf 112159515082828))))) (node (node (node (node (node (lf 286725) (lf 116557561593940) (lf 286725) (lf 286725)) (node (lf 103915460059277) (lf 7527136373262611120182) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1130484879725854732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 738667307118886924) (lf 8523800679) (lf 8523800679))) (node (node (lf 1207006484530167821) (lf 1008906382290452534) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 135802505322663) (lf 1117015860944044090) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721031) (lf 1130496976098770982) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326229) (lf 104457765650454) (lf 3326229) (lf 3326229))) (node (node (lf 1252047979033059346) (lf 810733702350274588) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4362592289) (lf 9150548940839411433544) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195727) (lf 1103490773510832196) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260753) (lf 91265370996768) (lf 3260753) (lf 3260753))) (node (node (lf 55528894275589) (lf 9150593961442522431532) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466154191170060422) (lf 9150593986731289870426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2040039) (lf 7231871349203642138632) (lf 2040039) (lf 2040039)) (node (lf 116558434197588) (lf 7453340390867895566392) (lf 116558434197588) (lf 116558434197588)))) (node (node (node (lf 1597579) (lf 1117015861950873696) (lf 1597579) (lf 1597579)) (node (lf 909355) (lf 9150539923744552026166) (lf 909355) (lf 909355)) (node (lf 62127843418185) (lf 1130504671472320532) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056411) (lf 792710506137124876) (lf 2056411) (lf 2056411))) (node (node (lf 1695883) (lf 105563317731392) (lf 1695883) (lf 1695883)) (node (lf 12416639157) (lf 900825487046672448) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882133) (lf 1130525563401519142) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 1071957873766367254) (lf 3178785) (lf 3178785))) (node (node (lf 981871590655615114) (lf 8265105201110486532124) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13356277955) (lf 109959619412040) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 1130534363252768862) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490139) (lf 7453313358275015016484) (lf 3490139) (lf 3490139))) (node (node (lf 8412526040113556504708) (lf 819754095744565300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039078920) (lf 1035953265735155812) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129856929895) (lf 8781478916191355863048) (lf 62129856929895) (lf 62129856929895)) (node (lf 94567060160556) (lf 8191291218610912624696) (lf 94567060160556) (lf 94567060160556)))) (node (node (node (lf 10000343173) (lf 136348771008632) (lf 10000343173) (lf 10000343173)) (node (lf 3959873587) (lf 1116992771199942710) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1130493676758532122) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040481) (lf 7305604288900155785236) (lf 1040481) (lf 1040481))) (node (node (lf 10403094675) (lf 1026937273474383956) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 9150566950839874437184) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275482) (lf 1130507971886301232) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 1071978764487606294) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 1116978477951549468) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943860034904068) (lf 9150566961834990714964) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1035953273856082082) (lf 7674512142180183867400) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408231) (lf 7305766428382346068006) (lf 3408231) (lf 3408231))) (node (node (lf 1368201) (lf 9150503893848021368884) (lf 1368201) (lf 1368201)) (node (lf 1486246156249423938) (lf 136347898544234) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 7583965233) (lf 909801897425715208) (lf 7583965233) (lf 7583965233)) (node (lf 963870385144250422) (lf 7674737355146901635140) (lf 963870385144250422) (lf 963870385144250422)))) (node (node (node (lf 145140366778372) (lf 900814493675225132) (lf 145140366778372) (lf 145140366778372)) (node (lf 103916265447573) (lf 109959619084346) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 134702522892320) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 7231952420594004721684) (lf 3318163) (lf 3318163))) (node (node (lf 99516071190661) (lf 123155503775840) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823350956091) (lf 105561572851776) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853149) (lf 1103492971728814136) (lf 14832853149) (lf 14832853149)) (node (lf 3227973) (lf 8191120065332397817882) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 864785694911365164) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 981902373625217110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 6493947543058389352456) (lf 16040911075) (lf 16040911075)) (node (lf 3375481) (lf 7010591503803715354666) (lf 3375481) (lf 3375481))) (node (node (lf 7181131819) (lf 1035926878798266420) (lf 7181131819) (lf 7181131819)) (node (lf 1495239061920055308) (lf 1103483072902791176) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056419) (lf 7453151215494289850380) (lf 2056419) (lf 2056419)) (node (lf 105562176831552) (lf 8781650092559614853200) (lf 105562176831552) (lf 105562176831552))))) (node (node (node (node (lf 1161964990027153412) (lf 1008923973335646294) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 6936768500368374268044) (lf 8486367065097252634678) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 1130496974353940492) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 891789696731185164) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835717) (lf 100065759707190) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107986675685277862) (lf 126451354222650) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 103367511432038939215151174) (lf 1130504672680280102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 909818389160312854) (lf 3277079) (lf 3277079))) (node (node (lf 101165338624136) (lf 8043645193033766928412) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691421873) (lf 1008916275210747976) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708973774) (lf 1103496271203270726) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424597) (lf 101160975794208) (lf 3424597) (lf 3424597))) (node (node (lf 12148056227) (lf 1035922479409578028) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 119854284488794) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876169) (lf 6494019600652427411464) (lf 1876169) (lf 1876169)) (node (lf 10201686122) (lf 7305793459875714990136) (lf 10201686122) (lf 10201686122)))) (node (node (node (lf 7158066364012550996100) (lf 125353654616164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 963870384271835190) (lf 1450033) (lf 1450033)) (node (lf 1513271052884082760) (lf 16844587030) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2007277) (lf 7674674273965792755724) (lf 2007277) (lf 2007277))) (node (node (lf 927828394321723526) (lf 954873082366558280) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12416639129) (lf 8043735284817523802176) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 1103483075184492586) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326241) (lf 1071961172301299734) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 963856090620674076) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 9150548943038434689100) (lf 13624729795) (lf 13624729795)) (node (lf 15101313232) (lf 630578716770140168) (lf 15101313232) (lf 15101313232)) (node (lf 3244383) (lf 6789194543922755797030) (lf 3244383) (lf 3244383))) (node (node (lf 1324114369164140578) (lf 7527136372163099492404) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14027399367) (lf 125352782151780) (lf 14027399367) (lf 14027399367)) (node (lf 8523751535) (lf 855758701897170952) (lf 8523751535) (lf 8523751535)) (node (lf 94567060553772) (lf 7305793463174249873470) (lf 94567060553772) (lf 94567060553772)))) (node (node (node (lf 11074117765) (lf 864776900563173404) (lf 11074117765) (lf 11074117765)) (node (lf 12282388643) (lf 1116992771602710582) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 1130500273828397082) (lf 5839167571) (lf 5839167571)) (node (lf 991297) (lf 765693303332274196) (lf 991297) (lf 991297))) (node (node (lf 14161240211) (lf 116558434123860) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 1008911876761583680) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 1130514568956166192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178809) (lf 882790193923620890) (lf 3178809) (lf 3178809))) (node (node (lf 990895282651824268) (lf 819749697698054188) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377182403) (lf 1026937270790029396) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 738665108095549448) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 8781505954281794551846) (lf 3391851) (lf 3391851))) (node (node (lf 1515685) (lf 9150539922645040398388) (lf 1515685) (lf 1515685)) (node (lf 120410416439491) (lf 134699301388296) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 1071931485487562760) (lf 811059) (lf 811059)) (node (lf 100064887128118) (lf 936856480538820676) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 10268844169) (lf 94568201453612) (lf 10268844169) (lf 10268844169)) (node (lf 9002839869819446395028) (lf 112158642372666) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531270608053633044) (lf 138004682096672) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 882786896731209748) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 125354527031396) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341883) (lf 8265060189303468556360) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 1130525564609478712) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 7305739400187512029210) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 918828889097732140) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1008923971792142422) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 7453178234893030866952) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 7674737340853250474026) (lf 3187075) (lf 3187075))) (node (node (lf 11476942986) (lf 98964503134260) (lf 11476942986) (lf 11476942986)) (node (lf 114912724082829) (lf 1103489669972656136) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763)) (lf 105562176995392)))) (node (node (node (node (lf 1335429) (lf 117656804900950) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 864791192469504054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 1103496267310956556) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 7305658327697637818380) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046280383705464964) (lf 119856968712250) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737953558581) (lf 136347495825466) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 1130511269750145062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195163) (lf 855780690384781334) (lf 3195163) (lf 3195163))) (node (node (lf 50029725442067) (lf 864776898818342940) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115624304824) (lf 9150611991234194735176) (lf 106115624304824) (lf 106115624304824)) (node (lf 1008928926440472734) (lf 1130534361642156102) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359063) (lf 1071965570347876384) (lf 3359063) (lf 3359063))) (node (node (lf 11611185285) (lf 94566456573996) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 1026943867859796064) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098570) (lf 7231916385199915925512) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 10201653374) (lf 8781532985775163473976) (lf 10201653374) (lf 10201653374)))) (node (node (node (lf 2483101701) (lf 9329049706) (lf 2483101701) (lf 2483101701)) (node (lf 1369155863667154988) (lf 1008906380545622070) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709085573325) (lf 138000520839190) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941693) (lf 8781505939988143390732) (lf 1941693) (lf 1941693))) (node (node (lf 11879456905) (lf 109961364242504) (lf 11879456905) (lf 11879456905)) (node (lf 106115288703129) (lf 954868682575216704) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691792317210438565960) (lf 1130514568553513002) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227943) (lf 108857557303318) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 1008892086894460956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 1035940072937799756) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 630578720528236552) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 7231952430489609371686) (lf 3514795) (lf 3514795))) (node (node (lf 11879637157) (lf 864790092018352180) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 126451354255462) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735143) (lf 7674728314962298044424) (lf 8523735143) (lf 8523735143)) (node (lf 1116987274648551468) (lf 7674737351848366751806) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 13221798021) (lf 1008892088639291420) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579237) (lf 981890277923356730) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698586323) (lf 1130514567479771162) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 81369766297620) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 117657945587798) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559197) (lf 1026926275673751616) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029675210) (lf 138000521166896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440955) (lf 6272640667264605274138) (lf 3440955) (lf 3440955))) (node (node (lf 122058542669978) (lf 963864884029112364) (lf 122058542669978) (lf 122058542669978)) (node (lf 117111478853765) (lf 1035944470044786772) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 891787497707847688) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 7674737338654227218470) (lf 3482023) (lf 3482023))) (node (node (lf 1450121) (lf 981883682330198068) (lf 1450121) (lf 1450121)) (node (lf 981896882577490058) (lf 1103472077786349576) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056437) (lf 6051198665889813790732) (lf 2056437) (lf 2056437)) (node (lf 105562176487482) (lf 936857580050448454) (lf 105562176487482) (lf 105562176487482)))) (node (node (node (lf 1269899) (lf 1026919681288339508) (lf 1269899) (lf 1269899)) (node (lf 34638441930791) (lf 1008923970718318650) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 1103483074781839396) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 8191246162823429537812) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957885309074) (lf 1117019161626607718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12886466742) (lf 7896161336625625464904) (lf 12886466742) (lf 12886466742)) (node (lf 53332690034775) (lf 1130511271360757822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490121) (lf 855768597501820954) (lf 3490121) (lf 3490121))) (node (node (lf 12013887651) (lf 8265105209906579554348) (lf 12013887651) (lf 12013887651)) (node (lf 1468229559387742274) (lf 1035945569556414550) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 127008828350631) (lf 891787497707929608) (lf 127008828350631) (lf 127008828350631)) (node (lf 85772108619804) (lf 7305766433879904206896) (lf 85772108619804) (lf 85772108619804))) (node (node (lf 24741897609229) (lf 981884780365168694) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 1103496267042521096) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007269) (lf 6051225687487578062860) (lf 2007269) (lf 2007269)) (lf 1035937874518523976)))) (node (node (node (node (lf 1335431) (lf 119856096477274) (lf 1335431) (lf 1335431)) (node (lf 516145) (lf 918834387058524214) (lf 516145) (lf 516145)) (node (lf 16040714439) (lf 1130494775867523092) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 10201464890) (lf 1187975) (lf 1187975)) (node (lf 1405158271937331252) (lf 8043681241621995257920) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135254830145734) (lf 1103496269055787046) (lf 135254830145734) (lf 135254830145734)) (node (lf 3375389) (lf 891813885987192854) (lf 3375389) (lf 3375389))) (node (node (lf 1270064574820999186) (lf 900805695837372444) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1597507) (lf 1035937873914544200) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 1130534361910591562) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277145) (lf 7305676355290286866468) (lf 3277145) (lf 3277145))) (node (node (lf 15369281669) (lf 7527091336166825705524) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 1035951068054077536) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 7231952413996934955016) (lf 15906676909) (lf 15906676909)) (node (lf 85771236016156) (lf 8781541992974418231352) (lf 85771236016156) (lf 85771236016156)))) (node (node (node (lf 4630618117) (lf 136348770959472) (lf 4630618117) (lf 4630618117)) (node (lf 105564995944592) (lf 1035927977370370102) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085524113) (lf 138002668584982) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523735103) (lf 6051225691885624573972) (lf 8523735103) (lf 8523735103))) (node (node (lf 1204243) (lf 1008918476918358092) (lf 1204243) (lf 1204243)) (node (lf 136901614280857) (lf 8265123235300205346880) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900407449987481672) (lf 1103512761998884906) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3522861) (lf 999913472794427414) (lf 3522861) (lf 3522861))) (node (node (lf 103914386186381) (lf 85769424027676) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 8265105231896812109908) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 6493920521460625080328) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 828753596807315494) (lf 3457381) (lf 3457381))) (node (node (lf 12416589991) (lf 8265042163909842763828) (lf 12416589991) (lf 12416589991)) (node (lf 50032947060803) (lf 126452293828710) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902862) (lf 7674737322161552801800) (lf 16040902862) (lf 16040902862)) (node (lf 98965375549492) (lf 909831584239665214) (lf 98965375549492) (lf 98965375549492)))) (node (node (node (lf 1630343) (lf 1116978479696379932) (lf 1630343) (lf 1630343)) (node (lf 1387139475112869908) (lf 105560230330426) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134467) (lf 134701314785312) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 747678907909849108) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 1008926173499752538) (lf 117108525670547) (lf 117108525670547)) (node (lf 864795044384964764) (lf 9150620994035402981440) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9224371956382669815962) (lf 1103486374658949176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 8191102050933888303130) (lf 3350935) (lf 3350935))) (node (node (lf 1297089473536073756) (lf 8043645201829859950636) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 8412670172896167502018) (lf 116556689129556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808365607) (lf 693629111553441800) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473779) (lf 8191291208715307974694) (lf 3473779) (lf 3473779))) (node (node (lf 3020251171) (lf 1026919678603984948) (lf 3020251171) (lf 3020251171)) (node (lf 44535388921869) (lf 1103475376321282056) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 6789068428839538032652) (lf 2056439) (lf 2056439)) (node (lf 136348770959418) (lf 8781650087062056714310) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 42334217805837) (lf 98966248079412) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091763) (lf 1008926169741606970) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 1103496268921569316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326221) (lf 765696601867108374) (lf 3326221) (lf 3326221))) (node (node (lf 47832446984211) (lf 10201579632) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 954873080621727816) (lf 1581121) (lf 1581121)) (node (lf 1576312652513886294) (lf 134702925807678) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3457357) (lf 891797394520850458) (lf 3457357) (lf 3457357))) (node (node (lf 29140078338083) (lf 963864886713696300) (lf 29140078338083) (lf 29140078338083)) (node (lf 127008023044291) (lf 1117010363386036310) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 6493992579054663139336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 100065759780918) (lf 882802289893998640) (lf 100065759780918) (lf 100065759780918))) (node (node (lf 1351104630041640972) (lf 100063074795574) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 1130525561388253192) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 7010456379322219577356) (lf 8523817079) (lf 8523817079)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 548869) (lf 1117009264881107028) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 7822284278442500816950) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 137998104707084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800663) (lf 765688905285763084) (lf 8523800663) (lf 8523800663))) (node (node (lf 95118293082253) (lf 1026920780799967286) (lf 95118293082253) (lf 95118293082253)) (node (lf 855785096552530086) (lf 123153758814266) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232775720983) (lf 1103478676869480486) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 130849265942550) (lf 3162391) (lf 3162391))) (node (node (lf 101165338624136) (lf 819740901605031964) (lf 101165338624136) (lf 101165338624136)) (node (lf 35737953509409) (lf 963880279876485192) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025195679) (lf 1103496271069052996) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342673) (lf 891809487940616224) (lf 3342673) (lf 3342673))) (node (node (lf 10773132750418740527108) (lf 1008900882987483180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466157489772093574) (lf 1035947768177016922) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892553) (lf 7305658325498614562824) (lf 1892553) (lf 1892553)) (node (lf 117657945825366) (lf 855785090176237624) (lf 117657945825366) (lf 117657945825366)))) (node (node (node (lf 1335443) (lf 1117015862219309152) (lf 1335443) (lf 1335443)) (node (lf 516135) (lf 954863185017077814) (lf 516135) (lf 516135)) (node (lf 62128917192781) (lf 1130507970007253012) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 7231952416195958210572) (lf 2056429) (lf 2056429))) (node (node (lf 1302663) (lf 1116998270905679936) (lf 1302663) (lf 1302663)) (node (lf 12953526455) (lf 7822338327135587500096) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 1103512761730449446) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 891817184522125334) (lf 3211553) (lf 3211553))) (node (node (lf 981870491076804746) (lf 963856089278496796) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624713411) (lf 1117002667207360584) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095056) (lf 5460866824533992112136) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539291) (lf 8781478931584518651940) (lf 3539291) (lf 3539291))) (node (node (lf 1368103) (lf 9150404814656219037748) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 1035953266137808996) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574827) (lf 7231979435594699227144) (lf 69826572574827) (lf 69826572574827)) (node (lf 864785695515344940) (lf 8781587028970692018232) (lf 864785695515344940) (lf 864785695515344940)))) (node (node (node (lf 11074084997) (lf 774704908015599644) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 100064014712886) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322158224) (lf 1130494776270176282) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040449) (lf 693635712381304852) (lf 1040449) (lf 1040449))) (node (node (lf 12013707411) (lf 1035944472729141332) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 981890280339488832) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 1103489672657010736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473717) (lf 738675003700281370) (lf 3473717) (lf 3473717))) (node (node (lf 990895282651873428) (lf 9150395803058917769260) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111478853827) (lf 1008922872280514644) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 666607517547266056) (lf 1876069) (lf 1876069)) (node (lf 3424615) (lf 7453340380972290916390) (lf 3424615) (lf 3424615))) (node (node (lf 12416589989) (lf 918833288486420532) (lf 12416589989) (lf 12416589989)) (node (lf 1486246157188956235) (lf 136347898544240) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 974931) (lf 936823495189987336) (lf 974931) (lf 974931)) (node (lf 981884783653765174) (lf 891820484265033796) (lf 981884783653765174) (lf 981884783653765174)))) (node (node (node (lf 17717329929) (lf 954857689203769388) (lf 17717329929) (lf 17717329929)) (node (lf 103915996881045) (lf 954875276826345530) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 138001460477984) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 7674674278363839266836) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235077) (lf 1117015863091724384) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362592311) (lf 1116998268758130752) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1103496270263746616) (lf 15101305045) (lf 15101305045)) (node (lf 3342661) (lf 8781415875692177211418) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 900814490990870572) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 981902374027870294) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007367) (lf 6789095448238279049224) (lf 15504007367) (lf 15504007367)) (node (lf 3408249) (lf 828755795830571050) (lf 3408249) (lf 3408249))) (node (node (lf 11544125602) (lf 98963563561012) (lf 11544125602) (lf 11544125602)) (node (lf 114912724082885) (lf 1130504670667014152) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 7674512144379207122956) (lf 2056403) (lf 2056403)) (node (lf 105562176880704) (lf 1071978764487606360) (lf 105562176880704) (lf 105562176880704))))) (node (node (node (node (lf 1106053) (lf 1008923973604081750) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 864791191127326774) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 1130500272888872972) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 7231862344203410636812) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552966797) (lf 112160387203130) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 126452293746746) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151126) (lf 1103486373450989606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 91265370996758) (lf 3293463) (lf 3293463))) (node (node (lf 12349284488) (lf 8265006121918684200988) (lf 12349284488) (lf 12349284488)) (node (lf 106115691389105) (lf 9150593976835685220424) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265145767599913156766) (lf 134703462678598) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473749) (lf 891817184522125344) (lf 3473749) (lf 3473749))) (node (node (lf 15369281699) (lf 1035922479812231212) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 1117012562409291866) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040009) (lf 7010528434717234380808) (lf 2040009) (lf 2040009)) (node (lf 10201653360) (lf 7453367412465659838520) (lf 10201653360) (lf 10201653360)))) (node (node (node (lf 1089541) (lf 1117018061242564708) (lf 1089541) (lf 1089541)) (node (lf 4362477613) (lf 981884782781349942) (lf 4362477613) (lf 4362477613)) (node (lf 1513271053890756684) (lf 137999849668630) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 2007261) (lf 828739303156154380) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 963880281621315656) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 8265096213702441074752) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 1130504672948715562) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 107758045659158) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236557) (lf 981870489130188828) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 9150593979034708475980) (lf 14161600707) (lf 14161600707)) (node (lf 15101296848) (lf 6493884492663606050824) (lf 15101296848) (lf 15101296848)) (node (lf 3277151) (lf 7305703377987562766374) (lf 3277151) (lf 3277151))) (node (node (lf 12282290339) (lf 7822284277342989189172) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614601) (lf 1117018059967430756) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 8781505937789120135176) (lf 69826438324327) (lf 69826438324327)) (node (lf 94567328989228) (lf 7674728344649111994430) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 13221601413) (lf 900805697582202908) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 900825483422728250) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 1130504671874973722) (lf 6107603027) (lf 6107603027)) (node (lf 925793) (lf 828743699054985236) (lf 925793) (lf 925793))) (node (node (lf 945853788618653843) (lf 981902376712224854) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1414162721943142426) (lf 1008911877164236864) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 1103496269726875696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277113) (lf 891797393312579610) (lf 3277113) (lf 3277113))) (node (node (lf 12819095707) (lf 9150404810258172526636) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 9150611997831264501844) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603336999258325028) (lf 792708304429301768) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 7305793449980110340134) (lf 3441003) (lf 3441003))) (node (node (lf 1351817) (lf 954862085505450036) (lf 1351817) (lf 1351817)) (node (lf 8043708269824413548682) (lf 137997836271624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 666609712141336588) (lf 679987) (lf 679987)) (node (lf 100064887177270) (lf 8191291225207982391364) (lf 100064887177270) (lf 100064887177270)))) (node (node (node (lf 13490135177) (lf 94568201568300) (lf 13490135177) (lf 13490135177)) (node (lf 9002857884217955877012) (lf 116555346772026) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531272257522401300) (lf 1130494776941264932) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260681) (lf 7453376399873705295892) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283269) (lf 1117018062114979940) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341879) (lf 918844282663174216) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 1103512762938409016) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 828746999737548826) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 954857686519414828) (lf 15235063971) (lf 15235063971)) (node (lf 1468220762355195970) (lf 9150593984532266614870) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16577781959) (lf 693629115311538184) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 8781541985277836836906) (lf 3219847) (lf 3219847))) (node (node (lf 1417261) (lf 1116991672091082804) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1103490769484300296) (lf 121509793849541) (lf 121509793849541)) (node (lf 1728691) (lf 693631310174011404) (lf 1728691) (lf 1728691)) (lf 105562445430848)))) (node (node (node (node (lf 1597573) (lf 117657073336406) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 900819988549009462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 134699570364428) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 747674509863337996) (lf 16577781975) (lf 16577781975))) (node (node (lf 7527046286980976582794) (lf 123155503644730) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 66524279136309) (lf 8456634426) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060220809414) (lf 1103490771497566246) (lf 122060220809414) (lf 122060220809414)) (node (lf 3244315) (lf 891809487940616214) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 7822320292945868685340) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624304816) (lf 1026930674659786824) (lf 106115624304816) (lf 106115624304816)) (node (lf 1004422578034032798) (lf 1103496271471706186) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178841) (lf 6789149506826970382372) (lf 3178841) (lf 3178841))) (node (node (lf 15369347237) (lf 1116987273641852972) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 9150612004428334268512) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098538) (lf 7305703361494888349704) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 10201686142) (lf 7674737348549831868472) (lf 10201686142) (lf 10201686142)))) (node (node (node (lf 4630585349) (lf 136348770959466) (lf 4630585349) (lf 4630585349)) (node (lf 12953460909) (lf 1026920778115612726) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 134702522892310) (lf 123709085573321) (lf 123709085573321)) (node (lf 1810621) (lf 8781532961585907662860) (lf 1810621) (lf 1810621))) (node (node (lf 14026940553) (lf 1117002668952191048) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184565) (lf 8043744292016778559552) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900407449987498068) (lf 1103496269324222506) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3260711) (lf 999907975236206614) (lf 3260711) (lf 3260711))) (node (node (lf 1279038238836817932) (lf 1026906484464451612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 1117004865827897420) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 666607513118081032) (lf 7181492323) (lf 7181492323)) (node (lf 3309923) (lf 7305739406784581795878) (lf 3309923) (lf 3309923))) (node (node (lf 12416508069) (lf 9150449850652492824628) (lf 12416508069) (lf 12416508069)) (node (lf 13490495625) (lf 1117019159479009382) (lf 13490495625) (lf 13490495625)) (node (lf 1958118) (lf 882780299661443080) (lf 1958118) (lf 1958118)) (node (lf 1116987274916986924) (lf 891817185730150462) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 7231862348606289805445) (lf 1026906487148806172) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140480991253) (lf 1008911876090232890) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916739) (lf 1130517866014703642) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 1071938082556870676) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046450943836164) (lf 117657945636950) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685058221) (lf 9150611986836148224064) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1130525564072607792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473723) (lf 6789149501329412243482) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 981879282807029804) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 9150621005030519259220) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 936823494652641288) (lf 15369543845) (lf 15369543845)) (node (lf 3359091) (lf 891803991590617126) (lf 3359091) (lf 3359091))) (node (node (lf 1515657) (lf 1008905280094470196) (lf 1515657) (lf 1515657)) (node (lf 981897982089117834) (lf 1130493675550572552) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007267) (lf 6124985642184786214924) (lf 2007267) (lf 2007267)) (node (lf 9329000506) (lf 8191291226307494019142) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 1400971) (lf 1035926880543096884) (lf 1400971) (lf 1400971)) (node (lf 34638441930775) (lf 117654858416186) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653364932) (lf 1130504672546062372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195149) (lf 936830092259754004) (lf 3195149) (lf 3195149))) (node (node (lf 7822230218758660702340) (lf 126454038773862) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12886466718) (lf 8265096218100487585864) (lf 12886466718) (lf 12886466718)) (node (lf 69825498701915) (lf 1130512370872401982) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162443) (lf 7305793443383040573466) (lf 3162443) (lf 3162443))) (node (node (lf 15235113123) (lf 963864885371519020) (lf 15235113123) (lf 15235113123)) (node (lf 118210990497987) (lf 9150621006130030886998) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805726941383) (lf 936823494652723208) (lf 135805726941383) (lf 135805726941383)) (node (lf 85772108652572) (lf 855780692129726512) (lf 85772108652572) (lf 85772108652572))) (node (node (lf 26941055082509) (lf 1026920777309962294) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1130517864806744072) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 6125012663782550487052) (lf 2007253) (lf 2007253)) (lf 109960223391816)))) (node (node (node (node (lf 1597575) (lf 1117012563684425818) (lf 1597575) (lf 1597575)) (node (lf 909361) (lf 9150503894947532996662) (lf 909361) (lf 909361)) (node (lf 16040845519) (lf 1130496974890811412) (lf 16040845519) (lf 16040845519)) (node (lf 8120901689) (lf 7674611223571009454092) (lf 8120901689) (lf 8120901689))) (node (node (lf 1302673) (lf 136349643374650) (lf 1302673) (lf 1302673)) (node (lf 11511308769138242404404) (lf 8265042170506912530496) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1108007568553951430) (lf 1130517866820010022) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3440925) (lf 909828284765110294) (lf 3440925) (lf 3440925))) (node (node (lf 120407194837147) (lf 7896161312436369653788) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 109958679838792) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 1130525566220091472) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342681) (lf 765702102512386084) (lf 3342681) (lf 3342681))) (node (node (lf 99517413499013) (lf 7822239241346715402292) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 1117015860944175200) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 7305739390291907379208) (lf 15906480301) (lf 15906480301)) (node (lf 1116978478823964700) (lf 7674755362948341383224) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 2483200005) (lf 9060728944) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 9150620988537844842550) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 138003608223766) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826438225983) (lf 6272586620770541846548) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 112160387498060) (lf 1543675923) (lf 1543675923)) (node (lf 12953526425) (lf 8412697187890150195264) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 1130534359763107882) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 1071971067906097174) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 85770363551772) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042086981) (lf 963886876006727764) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 6789068426640514777096) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 8191183122324250886182) (lf 3506533) (lf 3506533))) (node (node (lf 11879637129) (lf 900818889037381684) (lf 11879637129) (lf 11879637129)) (node (lf 58829979623499) (lf 1117019159881777254) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 891787498916200456) (lf 16040902862) (lf 16040902862)) (node (lf 1116991672963498036) (lf 936853182003937342) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 1122313) (lf 85772108546076) (lf 1122313) (lf 1122313)) (node (lf 1387137825643986964) (lf 105560632983610) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 137999849668640) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 7305676346494193844244) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283283) (lf 1117012564556841050) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 1035933475868033088) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 1130507972423172152) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 6789167515727921758234) (lf 3547567) (lf 3547567))) (node (node (lf 158336117375009) (lf 864785693569187884) (lf 158336117375009) (lf 158336117375009)) (node (lf 7822338331541218279556) (lf 1117009263874408532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 6051225685288554807304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506547) (lf 999890383050309670) (lf 3506547) (lf 3506547))) (node (node (lf 3959791659) (lf 1026919679543509044) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 1130496974085505032) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 7010429357724455305228) (lf 2023651) (lf 2023651)) (node (lf 954868683179196480) (lf 999910174259609674) (lf 954868683179196480) (lf 954868683179196480)))) (node (node (node (lf 1206988891270258692) (lf 900819991233364022) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105015777091751) (lf 119853881704506) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653250196) (lf 134701180977188) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178773) (lf 891797393312530454) (lf 3178773) (lf 3178773))) (node (node (lf 152835740327954) (lf 136349643423864) (lf 152835740327954) (lf 152835740327954)) (node (lf 35738356228145) (lf 8043744296414825070664) (lf 35738356228145) (lf 35738356228145)) (node (lf 1576329145255452762) (lf 138001460691006) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3178833) (lf 8781541976481743814682) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275619) (lf 981879283881033772) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 117656200806486) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711999717) (lf 6272640657369000624136) (lf 16711999717) (lf 16711999717)) (node (lf 10201686074) (lf 891809489148756016) (lf 10201686074) (lf 10201686074))) (node (node (lf 97318390292645) (lf 1116992771199549494) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1103512759717183496) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 7231817308207136849932) (lf 8121147495) (lf 8121147495)) (lf 963886877550231636))))) (node (node (node (node (node (lf 286739) (lf 1117009265149542484) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 8265006136212335362102) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1130488178260787212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 828739301008474124) (lf 8523800631) (lf 8523800631))) (node (node (lf 112710479126669) (lf 100065759592502) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925158) (lf 125352782102586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 1130500274633703462) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 828753594659684374) (lf 3211543) (lf 3211543))) (node (node (lf 10268868744) (lf 819740902544556060) (lf 10268868744) (lf 10268868744)) (node (lf 4362477601) (lf 8265123239698251857992) (lf 4362477601) (lf 4362477601)) (node (lf 123710025162959) (lf 134703328460868) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375445) (lf 96762929217568) (lf 3375445) (lf 3375445))) (node (node (lf 10773348923200854310916) (lf 1026915280557473836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 1035947768579670106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711983305) (lf 7674593206973476683784) (lf 16711983305) (lf 16711983305)) (node (lf 123155503964256) (lf 8191210153817619808312) (lf 123155503964256) (lf 123155503964256)))) (node (node (node (lf 1597587) (lf 123154363039840) (lf 1597587) (lf 1597587)) (node (lf 909351) (lf 963870383332311094) (lf 909351) (lf 909351)) (node (lf 62128917192777) (lf 1130534358286712852) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056413) (lf 7305739392490930634764) (lf 2056413) (lf 2056413))) (node (node (lf 1695879) (lf 105563317846080) (lf 1695879) (lf 1695879)) (node (lf 106115288719513) (lf 9150503900445091135552) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526963769431) (lf 1130534359494672422) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 909831583300042774) (lf 3244321) (lf 3244321))) (node (node (lf 981871590588432522) (lf 963856089681149980) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 954875278705459276) (lf 14161584323) (lf 14161584323)) (node (lf 15101313244) (lf 630578716099051528) (lf 15101313244) (lf 15101313244)) (node (lf 3162463) (lf 6789167522324991524902) (lf 3162463) (lf 3162463))) (node (node (lf 3691307043) (lf 819754096684089396) (lf 3691307043) (lf 3691307043)) (node (lf 13490512069) (lf 1035953267077333092) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574823) (lf 7305766411889671651336) (lf 69826572574823) (lf 69826572574823)) (node (lf 954857688062918700) (lf 999900278654959672) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 13221568645) (lf 810733705034629148) (lf 13221568645) (lf 13221568645)) (node (lf 12148170915) (lf 1116992771199991862) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 1130496975293464602) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 991345) (lf 8781343814799604269076) (lf 991345) (lf 991345))) (node (node (lf 14161191059) (lf 116558434009172) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 8412724209487914467392) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350219) (lf 1103490772168654896) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506485) (lf 765696601867157530) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651873420) (lf 819749694074175532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542276) (lf 693629111150755848) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457383) (lf 855775194571587622) (lf 3457383) (lf 3457383))) (node (node (lf 11879620745) (lf 8265096207105371308084) (lf 11879620745) (lf 11879620745)) (node (lf 120410416455883) (lf 1130480481410842632) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 8191291192222633558024) (lf 974899) (lf 974899)) (node (lf 1008906381418037302) (lf 8191246189211708604484) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 10268778629) (lf 963864888458526764) (lf 10268778629) (lf 10268778629)) (node (lf 9002857885867424759972) (lf 1035940071326974010) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257522516036) (lf 138002265882656) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178761) (lf 828743701202665492) (lf 3178761) (lf 3178761))) (node (node (lf 117110136316053) (lf 123155503890528) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956087) (lf 105561572900928) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 134702523154488) (lf 15101305037) (lf 15101305037)) (node (lf 3162439) (lf 7305703371390492999706) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 9150566962934502342742) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 7010456377123196321800) (lf 16577847527) (lf 16577847527)) (node (lf 3449251) (lf 855777393594843178) (lf 3449251) (lf 3449251))) (node (node (lf 11544125578) (lf 98964503085108) (lf 11544125578) (lf 11544125578)) (node (lf 121510062301387) (lf 1103486371437723656) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056371) (lf 666609716570521612) (lf 2056371) (lf 2056371)) (lf 1116998269764829248)))) (node (node (node (node (lf 1138821) (lf 117657073172566) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 864791191529979958) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 1130507969470382092) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 738667310608580620) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 116558433779770) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974220161190) (lf 7517061178) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122609976631495) (lf 1130507971215212582) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326231) (lf 855777391849848854) (lf 3326231) (lf 3326231))) (node (node (lf 101165338624136) (lf 864776897878818844) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115557171377) (lf 1008916276150272072) (lf 106115557171377) (lf 106115557171377)) (node (lf 1008928926708973726) (lf 1130525565549002822) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3490133) (lf 104459510726688) (lf 3490133) (lf 3490133))) (node (node (lf 99517413499043) (lf 9150620983040286703660) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 119855224062042) (lf 40136939708425) (lf 40136939708425)) (node (lf 136354878750920) (lf 8781415865796572561416) (lf 136354878750920) (lf 136354878750920)) (node (lf 136349643497592) (lf 7674728341350577111096) (lf 136349643497592) (lf 136349643497592)))) (node (node (node (lf 872488965) (lf 125353654730852) (lf 872488965) (lf 872488965)) (node (lf 7583834161) (lf 1008906379606097974) (lf 7583834161) (lf 7583834161)) (node (lf 1513271053890756680) (lf 138000118136854) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007229) (lf 8781478918390379118604) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 1008916277895102536) (lf 11879456909) (lf 11879456909)) (node (lf 136901614297241) (lf 954868681635692608) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426865737) (lf 1130507971483648042) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 1071964470836232214) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 1008892085954936860) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1026932872743518284) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 6789032397843495747592) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 792724799788285990) (lf 3318163) (lf 3318163))) (node (node (lf 15503646887) (lf 8265006135112823734324) (lf 15503646887) (lf 15503646887)) (node (lf 13490512009) (lf 125352782200932) (lf 13490512009) (lf 13490512009)) (node (lf 7449960551) (lf 7305793433487435923464) (lf 7449960551) (lf 7449960551)) (node (lf 94567060602924) (lf 882809986475393086) (lf 94567060602924) (lf 94567060602924)))) (node (node (node (lf 11074183301) (lf 963856092365504540) (lf 11074183301) (lf 11074183301)) (node (lf 819754100241744018) (lf 954868679756480570) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6107619411) (lf 1130507970409906202) (lf 6107619411) (lf 6107619411)) (node (lf 925761) (lf 882786895388737556) (lf 925761) (lf 925761))) (node (node (lf 1220629) (lf 1008923974476496982) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 9150593972437638709312) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 1130517867491098672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359035) (lf 7305649328194964455450) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 819749698637578284) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 1026937271729553492) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848296484) (lf 828737101985136648) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457387) (lf 7674728331454972461094) (lf 3457387) (lf 3457387))) (node (node (lf 12416589961) (lf 963869283820683316) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 1130488177992351752) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1666396739890462770) (lf 5682263784414951669772) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1116992772475125814) (lf 999906875724726340) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 7379382255801213173892) (lf 900818891721736244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9002857885867424645268) (lf 116556688949306) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330785941) (lf 1130496975964553252) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293449) (lf 7674737328758622568468) (lf 3293449) (lf 3293449))) (node (node (lf 6641530511650192507012) (lf 125354527146084) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115691372703) (lf 9150503904843137646664) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832738461) (lf 1130534360702631992) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 8191183115727181119514) (lf 3342663) (lf 3342663))) (node (node (lf 11476983971) (lf 9150539918246993887276) (lf 11476983971) (lf 11476983971)) (node (lf 1468229558448218178) (lf 1008923972731666518) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15503777959) (lf 828737101985218568) (lf 15503777959) (lf 15503777959)) (node (lf 3416479) (lf 7305739412282139934768) (lf 3416479) (lf 3416479))) (node (node (lf 26941055131685) (lf 900819985864540214) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 747674506507763724) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 963880280480464968)))) (node (node (node (node (lf 1138823) (lf 1008926172627337306) (lf 1138823) (lf 1138823)) (node (lf 401451) (lf 900819989488533558) (lf 401451) (lf 401451)) (node (lf 16040714443) (lf 1130534357749841932) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 6789167508031340363788) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046286980775231620) (lf 125354526933050) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524816023607) (lf 136347898544186) (lf 66524816023607) (lf 66524816023607)) (node (lf 135254830145746) (lf 1130512369261789222) (lf 135254830145746) (lf 135254830145746)) (node (lf 3277083) (lf 96762929217558) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 900805694897848348) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624272048) (lf 1035937872572366920) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 1130517869235929162) (lf 1843297) (lf 1843297)) (node (lf 3211609) (lf 747687704002871332) (lf 3211609) (lf 3211609))) (node (node (lf 12148056197) (lf 94566456623148) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852101) (lf 1026943868799320160) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630361895557480490) (lf 7453277314084833198088) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 819740903416971292) (lf 891813887195267128) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1409392645) (lf 9329164394) (lf 1409392645) (lf 1409392645)) (node (lf 106114751766673) (lf 9150611981338590085174) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 138001460477974) (lf 123709085556937) (lf 123709085556937)) (node (lf 1126034063100707004) (lf 8781541968785162420236) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14027202705) (lf 109961364357192) (lf 14027202705) (lf 14027202705)) (node (lf 12416622745) (lf 963875880890449984) (lf 12416622745) (lf 12416622745)) (node (lf 12691900403601495457864) (lf 1130517867088445482) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309863) (lf 1071965570347876374) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 1026906485403975708) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 112158642667596) (lf 46734412161093) (lf 46734412161093)) (node (lf 106993846205060452603936802) (lf 5682263782215928414216) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3375461) (lf 7453313359374526644262) (lf 3375461) (lf 3375461))) (node (node (lf 11208532105) (lf 864790092957876276) (lf 11208532105) (lf 11208532105)) (node (lf 14027399305) (lf 126452293779558) (lf 14027399305) (lf 14027399305)) (node (lf 16040902862) (lf 8191237149027105013768) (lf 16040902862) (lf 16040902862)) (node (lf 94567060717612) (lf 8191246185913173721150) (lf 94567060717612) (lf 94567060717612)))) (node (node (node (lf 1122439) (lf 1035913686403563548) (lf 1122439) (lf 1122439)) (node (lf 31339638464533) (lf 1026926274868150330) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1130525562596212762) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 6789140490831622602772) (lf 3195139) (lf 3195139))) (node (node (lf 10182981059645083369476) (lf 1117010365533585494) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058205) (lf 1026926276613275712) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1103512762401538096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506491) (lf 7305658335394219212826) (lf 3506491) (lf 3506491))) (node (node (lf 158333969637404) (lf 94565114003500) (lf 158333969637404) (lf 158333969637404)) (node (lf 117111747289221) (lf 1035944470984310868) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074083391570215076) (lf 74772696449032) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391859) (lf 8191246172719034187814) (lf 3391859) (lf 3391859))) (node (node (lf 828759099600830600) (lf 9150593965840568942644) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 1103473177297993736) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 6272559594774731063308) (lf 2007251) (lf 2007251)) (node (lf 9060614202) (lf 999907975236354118) (lf 9060614202) (lf 9060614202)))) (node (node (node (lf 1663115) (lf 98966247964724) (lf 1663115) (lf 1663115)) (node (lf 31339772698647) (lf 117655261069370) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364884) (lf 1130507971080994852) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244301) (lf 999880487445659668) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957683957892) (lf 10201579626) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565935550622) (lf 954873079682203720) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825498701911) (lf 1130514569895690302) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195211) (lf 7453376403172240179226) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 963864885774172204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 1035945570495938646) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 74772696530952) (lf 131407143297191) (lf 131407143297191)) (node (lf 94568201642028) (lf 8781505959779352690736) (lf 94568201642028) (lf 94568201642028))) (node (node (lf 1351106279510458404) (lf 1035927976698921014) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121510062301325) (lf 134699301928968) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007221) (lf 6272586616372495335436) (lf 2007221) (lf 2007221)) (lf 109960223506504)))) (node (node (node (node (lf 1204363) (lf 119856096591962) (lf 1204363) (lf 1204363)) (node (lf 352295) (lf 918834387998048310) (lf 352295) (lf 352295)) (node (lf 1712209) (lf 1103478675661520916) (lf 1712209) (lf 1712209)) (node (lf 1693419988264353848) (lf 765688908372852748) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1695889) (lf 10201579578) (lf 1695889) (lf 1695889)) (node (lf 1405189058732695606) (lf 900825486107148352) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 53332287348821) (lf 134701315194918) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 936849882931986454) (lf 3490077) (lf 3490077))) (node (node (lf 711654513434574986) (lf 8265096193911231774748) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 109959619362888) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 1103512764549021776) (lf 6510338081) (lf 6510338081)) (node (lf 3359067) (lf 7305703376888051138596) (lf 3359067) (lf 3359067))) (node (node (lf 125906229502117) (lf 8486322028001467220020) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460473106039095364) (lf 123153758945376) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130307430383788) (lf 7674674271766769500168) (lf 130307430383788) (lf 130307430383788)) (node (lf 85771236130844) (lf 909828285704781880) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 4630683653) (lf 9329164400) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 1035927978309894198) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 138004682096662) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1040505) (lf 6789095454835348815892) (lf 1040505) (lf 1040505))) (node (node (lf 1812111379) (lf 963886878691082324) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 8486484164185122619456) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 1103483075587145776) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375413) (lf 122052099637270) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 1116978477548830748) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943860034904130) (lf 9150548947436481200212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 8781478932684030279718) (lf 3539301) (lf 3539301))) (node (node (lf 1450151) (lf 9150485879449511854132) (lf 1450151) (lf 1450151)) (node (lf 58829979607107) (lf 136347495825514) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584211025) (lf 8191246156226359771144) (lf 7584211025) (lf 7584211025)) (node (lf 900819990092513334) (lf 999903577189843006) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 17716813828) (lf 810742501127651372) (lf 17716813828) (lf 17716813828)) (node (lf 1387139475112755220) (lf 1116998268757737530) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698569923) (lf 138000118136864) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 6789194534027151147028) (lf 3260675) (lf 3260675))) (node (node (lf 99516339658901) (lf 119856969007194) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738356244535) (lf 105560633327680) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 1103489673193881656) (lf 14832853205) (lf 14832853205)) (node (lf 3178821) (lf 7010528444612839030810) (lf 3178821) (lf 3178821))) (node (node (lf 1297089473536073756) (lf 864785693971841068) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 8412634141899923931268) (lf 116556689178708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219142) (lf 6125012661583527231496) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539315) (lf 6789194546121779052586) (lf 3539315) (lf 3539315))) (node (node (lf 7181017131) (lf 1035926877858742324) (lf 7181017131) (lf 7181017131)) (node (lf 44535388872717) (lf 1103478674856214536) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635)) (node (lf 963875882433953856) (lf 999913472794493008) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 1207006483456303108) (lf 954863186761908278) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 135802505339063) (lf 119855223881786) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 1103512761596231716) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 84668301131798) (lf 3195157) (lf 3195157))) (node (node (lf 152837887811602) (lf 7895981168451274506268) (lf 152837887811602) (lf 152837887811602)) (node (lf 35738356228129) (lf 8265105225299742343240) (lf 35738356228129) (lf 35738356228129)) (node (lf 1576329145255452758) (lf 1130525565012131902) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3211601) (lf 828753594659684384) (lf 3211601) (lf 3211601))) (node (node (lf 29140078338053) (lf 981879285223211052) (lf 29140078338053) (lf 29140078338053)) (node (lf 7896134315035445444742) (lf 1117010363788755030) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023753) (lf 6494001586253917896712) (lf 15504023753) (lf 15504023753)) (node (lf 105563317919808) (lf 936845485422542896) (lf 105563317919808) (lf 105563317919808))) (node (node (lf 97318390292621) (lf 100064014319670) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1130534357481406472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 7305604284502109274124) (lf 8121147479) (lf 8121147479)) (lf 1008922873824018516))))))
set_option maxRecDepth 524288 in
private def p28346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423615282f88cbb1974335805ea11723fc6225089843a00f2843c0a905f14216570863f15c5420e15e82ab05e54206018805ea0d300f410e9068a0ff32642ae8d08a0fb1db433a507b8a9219962e786650e6d41e6025808ea0ef16945c4507580e201040475073951a1694544417d881605f2838c7610dd5334e2418cd282fb01c4311817ca0df0c64179506d864212241b9506b804a07aa834c03d0cb2419e1138c868d2f00bc02f4659807a088c34b897303ca196401e50658176030447f8c46a0c3017c00080fc9fe327ec4a581e114811af63b086888cc7198c35e49898ed61a1234bc07114fa00f41118658820712240814659843a32a232ac7510d2d00f63148625007a1964038898912b619541068a7d82de07aa32ac03d14fa256c4c48c8104e230fc7f880fd0d0a195433381bd17fe4176019805ea03b15641b94ff18176030447f8c589a27021c3514c17861a09f4179495b994e196401e895b19b207fc10f8cbc94fb08d417949898cb200f41008205197a085c66c497585f20a7417a4659807a18a4312897500ea028432c821292eb00f44b986290c4a25d465e8213043e06cc6534659807a25cc6358c1703da0bd417d8659025204b44b58c588cb3055c35286590cea01f401781c717fd25fe3b6869292eb305c01e897318d607b431181fd03d632040128029007223fc62c812d00fa19cc32a869112ea0bd4054815107aa348c61f8d1b0182130408d4975807a08d44b9c6290c4a084410a897180ea05a40f5495b8432329a043c76b0dcd00f601e81e5197a31ac043809d02a205346918c3f18b2256c060862303ba077c548811914fa1a4427a865512031a8c0ac408792020be41388c6b0c5230fc17a82fb0632021c07e86850caa1a8c0ab812912d631644ad812d015e305a4b5c623024701cc091495ba0ce04b40388c1692ab179c2ed805905164192480c1e5197a240466c830d05e609f410f8ca692a71954333805e9203079410b8cbc91ff053482c47598d0a1dac33346cb8d4a1ab63b6867e807b188c01e897f0d5a1b2c322895a8d5b188c0f28cbd0bca176c0a8814d1a4630fc4aa8d1b205e1ab2365c6290bce176c17c82a5051606fc18c46ad9a2612742448970807b079465e803d12b2078c4c946658ee21d5231cc2f90b2706fc14542c785f20a76152831883cb01d40f341858c520c620bec3eb07a100f647f803d05e9021e05d80c120b900f617d803d1a4630fc47f90611312188c2f385db05f209c41528cef051601640d681e5197a061462c80c101fa05f418d80871a36060e03b901c810f0efc3d6808682fb1a1c32c86570d0a195433980c102fa00b400581651902013c0258c27182e04bc03e417d85f61a1434386550cb21b2c32b82c703460a740c18c8102fa002a163c2fb04a20a6a0c1c1a3053a060c640408798b20efc19083bb12ae344c4b581150832240404380aa853b18fc14e418599de18a431185e70ba601cc09380110176030c6138269034603f4640868504ae1954365829a807b30fc47f90610c52188c2f385d309f20b1c2608c5900e6049c0f38011004a02ec0618cbd184e0bd417c8271054a040c67782690d0a068c32a8c810d5a059412b803d03090b1e27a84f909e223fc83089890c4e188c2f285db1a3601dc81781e7093a32f44b9895312ea14cc2c9874d0cca1d641638c59024e009c1ea84bf881614a2163c4bf058e18e47f848ff8c52189c31185e50bb6027405080a902a205346918c5918d613e427a84c120ce346c81783d1093a23fc4b9814707d614a23a5c76f0e9525f60e4831892ab316431184c112fa078c4aa5067825204ac0968c27182e01240475065814a0be2831c09d05f141862c4905fa0aa416a82ed05918b1416e4cc864113294166311905780e6049a82ac63f0c8e265a829c5e50bb60e041c18419092d414620c8524a09f16f405482f4a09b17d41a684eb08e9410e82186ce810f0b4c043504b80d60432824c11502651b063b786c08553184c2f882a90c41411e0b6802aa08b17d422884ed01c211da821c7710d7d410622684688e171d9c3854989931219044c3503f8e461ccc36b471f8ee21c7a81ec48b0e0e1c4e3b88712a0770afc18c50398d3a1b0e3b386c29ff700940138542810f13bc04381468bab178c2ea8ffa888f0b4c31b443d887a027c2235037894240d62258466a0670044013835ca063098406280eea0230cac808502f80ee104c19583d4a05b17dc15882cf04cd40ae1688636a053016c1c0861506fd409e37690258ea21a2a811c381204315942b685ee82db05ac0b685ee892b185424a805b08260e0280fc05b08260dfa80ec41507a9406e20e80aaa03317742f484968e4f1dac3935017881e111280ac42920271b9c3b586fca02301dc20983cc8937126c2ef8494a01f189c296500d8a4618da805cbf109822fea804c497092a1854287500580ee0c94802450f881a016c1d283230701142e28780a90a1540062069000a00f015c05a83b300dd40161f2840b0799400e20683ad06fd40061d684449fff13bc16c86369ffb17942eb8ffb85a63fe627786368e731dbc39c4ff789ce18da7fac5ed0bbe0aac7f9c1af05153fc629985ce886b10d421d80aa9fdf032c0904fed88aa115c0154feb82de06c27f3c4a508423f9a7f4c423084e2cb27f3c36b073d) (ReplayFast.packedGroup 6 0x1304651815105c2323a0d2c0a10c46179c2ed814d029e069486381b512ae0a3c6478ca318ba254c80e8c83216a07ac0f68025024a04a4854830113e6321c86590bf0ea2302433c807ca153254c0ab8a890d5242dc3a88c1b0cf242a403e8c0892af42c40a68957195e42c405482290b7232f2866c221042e330a4abc14d015208841118956a19314742448a72836b06940a7814d036a328c67f90b120db088465c45778aee16f20dac1a5029a028431181b5191e31744a9901d190642d40f581ed004a0494094906d0eda19d403e8c09215f42fc10d8c86a0db1a941728156a03b06940a68221191d254e0178031181242a460d41b5836a00cc80e89530dcd31be1148cbc836b05348368291036a42bc637506da162431c0a6906d037242be1108c76a0db32bc13a8cac98df42c465681b518dd4076863814d04e241b480e827521620884857501d81520294050862319ee40bc1ea8cf500520c6c244901d036141b68588111030a05348368591045232ba836d0b1218e053405490c90b7a42c42ac906d0aee33d41108cb0a19334041108cbca18f06940a68c2d186e42c41108c2ea18b14742175061815231ae2b585bc834b0534863822503491a36337868d20c131962dc8c6a834b43140a685e70bb60694147814f0142188c8558c6519fe017c333866b0cda1dac3b087510d0a1a9c86580fd020228b405d84f7219127ce3118a2d05c627ca865c6a90d16028431180fd020202ec27990c9824a04a40ac50c5a18a0534863c225186d43160a680a10c4609e4855805f0cd21db433a8219043e330c65790b5217e07ac0f68c0f004a01f409481249867330c13c8c32a1871af434a4c7198e225c465441fd82d207f2371c7610dc5430636d86eea17f01c40ff81e6a16f02f461650b180ea29f20fec07503fa07a2856d09302ad429e31f8baea11f01f40309085a12219da83cc0c101f9413e0a682f49fe34164061814a99bb179c2ed90ad02091b463b786d09513055c07e8a438d7a1a9a4fcc63f16f126a638289918db619ea4c5c64115c525d603880af040a41e24aec30d05e51c263b787088b27090412d42c784820b2a0c2c18503ba0b1c4ba85931986085c6578a7d0432323a4abc5b91a0122660f58cae8b2718a42c9895d12ea18a42f385db0c4a0a3c1448a7d036a0a9410689568b2725d431485e70bb6189417d895711320a3c1448a7d0b25226617d88991fe22a424aec3151315255e4ab899305c625724c5c89914b525d6314862500ea01c410887ac858f0774163906f1895164e0da820c83bb06142f385db03ba164c4ba90b3029a423c17a828b046a06bc4c885b5214e262a4bac18503ba25d44d482f292eb25d44d4c23503ca311c0df821f188925d60c281dd0bce176c4ba89a183a20a2a4bac2f50142413c53e803d0446311a2c9c1dd0bce176c4c9823505e607442c9489991320b7c1748ae2913329141718a0c83bb07440ee45d38c9e2f020eec6290626179c2ed828903ba174c5068ae305d2226461b45d38bce176c14481dd0ba60b8c16f8a448ba7179c2ed8289186e22640e48cdd0c52174c2f385db04ce268414c86211485226666e8277037e323a0eec6290ba6179c2ed8a9112ae08d452d81dd03a20a244fc82e7186e337413b8293191e26a40d9826683bb2a3c54882f305ea02a40a685b9113200f484285a7035e2a220c2c5e70bb607745488975030a42cc0a6908f051606bc5478a890b6a429a0c2c975030a077444c81bf210b30a462685e70bb63114145827713f125d60c281dd12e93fc617389f892eb2a4431485d30bce176c0e8828913f23fc452d82e7186e337414982771352323c0dc8266830b077454885e70bb606148428975198642dc8588a5aa16f18a418a50b185ce27e40e0828ea10b2a4431485e70bb60c441448a5b13f20b9c66190b719b925d63148a8f04620c5452d4185830a22668418898830b41a42f385db030a0bcc827828a858f18a40a6897483bb179c2ed81dd210a42c4859814d05160bd40df82c6a17b191c5e050bb8c86056285cc1b9051542160ee81ed03ca423c0a6908495c3090412c41dd95c2313c0f681dca16f0c1463241dda16a077465750b580e6079a859c14d05f142c60f681e5210b07746234ae195c24214174883703da079c617827904ea320c857c1c11959421616e86290bce176c85782e3210a42ca857c2dd215d421685882a5055a4212858d0b1148942ce144831314192b8616e8ae105d20b7c5718ff10c52074418a4ff18c520c4a0e2c1c506292b8616e90af05c642bc0f685e70bb62b8414486411fe12b868578ae12163283415f863f14852b8615282ad0c7e2b82857c5e70bb6291414482a5055a2b8c3258bc2a15b426c14450a980e6188c85450ab80e6188c0178031181e3094854c0c3026e0492853c5a700790b1e0a68629058d429612182e90595427620885b88cff19fc3b68668a113311c2c88c52a017402c5e74d17884a0ef468b506fa11208ac314906f211242742f385db0515428e10b90a18432320a84fc41d0a21427611590690c520c648275065997232c48328102a09f0bcc0d7904ea0eb02b483a509b818623fa844d089211e426605485b8a12f188c659902f19614256017807e8d671d8435950938d4e42463b0866aa11702ec060908a8d9f1dc4367508f85ea)) (q (ReplayFast.packedGroup 6 0x3fa653c00500c5320620e8c6a8d1b188c1c9836d0d1a10a263ad085010131961148c6498df103c28a4c65802e16c465e807514fa31ba62ec21b044a321a2d8c41d0b71005e00b85b11a4631741118cb898bb01d453e8227194530ce01980628b6316c400b8c330446324a61ec003191e0bd417d815718b929d603b862314e930ce11085b094eb102c05b8c6507a916c63118c3d205e005c00185db0bca31d46498c81216230cc65782f905ea09c417d8c2f093a317c06084891512045453a85b114f13206640801718ea324c61e80770006079c0d2821d044e0bd411a8c86992700f46804c81802e32f463bc227190531d600b8c7512a742c44a94c75802e31be16e81a498d300bc0404c3d8982005c68d8c6900ea30f2634c223196530f653e8909844e326200bc909213a005c2dc4c0d864229ce1c9836e802f005c68e841b1a1e303467f800305f20e4c00b8d19064229cc13886ed0ea21a2c83c8c38981b005c0518c6f20d929ce1b781178ab216d200bd09d0b72005c26086270bb6179420d84171a12127461c8c0d091213d42948a72802f045408b8017187a000c63a8cff05f20bd413882fb151231a2632c01d0155005e00b8909882e16e200bc0170982045c08a8003187233dc17c82f504e20bec5448c66802f130431182c518ca006c00b801d014e07ac4844c75858a32e403a8c6f94fa08946514c65858a427426080030c4e188c3128c4d00ee105c1e883d500520c94204821b015607ac0578ca8989b32cc03a8a7d044a326231dc2c50c7530e661e84c1187130fe61f8221044633d42bb8d00987f42c46578cb10aee254a612c953184930ce84b84c11971309665782231a01306e62f812b18391d5e1c980608007000c0df8756981b179427885db06ce12743118a7f14f213042448c3893e706148448c5892bb188c31e84c11259254e1108c6e92130f546594899a1221c023abc0030eae226466190610cb118ee2c8863b1521226600190b10eae0884654466ba16219aa3abc003216202a42dc86590cd743342d0c21b195d06960d281b5844e08a464741a5994e08946804003800630b484c8227187d05f62c88cae82a71684834402d8ede1d5c2e74003805a000c054822718c900b662e800382fa00b40018153034a09c41799099194e08d405081e70446320a0d2c15302fa00b4001908b034a31140548a89025a302485f8c83044616e46534153805a02a42dc90688007054c0018219043e31c2001c00304e20bcc31481530632069482e86670cd61dac3b086850d4e05740da86b78432312a0dac151018203fc0da86b5843233520dac62309e613dc84188de82a7000c13b827102a206944ae8c4d19d603040a98c7520ba199c3b5868501fe1214674415383fa087c656402d82fa06940168153043206d46278cc3018241e45448685025204b43b586b5181e199c0308975006631da0dac22502a706940da8152805b06940a9802d036b323c0da8c09215e088464146938c7e297a0dac1a5188a05f4050812d02ae06d435482c50ea2320c33c81e703da1a26017807c836b03043498118805b0694314862704f200b40a38689062a42fc10f8cae805b09e4016417d85f605f413882f3036a09e4344802d8d6a226401686b7005e00cc6078c7712ea086461946b7834a313c06081530c4e188c03086670ed61a1407f847f0a5a142a016c6b5034a313c060815301520284311802d00c2199c3b586530d0a002c07f831b08fe0f542858cf70a2e2422016c09d014200b40178035181e1adc6794909834a313c03086670cd61dac3b086530d4e002c0ac831f121233ca44cc0a102c2059c44c46b58712254c67c86b519e60e6c67e4953873a33f235ac1a5189e0304054809d0d6a03fc342876b0ce61a8c48481590a2e10fc1eb83f5212a303a484c09d014204ac0968c25181e012435bc3f501211ad605480a508fe33f424386b719e91a260d2827105e609e462780c10152029409486b502b21a9c3b0866b0d12019407f838908fe33f4243839b19ea33cc35bc32306fd1ad63148627034a051c13882f304f2313c06081530c46145c285847f01fe1a143b5866700ca33f41c48517015202742908cf9073610fc1fa8cf28d27188c34a86930ec21db434486a501fe0564346c47f0a2e142a0dac2fb02fa09c417981a50c52189c6228c8f01820b7c173889f036a04a40a2811901c21a543498a6f19421d843b686890d4a03fc24f8158836b0694622809d0142189c484812b025a055460d8c09150a01240488ca10a5a0fd421b8c930736298a0bec1a502fa000c62290790d0a1dac33381b520ba31b20dac09d0142017c016802f181225d40478c870402428a001c1a50432000c62581b5188607f410f8c46836b069405481630d1a089c3978c590d6e27ca001c219036a41e4342876b0cce000c34b8c0c800741e434587510d6a1a143b586670152087c02f8227000600cc4a989f38356255e2ac85bc92a732f40fe8c8082fb05f43148627034a051c0dac1b520f21a143b586670d161d4435a80a900be086410f8227000600cc63881ab217e15642de8cbc836b069410c821f189642fc623417d8c52189c0d28147025202a40508623188a030483c86850d121dac3b086670d2a046408d81b5193240bc1e8817d07de325c64e8c9307260b8601a8060836b) (ReplayFast.packedGroup 6 0x86c625466b8c52189c3118b62877f005c4f942eb985e2a2462f41a5837e069400b80030c52189c311909d05d6313c67c807312d6049c00c80c31522005c61b8c4f2156105c20e841b19ee33fc67a832114d50bae2dc83bf213a188c2ed85e5083a106c335868b0dde30ec24e848916d20bac538466b8836028c110866a8d17105c051868b04421ad2345c6e72162107405380a30006188c5c28127004a02ec5c38559181a1bb41108751197230bc3458a7c970f179c2ed81b103760a225c2c6e72162005c1108c468dcf028c00186230dce049c01281eb0442089464146e7802e089462243bfa13a005c00186290c4e188c3738c4f19f201cc4b581270032030c5488017186e313c8558185082e107420d8cf719fe0efc67a4b6380e625ac093801901862a4654880aa8dcf08843734a7d891203fa373d09d002e000c31486270c461b9c8588cb7188e01cc4b58127018629f46808a91815e052a53ec017188e30bc31180730006049c0618c1d0062061420b841d08361ad465c866b077f0efc535c39309122646030836d12b7021c33346e78b72028c11286e68cd7005c001862318a219ac65846e7802e000c3118c450cd6320a35ac0170006188c6298cb30cd741ac09341538602294a031c2ab050d005e0a9866b20d2018c10b8063002e427465b807514fa086464e466b80c6054c3358a6a80c7054c03186b520d1018e0a98cc300c61ad60a98017213a333a00bc153002e41a400b8a91002e0692031c22919b1005e00b815300c61ad48588c6b0836085c65846b582a6018c2dc841b0432325a031ccc9083616e2016c55f005a1d0a00bc153002e188c2f185db06ce018c4c8865912b615ec37386b5190e157483b8b849323018c4c88a91a16230924c8c06303491b9e2e086b480c716e40a9806321621b9c32c8c248dcf105c20e806321620e4c1b38153002e000c31185db0bca1b9c17c8271093a264410b8a9116c6078c5384a9199a633524c8c367197232cc617832120ca122434790c106d91b9e0a990cd00c642c44c846b58c462e3c5c585ad170d018e0a980630d0b0694342895a80c710740a980630d6a328a031c15300c6076408bd0a3043e321a031c41701460e4c0a98a9103d605a45c48219193231b401980630cce1dac37381169713054c6658c71064200cc03186670ed61b9c669836c952342846544a6b82a629ac6478a7f8432330a535c15318b926460a985a18b4232a237bc623058a18f453f46ef883a104468e41b5893214520beca4302b9054e0df80030bce176c5358153036a33e405b80170006188c37b85b919261bbc67a805b205e33dc055862300ea05f440c46ef9926323c31185e30bb60d9c37746f782a606d467c8c8f002e188c2f185db081a104467a857b0dee324a377c57b0ded06d637781b492bb02dc33a4909825a257237bc55d170a2e242d28b868ddf06940a98411044a3272346c6e903cf1db437b415382a6107c00186270c46079c29685108ceb01d405543d180ee0f420f3c153083a06920a9c1b502a6079c67a841b0349079e0a981a50836089464b415382a606d62dc81a482a7054c64781a5002e105c67b8321036a045e08b8c0c836b1ba43b686f707820f6c10f8c0f217e32ba0a9c1a502a6089465184831941054e20b80a3072608841128c4d19060c8485f81e706da30240f686ef07b6264463440178cea054c00b81b518d6196200bc1530c46005c00186750a22044402e86290c4e06d460b900f016e043468080710efa051c08a8774836b19d43468c3f02a724240da8153036a2a2e00185e70bb629ae17a82f914d30c3414541b5836a242633a8c650b72324a3cac7950c7e1e42375cca706d91a36375867518ca1a348588c6b192619641118cae8d1b1bac33a8c650b721a32375c1bf0cea319400185b919261bac4844a678c46255603b83d49213088c11381a505ea320c64e830d00ea02dc4aa80aa8dd7319433a85b919261bac484822314d1242633a80170c46000c28a847f0a22145c63283670b72324c1c985db0bc615ec1b88a670dce04543b586a3121129a61b3862320fe157403b83d5190600a40f54a67a0e60dc4809842e8dd70e4c63283670cea16e464985db0bc615ec31180170006144428b851508fe0c841b686e70ed61a8c37e842f08520ef437581151213089c61e46eb9522169c533467598ca005c20c8675083a324c37590b1044632c2375c017083219d4632841d1926089c64b467598ca005c2078675083a324c37590b1044632da375c675002e103c632841d1926089c64e467598ca005c20e8c930446005c20e8c650cea1bac8588659195d1bae00b841d0cea3194346cc930d0b08748334675802e105404f80a318ca000c33a90b1196632bc19082f905ea09c417d8c5f185e030454480fd025204b460d86850d16302c024876b0ea2024437e86ed07ae1a3233acc65002e107464984150832103c2f185db0af619d453489090c4e189403c83db080a1baa534d07f14cf41cc54546eb94d229ac2d68a668ceb319400b841d1926045437586751213242485f8c769213319400b841d1926089c60446eb98ca005c20e8c93082a242233ac02f06420f6c03f86770cea1d843b686eb0dfe1a32680c059015533f61cc842899e70c0452d4ceb80ca32f6849815c98cb08846324cad8182))) (q (q (ReplayFast.packedGroup 6 0x2f1e20e85ba97170c8c1d3837e97131a0433b4b8780ca22642144b85873a14840328b69a12605623a4d0910d021af43a4806096c709041644a9187be01fa545c4eb08ed1d76225875c951310341bf4a7f8a42056232fc0ff204a197a53dc40d087d0fde04e82f4827f02c409f83f7012129d6014835e94e317c431b4a438a3612140ac8a4301fd29ae23280d48ee303fc861811a8edf13ac31b476d82da068a3b5d09100c11d9e20d876186460e023afc39d0ddd1d7633086be841f0c741b7420b841e18cc105475b86460e9c1b046fd8dfa10a23a9c12b00621ad23a8c0b107ea024a3a7c32306c11d2606a84a101fd0ca619483270bdd0a3602f875920f10a1614285e105191d1602d9022892b125424b473380b6414a0d2c05b03491c663b387448df31dbc37c465b8ec2196a37ac7610e311ac63b086b08d031d8434046538ed6194a36ec76b0de91b6636e86d88d931b7436446bb8dba1aea350c6dd0d411c8e39987228e1f1ccc38746f38e661bca34fc7330d3d1d1e3a9874e8e831d4c3a346fb8ea61bea378c7530de11cee3a9873a8cc31dc433047318ee21d22397c7710e811b6e36d87308e3b1b6c38e47058db61c12372c6db0dc914de39785368e5b1d44396471b8ea21c6a366c7510d991aa63a886a88caf1db432b46e18eda1b82357c76d0d5d173e3af85ce8eab1d742e747358eb6173a330c7550b9d14de39a853680171984005465f8cbe002a32dc65b0015195e32b800a8ca7194c0054a69809e40c252dc05b2005295605a9000879b01dc1e6409780e2025a049c071012509ae2fb826a84db17dc13643cf80ee0f3a1e9c07707a506c602c81b083d701d40f541e980ea07a223bc5f508ed135631184d489af188c26b44d98c461362269c62309a50e0602d838080df015c037409180e20242047c071011d025603880948aaf17cc2ab447d8bea11f223cc5f508f111d62fa847488f717d423d42698bee09a2137c5f704dd099e2fb82668c4317c43104a5380e63fba090c0730241047e039811e824b01cc09244db8c46136a1c1c05b07050e1602d838486ff016c1bf49f38772073a4b5c32b203d254e02c8fea925b000c5fc490980062fc2449c00317dd22360018be490c3000c5f046f780062f6235cc00317991ade0018bce8d6b42b402f46918a420e74675468b87ea1102335c6c50b431d4c35c41438b3218da0a0c1430c6a05021c3c59d07fd0bae13c9078858b016c1c341fd83fa3a2c13a8f3683fb09e41398e9c839f045c2f385db12a6045c0e782f303fa074c17541cf8bb6179c0e7828a83fb08d40f241cf858a045c18682f502a216840fe90bf03ca07b40e78003179e2f448058bd5178e030401c812d00fa046c339863b8ed61a422d0c1cf05d7000c5ec821f17b90b1661682c5022e0c3417a8151185230e461586290c4e188c85f8147180a04b4485864512590b1610f8c2e822f045c1628cc3043227ca162c1170b42045c62e41dd83ea00e403e4153817a03f208bc1170222005c0ee81bd002e42c40018bf117ba054c2c88bfe84fb01cc0a7818483c7009c00883b306c1077e327815c822f000c0ef811703862f3a0dac02906c5054e2b585b4822f077c08b800303862fa208bc629022e0c540ef90b102a6332c6338cb306020b145308a5b03c632041758d1a82a7077c08b8629062a070c858800317c2054c640827c822f077c001866b03be000c0da811703be06f431d468586f2126231dd0b100062ffc31d8bdc822f16c40ef8003022e19ae0de8be8822f077c0018117036b06f45f8411783be045c0de81b4822f077c858909d037a045a2bbc41b0aed045e0018bdd058a045a1eac047200d077e0ef8c8f002e29fa1dfc4190af50bae2d28a5c84fb000c5ff8bdd17a216441628cf283c7188c5298a610c4e346427a852714a9054e001862317ba2f845e8900b058a054a0efc01718b906d600186290c4e2ffc8058bfb17a21bdc5ee90bf028e24245e341178c4e14a4001862320162fec5fa8bd10a3a29ea00bc003022e005a0d2c0b7081a02aa08bc1d3022d061605b8127881e02aa08bc003044a2f6201ec6230bb617940da401783a62fa2001c1a5022e077c00186b50cb1000e0d2811703be000c17c827105ea0bec85880770c46005c4b581270cd604a405d841705d6088c01e40178006045c0ef8a752162005c0c28c470446078c5348c5883bf045c03b80030c461a2c0ef8127004e0f5420b868483bf1a2c00b86b71889045e0d2811700060be413e82f5216218a418c8623077e01cc0018127017625ac09481a521360be413882f505f6005c0c2805d0c52189c3358cdd05d6052c11181e303be00f44498861213a10740468529111a226c68b8894877f005c0c283bf188e078c84e8a698b7231546208c290c4e176c2f2841d0836315c24e8529219231424a9d04f14d242ca08bc1a50006188c2f385db05ea0be417d827112a601cc4b58127051604a401280bb061a07ac08b82ea92a7005c6298c450432087c1138c4b188e31640fe90bf03ca42746218c0703da3154019905d07b631d2345ca8b034b1a2c0d2895313e716846474953834a1a2c53f45a1a1621682377c5c108551ad620b8c6a8d171a2c4a986b48dcf0c040ab46b5834a3172345c5b9034a000c31180a30d16049c01281eb0b4343342d0468b802e) (ReplayFast.packedGroup 6 0x2b40374ea9802a007401180291fda11e2747c41b07013a0604f85bc9c9b0fbc643c32507992ffe0628013048e03ba461c09b01320c94028802a906f133c8084829827203e2412c52519d610d240fc2d9028e311440cc0c320ad205e20b8333079d2056439885501a2230a407c4510c3217ba406c613055a1882401c33b0b8f14cc2a345c58b8a171c81847d189d214a23e7c3390a8d1f0e31983148f7318cc3188147028a012404947ad809a025a3d4cf271e6e164479f47a18c9a20923ccc5330a92321c39f477d80e201d42cd819f0425136e26d877901420be43be87978f8e0c5a26dc7790f2e136c3e787a10f3218843d680a30142183c3d485bd05f21ee42d682e91d563e2413b8f4a8f331de43d09065014201d43e1879903c20be43cf82e90fa11f0e3bc87a11d3a028c0508073100612f408a82f90a2a1f0c40681e1101e13e441b480d80ea01cc76e8ed304e63b7a401c779101a200c0f0807700e6418440c480da00e137403b80731c99200e3d080a100ea0be43e8cf291d1e09dc7b147cf8f2e20fc05180a100ea1ed441d82f9108616e4401883489b720fc26d8bfe8f970b3c13344db8ef23a7426d880d0c86205226dc4db05a61de405087c585f20c4a26dc47f0f2e1de405180a1004201cc26d850d0f8a183c0d882f90f961f0c3e782e9200e04543cf47cf9f0e3aa413b8f488f971f2c40b84f7103d1f2e27984f910511f1e0e9810c8f8b1de431047c39dde3a0413b8eda8f4300842c181b089b71de423f86210146028403b80730bbe144c26d47978f2e1f1c32187d08f2f20fc3e787790f8a3a7483287970f421f4408a84bd0146028403a80730f86145427c8ee303c21f2a3e2c77900ee01cc3e2906189ba393626c8e3f8bbe188241fc63f107d332621b852c90070ba466447558eaa1fe638784668f9b1c3c3aa479189de10123c5ce4d1c7e04b46ed4779857e1e443c590610f9a0af43bc47cd846a0b44148807100ea084410586310b3a166c0bc86470f9a20ac41987f90c02090c29982b10f762b8436286bf0e7619842a68449066a0cf423a8802a0db1524835c73b0d89419e11f825a8f171e2c830506585a63d12342c6150d09418615e877ca0a7139463a478b857a0ac43c582d318151e2e15f87912006007c15e800f056203bc70281e10f1537ee724812d1ba537d66f68df504f237ea725c22b05ba0c5271ec5330a91381603a8e3d1c0a04b40978e4a9c0b38f403880751bae04ac702504f8c8e20aa80ec07700e6137c80e504d877a165a818c4692047096c80fc6c90e21302e038801f001e01cc6058140a03b114c26c4791857a1e422b1c5630bdd1fa63f486451085404e1618e9c8dab1d1c36a500f85823a72763c73b0a8d38f6038807500e637dc76381311c79402e3a38594a00f207c17487c4904319243238820a00718fc3cf483f8c8e20fa800c1c7063131c62fb8c709fdf05747f5c65d0d4d3e0e22284049ef700bc030908518d13de616983129e8b01c403984e9028d1fb6325863f0fd92ffe5ff88249d5b18d418c4ea78fb6191c3ec4e9d8c221882649c45108ea125c24c8419180905d60b981750bdd15fe64982d901210c9e193845106c615fc1ae465382c6194a602c32318093a2e28d85211b8d398e071826e9a4702bc0ff80929a3b053408f4d1b9f220e647d04d199cca0e647314d1788360e12687c40d08813426022806e99ff191c31f8b2299f333dc67c86410c8a2b9267ccbc50c9e2ba267bc6470c7e192c573432f88b6124419785ee99eb14cc2a64cf389721c743384ceb80b6126a66ec39318820dc266cc39d07323ab232ac6550cf201fa66ad08500f929ae01f8a6a8cff0e6c232867f00c1334e05e80c11b9d19fe33f80d4999f14fc30b85ee999710641c24c9988263262664c1e10b4a3da265cccb90631330e15d8268992f139464b4cb9830a14b265bc5310a9132ce3978736996314c483d4caf89d2149a654c0e7056609a2653c4e508e9328e22c84d481f3030c08f40f381f200440794ca188a611d264ec2c10c4132661958380992f14b42938319030a0c4a1b2c5cb0a990d6e1ad801506c9324e0588092991f01341f7832506b9321e3648258990717ac2ab4c8189be114c23b449d8c32127263bc45108f131d6228847698e30b3c31b4c6d859e09a2633c3550aad319630c849698bf14f429d802a98bb114c2694c5981d609b262bc0e108ed3156068813498a709041664c3782d207a2617c235062107f661b81fd185e3d12262c44d098931460388146989f138426c4c4d809a0242625d07d0dd1311e098807c988b13a40a54c43806a0e3c1b78c4192b6018261fcc3d1efa0e6c7bc4c3d871e0e547bd4c3b89ba139c0908011012130e60208090986f07f47534c2f84f209dc7c14a538b3a101a266c4cd14a530b613a80fc979f01f45e781589857032408f4c2988b2137428084d28aeb15c42ba85ee984b150c2f74c1d89da18da60dc32f065a17ba60bc32906b9303e2068380981703d427681469813114423a4c07848a099a602c3a707012ffe326883a97f70c3c31b4bf9805e0e641ef8bf580c2421403f4bf18e0a10ba5f7c989120106160a8818497d3054480d4be581e203e4062826697c311448264bdd8a4210a25ecc31d06d92f561da835c97a3056403f8bcfa0fa1a925e6c27720f1)) (q (ReplayFast.packedGroup 6 0x9c414648138302097c400d06b0a9d197601780810cba19da3eec389071e0e543f387dd0a591f9e7618d068fbb0e541c780030712016431b87a70fa73d443d9c219187908c63458d390f460e2402d82310f660e6c1ce8d7d1f851ece02d83891fa60e646be8fc48463016c11880591eaa3e5c0e887ab84323df2118c68b0f46000c1c480a700b6015c1cd82311f1604346bc881306aa1e343d5878509521e3c310860f0b761e243c985a71f351e9e053809b07e611023bfc619192508c63d1839b00b608c43bf81d1187d1dfe02d805904323d32118c09b0712029c22083d71a721a2c3d18d850a46000c76181cb07e60f941fa863718d21f4c6c682d90f4e1e343bf82310eed1e9e1c4801d001a03841b087dd0f4e0b0c25787b28fbb1f7425785890fcd1f763ee82311001363e25484a1100936361c4868b04c6006400680f708e20d543d58d8c8fcf20e411887e69b1b029c0528829189e14523e9c263003200343e94c69800618dc13180a500b601646348309061e20a47b98f2d1d2a38847738279005e0a32634c05b03a2388478f802f20ba19a483e8c6900fe07b46c5c12905b536161c4805b1fae0e6c1ce8fc71ce63f523d1cd390d160e2402d80570f4636146de8dbb072e35f46d74d8580ae0e246c28dc5071635f46da4d8580ae0e241c8838d1b6635f6696852c9af300740068e6e9a5b007400684731213139c1ae483180b6015c6ce8da10722367a3d1c05b00ae1e8c6ce8d4f1b4204347ad8e9d1c151e8e3d188309027026c409483181360e24409c0a708811e8e02c80570f461f5e6c481d1043236623d1c7a300b6016402b87d70fc736140e882191b291f5e02c8057071a360c0e882191b2500f605380a500b600f23e9c2d30f6f0af407747a387123b0c1f983f51a721a2c73b805900ae072c3d187b70fa64034184830f1b2208946bf47d380ae242443047b784561edc16882148f6f006c0f4805900ae086410b8d7c8f471a2c1c48ec307e634e473b83e51f12403413181d103960fd43d147af83e207d46bc47a3814a20a405387a308e20d5462785150f573aec409858e8f47029c02b8019001a006c07b82d903d216e43d187d31a5a35ec3d2c1f31b151e8e05282f500ae1ebc3d187ab0f6e1e9417185a51b591f4e05282f500ae1f4c41887d7107a1f940f082e31b191f4e02b82310fa61fac3f181e10b4a363a7c4c0a505ea045a761c01d001a17d42f983609cef0e2402d80571b9236fc1c8838d1b8e36dc739c52713e7007400683f108e60d72484c0a700b2015c00e8a6713e62422737c36106ba16647614e5184c618da69dc64b104534e675f88278ef6208c31f88268fe3016c02c8f550fe23d4a345cd3900b6015c6a0868b0f0739bc1ce8e708d17015c02d8d391a8239cc1c480a70136394c7388107073639a473b878509421e0c6408b890d16016c7218d3b1ca139de02b805b020e394400e800d20a614041ae8b8907ea390c69dc1411a763782729c3891ec534e669c83891ca63d8c73ac395072639d2729c3891a720e3c1ca83931ca639dc05380a500ae39ac0838f891f32320428a4f99803a00347aec58106c1394e73b90530a0239d402b801d001a39ac729810706ba0fd45c48de70282391469dc12d0ee534e602b8d3d00ae016469c821903a234ea7adc4870f09350e6a283911a853afe28b8ebe9d9b17a42ee84989d87006400680f501e217dc7d147f7857a1fda75fc6490ef6190c4204ebb8c2a3b0a705c78f0c7e1e4a6ffc2b701ed356e360825e9ab313ac63a4d2b8b3a40aa3e0c1310f8134a66948ecd025e382a694c131025637fa3f7c4270ef61fba625c32107812e26052801920ad1fde32486510fcd1fd63fa8d2b025e356a3fac131025634a23f9c1810a9d154e2a9835e8fdf192441c47c180fe2e2406a47bf989601fa3c0c59b0c6d1dee3df877b0f021e1c213878c8f0316343c087bf8f821dec02d805900ae0b0c2c68fe31f4e372475f8f5d1fae09dc1c98fbf0f7d1f063bd8f5b05863f8c310805b09361634053860f0c2616ec3e08d591d760e743fa87f30b4e1fda3e0c7c10fde0e447cc4f5b8b1a3d6c3088f569f7f184c157862098870c7462148138c223b0a3f8c05b00b2015c1c8839d1b091f263e4849f09561fba3e4c7f10942202a3bdc7c905861dec40987c9014e026c02c858d03a211147ad8fb79eb208647bf4f5b8f0e3d5c3c08ec309561e0a7abc7870f0212943c24ec380b63ad622884989027029c05286110a251dee3e482bf00b2204c7ae8ebf0f92029476182ad0ef609e417b8fbe9027204c3e48f570586356402d8eb5072a16343c04f578f920afc40984870f923b0c156805b014a01647ab877b04f20bdc7db4ec385861f226acc05b00ae37246ac84871b7d204e02d849b10251f263e486209d77016c7f28fdb090e3b0a3e4cfe3014e026c30786130b1a11147ad8ebb0f913f8e05380a51d3a144a7adc559014e026c02d8059088a16ec7ad8fd50aba3f8a75dc0591d75204e409864310153e6602d80591f323ad413b8f569f470b5c7fc4f898f121e041b587849907166c0cf8c8304cd1f7e32887de9f0f16241b04ebb9eb63e8c13b8eba9ec7029c04d84448dd719b437683930dd53d2630c8c1a9ddf0c741c6836c9dc703d40778edf89da11d276dc4291da71dac3804eab8082) (ReplayFast.packedGroup 6 0x12c4178400d8712029c052805b003a003424d809b06ba320428842f182a60e241788f5686e7006c15d838d0722015c01e8db302c6121c0a980cf07120dcc2bf868b05861e12345c01d001a414c7c3457f80ae033c083878e86e7006c15d8163090e033c257837320a618fc4044373819e015c0838784807b058c15d803d00350bc616188108137016c24d8d5909e21dec3ff84ab095e208a01ec487071a02f4067838900b6015c0838785093613c401e83730a020bc46b880ff0d0e1a3c83e90c101350bc676181a717120bc21b9c7870ef612c43c742f1819e015c3fa81410ee5026e1c68389014e016402b8d8301361e242ae85bb1b71026e053809b00ae15641b98441000a0c841eb88311b620fac69842bb82a6016402b87d682a71abc02b815300360bc415d8da085e315fc1eb816300ae054c1c4888d17c6069c69780371a9e02f46b782f1106211fc33b86bd01fd15fe0b180cf0712029c04d801d001a10fc1ae905305e3015c0a98d4f0036058c06781051eb636820d3c7a7014e026c00683f5087e15fc3e9863682a7058c018805f0d16199c4c4866902c600c400d8395019e0e2402c87531d423cec1788153017a3e7c19081a68ea7058c33389890cd2006c1c9803100b23a7c79c8153017a03fc1b481a7834e195a345c01b071e0e547c842f1803a0034175c3e5200a081e640835c82cf07d403e413b867612847e2401b80b6006c784813b03a23c1209dc01b00b6016410c8f008037059c00d87e302c600c402d813b1d6202f484086670a4a262428b80ff0f923f4a09dc7e302c600c429285170fdd006e0b387f102c604a409d813100b6006c71381d1040d006e00d81670fc60bac04d800d0122023c2ce80a500320484270805b00ae224c1f7868b0c6d0bae04d800d0122023c2ce80a500320484270805b00ae224c1c483ff1d8618da103c05b003208641128d1d1ee504ee095805b00b23b5c77581d104323b9a00dc1670c6a14b40b3820700361f8c0b18031014a016c02c805f0cce262409d8f531d623be40a9875305d609c417d82f11f6504ee3f78787057a0b0c69d87e08037016c02c813b0036384c0e882191c41081e0b38163019e016c02b8f95020a1fbc3c3401b82c604c43f18031014a006429287ef023e016402d8f5300360b640f4821f1ed504ee05280190276047a0b3c389014e026c0b384448407089c10f8f6c82cf1f8c0b180311fd6145c3f18163014a016c00c81590252059c08f8d2882cf04a402d805711260e2404d800d0122139c1fa83eb02ce080c68187aa8407016c02b88930736343404d800d0122139c1c487aa82cf026c094800d011e04ac01880a500b6016400c8203040e047c77b8ecf1dc23bd476b8e7d063e417405e81670cd11f8e02d80570fc636723f7c51d0fdd20c6098807e82cf059c32b47e380b2016c02b87e2900b13b463a47ff8ffe12c440248298fa614b23fec037025e03523e9c01d001a139448447c1806e1f023e4c485094a12a43bd88228f5718dc053809b07f211023d1c1290a4b2da402f426383ea0202118c5a70abd058e1c480a70136007400685250462058c13187a307e20d74272843e8f47016c02b8783857636741cd8f8a85770e541c68d9a84c7058c11885250712016c02b8e671b423e5c4f9838f1f21058e292816309e233ac1c4801d0032003413184e709d213941ae82bb0f0603dc15b80f08577006400687a301ee03c415d8d8f0ffa12bc40847a380b6015c3d18d41073639a23d1c395071a34fa3c1c05b00ae3514738838f1cd5098e1c48f63046314940b184f119d60e2402d801d0032003435787830a56098c11887a31fa63c441cc851d1f8a1e1c239835d09de37fa3d1c38900b61f241cd839d1f863ac423984850ff9098e278852b19d60e2402b82630f920e541c88483071a1ff42398db284c7016413183931eb208640e88f7e8a4b058c27887a310521eac41887d30a4a098a3e9c83109e233ac02b8391090614943e9880a9063016c02b84f119d636ec6de8d530a321214292880a8f571abc2788ceb00b620c43d5839d1d6212143c282c3102214ac258880a8f57016c3d587f0906301641ca83931f6d20a672981630fbb13c4293478380b61f7473a87828fbb016c02b8d431a811f4e28d8d748f47058c2788ceb00b6015c0e887a31b3a353c6d0810d1eb51e8e2788ceb00b6015c3e98f971d3612143d147d389e233ac02b83951d4212243d1c10d0f091abe02d88310d5e0e541c98fa08d5f3e5c1ce8f948d17342c1cc8d0284c713c467580571aee37146ab851d0912202a118c4f119d6016c02b8d731b7a3a2c6a984851015058e1c4868b1a721e8c1188393071e0e5413181630d5e07447d046af87120e4c1c7839504c61f9c001809b00ae006400685230f4e18dc0e8810d0d5e08ec16982cf01dd1abe00c800d05aa0b64077452383a23e42131cd2d1f9e148c7e541639a7214b43d18231072a0e3c02c87d31a721e8c11883950fba01640b18e9704323a320b1c68b0f4608c41ca8ebf0712029402c801d001a30f47b88f2f1e0e098c0e58f210066058c82e86690cda1abc354815902ba0bec6c581ed030e20a42a28ee906be04b41fa8e22987b1a2c3d18231072a3afc02c82191e763c0c0e58f170066017c33686a902ba0bec1808f47014a016441482f11db2)))) (q (q (q (ReplayFast.packedGroup 6 0x27627b6c497093210642884f6b828a051c02480f49ec718342464f5b813e144a374c6ad0dd13d5e38f84c29ea7127c2558b01201e22ca7a6c5a317352db620a83ce96930af40874b3b889a130a57ac01300520d72579c3490aad2a6614c8a0493af12b425788ae938f2d242588afa937f2a6455649b9970611345a347ff8ffe26fc4eb84ab13951ffe4e387ff096226e24e3c9bb095e271a54cc4b1153128c647288b5095623224d6c07100ee02640518f82933b272c4d682971339281e5038a30901f2bd44078af31e992bd657a8f5316d92bd659d8b4709522bd27a9c4a3095e2bfa5b6cb0d09422db27a6cb3f094a2be2797c5350b4616520e2c1c506253cb625384b111593c5e45784a9119d3c4604f850c9e0701cc03881489b0b36142034a3194620a4c5674f0181aa1b2c0ac4ef986aa0c941e74ecf89da3b3a503c2950532281a77bc41b06fd3bd619283d29dcf01240474ee19f9a3f541c78dc69d9f038423e4ca189be3282761c35508e93afe30b85410bdd221614a88849d63137c229847519020c94750c05106bd3a7e32889308e9b0a4c4a647198c2a17ba2b0c2730e9a1c642b04e9b80a6013c23d47f98676200c3fc873c96cf112c5b34e8f8362075a746c649172d3a2e067825c9b272c943218b0c901320246c94e77a04611b273ac2bd063139ce29a85ad15cd39be22c849c9cd30cec23644938c2a0de42494e558096025a729c23f052a0962404c6491011388631f8b5a901719244054e0b8d920972700c23f04b937fe5d8864317293666835825c99d736643258cea9b5b1cf439f86c90e1e36b412e4db1832a08326d6c5cd08d5367605880909b370cf42a34d99928619144884d9393da190c4eb4d919c8e39540968dea9b1f102c1e74d8d8656104c1e749238946248a6c5c4eb07ca102c23a845508a625526a4c2d11a9136164aa840b081135f605482f69af30a5451a4d75854a0a12538c2d114e135ce6b986450c7e2b0a6b9cac50c962e426b8cd6f0c8218fc5ae4d6f96be191c5b04d559aaa19043218b449aab2d7c3268b489aa3354432288229aa32acc3258b6093b327646a886410c7e2e726a8c9d9173e191c5d049d98c8619343248bc493ab35444ea864113b13546321864d13d5353e6a78ad18c92192c31f8ad09a9f353c32286511741353e5748643159d1ff66a7864b0ff9353e4f6864513692b7e3258ade9a9308d410a4d4388b600aa69fd04316c534ee2358d398e1e1cf2698c7650d821c2412d8b598b9a11a25a8cb5116b1346668c8d3c96a3169c5a84d2f8b4a16b458c4d2d8b4a16b45cc4d298b4a16b45a94d2781a22172579c4a709622bca68dc45d0bdd33ae31f891299ab346c6d04ca98ba218da649c5f119f1320e11b821498d331a45598641155d31a6322864f16bd311e2d18b56987f273432089c895cf0dac2af4acd85c629da418cacd0c9e19444184acd95ce190c3208acc95cf2b9c3268ad0987b29dc3278a5098770cec81b4b1d8c9e19444ea49af935e19344d945d3931619142e947738ee62c724c5c98b15bd30e6148862097970a4c8334359852a419a0d0c3590342155a5c4c93f01a22d72420c8410c8218fc5df4841a17a2f0a41cc8390c82191c4204839907a18fc41c4b17962e190432789b6962f27ac32289b2960718fc32389ea93e7207c499c6410c8e27b2484cb970c822e4a418cb9f0c8a2b32414c4ab095a2462413c4ab095a2c4a0aac1550265208e31f8ab0903f27ac31f89e89023030c07b480f895612b424f8b02901718fc49948098c7e27623ffc4ab095a26fa3fec63f136d1fde274881e81af00fc06b42318c0608c23a9c0710ea51fd605f87fc84c700e413147f18bea203a3f7c4e918751f9e01b8c468fc700bc8474153829e054a3f0c14f00791f7e01b88308faf0b3c65447d38c4604940138123015225540a681168efb0b543be44cd829e133209fc049027d1f2602581a28f67147c0ac41fb830207ea3d5c335194d035e23280d68f4f17b414547a3816202523c7c4170b6d1e260a885108f0f013c07b478589ca11da3bdc6090bfe18145de47778ee62c6c2d18b1e8ee7169c2d28b1682c700bc0b1475380ae02b480d46b1873a148421746af815a30e2345c45309a915fe0a780f88a4717bc19484678a8200aa1b9c32315110bc618f83d907810aee2b48e8e834f05bc0f4416399aa017a0a9c415099e144202cc2d519050076026808e8037011c1da806e801b0164006801b02c6054c00e83951d1a074410c8e96803b015c35c83891aae0e441c68d551aa21e9c00e81d11a4e353472987d30a4e015c5e586b9019e40340838d49039604c46a5877303ea0b643bb41678262059a0c3c6770d62061a053c4eb08f502961c58dc681371134233403d899e048200ecec3034d00361c4801d003600341c98395071e00f44148fca807b003400d838f072a016401e8f510a461eca01ec01b003a058c0068389072a0e3c3f3800302a601640d3803d1e06074410c8f06807b145c018803d014a00643d1811e807b015c067810702821dcc098812b1c01007600d8153007a007404d84f1091233ac3c2881105821f7a04dc01b007a00740a9877b0fee1e3a00ec823003a1dea01ec01b0c92209c00ec4f1091233ac405400d8036058c067805705760e441c68487007a36cc1b9800d1016) (ReplayFast.packedGroup 6 0x36643f9420389ca14b4293840f0766110427291230226001c296904504fa37b42938509081e0bec28b83d70406073473c420380ae080c33c86a902b909f61fa86ae840700e4040867503e639ea089c4e5224614b429381d3022506ae096803900fd044e15e840f07660c5c0a88df508a61452003c4e5224614b489082bd0a4e103c1d9805705f6145c0ae86a70d4a1af4359811320f2040407e847f000e385418b81bd046a110413e8347151238b40d589571c5a07941018227044a121c7e04e2d9dae121c76c4e1588e203840a880f91beb0544207865707ca425a32bc40f0881044e27291230a5a448406c80e1057a149c138811306320c5c16884db024d07f61f28440822709c40f382bd081e0ecc0238057037a08d40e3827d088241d41eb834707ca136c09380ab005607f42848161151237d4709832107820f0c0f29099022609dc13a8f290b223d2a089d07d1e3200e432b808100fe044c0f98edc9c27384c79a82791f01384e13b82751e8537d66fa80c101fe38542438e2704ee384a70ace311c2a09cc716512387aa14b2890c2bd0211447e372867a81eb010c07a511d88260cac1624bdd87222f7288dc32516d93c2e15e8c2f85a230ba501ceab03ad26ae28184bf09a5266e4d58a030532266a4d5c297052a26aa776ce2d1e1604c40968e670afe3bb20dac053036a068a88cc05303450cce2f484d509b20ccc5b65117882a0f3288ac5ed0bc2125a394c4fb023625fc39451139fda11d2888c2ef062d0a8616782a0a07f0b3c0cc82a095b7117424c42a18542301a51ed03f0985278651e8adb05262782248c491091e05d2887c137024130162b78c04a1bf00c405f812b0236437c030510d890a435a885c4871ddd049e05a805702a2049a884c32106d9441e05f811aa20b146c0ac467f806219fa881c31d071a440623283408d17137c34550ff82ae424e8498060a1fb17ac2ee828aa1f7090433050bd82ea07aa0b3c03702cd332604690bc9947139c6644c5789da315a0d0c59d0341319e2cc8c668ea705443a9440389ba328a200c4030c62100287cc39905c126463758393204a03fc0048001132143de0229046a1eb139429650f3808601ba878c7390a9d43be16a819104cd43b60688592a1d701441ae50e983d6084a641c0851905439e77982251db131460398c50a1cb01c403b8406a1c301cc03b84d89eef126486684969ed343845098295136d38ce7b48e3303e23dda066c5df0bc20332871ca4b15d20a4c4f64f0f96fe2c942508b60968b2d147ba83051e1d438614b8299134d2a6654c899ca1bf25fc33450ada15a18fc85b4b758bf62dd2622c2d318893d86226846a9e43054417a4f1d80a203d22fec77b0bf907de0f081f6994714046514e238d96035270fc36b16fd346e30a8d1a9c1f383c7b08e2303e63c82707ce0f03de07d470f4e0f9c1e07c478e494785ce0b8c4a3506f90c241bc08b50dd881e144a7f8c6371fe2051a86dc1e105912a4601d8a90a1b30f4c29d83250aad435e05e80fea1ab00a4012862320ae23fc0548a6794ce045a869c331079941ce04e907296eb1dec5ba50cd88320e0281bd0cd13312d9e24d880e968740dc5b38b42a1a3047426a50cf9ee2086479d4f2d8c2e432c2f749ef85c627ba78bcf2d1e2d43365e181e1152d092612382490055432e12590ca8ea301343a8498392ce260c255896ea197093401550c9881e10fa863c8ab095a22ba506ca0d0b5a282a7c2c4ed1fda00ac06d8476938f431c7c289c69543186414549bf937e2a8455884ab159d26fe4df84af095a2a72863cb2516c212ac5d04f85895e12b45874f079f0a3dc41808f0a968b0bf417f8f06919b233446d84f9119d237e46f84f311b1293e5a28b6b09422c2a502ca4f05d22812861cac309ea2b3a85fc0c5018e17ba514c5fb145142f62778a528bfb17f45bb50b7919622dc25088d8a16742cc327864511f542ce4518641114d42b685688c895332a6430d829513390fa61f4863692bf42cc322864112bd42ce4cb864f12c542be32088b6a15b22d425088d6a157200412c50a98c8e2922851c5330f9d42862fd85ff16f918062fd860114912b7e3238ade8b2f07642cb416383ea058a84bc4d90a292dd63018b749e4b19144f645978772165a17bc09d05ed3c8e1ec8eda9e333c6479285911e454256191838296cb11342258b648f3308fc3cc4ab5889a112c55a5043867a410a847c6411381422e5918645153d2b9e2d18ae6a11326540c089e8a10b2c943208b20a0ff41fc5c842ad855a3a72197c5ef09320cbc2b28c0ea10719045bd507f8c822e32514c6050c0e28a283dc4e90a5941de0f386fe9e9b14cc0c0823f1e9941ce04f8514a0c319143278b8e95832b143208ac0a0870cec5775037889a113c59f5031887210cc055488589da11da439c88510e514fe30a85ef08cf14fc2335023868e11ea803c5cd09853fe638286aa9fcb1864155828a9fc726a42144fdb8e3e2cea484c9090c8619345d74a2f8c8228ba7dbd01f08d53e9e7ab86be95db0cf419d8aec9f471f342354f4d8cc21cdc71e475586761d52696cd2d1e9a2e7a7c5c4ed1f153e7e08881449f331bcc39e4f8b993a177c62b4f8989da30227c3c4f509ee2d92466c4f509ee23323ccc1810f3134e62358d390b8d3e0e60d82c49eff34e42a74f7d8b12)) (q (ReplayFast.packedGroup 6 0x103c81484710a1e014400682fb0a2e057c352907d005e01fc1eb835f0a7242fc03e837300b6001c03c810d193a0c3c25a84910056400c3ce4491892205b470744b586e611fc17d815f0d4e1bd423184b50a4718fc3238940865f13942968c9706e611fc17d8517001a057c35386f50d7a001c231832f00e641943cf87d30c7e12d2197c4e502fa149c2968c9706e61404284847f0646103c81482fb0a2e00340af86a520fa1a9c35e8471000e17d440c85230176031407f86b9065d148e03c83bb06e60c8c207902900b6014401586b70646016c028802b06e6143c20790290d72148c248816d17fe352c086830f09991ade23f80ff0002030403e86b7092205b46b081f31ab91f4e6ab8cad1ad91e960038d650f4a325c6b547a585f6145c006815f0d4e325c37a84e502fa14b4293840f000e17d423184bb125a1e9442688b505a621f481d47a5821a038416089188cb71394293852d200a003403c84cf0776196c42e864110b1196e0038d648a4b00e402f44cd807207743d2807c87770b4c0a341db882a133c643417d800e003403c8c4503b6118c28b82fb02fa0eec0af86a70d021fd42668d468777145c17d81db006e00347f5815e83b713940ed852c84f3105464341db800e041c03c8c45001a076c13c802f05f643fa13cd0530fa635041d2884c83b701e462284cd20a60e241b98007020e01e4622800d05f6139428b827902b61a9c352907d0a4a3504017807f00fa149c0f683d709ca103c23b8c811c72434c0608e6d10a20eec32d816103b607a472e4525801a001c829810700f231143e9800d0a2e00bc29247d39a8a34d4243884e8f6f1394293427987120dcc3db400d825204b409890f504f20e24006905306e61f4c2668e45072a390a3e9c00d000e04a40968131099a34da2a9c63f0c8e2df2006c5f509ca43d413c8389000e04a409686b7001a149c207890305f6145c2a982cf05a20c243e94d678aaa44623e9c1290afe0144096810d01de00940f48d671ac6085c6b0455389ca149c094857f0bea43d413c8389000e04b435b800d02a2014417d85170c6e0fcc2a9815d0d4e424435e8df106e61a5c6b48d6d090e1f4a6f8c15108fe1f4e080827105f1154e1c487d30646154a481c30b10f9003613c838921ea001c17d84e5001a0c4c18b82cf05a2240c293840f1be23a7428480b708820d542c781bf1d7602ac14284da9be304a402883890a2e0dcc6f8810d01dd37c6094857f025a02ec3e9815d1be21a9c7758ef10d7a30b26f8c12d025201e40ae86a70d7a03fc2438eed185a3bca481c131025a001c17d8517120634dc6b3c02f1fdd240e09484cd89ca149c2668476801b13942938279071243d4098812d0252001c272800d20a611dc1b984cd0f6f390c69b83951c890036094857f0a2e0bec0038129025a09e487a85f509ca0e2435b840f061e0c54167800d0f6e359c4818efb180a439a481c31505a243d413c8389025a001c17d85171cf20d2c28b846321221bd46f88a8908fe12d431f86471205359e1b38df50002057435390911c620e546b1821b1acd38c602f8d6c8f6f01441c4835f004e1eda006c0510bea139487a82790712001c094812d0d6e103c1878315059e0a4400682fb068e10e43db83890a2e007c05d8df5081e2a2428480aa9beb1f4c0ae86a721221af407f8df1090e3bcc10d8ee89be31a5c6b447d39a8e39fc1ca8e7c861f0c3c43e46b78fa61ada43ec63707e6388a13ccdf510fa039c87a827907e618cc2728527081e325c6b58e231be20c62711c0b7088137c615a88b49ad718fc45b4c97876243d243ec2790c6643d42728df50a4e11c409680070a2e118c43e8d6b062a37c46a38e7f1c5a19b438d84bb096611fc1d8815107e6103c28a8c971d6213626f8c2790c6635ac18c8df500a204a406187b69ad743d413c83f309ca149c20780b70762110243ed0f51bea0144094800705f6145c231887d018603bc6b2c2bd0219357e24384b2992f166c31f8c9690fb04b4711815d0d4e424437a8e2d096611fc2438d6910c70e941b94279a1ea0ec417d85171be238c42728007025a37d429381290bea15fc35b902b0c6e43d420782fb0a2e118c6b68d6505ba057435390710dea12cc23f88631ad60c5c6b181f11ac2069c6af8d471aea0af413c887c9ad7186c05b8441068e0d541f28a890b1e35ac6b485591cf70c841b748638d6e218c73d8bfb021939ee10d8d629acb35b46b383090c3a3592718c4e5000e04b46fa8527025215fc17d851708c638c425d86f51cf31a9c0ae4e3185f6388a716c02f00c1388e6f88d6c9beb37d43c24e15813a02a42204df5800e04c4096812905f6139428b8527099a34dc6f8c02f197b32f40304def91fa37b632088f8992f25a403d8af0840700441014903932e01ec59b46b384860b2a13ec14f023d001e2728007016a14b2127c97f0d4905f605e817c8407009c1af41198052009c08c41ab90b6191c42c417d826200dc711815c8233093c194411382fa03f2003c05709ca448c29382bd000e01cc64b82d30afe4482003c4e52246001c2968113208a09f408c81c303a637bc10c8df08233139489182fb0a2e080c0ae86a520fa25fc2968527022631d407380cf208a403c1d98335025a195c1eb8355010606ac03f800102321acc323864112851ace48189350482) (ReplayFast.packedGroup 6 0x28c46ea81d31c85300e5188dd51c7637740a68dcd1b9e300c8128bcd1bb639160e88e4384323762601c66d20ba374c5188dd50432300a720c3ab06560aea71dca31044a3752601c1c91bb11d663ac806494630b146018a311bc215bc4a982171bad28c651889891c7605340a88dcd19a629f46f44a318cce28c40dc905d1ba5300e0dc8dd3058a070c692803304e2017c3338989180638ee10d8ddc980705346018dcc9c7300cc6e9437189120dc2601d0791b9d30060dd8dda8503088c6f582171bb215ac1404a878366374a2bbc1c3037e06e42b58d251ba615dc6f08a870b750b160df8dd88507106c2db41bd837a0c5a140c0b31a4a087c6ea8033013e300c6008e391bc20b140d8827100be199c11089891bba0404140828308fe3e0a71cc0b31a4a02dc6f28991091237a41118e31978e37aa162c0b31a4a02dc6f28dd10052027c1c082c5071211fc6f38c330a42199c33689890d520884080815d1bba09c417d82f692bb086410f8dd912ba375a711cc1b14b5349e1d58a88951b0cac52d4a0984322822543c9d700660184333808713ea37ac20e84171bd2295e6f189f7221128c60e18d249413070c6ea49f78906379a198c415066127d610e8dd893af0e446f34205840a1d422b1c5670ac5258e1d382ba92b30b64042814a8f171e2c6da83931f951e2e1c5838f1b8912c651890c713ae12c4460415f82be1e2a32dc65b151a0b7c51f495194722b5c16f8a86929f253c50482e914ad253e17382e313e9252632d82e705c627da4a3c947129225441748962928f251c4a782df12b12ac6558891101a226d242fcd2711952116432884501a2217a70dc4e321a12d165a28f069c133b4c2154e07890e0402702c521072210ba701c04901ed2a6602685f30bea2a626fec05101ed2a661928a9888570f642154dfb873a3b4c2174df981ee2f2252cc04d14b137de004836c9a4f349c43d4df5816a43ca4f7c2e713dd37c65128a6f05be2aca6cbca7914560b7c55c44c787da131c13c4d9588a21c626c8c0eb05ae13b47814d7f8896128c234483381a236421aac59906a90506038807302821e6c4198e048fab078403b807100ea01cc03d8e1b1bee0ef408a87d486ab13ac1aa90e49af70d44604477981420be43bc4d6b8b3a3ffa1f1c07b07c535a616884da9acf37ec71d4c4f9c063b140978e488cd719ac0fb434f8b3226b41a790e48ef31de4627482f8c8220ba6b1c12d02b1313e61784da8ef30a943bc48338f6220cc0f087d8981f3264607840484fb009c22f8c4f04fa134a1e3c3c70a06134a6b0c2131abb02bc0484d4d872631e26a5c63f1571351e323892684b3172c12c4d35810e1c52197cd351a8e18fc69a832f1a8d256e4ad91089a8f17c46f74d4590ee190443d46658cca151a6a0c64116c134de2f889d89a6b324c15e862f192e324c15e80cf021d325e0e98318983b021c36f4c078a5a353a54cc3ef06c5288e1fa8c4c8f7f44241ed87be933b2a644ce8a2305262ac25ffc5090a4d2fee3168526972b18b4566c1510a4d260e0688928904f041c0ea81088fff17dc2f885f50ffe17cc4c18181169a209c5ca4a758556042a52cc5f30bea1d3a496cbad117f19045d848258a0e2092438c4ad11c5213e438884f01a222fa46fc03f2205233646688df11cd0b3612081e10599132e2fa82d918390cc619884cb12a924660098a749207012404b489389d63b0a43ec51d02b5214622888498c321262423c0bd1e01084631886350421206627691129003114463247f5a0a613943e9c05108e91f0e81a844b20791ade17482430591057e35b815f025e3b223d7c651085d1e9606180c709a91e7e276847a85470a8c60346b9886e353a35bc13102bd196e56e8a5905d2282a329c48721ad14962068384899b13ac23e44b5956e2b345be4187830e04bc0958e08830f37f40988eca82fb39040968e4e82bf381c0958df8801b20b43da81810f79001e01c81f5030e098a001c4e502fa14b4293840f001a001c17d851702be1a9c35286a321221af483e865b192e1e9400184b50d6e15fc266852520de001c006817d05f6145c0af86a70d7a1a9483e865b192e1e9400184b50d6e17d4272852d0a4e103c35190910afe1334292805118e240ac3298d6501de21140128d6700f2383c35c8d7b072a3c7a35cc1f10f5e0e5478d46538d6e13942fa902b18e2001c0be84b500a21ae415e86528d730434329c0ef004a07a2292c4e50a5a02dc2fa8527081e033c19a844107ae0d5403f80010a4a31c45fd810d1092211c42a824110020972292c92d0d72224c24380fe899b00e403f83d71c4600e403e81ed03ba1e7c29284cd1ac6365c6ca81a701820c843298d7e8d6f12d40018c970cb61adc0be479f9d2e35341ca8e948eeb008c1af46b789ca149c31985f50a5a103c312887d062a0c64238857f09b20fcc207844102a241cc17c827f093112d6272817d0a4e036c03c83bb0bea14b464b840f05a6053c82c887d1fe21f0c18c814f2119124631f832f8c8e23ea187c64710d5000e64b84e502fa14b4293807906e61424280800310320eea001c5f5065e000c64b832309ca05f42968527081e40a4238850f00a2003417d851702be1a9483e802f00fe0f5c1af85390bde42fc02d830f01de1dd4124430f8bea0cbc0018c97064613940be852d0a4e))) (q (q (ReplayFast.packedGroup 6 0x4cc34e869b0d861c7c803825a9dd311448048ca69dbb18d42934ed99192216c06888789daf0b4476b8cf895632ac42c989b49daf3b5c30884590a02125a76bc2d11061125622c84949da718bc3148103051d125624a84d2954f0a4474e4a1d837e42c410549c38c2212624cdc99b13862a9c1498a1c9d9708941108f26892b116424a4951a03e09724a7c94f12a13b2617182c68bb317842ec85e70bda42f2763c6490c8e2daa66eccdd09b13b1606481249d8728a43068a4a9d7f0364072802a9b2b0af48254c2d806a30b220dc40b08350f262fa8d9484fb0f2413e49ab89ba26aa641c2d31905174627385d09d7702dc11d4eb189d6408a1e3c4dd078d3a5e2418eee9d2b04ac8834e7f854e44422fdc61b0bf5317626f8c5c8feb11443fa4a238162288a73ec4e508f939e602b90f68e9302f43a44e6d849a0a2a2fec2d121d117ee2fd85fc9613092c75f4b0795fa2c2427b8b0686e725ac1b984049cbb0e9453d4e51809e411a6ddc3d90a3a0bc483b8cfc9b67139c296468983e21a226d7c04d064a0fbc1af41fd881607f23d3c14d0ce90c2e18586368307133c0c1478b8bbe1e9a289c5130f160e541c8838d1b65144e2898daf07360e5c6dd4daf9f860e746d745138a263f12727c0e901b6119a724cf991fcd279e1698d9c93cb279c4f24e459bd630ea65cc4e905a632e47bc4e43868a11d271cc0cf1f3d38c60d78d749c37183c64e49e78c82279a704c14d024537ae763870c8a27144c7e94db18b360b4411a8db09bd303440994de78a9241ac6eb4de5971e04544a04de3972204544a14ae595ca26cc4f4829713452b965728a0f0532291a572c293052a2b925dacbb5177216b45df4bb58b4a169c5da4de19ed2438a6efcbbd178a168c5e14ddd8c2a12626edcab301a2244a6ecc4eb08e91c6629c87189baf090412e4dd5859e0ad46e9c2671ba31784310446f8be2177c2f2846f1ca218826e7c45118ea11d4028835f1b9b0c8c24c4dbd80760d0488f807e9a57060439c86c104b309642a442af855e3a72593c2a7063120e641c8d2b1e420b4c0a882f9054a3672576caed15ee0ce45934d9d84720c626a1c61b13b120e641c8583178d34d67df8cf89a5705445f4807305ea0eec83284e3213d34963c085431ff6004c07745cf8a6218242e74d01848242aa66ec11f024a053c269487598360dfa42bc857118a034443a4cd385661f2a37ac4b30dea1a9c0ac4c6b8a36120c1b68d350965316616f82e9154531061d58a7a985b0e6c600d09322091b2e53f86cb14d52ffe05f867e97030e3c5434145828e01240a24a879882442252bc1e11e5d1b560638d42837b06f46ba45958a0e14ac206849a8593165436a82c89463030c0904a09809236724fbc049012127d62828e1a8ba317442ed8d2a8cab00ec09686550235275e16a824904d9258e1ab80a692b318d45ff4781804e005407743118c660c423b8c4f316f91d665c08f87171d0a262ef85ed05111ade2f987808a271e2c1cc8dbc83f70b4c08f412f8482060416681e103f604bc12e42f788a2224a146c2d718b10a0606087708377078435b41b38222314a0b7c1510a2503f61f78ef48173030c887405b85a60c5200ccdcd0eb2375414680191bba086c13a8c011bb100663ac8dd51b9a2824692805b003228c405c81b31ba600cc140805f1bae199c0b7898912b206ec11c8cd301f902e650480b900b50a36504805b051a02e66ec82f701710a363ac8dd51b9a016c1468dd705022a1a146ce6d1bba1d646ea8dcd1412349402d8019146205bc4ac8dcf1cba0a324accd1d03d2415c27189588eb300645188219044a37646ee87591b9e347482b84e302960c2c17a47599b9a39146ed8277043237645048d250eb20a324abc51d09fd15de1d5896a80b7016c2bb82191ba916e633380648aef15dc6f2805b05ef0bdc10e8dea8aef016c11589f50aee37aa1b7c0350732382202dcdd900b60dba2aec58319f10dbe1b78e4e88370ec40fe436f86de0bdc724436f9bc20dbc6f2841b1bc628246928c0d218219c41c980648837106c51880771a02375411385b91bd5106e6f0836f039206fc6e98dd51c922824692803305ee10746f28de913ee33721b7ca091a4a06fc6ea81c91ba600cc02d8de10aba37ac17b8de5072638c40308de90cce021c1b7841714ad0dbe2ae89571bd5016e0df8dd50836016c0df8dd514620dba20dc41b1c910dbe33a821f1bad083e1c5820e85ef104417b836f1c852576191896286df104405b85790ab2074c2b48d251bc216142208de7072a310c6ef83e51bc60c841b790c10ce201843acc1c91c7115e620885ba8ae70c040ae42f798d63752162c75901fd044e32084fc820715cc2bc85ee803300640818deb043a0b12081c0190176009408984110836107420b8de51bc237a46f182f7036209c44eb8dcd0912040c813910885ef15ac00c411398d600666ea82191bb228c400f8113044a377400c80ab043e375c01281e9046e0bd2089c0191baa0bdc6f282251bba089c6f580bb146210746f482f905ea09c46e882fb0a3a044c6e642f7844e37ac518841112b903f66ed8c2d01fa377413882f69cdb089410d82c51ba939760198a869c6338c4727c1bf1ba938c62ac855d1c6128260e98a091bb139261138dea9c7700540374c0387162f62518cc031a4a) (ReplayFast.packedGroup 6 0x15c233453f80ae14fa59dc0571e592cb602b8c5e9033015c40c4b1d80ae3e12124c05704912c4e02b903095fb015c865467580ae19d2574c05717d1061602b81848157015c055443580ae10d2015c05700552b9e02b8fec8e871d2c3a1486f81a221ba568c33d11512b3e0f082c89537191c54d4ac98b3a29c22e7c6c90b9d1f3629a87cc958f16740468212826b045403d81349587130457e4abf95f2410c5894abd868e376255dc53515cd2ac618e8340955f0acc556c2cf06252aae2cc84e718e11e4e16983188f1b1e4c136405780ae1e3235dc33b0a62391202bc6bb00ae3592553c5ed0f092a7606084bd02351e4e2f6847a8f1b1e343208792907b112c30485310676199235dc6bb0c8a1aec327883c846314c41b58547196608c23f5ce131d4909ce7098ea504e63a2235dc6bb0fd51f96067847c8d7719043f2412f8e6e1cfc36786bb0d9204ba54dc64916152a0e16783188faf039c3eb85ed0f0a178464e89d894c718fc7464a5394a6359a52fc6af20ea139c1c34a53989e04c40958df2940f18bc18c463d8c7a3ef24ffc07b0031270e31f8b20937f3fb423d49b99d7e11e24d7c44f1555244e48982ff06023a42489ce99060a3a4a488c63f0c8e2cda230c6230bde117e230845f0055243e55b890d8c8a2df2485c5c1085d236e168831891831e1c6fe8556914f0fec62648a589522352450cb9316e213dc5d74417882e0f3a44ac075203521ee0198eda90b31214656484b829a30aa3fec09d01521112279c4f509e62c123b7c5f50edd1f3e45090188eff1904482472390b2034443b471f9286190449f470b96f61b5e3208b7e8da7163467c46a189ba140c26b46939932185424b468d890e4422328d0271959147e16a819104dd13fe05b8444898b3c5c45a446d976a377a181cc4b0d1a442200ec405003a0ffa157c08d0b3a36120aac5310f9d04ce03581d68233224c2f48c6681030b64099869308da020474f81330d263b5c040846d055e244c168863502322a0c5c1811502aa281c3bf8b471372034418186d30dae1c2c34f872308d63154262833507ba01e41dc8a5316590c0e08a8ec91741055631a81550606033c43d4303970604542c986bf0d8e1b3c34f82c7060641220aacb83022a034487686bf0d8e1b3c34f815482331944236408188da194476b813305b20b54489846d055e07b4040901311b50206314862f0c6a04640409013112902063fe808120262302040c11508fe11340688aa721da1afc363871f0d9e1a7c38784c509863b2462a846b07ba00ec04084ff0e4e19ca236c2af12261a4c0998ed705b20b5416886350c5e18a42368abb121a2b3c5648119155a1134068851f0b122b1a28fc5310b1a2a7419d8deb08d511b676b82d105b20abc489869305aa18d431786290a3e2b0c4858abf02322aac3508abd08da163454d446d8a620344255833b1bd611b2350c51f1dae0b4434985891585147e16888a70c9a18a4317863505a20b5416c89130a3e0464557451f855e0b64168864d1096243c32680d120821c1c388871f0d42297408a90490a3e2cea425c64d055e0b6416888a51d3a0a444878a5d022a212c876851b1fb61afa452c4630d2604cc76b82d905aa0b4452f8911137e229408a89ff16761c843618ab105221aca157c13305aa0b444d782d502662c7208ccae9055e18442288c091386298c08c8ad095d3114463a8c091386298c3c08ad1874e4332531c611145b114424b49ffa1862ba2489c2d10b06229e0998d4e82ab3b240aa8ba090f731d45a347fd8c9e24ba3bac45108ea214424e88008d6701b4086469385a204cc568449d864643321e4c45118ea214475f832308e904964f78a628197049406580270c323b1409180a9029e12740a68ed307010b2e007877482670b6416a82d1079204cc165864b019e414c3fe864516c203444a142cb85960f2445382df048604cc76b82d905aa1a4c792829304b61afc3678de30d651a4e32583c885970f2448981330c8a192c525413392260f2476b82d905aa18d4349887b13fe0b2c09985268597033c8298eec826713c44d38241120e28b408a8e9d0522164c09986bf0d9e0c0c165487b8d263a7414883c91dae0b6416a88a7058621ec16f8ceb0b261afc36786b30c9e3792675c0cf20a6217a562c50918c928f6038820a942318d420690509227244c1e486930c9e23ea453c3c90d26193c54a46938c8a0f26349862905a20b541e48cf89143433476643c99dd60cd482980cf08a2184474e89c305220e9c1918497219a15f41e4823d1142096c50889b69143174c362873b0b8e2b5c3208ad28d271a4c76e484b822a43b481c8de88d273b5c16c82d505a213c43498ac11142212c4538a3d0c82297251ec44d022a130c39086c3147a18fc4524a3d9d3a0a448768a118c8226ca349c69312270abc1688cf88d273b5c27882d905aa0b4448990130d25208e08a844d1f4e164a36cc115089a28f2349c2d905a21a4c67588230db235ca349c2d10d251c966ee86a68db3113408a84c30e4a1b648528a109227284c4898a61136e2b145598ddb089a045426187210d86419c1488e9d1bc128f651e86b29ddb269c48380d114491d6e02985550eb5378e3228de2942318fc5084ddd8d7a32b22b2d0331bf90f2622883c90aca3772775c451194d1a768308ac48267)) (q (ReplayFast.packedGroup 6 0x2dca0cfc19f14020ac40d0819f17ca160411b44678c2e3fca11bc23711910ba659d8f90834323e40cfc1a1215e067a15bc641142d06860d0819e846f08dc22587f90567190447742378c8223620fbc5350b4636820d0c5830b120ad44eb8a4d034207dc46c823711020ba444841a193ae232c43f888f05d2090c0d0423791a2219c44088910a6a168c78041f788961fe4233886911d2225c3a18a5683430ad42c18a4d118a219429a85a3159d067e45988d5118e112c2c487f911d5038e6978b2280b32e7c15b8a01155e0b3c159831903f20adc0cf81a103ee35042508b7f125216944ba8cef01c62aac6ae8b2b1c5e016403d897883ef0acc1678319155e0adc0cf81a103f208ac6748fa9155616946a0894316fe25d4067805903ed06866b881a109421b5a0cfcaaf059e0acc18c82b7127e2dec5ae8bc512ea112c2508605019e33a4234870d0e0e1cec2d086cf0eaa067c5d641f98b62427429541f7889611a438685a10c822ce44cc903700f607e20d0cd7103421fe445f41a188961b5a0cfc2cf05660c645e2822b00b226540cf82a102f207dc549419f932a291c0dd8a9280b30acc16780590b36067c0d082370d6e229c57a85fc8eab0cec3aa8cf5047a05e466942b7859e0acc15b4b9f973e2762696c42116691d562998754973f0acc1678dd51c3616d48008b9f1a5a3ea46d18a4f1d863c7e1cd83951f2642547cd4b9f9c3616d432682b31baa386c5cf8b2315ee34bc7a98fa8973f0acc78f81b9173d3c7e25584a516792e7e7d482271e751d665b58b9f09f21d623b8cf870ee21d62761c641161d36861b5802c9317262c4f24be588da3b0a15bcdd520020ada4bac26f1e3e25d40af4b3b9b420e3c7cb4b1f86763dfc61d498b93162bcc420478d8f1a1f2a579c2b5059e25f64be8dd4949b0b3c11a8a4d03223d2c5f247738ee62c7a4ebc2b50542091430990b88efb41cc295446791d6165c474426d999e119c59d4267811e10e429641a185aa06843be819f00b2099c0718f76842701d403882128343067c2ce826d034217ac57941a1833e1df413689d70bd606827c1c4511bb12ad659e84a915ed26be55a89ae9eef0d241244f6989ca35ea721ce4311653d6e07480db165928365068a128e471c8c4634ec38b6a3ea2758ceeb1a9d3a268348116865b0e0c19684749bff14e47444cc98bfe3b0a531ca631bfd2e06284852a84fb138413e4abb88aa3ac24f0c6290c4a43a248fc2c302111d260188748923b00d45c041bd854a06f214bc29713c1165e3048aba895b2b1c2cb8cc8894f247c25684a712392b2e3248aca9e9701240218a1d03ad3d0e11a82b105aa0c62727c4df079e02a407c8e4e91730cec19c88b88a3f147c87780ed0bda2af41244a0b9416329a797c4af119537ae31f8dea94cb0cec19c8a649e5b124467b82cf1cea3ca60e98d649e4b2c4c2944e43895e231a6bfc63f15532aa458284a315f52aa625484af168126be4d78aa894170d4c1a280dd15ce1e121ddc4e9188a030c1dd42b7856e0432249c4590a02124a4fdc0d11afd26c616882351ce9267e2d28ba6929308fc4fd4409869a102232dcae70cb603bc015834500ad196e23b8e4317410a664a4865a852f0a6414a829713610a665058299133d3c7e425814d01f209a21bcc61506f23ad278dc5ed09313c66027802a9e0f17242a64d4b8c96352a780c243159d3bee28087b69cef034473b4ef789be32023b7c59d0edd3bce17c805a9de30d2c12380dc9ddb14243db453f8bea14fa772cba118e93b760268c449daf09044a84b2f866e2cba569c64515a535e66bc89da94bb192c52e4ed388ba3a42088c11105993b3630d8d70888f13a42234ec983c204547724ebf93e640fc67c4ea5846a1e4a74fc59b205521c643888c69d33066c0c6802a830b0c641898527030a14b2749c4511589248e15382ef0509247e491891e9d2318647bb4e8d8c3211447154e898a761f3a58ec345163939be26e86369ca300440494e4f8d16105426f4145828a024c1dd44df88a6137c26cccdd01861362722c09d1eb538ae2fa85ef0c4e11da712c7d30055037607680dc9c270c8c77b4df389d637cc23b8475068e2e826f9c4eb08aa2b9c5d0835708f91f4e3e984768feb1fd41af8eea9bd7236425188ca9bd305440554de5886a14b26f1c2f514cd377e2808e6e997332e42c940dd81ba00aa11cc2a504720c5a6c7c4dd0a5a149c28284348797191c85343c78a06134c1e387d10796363a6eec9dd05322b5a6edc2ef0155254622580d112a211a26c9c0c301e135ce15e89ee9acf11347db859295ff034440944f5960e13d427c8afe8d271a4c24d4c5985b202342778146968f190c5854a03846a280c6a44a4d8562147a500ccff210927be8328b47195d04960928a01024a31645264125824a0b7c4f78a1699d70af418b4cb9822a3e9a29fc4510a7d1e362f68ca6833b2b9c23b418f85aa11ec3c6845708aa06740c7802a98bf317c65c83db07b2389265ccf8d07be38a262fce2b1f3a0f747c74c4fa0ae0eea563c2d9158d21be059806e909b21bc4264a9b9536364a4dfc2390155015e02b89be912b015c44a446180ae118222fc05708bd26e602b89b88793015c1e44be980ae39425d0c0571d7d2e0e02b8e4e8f4f015c3d34b4780ae32e24ebc05713ad1b5602b86d488cf) (ReplayFast.packedGroup 6 0x14b215cc09d023d09be36a849681db03b413742b180661d5a143c3f7050d04ce09980aa8547190455a84a3095e2c02135c64714b9037606e82b909f1099619e8d3b1b3506664fa80aa832f22ac56888b08323011c03740dd8da60a8c06e818ba116190406fc64f154503762ae82a301be0bcc16a80dd031606640cb82650b6a07a42c78e9d0abe09ac1b083250ba6064442d426b8546037c2ae80dd03320994158858f1d3a157c17981cd04d628441c2426b8cae12d4223426581ba066406f82650aba0ac42c78e3f0f09037627c826b056213e474e855d01ba162415180df05e60b5416b86350c66014416f835b09fe157c014832504ce101421c83770386074c448819188de193c320819088df243c2508c6885bf039c85940dd89f209ac2ae85b5056213e474e85890546037c179863508de157c06e852d0a4a070c0e988910b3e0e347dc87eb060a283206ec2a301be0b542ae84f90b120ac474e846f0abe0bcc06e85250cae173416f46579f5636941ca8fae8b9b16d425a833b04d23f02135cdd104d5167e7d882271e81157e4a7829911a21aec46e446f8c6611bc65345498cae149a25ac39b071a369a182cf0d1ee60c147c040dd81ba0e141c1809f00520dda0c8cab915ae2acc35d8adc81bf064443480df02111186298855f19661522134c2691a522d421e8c015005201dc23083d084d32d7c6238b5a832309a40c88dd309f10b8e6b0820c856b22f445f8b4c84d30a8c171886905620ad42738269118a0a8c2ae84f91d3a374c2c6862102f230dc0e485e11986033c13382df0b6a0bcc25a8c6912be174c71e87370e7a1b3c387859f01c638ca2cfc33b187634e461e85cd21b512d64a3829911a2049465b87370db2174c39884a1187a295c25a44958a02125215ac2a3056a0b8e2c48cf8856b0a8c15a82df85be2ebc3278ad685bf190456942b590d20ac413482a305e617dc2ae859f0b6a33e474e858d0c421ee41ad85e11986033c16f8c690ba61d5469c8fb108960ad45b242df824a0b7c468833b0942174c69c8c3d1b2e0b8c4d7475595da0cec19e875491bb365c32084b491a337c450282e305ce27c22aec2a30ab909a60738268918b065c73142df85be049245fc33706762cc245ec33906762ca21a3cfe9068d1b4e15186d291233d1c10c8f749113193c3228b2290d30a8c859485b9f763d9c2c88fc08f73188c73742df929e0a6436c85310a8e055419d8a6514320b7c55246d98e7a1c3c7348c6884d32a9c13444f9854633e2223cdab071e3ed21bbc23b1d1d0ac641882a380b20ac435982a2859f106429542a385622a0c0e480590bee40b444885ed048e0ac416782a30ef2282c2f384470b1a0ddc18982dd1b1e124442d84f911ba222446486d911390dde81685e10bda0b3c1588d9d00b212641bb80ab10d22e02223cd9d0f2608d47bc84e9088e0be40a68151028e1ee41fc8528917716d40e49068915b168c4cf48a9867a2d7244bc64311e9224602c887f8b1a2762434c5e107563c6a3ebd0bd04151f2e60d84988ee32cbc5a5436f804e3b4a02cc2cf05620c640e487d70ee2016415887cb06de142488a47d785622ab23c6c5911c5d1dc615889d91d3a016227ac77109e91dce29685270bfb02dc32b45b191d60cec46340dd8b6203741c783991f6516c67d68da507263eaa26dc3d915d510960138360884711d4318855688430424755436f85420be202ccaf300b20ac44f789d8868f2c84577842516190a6e7e78fdd06de3f7a02cc2b100b109be45988a9084a22ba06ecda7071636a202cc0590fae0b3c06e8d9d0bf903b621088e3084622ea06ec059059e3d0c14d84e50b620a843e5826f09b6179c12380ed18e203743b983471de2167a3b9c059053616c43c644f991ae237427c88fc85370b3c02c85b10f96091c13780ed1e860a8426d80dd0bce0a6c7788473068e167c638429b8b62375402c87d7098a1f2c2f68dd9087a11d431885eb0aae2804289896b048e0b3c13780ed1e86025c6508ec503d20bec128858f0ade13d42858cd5053635b46ab8dc31a6636d46e4887f1aee130406086548b6316c457988688b6301643eb85831e5a37ba262c5b10989038e071877281bb092406e44218842109c45e45b19e2e16c2447c4e52055220611a831890ff36d469983df1b8921a60cc858e90cf190459e47718ee2361c1cd8f4e8ee30e741cb8d828e873d547a8838b1eb102966db80a51b7d13fe028836085370a6c13b8cd91d7113d66c48f5107323d6214dc21f05361b3433686971c320e6470e41f39e2a38440f98f2680b30bec128898b1e5a016211ece0f20a908de093852683ef103427f40598e86016414884f50f9608f43b882370b0222d447c88d7119223cc304844b03ed08de3b88743046d1dc602c8291150601640e98291021913d63a1819909ea08de8568a01046e23e227ac1c9059e39d2279c4f5160e13cc58747598c9a2c3a071c77701c51d563208af08e870164167829112f91cee20785268daf190459c45fd9a1201bc076826e8b63239425288d68b4b19345b745a18c9a28ca15ac5a50b462dda0d0c7710eb1067e5b5864316f9037606e826880b30b3c02c819f215a375415a86210bc2183c85b82690b6a013c0788027070607340d08d2f1d463e6c24388ac8343068478f8da28343169469485ad0942))))) (q (q (q (q (ReplayFast.packedGroup 6 0x350c093863509ce0c6414e81c70219049e293852d021a049c0de41859946139c6d98aa9030a10cc21c8959015502267fa808890b735c44a08b7d1dae2a5241ac04f03451fee67b829113de350a3f9c24b035a2a823f5cc1d15611f9642f86410e450df60d782851fea2b1417a40899b2a12641be80aa8047003c011836121c901a603a8a3c80ab02240c9806906a603a402a428b849606b414547d5963a20623e5c20d2162075a3aac75519ed1ee611a87a28f6b176c65447a385a639d211ec5931c720b1a0a2c145047a415a3ccc61b01ba37823b6c0dd0c7e0a5467b80dd0c7e1db432389b111f51db6581876d0c7e191c5248799132d1db630d88408dfb1b7437e409b8676026a097c12f1c790a56581829521511d5e120894885b7020416d453d8a7a43a22f5c33d08d50a7667b81059a86124402d829d05221acc1e5876d053a0a4424887a30bd604144d8805b06b618fc323891120aa2504576818100f63832082c9b112061abc08245eb8eda0a8458141979172065a189cc291932377a14ec76d09220a8402d82a5053a1e8c189429d8eda124415286b30eda12444d882a10eae0a742f547578c361d5c4f943138c7e0c4a1b7c2a5021204341b7806701ed1eb615e86b28edb1db424882bd0f4743d43db840f021a1dce03687408edb03743b6805b0ee61db41de8295092226c43238a21143624144a5833d0efb03440c08dad0fe51dce3238d788edb016c1e58491077a26c43abc6470c7e2d7c59b8941132e0cf457f4755936212423a0c0b508811cf623b87d308ea080c077473b85561aca398c47f1991196622a8abc8c73188c817811702a23c8418685e70bb618e2054c2f501520bcc0d785bb037e196237cc04f1e951b6606e876c8dab137429646d383722872258c63121d10f1e25784b08333419427483c703310c4e49b89dd169e12c447784af06262c522fec33d0a9d17362578d708b3f191c391455f8e7614b229ec0490b3d113e22889b8884713943ba43bb889e43ea071c269095e038a02dc05b19ed0cce2f48f5b0f3d016e2c5805a86270a9c35942999dee320465083251c9d09ee228880110a243346ff834b0845016e02d8d4284b70bbc189405b80b60a7413d405b80b6157c12d827b054e1f1a13dc27b0bfa016c12d80dd07760a6478b82a50b023ab4187429981ba016c1dd85fd04b60a642c08332877717f402d825b1cfe14f42e688510776363477b453d854e160429e45fd8c36276412d805b0abe17ae59386350a5a149c2078d95088108f6728823c828b13a416981448ba718fc30d85d2853b1edc2fe90f480b7124402d829d0f8d174e32389f31ae212c44a041418c8e050202dc58100b609ee13d825a80b7124412d829d00b6186c4ec853d9cfe13943db90f50eea103c1fb8359223632821fbc7b721ea3bdc63743bb88a218647b6430f88a20c3c63a4333a0a61144187c7811d21016e02d8d42853b0a9412d427f854a075a02dc25b00b609ee1528792847b13a41dd8c4e80b7096c02d86330539016e02d85570a7a08f416881eb041908f602d827b04fe08f43d1877d012908f62ab853d047909fe02d8dff0aad09ee12d82a500b6155c2f585dd0a7a07a429d85e909ba0ccc1fb80970516070c0828e0f061d016e12d80dd0be640cc2e982d309d21e4c02d8b271ed609ec13f8f1d11fe3b7460b45d384b6174c3d68af5047b07a411e4105854a041232bc2350ba70a9446d45c5852227ba12dc61b13b2096c67b907b09d2162c3b98e151de5136611a9068896303442e28d310c3d0f86059821486b3149c18b81510a29096e67b80dd0c360d642cd8d491b62160411a86af12a6075c15e858b07c203cc12d84b10c8e1c8c72d82191cc1096e1f08cf706b2166c6a486af046a16046d889530b16075c15e829105a203742f987b90c8e1c8c72186010c3e1d94360870909b2419c12d8b59144113664e4904113a50f8667b83591a8608d42c0859b05a217cc44787b921b216d474443598b160d621dec0dd16050d661de83590c363b342578a00877b0d6406e86470c7e2d7c59b8941149227ac5918337047e0a5473b43598c36276432383590b1633dc1f0891109ca136430d863f14024154420861d12822e3c254807b077a2df447d8eeb057a3bd471443e188a632044d58ca11df2137a1acc61b13b2244406e86470c020f8467b858b0b020d621f0c63f0c3e292414a89ea86b30f8477d86010eca1da43a08359124e250448b89391ce624ea1acc3e11df6186c31f8a0120aa27cc5248b7d177601ec1ac829506d61eb484a8491057a389a1f0c6010c3618fc82a8841122227cc5c78941149201ec14a83bd0c3e1d9437c85d307c10d6636084e50fca0d622e9c41f21e9173632486471d8e12a458542998c8e2294459412591ba04941b582988b3f07ac171455f8c7e3cbc45b409b895e026a194c32909690ae615c85ee8abb00840118542857305dc5734097812e025400882b889f3027478844d98f4614b225ac16d1849128e3238a8e88df24c4490849f12510abe27782ae88c3013487440dd81ba203427c445b8c120dda223cb131b650a1e70f8b24836f06dc143806e87ef13641e78b6d015203e426a437786d6118215ac2b5157d0b7e4548b3485af20d43ce87db0f6a1fec3ea881c830f116c3e5417d830e05f400c42d59412) (ReplayFast.packedGroup 6 0x94e06e89a4841f0f7c80a820e847315a468b423795523c3a0fdc3d919f907e62c090cc839f262404384891bee29f20dfc3e707d10696225826483372c443208b14831b0044212415f8b323fda08fc8c709422352082c3850706027c71d40f98f060ba2065c8b711ea0dac46c40a3854a047c06581a50146032c0cd80f903a60a942c680190f26063415280191db2396410c8e5e81f30a9408f89ef0146047c065819b1aea0bbc0af8435054a145c2c68389003203e42cf8d3d1cca072472b810507ae21ea07cc0190b0a03e20afc0cb054a00643c987e502be032c15280a30b1a047c0cd8d750f261f9400c82ef086a399472f85c311f1066e065811f01460a940cd81a593de03ca0cdc1af054a163400c89ef01f206362cf815f9bd6399a07cced911e6232444e88ed10f2235c22582410b9e164a065c2a5023e028c07c80cb050903e608f80a301f2032e17780ca81f306fc11c82a513de057c6178ee7035a20d40d784e50b1a44441888435015603e40d38409051226ac082818c82bf13943c28e7d0bbe115c1a9828b0cb5047e43f80a382be074c0af811f054a028c18c8635046e14b20afc11f054a066c30b80a3035e0bbc154815f137e43f40e781f90a5606942bd41cf883a0efa0d5c5230e3d057e15286a10c2e0a2c0d7801906321e4c0eb81a30f92004402781fb02be06aa0cdc2a90b1d047e154811e833308647b8411f9c62163a051c2a9098a163c00c82a50c2e06bc14580a31eca07a411a90ce81470a9400c81af043e3cea050c72310be169c42b401981ba116c0cc80a10b0200640508583023e413c41640a18522066c05082b50e76108a050c0190336419415480a100ee0fdc41f801f001e03dc05185bd00e201cc3de8843100e2ed4419879c83373df415487da833300640cc85890f29066600c811f105e20aa00cc0dd0031063623685b520b61c7c0a088411d9241fa0c2c2dd022d050e2f98142814b3b84052839307323f1a0a2c7811d51049e42883751741025e30c8e6c81132b5432280968033022400c89b11a69025e6ee8bb08113025c2c58088812f02242c48291003233e42cd81951b6242c45014089823e0acc4754019811233dc00c408987921e6c148812713de1cec3f98089012e0dba093c77b0b161dec3cd82910032049c3c989e704b6061402d81450336063422f8198830b26fc16985f302862c4c3e88415037e073a093c79b07920064148877b024e06146bf805b02f2049c30d8ebf0c7e191c42d41858f360f2400c8291024e094c151818484a71e6c1e4877b0522160400c81270bf6186c75f863f0c8e35c442d884112822eec5be844b13f6094c3e6477b823e0f2c00c43c989220062189c8250155032e2728de48033006422d409789ca0f2200cc79b05221dec3f4858b13de3a742c08423056a3b6407980cb0e3e0c4c3fd8019012e11b42da907f0ff2391a3fdd05b00f61b5e36b8b34819727bc2c08423056a03cc74e8ed90be6139c2cc831308da16d461386370196391c83f871f0ff304540a047e98ef60a4474e87f88ef71dec2c5877b0b1a047c1488bad0d66047c159477b8f360a443f487fb024e16047df846d100611b44f68b7f177a2d8454b8bc3050e1dec22582410a6a00b2401cb750c8226545bd89e917722efc5ae8a930a6a0784225824120161cd23fdc7e91f7e1fe608f892c824f139409347e98fd2162447e85891bd91fa608f82a905662eb219cd07506711f6e08f8a628e8f1d1c52b47d58c7e3772199c55106651eee3208926828713bc0a1479f926e1e7c4ee47a18b4e2eaa3cfc0d1169d0ce6481810e82832a5c3208a92823f0ce408f81411bdd1a8616888808c27366465b45a58c821692304c89711c117263c08aba89bf18cc18c40e98faa03a41a9879e84b70b4c12d437783020dda25fc8d9116e232c35d88f488cf0cec27b445b99f20ce63098c38837b18244018cb31ce5055619c8e4902a905f61268466823f047c03b8071003e003c010807301ba05042a2817d037a3efc83289b10f7a1f6c3ce800d0346294c12080cf01ee137c6f3825d0f6e20742e486bf09e204547ab41bd82fa06f43098c9c837b050408f883b023e05043d0417d823e05047df87e8823f1e6c0de8141052234d408f817d056b037439d89ef06dd05f61488141037a1e6c69a811f13623efc359814101ba05f44f98a010ff606043dd8b1f210505f65b08b5516ba2be42d3845a823f047c044c1af1246185c044411f9f7e35c408f84e7024d047e30b81af1cda248c2a285851f7e26c406e82b513de047c0be8133097e2d0c4f98a0110821fe44c18d38897f137428184bf0d4104ce49189bf026505f62a282b506b605e43c38e5502fa280458f8928825f0604097445b96aa272c4b7845b167d1fee4b389790d76263a3fcc44b09421fe23ecc18112a11f0e2988de68f772c9458f8b7e8f371e6c41847b18c822dba22dc18108b5180e4b48181138113de255860306d613dc3e1437392d60dcc20341bd852206f427281271a6906f60de879b855227621a3c347173a34b4590461d82ea0b8a143c287177906f67df8d4e828320843aa81bd0ff6187400780dd20ca007c3cd80f702811e6e06e9065203a191c2a2800f0042068c03987b10f76206c3cd87d9030204547684821904206f23fdc7ed037b12441488cf70ff6)) (q (ReplayFast.packedGroup 6 0x1679d81130a4602c479c809d015a384477f8521000a3ccc1ef8169025204c40968e591daa00f45188f37097a1bf41784169815a38440588f39000a3ccc79d8eff152219e43548a7e800b001479a8113013e3224645832307520a22002c0ad1c223bfc0598f2b1e76044c0588f39041e3ccc00283d707b63cdc1928279081212f476a812d02d20cc608d80c11d0d05a629086990c761c143518e05045e056a002c0b11e723bfc79d81130a462f7438086ff20e2079c83e8169000a0db418dc4871d0d05a60568e111dfe1f7c72c809d00fe05a4094812d097a0ade5188ed4841f3bfc0568e1101623ce41ef8bdd03b71c04838910b1d0d068e0ed8f3682d302743ef807f18960c1a05ac0af1e5602b46c080b11e723cd4291809f006a310c03085590ce21c1405a85c10b6e3cfa05ac0b11e7202bc79585231912322c2158f37043a085c79f80b51e4d044e0588f391e7a044c28c8f3a82273cf40b48f35034638441078523022636040598f2b042e3c9c15b87010dfe41c483e831b1e6e0ac4884431b81623ce418d826312e23c5218dc3d707be105c1928f32856f148c0588f39013e322421483d707b60f4479b411381623ce4291809f056e1c043958429085e0f5c1ed83df1e6e3ccc64384bd02250ade01785230ed5083e0588f390a463cfc1078f3706420f6c21487010dfe0c6c0f382b6841f3cfc10e8f2b0166360477f852301623ce410790c50e024244716420f81623ce4291809f0b5216ac1078f3306361c04395842909fa0f5c25e8c868637148c83883711d0d068e0b48f35015e3cac18d83311e6e02b46c080b11e72148c23781a31e6511be01a8f22834702bc79581a30acd0ac62418f3a8347013479b80ad1b0202c479c846f056208042aa81a2856336041588f1488df02c479c8667010e1344606431b815e3cac0588f390a4611bc3338671010e1c142b8842912160c6c1eb84171e7d159e10b8f2687a3205c20b878f0ace0f422b8c52301623ce40578f2b12163cfc0568d8114e613462ac8e8088df02bc795809f042e3c9c23783cf005207aa237c0ad1b0202c42688f3882d302c479c8f3d08de3cdc19581691c2202b40578d811e5608742628f3f0e02105c84884d187de17620b4c1690cee19ec8488705098a3cac05985711b0105a679e846f1e6e0cac04c84d11b0202cc7958eff043a085c79f8f27082e0f5c81782630fbe138478a8e590f4a05a478c44d188de3cdc0588f390a4632246458eff0ae2199c33686710e4e1aa43828429085e0f5c80884bd09f613f423f85ab223a3cfc2ba8f3b09a244142bdc12d1da915c6017852300c111be29185cf0e021bfc84881e720fa11bc79580af016615ec708446f8a4602c479c8c891916086c10e82171e623cfc79385fb1c220f6c1318f1502d2180c79980531c5a36042b8846f1dfd180e1788a91097a13040948e091da915c604f809906460ea40158381205215c485f45fb815a360479f80b11e7225742ecd0f91e65173e29180b11e7210a41ed83d91c223ccc05784d8898b148c0588f39121613122d7c4851e7515ee7168d808a4702c479c8f3b073a0e5c1c88d811e663cd405984d992ba129e7958331843a3cfa183ce59007a3cda05bc13117de435a05ac5d90662158c74040b1816202d47088d810d2e129c79f80b51b0202dc0b38f3a83bb347476a416787360e54799895d1e6902de334907d016a360477f80b11c2202dc79581dd1cb204c40b3857b0fcd077679d866920fa199c04380b51b0202c4708802f1dfe02dc795809d09b2148c79a830707623ccc74b8f3d007a01f40ee857b8d1207b42bd403d825204b476a80c300790c1e05b8f2b0162384405a8d810cd241f42d7866d0d523bfc1eb843d0a2e0c1c0ae45bd8fc23b522d7cf7b04c607b40f8857b9e2a30dc7934523894e390479f44d99e6e148c26c8f348a473cec3338087094e3cfc8848e7b090615645e38f3c89b3129c262cf3f0ad23a02253c0b7091f0874795446f8fbe39620d9c66b15c105260a481d90365063e42688aa81fb0e7476d40178b3617942ed85e30bce188c3148581032a16d422d80a9022e03f410a86d3002d02a62f385db09b241a417980a9134103ae27680eb031d11865dc86411779117e1f2900503fa24641ad82031186320222dc5f30aae18942f744578b0216d221ac01913391076241841c884b21dc14988a2883b0e3474b86ed0e3612e2204c4cf222d10162078de887d300646bc8bac87cf1d4c41c43c980ba043215bc5af0785062e352897f0d4e1af40608cad023611fc25e850a80b328040c582b7056a016484743bf9d5a14b215bc291056e3a7415942b78b060ad432682b508fe0adc857829103160ad47618f8b0c42177c2728ca721ea1edc207810d03a602d41ac81fd1ded0ade15a83bf056a062c15b823f0c1a112c3208059163622dc2c489b1162a180c65842b780320ada1dfc64115f50dbe0a88674856b2c8c15a89c286230784174cd3f0b250ad65918b470b122c445918889153e016440689bd142a08fc30388b3201e327470d82b30bbe2c644d88965030232c465b844b0e7e2bdc3648e8b0f090ace582864116010a8e253846e852f190c441428b80a6118203bc07100ee1012144c3810ada1d14247887484b7006414b41a382d203740d142538302094a0afc5f302bd) (ReplayFast.packedGroup 6 0x56c336401b87123cec04f8f3908c6001423f8451015e3cd40898c571f12006c0b54113813e02bc79a8be108fe0e2479d8f3908c600144fb8e1102263ccc1da816b9b021bac0adc71b096604fe2908efe8227300c01d83df0fd502be5f083891e72118c00283af074e36047998ca11f1200d487c901113ee19a479b8c5f0dc202ba05ac401070e41d204fc005013e02d479981131e6e0c7c09f8a7b21923cf479a84631e760e346358efe827f02d479981131e6e0c7c04f8463000a0e2479d813f01c227dc708803b07ba0d0436f86e5010e19c47168d81075a3cd43468e86827f02d40898f37027e32840ad413f87123ccc18f846308fe302409f8e1100760f741a086df0dca021c33891091c5a3cd40b4c3ad1b01056e28588cd1e79044e04f80d9800a102c22140b5876210f404fc005013e3cd420680b5069a111205ac6591bb2114469340af863e0d0204fc6591e760f5c2318eff013e3ccc6ec8ca1071a0c742288c6b015e3cf4218850d02a2053c1428ed51d0e030424380ff0d0e1a3c370871d067e1db425b40b1872a02c204fc3e51e6e0fd47088eff1e760f5c23180051d0e121c05a80c9072a027a064ce8701b2038408681cd03a63c5479582630cee1af410d8cad03ba3cc205ac487064231ac88483031e7a1bb425e840f0a2240940a780b3995a3b52058c95b1c5902be5448f35071a02b618d82b2813f006c6c0409d90e223e204ccd81073a3cea041c3df1b7900f606e80f2800b001470880ad1b0202bc795803d1e7a3bfc0588f390a3a148c032866d0ce21aa4382815d045e4312002c03d1e7a3bfc0588f390a3a148c04c84290dfe1c0c83e86a9000a21f403f8039005e3c546c081c71e5608b40414005813e396477f8005013a04a409682b6813302c479c83df01323cca04fc0b11e7200f479e8eff0a3a148c01b8131010a3ccc04c8fe300fd026600280b11e72027c1eb83db190e3cda002c4bd013202cc76a80051c2204b477f4005807a00142f684bd0166135427086350c621a2c76a809902523bfc0958e59018a240c7018261048e14f2059c0990252001404e8c2a81333bfc0588f39007a3cf428e8e87013213ec36d86ab02b1026601e85af1e7902161ef8fe3152100f629181131dfe05ac79980b31b020b84333866d0c761aa40648ed50346044c839803d1c223bfc0648ed5025639640248005018a05ac79980b3016a148c0588d8105c2199c36e80851e72026425e82f11e6e0cac1248ca11c0503260b58f330a4602c40598d8105c2199c36e8085000a3ce404e80c902421f840b4403d82d63ccc29180b10166360417086670dba021477f80051e720274096803d1daa3cdc0648121097a0bc2059c0851dfe001404e80ad1c2207c40b58f3301623ce40568e11010a00140898a910ce618ec059884b20e63a1c54e8ed4816702c479c80ad1c2205ac7998a910cf21aa40598f2b1dfe1b9c798408582d63ccc77f852301623ce40948085016602b47958e1107be2a4433c867b0d521c143778f3f07ce3cc4180815b0a423cea042c0851daa04a40b58f3302263bfc2918d8105c2199c336863b0d52068e0ac851709f212f41984085825205ac79980b11e72068c6c08bf91c2202bc0428f2b216a159a0d1c12902d63ccc29180b11e7202cc0568f2b1c220f7c548867b0e0a1bbc79f83e704363cc20b5cf3b034636040568e11000a3bfc04e816b025207c60968c2b1da905ae0d18d81015a384477f80b11e7229fc355870502d607c419183251e6a3cdc1ed8bdc82d702c479c8eff0a42068c6c080ad1c2202cc795816b179d07c60568e11000a17842f680991912322c01c80371e2a39640628e788347044c0588f39013e3a1c79d81a317163cd201ec1310079068e243899082d700140f681f503e23c54793816b03d105a625e820e822700140588f3908fe044c79981691b0243e4333866d0ce2262435487051e763a1c6568ed50192068c77f420f85e23cda0d1c52102b207ec09487e11e6d05a60898f3308fe00140588f39013a02b47088eff1e763a1c29080b71cb205a433b86790d7a1aa465681591daa04a4615416981623ce45488129025a15fc76a41139e7605a408980050bc217b404c804709320c8c57e9062822705a46c081131d0d05be06e80f6822702c479c8eff0a42044c34786bd0e0a1a9c0ef86b082273bfc23f852301623ce408080ff04e2000417982fb022505a677f8f3102d23604059821b1e5505a60b48e1108fe148c0588f39005e3cec08980610cce262417281011d0d05a60588f39015a02bc6c08f2b1dfe0c043488f3a8227148465e400582de05a470881a31e66013479d80051b023bfc0588f390a4202bc79581130a463224645820f00c237ec33885c10e0a3cfc2148bc707ae0c9c2b1420f800205bc23f80051b02148c1628e8682df00146c0852300ca02c479c81691c223cec77f8521015e3cac089866d0d5205bc2b98f3082df027c83986d502dd068e79d80051b0205a47088eff01623ce429080af1e56044c29180b505c219c438284c482d33bfc0028d81005e3cec089852301623ce429080610cda19c435487051ac63b540b48f33041e0f5c1ed81a2841f148c05884291e7105a60028d811e7600bc29180610ce21c14334907d01623ce42908113013a0f7c54881fb0fbe0c1a01ec03d1cb1))) (q (q (ReplayFast.packedGroup 6 0x1c0028f3b010a10341d68e870882030428b8c8919160fac1fc8f37201a3cf426084850e51021679d802f1e66000470881371daa04f400384e91912322c79a838d010a0fac21b83f91e6e403479e84d70936120c5614085805e3ccc79d8eff0252001c28b800502b21a9c8388e971e7a103c1db8440805f00047088eff026e3b540948007000a02141fa80e3005e36041d98f3b08823a1c20780c114863cf2017cf350a2e05643539091005e3c5461983951e7500be3a882050402159c795401b87ae10a2000c00720f6036476a81391dfe00046c0801b1e66001c79d81290a2e001401780e31e6a0e545b48e2c81c70e94687402f805e322464583d707e601fc80686791e7a1aa488240d99dfe00046c0802f000e13a40948517000a358c35386a5212241f4716807f07120f5c2a4907a8133026479c40018002021683d800680e7056424381010d450006003801b1e663cec094851707660f5474380e11dfe056435386bd00023cd41918073034602ca000c01b1e663a1c09480070a2e0ecc77f81590d4a41f435386bd000a27bc79d848701fe00045e7807f03da0f5c22084110476129a00dcf3b00363a1a01dcd631dfd006e042847f090e3cd4003803b0252145c06c807f003619e206cc3df07ba3ce42bb8f36810b00ec09480850dda19e47778a9100fe3cd479c83d707ba3cdc80884bd01b20a0476a40d9881a04a400288371e7a3bfc61681690881021609480070a2e006e35481591dfd001e6448c8b000e0e2404280e31e66048400d812901b20f5c1f58e1100762fd46c083ad1e763cd4743848700fe19dc35e8cad1daa04e40df40d9810a0364090413f81ba1e1a090cf3701c63ccc042800707123a1c1d583b71e763cd46c08487006a2a1a07ac0611b01038e04283b1000d021679c8f3b027e038c79e80071dfe021407a8e868203021c4c4836d001203fa042cf391dfe02147998051000e0e246c0812102d63844086810082d700144fb815b87ae2e1a090ceff0252360479d8b851e71038e743801b02523cec0038389090a038c6c08121131203fc77f80011801038e00d81291e720214799800707120ea479a80e31dfd04861c485b88037001c00d86b30079040600d8d930af6214a042cf3b1e72001c1c4816b1e7a3bfc7438519090a056c4ab84fb097a021476a80c110b2290c34781290e0a027c21440858186021404f8121085205343808f310d7a0bb40804085825204dc0428e1082b71cb436d87030d5610a40ad815882d73bfc743800702d6360407ac06d1e763ce400d80dd01e603d409480c314fe062c76a416b9e723cec290801b00ba43e4086866d0d520564094803c82b704a404f40fd8ca2300a071c51d039e240204fc00507ae0f7c4fb8e10800f001c7998f3b013e038c6c0839b1535038e0718f39000a006c04f90171e7629545b340e39e76006c04f80071dfe3ccc1cb8521138e18fc586409f9e76001c7998005013e3a7480b8f39072e0acc18d8f350b06332a04fcf3d1d3a027a056c51b19e6018204fc61b1e763bfc0038f33000a146c20e8f3512d63cdc18f809f1b0200d41cd806109e6199c25e86dd1b760f0479c83d714f5027e0038f3314aa3a1c79c8485072e0aca003c01b000e3cd404f8f3b015a3cf42418eff0a361ec452740ad813e3cec0038f35000a405c79c83910159027e79d847f013e001c79a80510036001477f80dd093603dc09480e321d643241928f391e6e0e4453f8d132211038e028801b013e037407b81291e76001c79a83d701c63ce45ee8ff914fd038e0029016813f001c79a801b018e030c8198e871daa0f5c04f847f195a1a3c35e87050d4e3cec24c8611138e3bfc5ee8f3907ea384409690ba813f006c0c68f3b0b12203a003c05100363224645874f06460d741eb809f1daa001c0578025018a3a1c07185391a3642fc307880f1e75038e1918c99070643343b38f3708fe3cf465684c10d0e079c1e281eb0f5102be06e8dfc800f006c028832306ba1d3c277834f000e006c028874f0aa20c8c6448c8b217e15b44ae83831e7e184479d80e308d9001e00d80510e9e0c8c1ae802b12ba3cfc00381d3091d001e057895d1e7e3c5479d816106460f5c2a28d810066001c0fc81f71e7a3ce428c80fc800f360478a83d71e56417400386711c221c141fa875f1e7102be1918e98813f006c039c0510e9e01cc0618b2d06460d742cc809f09de04dc2c08c0e813f01443a7832306ba166406e88c08037027c79c8f3b003602bc79a811302b605ac08688ae834711fc242837f08323cf20b5c09f1e7204fc79d415b813e3ce479d801b015e3cd40898eff0a4205ac799815b0656196426d8f3682d7006c0578f350646056e0e982bb094d044e1cb839d1e6636040e984d8815f02bc2288f3b013e3ce41c88367003612643088a9a815f3cec04f8f39072202b400dcf3b013e3ce400d8f331942044c79a831b015d044e1d78d8121f219c4382813f03f63cdc80883d719f902be00d8f3307123cec04f8f3908c6044c79a83af1b0202bc87c411380363ccc1c48f3b013e3ce42318c0302b61bb200dc01b07123cec04f8f3908c600141a68471068a0ed41d38d811e6a044c70889f71dfe315c290831b119d044e716866d0ce21aa4382811309063cf477f85211ac62f7476a83db08123cda089ce2d015f) (ReplayFast.packedGroup 6 0x11c231807f0cf61c1403c84290a32127c79e87bf1e6a0c8c1d490cd06c20d742c185990f2220a205cc39d17e9002679c8f330012020e1cb8f3a80133ce479980011cb23cec54886770d0211945358009010502de6c08f1502c63caa05ac3ef000a31340008805000a000405a804d07de0c942c58362816b0fbc6268805191d02ce6478e11064a3cd40008e59008e0d741eb8f3b1dfe1f7c4d48bdc81330e4479d405387120c94000896b1932014c26380b318ea02dc6c04053871225ac64c83250002026402980b507da02e204cc389064a25ac00280c12022132404c81fd1e71026620f83890002026463a804706b903061c4896b19320c9400083e507da026405ccc75016f011c7ae40b59b0202cc1c4805307ca0262029cc99064a25ac002901108061a2c72e835d06b63ce4029857d00b60d1a059c38912d6001479d839d1e7240141f284cf08064322058c0011cb204c400290d7016e1a1c35e851720fa1a9c3ef83d707ba3ccc1d990c90f663cf2056c00121023962039c0731e750216192804707660baa039c0011cb202fc74380731b021d245ff86951e66046c25e900480e700040848e871cb202fc1ea8f3314d619f44c48653195a3cd423f8a8c807b3a5c3748a6a8073001403a8ae91e7a000472c84111dfe1e9c76a812b098205641278e94800f00e4003403b87ae0f6c1ae804d1c2100e619183a7059e0dfa01ac0011cb2053c77f8ed502560562017d0f9113207ea003c0011cb23ccc79c80051e763a1c05e8eff0a561b2c098812b1c223b540a787ef0a59000e1d7891480033a1c01c8f3500063ccc79d8001000e145c0028073004e030c76a80850076360401a802f1e7203d4333866d13121aa465681a3086e27dc77f8d631c2100be01d8d81000600bc799403b80e6001c00180c7194e000401e80ad00da00e479a8005000e000c000852b0832030c013803b06fe384420189f7205e139c05a40ad80e6031c062802700723cd46448c8b081a0eb43a24085818e031401380391e6a000c7998f3b1912322c1c48397010901ce01c8f3500063ccc79d8001000e01cc1cb839b1e72360402180dd01ee1394775847508aa349a039c0391e6a000c00080071912322c0398ed5015a360402180dd01ee139477584750bbe17b471190f4815b3bfc0018f330002001c28b800500ba0b84086866d0d52358c708807100923b9c4fb80f10a3e03ba04fc0dd01dd01ce0398f3d1e76121401c8f3500063ccc00080070a2e3bfc295809f1b0200d417080ad0cda1aa40ae82fb19ed027e02183ad05663bac0b74073800215fa01cc0031e663cec00080070a2e0e3401c846309ca11d40638e87090e357c38a80871312073c8848cad1e7a16f479b40399d0e01cc002800100723844773859d000e139c79d80031e660e34243809f056610dc79c83ff01fa3b5406187e10a55027e79d848700e6001400080391c223b9c2ce836700063ccc0038c891916126c2808509010202e48068ed501fa3ce201cc0731e76000c799838d06ce0004003851700723ce421b8e87090e0acc24d85010a1228c477f809f1da901ce0398e86813f1c946b1407380023cec0018f33071a001c28b848717b21bb4812871b195a12e476a829d018604fa01ccf3b00063ccc1c68001000e145c04f81db0851000e003800309ba01cc79a80b100723cdc80284c70a5502c6003800309ce11cc000838901ba1592039c0070006139c2398323074e43aa01cc001000a000c4538e11000e137479d851706423a1c2438eff06da01cc376812d204a1aa476a8e0702ba28c4172814d1e61000e79d800100063cd40598f39144638440608f370072360418d80b0807300e40018f35018200040598f391446384479d80070a2e0ecc7438eff090e01cc159812d1852126c28482b68073000c79a80c1000202cc79c8a231c22014479d80070a2e0e546c083d5039a074c74380dd1dfe3c547958487007207d410d8bcf1e6204b476a8811029a28c40648c5d0a060f5c3b940c181663ce40018f351e7600140608d81072a00140598f390182360419283e50002288c70880031e6a38b4336871b01c6118c1d890ea81c73cec00385171abe3a1a060c3b303f902ce20f80e2815f0ed415940039e7600040038517064603040808d81075202bc2318e870346000c79c852b022612cc1598715170214044c48a310165000e0808d8107520c8c028800500de030400080af000e03fc7088eff0006039c6448c8b14b6048477483f305b64032080c0ff1c22030419180510002322464581011e72218c2878615015e11c409083d7112619740f686d903e6408403a8173005504861d2840d000a1102080c0ff1c220c8c003810107ae0f6c79b841320220e9c24a837e82033cec1ce8e2d0ce21c140038517085103fe0008a2301c714b400340c18646014479d8001000e145c0028025003e02ec74380c11c2227dc5118f3901b2068c07f868f0e0a038c6c0806f1be614ac0fc836081c700045118f39000a27dc79d80070a2e0e7400d40d987120ea40ad8d8081830c8c1d3803b9d0e030c76a80bb1e76001c28b81a301fe1af4353803a810b3ce42068744805f00040038517013e43e444c8cfc8003001c83d802f1e663bfc00381290a2e00046c0803502b21a9c848806107363cea000c0011c2204dc76a813d0252)) (q (ReplayFast.packedGroup 6 0x472c8f3b021e146c232839b115e39f445540399d0e000c79b803d1e660c7c0008e59007e02f486b865f008236040588e11009600e4795404b82c2071c78a81651e4e07fc0f44039806a000c79b821b042e08747988f271e7e00e428d8f3a8083409433680ac807b00d40008e591d0e012c86b90250cda00f48408d80807b3a1c0008e59006a012c86b86bd0d4e00f40ac851700820e240018f37016238441fa843c809711fc24488631e69010679d80011cb200d401e851b00a600c60188b6900c100f60008e59025204c45118e10806f000472c8f3b08ca000c79b8e87021202f475580411c2100d679d805f1e7e00d40b38d81007a002401b8e10807b017c79f8f3b006a059c6c08001007a012c799403d80be3cfc79d803502ce36041c480031e6e0e3479a80370472384423f80b11d0d00d602f8f3f007a3cc479d8f3d00023964002807d1b0200c403086690cda086c765907d0d523cac44a8073006a053c70885211daa07fc79c812b17fe1d44799407d807a3cc410d80b680e7000472c813100121f9c373815703da3cac17d8eba80bf00f41148f3080a73604025c10907a9006e094801b189901061ee87c0807b3cf401e80411b020544002840f0cea3c9c0e982171e55010679e8151000a00f420786751e4e3cec02581670081012e0008e5900623cf40a88005007a103c33a8f2700c219a483e804b1c2204c403e868903e60724795404b82a2001420786751e4e01c4574804184463cfa01ecf3b1e7a000c79b80011cb2001479c80090a4238440388ae91e7e00f46c08031005e0e740308dfb1e6619c42e0804d0e0a3cac00d8d2304463c9a01ec0091c223cec79c8f3d00063cdc0008e59007a3cd40208f3307b203040254041876a0102025c3d911bd01060e980091c223cf479c8037000a01c45748f3f1e56170415a403d800a01c40a88419015500de0008389084100260008e5902620022003c4bd12a9000e00080371c22012c020803d00063ccc1f783a90165000e039803d006e3844025804100063cf40438ed51e76000472c800501220fac1f784cd1e723ccc1cb851908ca014c25984bb08fe186c003808f0545014e0008e59017e1c5c356808f14d500f601b8e11009601040018f3d1e76000472c80051e6a120c01e809107ae0fac1f78f391e66300c60e88de807b000c79e8f3b1e6a120c02580011cb2021c76a80bf006e3844094803d1e6602d40428f3900a602ba025c0031e7a0ee402f4003800239640438ed5017e00dc7088f3b01720fbc79980031b02023c33f4003817200dc70883ef1e660fac79c83d71e76000472c80031e6a237c371870117ba3bfa001c0b9006e3844025808d0002396479d83ef1e6611941f58f39072e13340438ed50006000472c808f82563bfa025c0011cb200dc70880b907de3ccc1f58f39099a0f5c0438ed5017e00140258073011d012e0008e591e76119401f83970082012c6c08f1521f219a437086ad0686035c0c0810b10c902e60008e5922363ccc20a80871daa00dc7088f3b0172005402083cd1b0212f41cd90df1dfd02e688d8f33006e3844002809100e704a477f80011cb23cec0438ed5017e1b2c0398f38810f021c79e84cf029e02e40948122817302e479c8f3b006e38440438f3d082a133c7268f3300023964232803f1d0e3bfc290884681831b8c3808bdc810f02e479c8f3b0002396428c80c11dfe056404386a6818300dc70883b901723ce402f8f3b0a32000472c81290d5e0f5c1f78f33072e10a438080878d7a021a05cc0371c220ee41f580b91e7a030409486af00bd030601b8e1101723cf41f5840b1e763bfc1e7851b00023964192832b1e663cd4232838d09061bd205cc3eb099e053c204802720ad00de79d80011cb200dc77f81310172002479e80c11daa133c8028f3308ca3a1c423851702a5030677f80011cb204c4039800881730ee402f80011cb200dc79d80050262146c5e8800902b20f5c04286a71e6641c474b8f35075a104c22040b783a63caa02fcf3b1e6e000472c8d810062017c79c839d00c2199c4c48087a21a3a1a02fcf3b000239646c08031000a102c02f80b7087e0e240308667010e0ec40028f3b1e663a5c6208f34816f000472c803107ae0fac1f28e111e660e6c05b8bf480bf145c79d80011cb23604018805f0cce19b4043871b01723ccc1cd84651d2e12cc79a847f0aed02e6002841a816f04c477f407f89ca0d6a004c0011cb2002405e8e868013002479c80011cb200dc0028f3b01720c94029807f1b022fd471687e307ae19a40f686ad01aa034c231825101823c5405b8181082e3cfc11d80c306b6163406286490b7e37ea062cb4911d9030e02d85890b16043c45a40c18aaa06d203fc00901720004023807f075225ac64c80b31ab216043a740b3864a081c808407f9e72002479d80b900a6000472c80371e6a01fc1eb80b301aa19f4341863b0e3a030479e84830a3212ca060c3250002396420482791daa12f474a8efe816701fc1eb8009008e02e4192846317a901fe79c80090172000472c803700fe19dc34080d508c60ed405940538722014c79a40b99e76002479c80011cb200dc79b83db00fe19dc33d86810e0a035405c8d8101820e442558f35085a074c4ae8f2b0b823cfa060c0090002396401b8f391e763cdc1ed80b91b02) (ReplayFast.packedGroup 6 0x24e5b780930b122e5a01cc1d30071039e02c80370b063a7415480e90b52039a074c0590b063a7411c85790a25039e07380e91fb23f441c78dca81d303a47e483951b7103a61c6839b1b81039e29280e709ea09dc7578ec1072e3af2050c5831d3a028407480eb01f2149468b8cd51b460e6c7c940eb8c42177c01b8589000617e474e819b056614c4320823f01d903a605082a90b06188401b823f04a2000c2fc85df1d3a169c07480010ab603ac15980ed961e329c57d875d20cd03ae00186210bbe160c74e80f90706149401380151a32043477140e981ce03e43bb40e7870600a40d840a1806e070c0d48000807b0c5c84385ba80733ab423a4037806e160c01c80a0806f00dc01e80c189ca18842ef8ca713de3a7487a8d650b1a16242af845f03a63bdc1ac403d8b0600f201bc58301822d4c0608583006e26c447840378182160c74e8b73131a112c2c182a9147600dc31085f9176616247a68ba48183162401b80030c4217e42c18e9d055219045bb8a3f16ae2e9c225823f018214cc5db40c184ca1994599833b19462c6a050cb9b0c822e6201bc0dd006d00e63218038806f160c01b407d8a4e1f1c756403780fa278a001c003019e0422001c037000618842f080cf18da160c42b89ef0c1101f632089de807b23d432088f0806f033c31085df0006160c3c28037173600e63268bba806f033c31085df0006160c3c286410c862e62001ce9d006e000c31080cf0bbe00e43c285a5033d00e64338b40806f000c06780370c42178463685df187e1e144ea40378006033c31085df006e00e45458d548073033c74e85830c42177c001858d006e042421e8d55190211e42859095018a0dac07688cd1fa900de2c4858d0c4217840678c6d0bbe27bc3c28039006e1c8c0c78815018208c442f4039819e18842ef878513de16242c685e118da17e42c185d1021202840c7881506ee211201bc58d021e01ac0e98ead0a9202fa001c003006e034401c8e9d1256039c46c403988c600dc06880030c4217840678c6d0b063a742c68589007a039c01c403d88c6246c35d879e806f000c31085e1019e31b474e89d10b1a16244e086bb13b9000e00186210bc2033c63681091a89000e01b844b007a27bc23180030c4217840678c6d0bf2160c74e823f01a216342c4810910aa028403e8531005900de01e89ef006e034474e87ba806f18842f080cf18da3a7401b403d8c4217840678c6d13aa00f474e80d10c82249c07388d4807b190401e80d101d216342c480e7056a24bc233893481d3118c2c680c50b12238c2d884f6807b18842f080cf18da2752001c0e9055203c4001803d01a21dfa01ec0eb01d20aa401e40f193de039c07482a9052d03ae31085df019e0aa43c280e90c8628ba001c2a90c4217840678c6d000603a631085e1019e31b415489a70bbe2924074890701a228943c285a081d30aa444580e785a6325c086406d892233dc15e855309521244086806d19fd02c66b987b721ea31bc0588d8b0531038e21c90f481b3164c04340d79c7a279206acd9101d5034e012801f1be60632064c0711be61aba063c89f0c82226a062c0ad116d030e08c805a818320541c48196817f0b041df40bd8032266a05cc0191bc102de15587f2816b00643cc40b3808a06da058cd7307ed02be0248266815b190415a4099878e3552049c6bb1aa9024622880e8811f0a441394087950a1904540408585a604743e2405f80be2532041cc6700b501f60c7885706d6213a039c53b0aad01862f9871880bf094c51b40538cb23892025c60508963e8a020c1e10486182c29a85a314ae1584164403f81ba268a01ec641144100ee00c876d10e500e625f88ee806f19044e74035884a221a018c5f31d3d00be00c876c80370064572400989de0b640468149158d00163278a48800719044d140019dfe001401a80371e72002428e8e11005e3ccc00083d7189a04a40ac86a7006200dc79c80091c2200bc799800500020f5c626804d01260b6400d80031e6e322c191803b06be13b435b400180023a1a018c0371e723cd404c80031e6e0c8401e4001806e00d479c851d00623cac01f80411e7e000435e86a703bd00060008e59017a00bc799801b007200d2020c037001238440178f33009a00146448c8b0452088c7988f271a4607fc1fe83fb061608ea01fc0011cb200dc01a8f390a3a10b438086bd221a3cea018c0011cb202f40178f33003600d401b8f390a3a087479f8031085a1c0435e8039a1ae29f423f8e131e6900c60008e59017a00bc7998035006e3ce428e822f02ba25743538f350d7a29f2017c01b006e002470880351e7214740018f370002396418f83d9005e360404180dd007e0cd421487010e061b8c354834102b203440948a5f1375006e01a80371e7214740018f37000239641c4801b1e6600fc18f83d908521c0437191011e75006e00d8f35071200dc0048e11006a3ce428e80011cb200141d48d810062036401c401b871200dc0048e11006a3ce428e80031e6e001419080411e663cec241836d0dda41c43548701003629fa020c0031e6e0c8401a80371e7214741ec84290e0200f6029907106d900e60948c4c806f00f47998035007201046c0804b006d014e158803480970eb40254041807200d402083ab00970ac479a4041807a01746c08f33006a)))) (q (q (q (ReplayFast.packedGroup 6 0x4c2ce8451001e18942fa8ccf0fea0ab44ec404980c20ab42c740138102004c03a804910a2022c00787f100c2150c22885f52041022e00780490fe201d42a087ce80eb003c02486190bea061a024c06708a20122033c08104260184007861908a212646328323083243341af80670c46299c3c48151088d019e22885f50fe209b45c180668093189c23a40138026012487440618b160654007807508a2018413d40758c4e35ec22884750696160422887331091014e03380ee802b150c25a80130c39003e156800f18ee014c04580750029022e007824b01021144822810d08ea03240e684b080eb014c37c823519f1014e152800f1d610056007824d048a1144771400f801e092c126801500e2025a00ac00f049a09142288015158a414c77d87f701de26c439d82ab06fa108a00ac00f049a092c30c8451002a3734015401580a60914125824d002a003c040807505961cec60580ef18ea18c410881c921d1014e12580810b360654874401588a22f84275859d135a014a007c24b001e0204228859d0116258c02790e8801f0054007808108a21f4c31884ed0516113c63b8a690a7901be75583e100dd02861a28c76812f00ac30c84511b99024e1568cf880cf01f40334085854a05f2033c06701ba03cc239824d01ba03cc2fa830f0c322b6c22e802702fa0a9400f8011004a09bc20c81af051e05446f1902080fb18641d38ada80cf0aac04b8011004a007c30c8adb04de106460240599ede3e041808f08809730846118636808311f4023819c807328a43988b7e80070afc0014037807200da01ec45118ee126424e849680731e0407990cd145900de75a80f28007037401c89d5006e00e40208587007a27742988e9d13a2351400180c1194627340d289c4807b190401e4041807a190401c8d450b1200e44e089d50072277474e89d1006e030435d8c3e807b037401e80391a8900f606e858d007216244ed89e513d600f401b82b5037a275406089c8807b00e474e80dd139d00e674e804100ce00e42c68589007a0ad45b88b3d0676012c4f789b1124e1df44bb404b9d3a01040cf803d8072019c02080370c4217e42c1858d0b120ad401e8059094226c44b6826906ed00f62c6803900ce160c74e804b007a332c03e8d54807b010401c804b006e163415a836b00ce160c154810d03a600f41348fd8809700dc020858d056a0dac2c48085047e00e40338003107a012c3b880931ce224244f7810d00fa26c427380af03a607340358317130e157c1b78e0e812701042c48baf0b1a019c2c18e9d199601f4049404b80ce012c02085831d3a3f14665807d11423f3a042c039008200dc74e82a91492289c510858d0b120ad451a81bd148100e602580410c42177c2c18e9d0072163415a4039994e328428581a11bb20e2401c843d014a3264042829b1b910216042839b072e371a042cfcd073a36da033c04b0082094431085df0b063a742c682b500ce329c23c8dd919423b7c01c843d0342142c3c083830149019e020858d056a3a7408f80410b1a0ad42c4804b04a2000c03389ef01e602ea033c0410b1a0ad42c4804b04a2000c31085df0b063a7415480670142021405dc5b11cd502862c682b51c8a332c80b851303a6070c8798e6104321d0a042c0f309c6021426a4067856a068428585b11f9d012e025804104a200dc00185831d3a16342c4909503362dc45d7836b11d602ec02c8e7100ce024e3218b9280cf27bc0608dfc80b33a745b884a509422e4c0608b4a8097010401b86210bf23a74154804b14921a844a58a270b1a0ad42d98376809708fc01b8531066a000c0258d990a95012e020823f006e14c419a80031d3a06043508977132e21ac025896d0182190c4c040418c821634033805911ce3a742c18041212a019c02c80c5006e18842ef842711b20dac2528fd3087a1ff41f290dd07e2134c4668fd680b3024c0e9806700b208fc01b80030c42176c32680bf09be29c44c28589014102fe0e98eac8127193402c804100ce3a743108003006e08fc3ac85db0b060aa40498589172e043c309818108e605e44c282351592246474740bb81a6080a050cb970302184a033ce9d0b06010484a80030c42177c4f780a10176074c033807d018233ac05f806b02a231bc756858903c6106c66e406784a2019c6fa90f501e502ee05089ef1d3a160c020909500b2094400182a9021a019c02880ef004a032c7598f9704ee06c47aa40a193de0104128858901420304086818d008e03dc48f40a18c42177c128858913de3a7485b84e50e7a174442e80c710da23bc09788f680b3162401b82a9147214c402083350a8e1cdc3978e9d1456163450b85971489010601b86210bbe3a7415480410c8228ac2c48a3900b2163450b405980b228cc65386bb144901660aa8a1f0d76376451240418c9a163412880a101d219040738059006e000c31085df0b063a7401c809313de01040798105216e019e0658e70808307340e181d313de016401b86210bba17842c18e9d055201f44d88067017e39d4665803d09be3ab483a840f1ad20d643b981e5097a0f5c13e840702ee060c01580bb01d60dac5bc897b008229e2075cfc91dfa3c4c32a8e3681d3188401b80a101ce016411f85df1d3a169c2d18039012627bc2c18e9d0b121a841348b79175624f44c984a10fb1) (ReplayFast.packedGroup 6 0x3442057c56f004602e4055856b0b0a07040dc80ad017a02bc68883931a3d02f66a68c7a815f02b42f985f5015e342c1c78d0520ba0d6c333866907ae1b7483e826318262a6468a81a706420f0c2c88cb4815f17cc2f885f7072617040578ce0817302ac01185f30be217dc5f9856b038206e45fe8be317a61704057c3e9005e4222055c023006633345ef856f198e0e4c054c585015902162368cd718fe07bc65d40239a6e021405c802308762fec0548404804702e404280330be617c4056858f017a2f7c5fb802317d60e345f6856f01c9008e5e98bf7006618b42f9862f0bea18ac1ad83f500460854057843308722e5405540bd8be617c404280330b1e02f42b780c9018e014419780df183d032605685f30be202142c780bd0ad215bc064839b01b2039a064c03319a2087469040bd815a00cc2f985f5019203a406540b98172161405e8085006617cc2fa80ad0192034c5fb80cb99a234341c78d0706b60fd41eb80cb1829034e01980e901a62f7a074c0ad006617cc2fa839b072a340c663835b07ea0f5c60880cb83ea1972064cbd318f20e5463e40bd817217cc1d580ad0ade15a42fa80bd01960d6c06480e780662f7c1cd8cc4819700cc0658cd7044e3212065c0b9015a18b42f985f50c56032c1b9837b065e037c27f80c881cb08645eb40df8432306206cc2191921032e0568a5901930864648839b17ad02f601980c919a102be05685f5015e1ffa054c62f006601a431685d721c217cc2f885f50c5602a47a2829d05ad02e606580330be618bc2f8858f062a1ae42f985f10b1e02f405c40d384362f9a05ec0330c5e0c5410d8cf1017a336c0e082191919032610d8cfa817300cc3178315198a330405c80bd197e07041128c84817317c435c40858396021406480b8819717cc2f883b10b1d031e2f985f5074a1d3a042c08519be2f8c2fa83b10eb602b4670839519cd02162f985f10bea17dc0648085019602f2042c085037200041138cec810b021406480c6810b02145f18ce1071e02b42c2878f19ce2f8c671891d090e30d2063c5f30be217d42fb80c70197008421a833b0d7202b2064c033140d031e019862f063202f62f985f10bea17dc0108435067a02f2042c5f30be20eac042403383a600cc0e8810c817317dc2f8801b0c8202e2025c6471bdd00ce02580c10be207440e981c917c631cc0198def01822f8c63181290c961ad2025c5f50bee03cc060862d0c5e17c43158def018e074402540c78bea17dc2cf40c584ea3d8a060c5f70be617c401dc03b1bdd02fe2f885f7128a1d344b040b3816616b42d18bae81772e8c4568ba481671e845d440ad856a02b406f8003140102be2578d548153139c011843700ed02965d6893f21122542051cbad103e2a4c84487c281433ca43d14059860a016417e82ff1e09027e3608593019e13bc36882d302be31141f78185047900c62738017802e00c204bc63f14dd024e67b861b13b212441538093021a20fc2ca81c3039a04ca049c64700324284036861e81231db41e5408b8c8202265c780890c8e2e42044c0030d3902162b4858e80fb037400780a280eb02346224071819e0022033c64115b1018606c89d480930c8c75040218faa022200aceeb13b1004e27289d8801f003c0308013002a00845f08049068a019c31183d3022e161445d40678042003c0308013002a012430c84510bea16141944049981231dc7c486270fe20de402440218cae004c0e580710026018422884ed1d3617d430c800f002a019c0b6802106521fc42ae881880e3008400a801300c2003c30c84510bea195c03884b5065203740a240718c32072c033c01901662232010c01303260084040876f08a2003c2fa8021199e1864009801500c202041af806708f601c45f48c51013d019e00a84ed00ce027c038c0850125019e228800f0bea0084667806106be31da010c019002607340e5888c802b0184007845110a2200420c801500420dec03386230c4e18e4533878908ea25cc3fa83f51b65019e42884510bea040c7f240219002214420c85f50eea0e043138f48802b20044288419208a004c030800f0c3211442fa8be10d0a0dd425a85e30c46189c31c8a671c561e2416a897280270184007861908a217d4009806700e21a1400a8021016e049a033c067002641140078619010211442fa8c7708ea0394318862704260b8c0c38175174101c6033801310a2018448c820305960c8c5d0802b008e041a033c45117c216747c18a8b06ae019a010c02100e215744f085ee8027004c049404981ba349200acbe100c2003c30c808108a217d463a80a118ee3a3444286310c4e0d4c03e82130a7e0052009c01317c201840078619010211442fa804900ea1fc40458c75014222143188014811701d4009800f009201843f8855d0542349404881711f120ed411a827e80eb0a840098be1001e186404084510c4a178c3118627042638ac23a87d31dea014c08b8c8305de0c4c7b640498b0a004e00980610032020422880490c4a189c23d8075042a074c0e8888c80eb01d46d7811705ea426405440758c4a08d4106821521623aac37b821910c10126024801300c2003c30c84510bea333c03a86310b3a11ec1af804d012608d43eb40758102004c1568075041a08d48298d4e80eb012422885f5161207aa009c04900c2)) (q (ReplayFast.packedGroup 6 0xef4128876d01261d943a58739016a167429985c71c7a0cd40bc84ad0c96022416882db0119004631f8009016a0044311864b0c92021c0458a6080231db404987650d820ef42c980cf010602b43848c3b0012138405a859d0c4602241688c8118d100261de876d01261d9436886c10ec602d4011801100e2002405785330c7e24f408a8c5304420b1a004c3bd0eda024c3b286c100221b4405a8071004600240078d470eda0ef404987650da2045416382dd0c7e1db405a800f11b21db405a800f1e16352a004c76d01261d9436083bd0022164c06780090e12020c0568023013618fc53a88ca80230ef43b680930eca007c0678d5b02f202d4008800f00121674325802514a20a9405f40258946007c067876d00220ef404987650e72171c19a85331ab6009c6ec401f8eda024c3b28739004a007c00880a7094614cc3b680b5001e009c3238a76804f179422483bd04a21db404987650d821d8c05a85ff0cc209543248061011609aa00fc76d01261d9439c8e3d0945002604183bd0eda024c3b286c1016a167400480cf0086356c2c981790022007c16c80e100dd007e3b680b501261d9436083bd0012033c2c980111ab605e404182510e72007c012c3350b8e128a00fc4eb0086007c155847503861e2a00fc5c9005500463b680930eca1c2404180ad0046026c04b4009810602d42ce8545001200940088027003e0d840148eab10de36140f582108053007c3b680830012009c05a854500220d841578028805716740378eab0c6a3612014c2ab038639b41428e090199007e004801f004a13ac020400980ba008c041876d01261d9439c80b50a8a011419a80470b8e43c4015802906c2003c1de876d016a128c0d6824b02f2024c3b286d10ec6002402b81770a5e17740578925022a234c02682c680af06b40ec8b63044a0754000402b8eda024c3b287390b8e1c2404180ad0046026c05a8e2101261da4378859d001e13ac55d806d00560e8c20f8076808b1db404987650e12020c056802301360ef43608739016a167403a8179008a062471e8ae100ae29b203ac0750eda020c75582ab03a603048588001018601b40cc40c3816e07aa060c76d01063aac15581c30002087c10c8f5e80eb0ef41288083015a030427784e709d601d2060c0b5010616746a4876d01261d9438480ad0046026c30d8d851576354202bc4eb21ca015a05fc23505a21f2a05ec493004502d605a90548173134c01140b58eda006404987651a560ef2057c5ff077502ae12c80d681230cdc0564017812213a400b40918cae024475282bf0f7237ba054c4a10159027e14889ef19f1027619d80a880971284025408b8b3a139c04540818102022204cc18104bd01fe6d9807f0a5902360468ab680e32b842c9817900e102363208ab88037006c15c408b803640aa044c01b0c6d020e2c68082810b000c41840839946276202dc09100b60214044808306aa0cca044ccf70122021403280dd015a0b4c02d84ef0b32186c31f864713e627646b881430f6a17547fe8601095e2a542f3845b0c3e027c3b240858122030c03280dd015a186c2e685d280eb186c40480991015019606e863f0529018e00d82d10b3a01d46b5808d18b2435484d81c521d1013e19d80ac809b0b740314023a0c22b0404580228097328c0564033867a3c1c2f5402380062e3431f8088803702ac0ea801a80430e5c056401b80460084057801a804302742f8804a8037008c026804f010a006c04e803303ae02b42c2802101820864000402180ca0084019862f1ce9008633686cd02f217cc2f885f70c9e02e4010825b196e1cfc36480b5005e0a7c11f832f04b902d62fb85f1136a190405a40b98b863392055c033140e324a04ec04f00460134042801b0432326c62d8065193e19c42908bf0803702ac01985f10bee027400d8be2813b027401180af8c5a17c4057409d804602ac1978bc90bea17dc07985f117ee41ec04e401b940e006a055c023009e170c5f94085809e013407280ab004601340428c9a8157013c0268399072602146488c9512ba087465240858432013e0118033199a2f7c042866d0d52013c094803319a229fc630404f8156008c0198ccd17be013464280850cce26242fa85f701720a440eb804f102231245e68c30817317d42fb80f3006618b42f88cbf015f0af460340ab80660cbc60f408580ca00cc1ce8cd0809b01340118085006633340e08ce50032254c10b8cb4810b07040dc8033015601340578953010a02e465f821d0b6a33b205cc0330c5e18ac10683190be617c42fb80210eda02fa042c1b9009a02ac05780b912a600cc2f885b5010902e60198a0719ed02be2f985f10b1e0e240198019197e31cc05780b903da07bc0d38caa817330cc3378663006632fc05c864b046502be2f985f10b1e00646398033197e0e240578019017300cc2e18cbe815f30cc33887050cde198c2f985f10bee207c5d681810f5e08ca055c02317e600cc5ef804d0c5e18ac0e081b917c62f4c00c895317b608340f780ab0b6a2ff2055c5f30be217044ca802f130d013601180330be618bc2f885f50c5617dc05580af01722fcc2b7856b0b0a07040dc8bed17fa02b45f1821517a60e2c2e080c117d6207c00d818d009a095c3d18df8817302ac011856f0ad6161405680b9043a347a05cc393043a) (ReplayFast.packedGroup 6 0x208c051401b959a022200ac9d9006635c467c80cb09ce037440f80150062166402b802f00360b4c0a185d51ffa21043da85e700a607842e28d6705d20cd416e81c508b5006e67c8599005e00c402b80dd103e139c0658d7100b6008c00c8ca3004e0454024869b0d7e1c1c62a8dd71ec201e40bc8335000f101c00d855f000d009e67c802700ae35c402680d30051008e017803100ae139c06585930d7e1b3c01d80650092025c05188410222008a024c6cf022a025201dc0cb0b261b1c387844b009611a200ac03301ba33e46b88015005e01240328009103e0904030803b001e1eb4054808680c3112c06585930d8e1c3c651804f08d50126004881f0196018c169809f00ae01cc017884103c206cc72582e8802b002406e881f19f2032c6b8802f002a32bc04f80a31ace328c027401599f2139c0158015017a028c024401599f235c4273802f01ba11343ee805b022a207c06584c319721c8400c86c3001e0052019c0dd19f2003c01989d919f2033401b8057103e01846b889ef0672016c038807b0b1602442b2858108ae01b471a403399f2032c6b88061001201bc04080dd103e01cc0198dad06c902060078cf880d302a40578f9680bf155c297853910821cd43a3808080a3034402f4049812e1a4c05c403d8de61b1a019c33d04ba36b4363870f006500de15e80cc804b0264048401d81220f8a009c0251add004604d80d2801f26c4066400d8026003c008803d19f2003421e84e5005618546e7400d801a003c041400d89d6003c67c800d13b2149c77680e313621de4064801d19d5004e87a803680230bdc0078cf9001e020c15e800f007a020c00989d90a5a16540084013801e004a01ec00f006e3da42c2802b19f1005600a8008806f003c4ec401580e6207c7008026801f00542c68583001d00562c486110b1a3ad401b8015009100de809858d01ba18447c48583006d00562288611092e19643088eb50b1a160c866400f8c2200f2006c00d0b1200344008851083200541a885810ec1003606e82ad00260ab463a800d01b6003c67c82d313b23bac74987b720f6028c3a880a7028d003663a800d00a23022006c00f0032302442883350646003405b8ee4801b0024753800d1a0201a204ac2cd108101c6030805b00e227fc02b405580aa2762044c0890a4d015602a8cf88113157c055405f889611aa015c0cd1362037404080cb01120374040802b13e501566b980cc8057032c00480cd136214c4015805f20bd00ae06689b1001214c40658019005603344d880cb047e1904309818100a900765748151018a103c20a80dd0142007473a830d01861f1200ec6330c6a0c240f2801d210e210404a80d50032385c3c68e28818b376c0a882f88187006406b89f2808b1eb406640298196007c32080a9089600bc23487070d9e06ec420400b807201540228d6f0486112c0418cf9019603743d68029015211a44a887070e2206040bf817b0d9e1c4c33086c9091a122c83380fb015e030c062800b21b614da06cc6c70e1e17ac6b840998b16002202fc18120da0262015c00900be379c01540d785ba032c420905f062201d206ac1ab20be01ec03e40c9937e141c06440258052034401240d38146149a066c0030105032e0678003104e020a064c4e71e4902b61d080ac818f0e7c05640c386d202b2060c38b015902fe1c880ac81770e5405640b5873602b2059c38d015902be1b580ac815712f428a40a7897a415a011c4d500450296282802281471404011409b89ba008a04bc4590045014e311802280a301440294035803200d2049c0ad11ba0494468813b129d022e6d68f610a9a1c442e58e0a8013002449640898012028a043c0090149020e0048dee8073002401c405f8012017a040c00908c101f600486d680ef0024143407580120502039c009211101c60048b8880df002416f406d801211b2006c009001901a600487bc80cb00245bd406180122cd202dc009127d015e004899480ab00244cc404d80122f12023c009167101160048a96808700245bf40418012292a017c009152500ae00489fc805300244f640278012291a012c0091285007e004870a803716641a48072802f02cc05d40118e820432004c7550c7e191c004801b002e05e41de80111492265c3ab8a951ca61afc3678cf71782436c0d982dd045633ac47d401b877a004404987650d82191c54a8593019e23ec1558108802f162c02d400980120f2a008c01900c9002601780dd0eda024c3b287390012004414e8179004900463b680930eca1ce400b80b505b213b402080110a9e0cd406a80d71ab6033c781802b0412052a008c0b5002e1db42a28179003e1fb40bc802915be1db404987650e961ce400b802708a6008c2f685e90bca177c00880b50a66428c82680ad03b2015457381ad003500a605a87b90051010605a80270bca132c00b402b804e17b400b828d0eda024c3b287391c7a153c06b83351ab6192c0678ecf1cfa2b2c014c76d002e02d42a2807c804f005c00480b50a8a009c14e876d003e024c3b28739002e2b7c6a187ab0b8d009e0bc80dd0eda024c3b28739004b1b04055401f846a01a43dc807c802f1db476680930eca1ce400480b50c3633dc00885fd02f20a7400b89d880232444004c00909c2188c05a859d0102007c00889f8803f004400484e10c46))) (q (q (ReplayFast.packedGroup 5 0x54007847508ee149c2af8335019e004c51a803f144e204c057894b110e315c0868a2300d607340e9820b06de0162009c0270012004c00fc0af1219004e06e8025001e008c2ef8477019e11d419a800900062f2c36286450de223ec1e480ac8013000c000801101ba00ac014802f0012009c0118525006e177c0578f970152007c018800f08ea11dc0868335019e0174833803d0159002606e8035002200a401580030002009c2928021015e043402e80330025000e013801b000e107c00a80110086002c295852d1996003c04d8003210e0022021c015083e01fc0054013811e070c00940418152007a010c037144e0a4c4e74003800600847da8fbd01823eba010c0211f6602cc7d64021804202fc7d540038006024a01ac003006900ee00190b2800f203400340398586001a01bc003011900ce00182f28063000c451402f800626ca016c003136d00ae0018ad88053000c50740198006284a00bc00315c500360018adc800b19145dd40018006003400280dd00020a4c58b4005801a000400c80050c8a00360038583000e3a74001800d0036005c0008019011a00a47e980af0006019a014c0031a2e332c1c28fe11fbe35f431e400d800e000c00d801715ba162456b8027011a02bc7e99095001a3f2c0278c68804f3a7400340178036001c74e8003011a02a4634800f0a5a002a000c0070b1a001c2c18007004e00341418fa5000242547c78589002d000600390130001005e00b804f04d1009e0038f950b12000c7d080b31f1e01fc41840019f4200440138f95017602cc6cf8f8f0322070c7408001044e3e92013c0070022009c6cf8e9d0209009e00380111f4202d47c78e9d21290036007800d212a0cb2012c003162d008e3108006803f000c634401d8c16168c29a80af0059006e2c68006802b162400340139aa609d46d340038006001a008c583000d003e003800309ca20c2005c085000d00260a880aa800f33e4003800913b2033400687b7014a02c2004c00713b213940068037019a006c3cb400781ba001c4998014800f01d400a864100aa094467c89d91ae206ac009800f20be002c00380090056060404e808a800f0454226824100921a6c35f8707026a315412e846b008e01e40bc833509ce1664003400b802a33e44ec801f0c82003c82f8019008201541288013035635c4120809b002201140218039001608dc22584f112a211a4294817903021c3420f80090de21bec00e80470b32017c2c0833500ee031a00fc0150c8201541288cf9010235c44ec81ab0026417c87686c70d3e1c3c011807d026a004400f844b00a20364012402389ce00ec021852709e2) (ReplayFast.packedGroup 2 0x3f642408eb68013193c002c0dd000a00d40138021000600040088525001204340e985b500662d1402c848712263a141148e82800b002c008800f000a0022007c0270012007c013800300020044292800f002600247cb804116fa0b9c0198f808027289c0348a20801f008c2ef80030002004401385250012)) (q (ReplayFast.packedGroup 1 0xe400d8007004e002401b8003015e0002001c009000a0044320800c8003000c0008009006e0044292800501ba190400c802d047e16d400b85a3003a) (ReplayFast.packedGroup 0 0x76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28346 : (runProg 6 (evenMask 217) (s28346,get4 s28346 0) p28346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h23 h64 h75 h80 h84 h93 h108 h116 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28346 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4578 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z5431,Z1108,Z1108⟩,⟨Z1972,Z6030,Z1972,Z1972⟩,⟨(R u57 Z3022 57),(R Z6928 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4804 u12 12),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1378,(R (R Z5569 u93 93) u120 120),Z1378,Z1378⟩,⟨Z2193,Z6400,Z2193,Z2193⟩,⟨Z3415,(R Z7185 u75 75),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z4933 u117 117),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1614,(R Z5677 u120 120),Z1614,Z1614⟩,⟨Z2428,Z6600,Z2428,Z2428⟩,⟨Z3691,(R Z7416 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z882,(R Z5295 u120 120),Z882,Z882⟩,⟨Z1814,(R Z5820 u120 120),Z1814,Z1814⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6808,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨(R Z4002 u12 12),Z7734,(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4664 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5470 u120 120),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2041,Z6130,Z2041,Z2041⟩,⟨(R (R Z3120 u108 108) u128 128),Z6985,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4828 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1421,Z5596,Z1421,Z1421⟩,⟨Z2244,(R Z6436 u108 108),Z2244,Z2244⟩,⟨Z3458,(R (R Z7253 u75 75) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z647,Z5019,Z647,Z647⟩,⟨(R u1 Z1672 1),(R Z5705 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z6698 u108 108),Z2472,Z2472⟩,⟨Z3737,(R Z7518 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z909,(R Z5323 u117 117),Z909,Z909⟩,⟨(R Z1841 u52 52),(R Z5852 u127 127),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2825,(R Z6844 u108 108),Z2825,Z2825⟩,⟨Z4196,(R Z7759 u108 108),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4730 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1242 57),(R (R Z5503 u117 117) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R Z6236 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7060,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4861 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1439,(R Z5629 u120 120),Z1439,Z1439⟩,⟨Z2310,Z6498,Z2310,Z2310⟩,⟨Z3564,(R (R Z7289 u75 75) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5055 u120 120) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1734,(R Z5760 u127 127),Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,Z7597,Z3784,Z3784⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5362 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R (R Z5870 u117 117) u120 120) u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2888,Z6868,Z2888,Z2888⟩,⟨Z4334,(R Z7793 u108 108),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z4770 u12 12) u93 93),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1322,(R (R Z5520 u93 93) u127 127),Z1322,Z1322⟩,⟨(R u121 Z2128 121),(R Z6306 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z7124 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z479,(R Z4884 u12 12),Z479,Z479⟩,⟨(R u23 Z1555 23),(R Z5648 u117 117),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u126 Z2382 126),Z6542,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3633,Z7336,Z3633,Z3633⟩⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨Z1762,(R Z5788 u127 127),Z1762,Z1762⟩,⟨(R Z2635 u52 52),Z6767,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3854,(R Z7639 u108 108),Z3854,Z3854⟩⟩,⟨⟨Z1032,Z5410,Z1032,Z1032⟩,⟨(R (R Z1948 u46 46) u54 54),Z5988,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6894,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4442,(R Z7845 u108 108),Z4442,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4586 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,Z5437,Z1121,Z1121⟩,⟨Z1976,Z6052,Z1976,Z1976⟩,⟨(R u57 Z3032 57),(R Z6938 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z290,(R Z4811 u12 12),Z290,Z290⟩,⟨(R Z1390 u75 75),(R (R Z5577 u93 93) u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2207,Z6410,Z2207,Z2207⟩,⟨Z3425,(R Z7220 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R (R Z4978 u93 93) u127 127),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1633,(R Z5686 u127 127),Z1633,Z1633⟩,⟨Z2434,Z6632,Z2434,Z2434⟩,⟨Z3708,(R Z7446 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u84 Z891 84),(R Z5302 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1818,(R Z5831 u127 127),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6814 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨(R Z4030 u12 12),Z7740,(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4672 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5479,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6172 u75 75),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u126 Z3199 126),Z6995,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4838 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,Z5608,Z1427,Z1427⟩,⟨Z2250,Z6452,Z2250,Z2250⟩,⟨Z3472,(R Z7262 u75 75),Z3472,Z3472⟩⟩,⟨⟨Z652,Z5027,Z652,Z652⟩,⟨(R u65 Z1695 65),Z5715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6715,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3752,Z7569,Z3752,Z3752⟩⟩,⟨⟨(R u23 Z935 23),(R (R Z5336 u93 93) u117 117),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1848,(R (R Z5857 u117 117) u120 120),Z1848,Z1848⟩,⟨(R u23 Z2832 23),Z6851,(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨Z4236,(R Z7765 u108 108),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4737 u12 12) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1271 121),(R (R Z5507 u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6250,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7068 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4866 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5633,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2330,Z6508,Z2330,Z2330⟩,⟨Z3570,(R Z7297 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z703,Z5209,Z703,Z703⟩,⟨Z1744,(R Z5773 u127 127),Z1744,Z1744⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6749 u75 75) u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3801,Z7602,Z3801,Z3801⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5379 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1902,Z5958,Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z6878 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4350,Z7802,Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4778 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1337,(R (R Z5538 u93 93) u117 117),Z1337,Z1337⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6340 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3352,Z7145,Z3352,Z3352⟩⟩,⟨⟨Z484,(R Z4889 u12 12),Z484,Z484⟩,⟨Z1566,(R Z5652 u127 127),Z1566,Z1566⟩,⟨(R u126 Z2390 126),(R Z6556 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3644,(R Z7349 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z5257 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,(R Z5795 u127 127),Z1767,Z1767⟩,⟨(R u116 Z2645 116),Z6772,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3862,Z7659,Z3862,Z3862⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5415 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1953,Z5996,Z1953,Z1953⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,Z5441,Z1126,Z1126⟩,⟨(R u71 Z2013 71),Z6074,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),Z6961,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z295,(R (R Z4817 u12 12) u93 93),Z295,Z295⟩,⟨Z1394,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1394,Z1394⟩,⟨Z2232,Z6418,Z2232,Z2232⟩,⟨Z3441,(R Z7238 u75 75),Z3441,Z3441⟩⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨(R Z1654 u128 128),(R Z5695 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2451 u127 127),Z6650,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3715,(R (R Z7470 u80 80) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5307 u117 117) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1823,(R Z5837 u127 127),Z1823,Z1823⟩,⟨Z2735,Z6830,Z2735,Z2735⟩,⟨(R Z4044 u12 12),(R Z7744 u108 108),(R Z4044 u12 12),(R Z4044 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4710 u117 117) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,Z5492,Z1197,Z1197⟩,⟨Z2057,(R Z6190 u75 75),Z2057,Z2057⟩,⟨(R u126 Z3207 126),(R Z7005 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4843 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1431 84),Z5615,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2259,Z6468,Z2259,Z2259⟩,⟨Z3491,(R Z7273 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z663,Z5040,Z663,Z663⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6723,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3757,Z7588,Z3757,Z3757⟩⟩,⟨⟨(R Z969 u87 87),Z5347,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u116 Z1856 116),(R Z5862 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u23 Z2840 23),Z6857,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨(R Z4244 u120 120),Z7775,(R Z4244 u120 120),(R Z4244 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4743 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1288,(R Z5512 u93 93),Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z6268,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7075 u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z459,(R Z4871 u12 12),Z459,Z459⟩,⟨(R u126 Z1541 126),(R Z5637 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,(R Z6518 u108 108),Z2339,Z2339⟩,⟨Z3591,(R Z7316 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z751 71),(R Z5222 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,(R Z5779 u117 117),Z1752,Z1752⟩,⟨(R u116 Z2589 116),(R Z6756 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3823,(R Z7608 u108 108),Z3823,Z3823⟩⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5389 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1921 u117 117),(R Z5972 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2949 121),(R Z6886 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4368 u127 127),(R Z7814 u108 108),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4790 u12 12),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R Z5551 u93 93),Z1341,Z1341⟩,⟨Z2171,Z6360,Z2171,Z2171⟩,⟨Z3359,(R Z7154 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z488,(R (R Z4895 u12 12) u120 120),Z488,Z488⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5662 u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2401,Z6570,Z2401,Z2401⟩,⟨Z3656,Z7363,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z853 65),Z5277,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5804 u120 120),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2651,(R Z6785 u80 80),Z2651,Z2651⟩,⟨Z3881,(R Z7693 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z1079,(R Z5421 u93 93),Z1079,Z1079⟩,⟨Z1961,Z6008,Z1961,Z1961⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6906 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4636 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5454,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u71 Z2021 71),Z6118,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),Z6974,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4822 u12 12) u93 93) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1407,Z5588,Z1407,Z1407⟩,⟨(R (R Z2239 u75 75) u108 108),Z6428,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3449,(R Z7248 u75 75),Z3449,Z3449⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5000,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5699 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2459,Z6664,Z2459,Z2459⟩,⟨Z3727,Z7502,Z3727,Z3727⟩⟩,⟨⟨(R u84 Z905 84),(R Z5312 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,(R Z5844 u120 120),Z1831,Z1831⟩,⟨(R u126 Z2815 126),(R Z6835 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4108 u117 117),Z7751,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4722 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1225 84),(R Z5498 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2071,(R Z6212 u75 75),Z2071,Z2071⟩,⟨(R u64 Z3217 64),(R Z7046 u75 75),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4849 u12 12),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u84 Z1435 84),(R Z5624 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2267 u12 12),Z6484,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3531,(R (R Z7283 u75 75) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z684,(R Z5048 u120 120),Z684,Z684⟩,⟨Z1724,(R Z5752 u127 127),Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z6735,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,Z7592,Z3776,Z3776⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5353,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1871,(R Z5866 u120 120),Z1871,Z1871⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6862,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4252 u127 127),Z7781,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4748 u12 12) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5516 u93 93),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6292,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩,⟨⟨Z470,(R (R Z4875 u12 12) u127 127),Z470,Z470⟩,⟨(R u126 Z1546 126),(R Z5644 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2346,Z6532,Z2346,Z2346⟩,⟨Z3596,(R Z7328 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5234 u93 93) u127 127),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1757,(R (R Z5783 u117 117) u120 120),Z1757,Z1757⟩,⟨Z2613,(R Z6761 u75 75),Z2613,Z2613⟩,⟨Z3837,(R Z7623 u108 108),Z3837,Z3837⟩⟩,⟨⟨Z1023,(R Z5402 u127 127),Z1023,Z1023⟩,⟨Z1925,Z5980,Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z6890,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4412 u93 93) u120 120),(R Z7829 u108 108),(R (R Z4412 u93 93) u120 120),(R (R Z4412 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨Z247,(R Z4797 u12 12),Z247,Z247⟩,⟨Z1358,(R (R Z5558 u93 93) u127 127),Z1358,Z1358⟩,⟨(R Z2186 u108 108),Z6374,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3376,(R Z7174 u75 75),Z3376,Z3376⟩⟩,⟨⟨Z492,(R (R Z4901 u12 12) u120 120),Z492,Z492⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5670,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2413,Z6584,Z2413,Z2413⟩,⟨Z3672,Z7378,Z3672,Z3672⟩⟩,⟨⟨Z864,Z5283,Z864,Z864⟩,⟨Z1799,(R (R Z5813 u117 117) u127 127),Z1799,Z1799⟩,⟨Z2659,Z6794,Z2659,Z2659⟩,⟨(R Z3984 u12 12),Z7705,(R Z3984 u12 12),(R Z3984 u12 12)⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5427 u93 93) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1966,(R Z6016 u108 108),Z1966,Z1966⟩,⟨Z3018,Z6922,Z3018,Z3018⟩,(R Z4544 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4580 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1110,Z5432,Z1110,Z1110⟩,⟨Z1973,Z6032,Z1973,Z1973⟩,⟨(R u57 Z3029 57),(R Z6932 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z4806 u12 12),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨Z1385,(R Z5570 u93 93),Z1385,Z1385⟩,⟨Z2194,Z6404,Z2194,Z2194⟩,⟨Z3420,(R (R Z7193 u75 75) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4949 u120 120),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u64 Z1616 64),Z5678,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2429,Z6602,Z2429,Z2429⟩,⟨Z3692,(R (R Z7419 u80 80) u108 108),Z3692,Z3692⟩⟩,⟨⟨Z884,Z5296,Z884,Z884⟩,⟨Z1815,Z5821,Z1815,Z1815⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6810,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z4010 u12 12),Z7735,(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5471,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2042,Z6132,Z2042,Z2042⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6988 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4835 u12 12) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1422 84),(R Z5597 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2245,Z6440,Z2245,Z2245⟩,⟨Z3469,(R Z7256 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R Z649 u93 93),Z5022,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z5706 u120 120) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,Z6708,Z2482,Z2482⟩,⟨Z3739,Z7525,Z3739,Z3739⟩⟩,⟨⟨Z915,(R Z5324 u120 120),Z915,Z915⟩,⟨(R Z1844 u52 52),(R Z5853 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2826,Z6847,Z2826,Z2826⟩,⟨(R Z4198 u93 93),Z7760,(R Z4198 u93 93),(R Z4198 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4732 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1248 57),(R Z5504 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),Z6240,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7061,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4862 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1440 84),Z5630,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6500,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,(R Z7291 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R Z700 u80 80),(R Z5056 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1738,Z5766,Z1738,Z1738⟩,⟨(R Z2556 u117 117),Z6743,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3786,Z7598,Z3786,Z3786⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5371,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5871 u117 117) u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u64 Z2898 64),(R Z6870 u108 108),(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨Z4336,Z7798,Z4336,Z4336⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4772 u12 12),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1326,(R (R Z5531 u93 93) u127 127),Z1326,Z1326⟩,⟨Z2136,(R Z6310 u80 80),Z2136,Z2136⟩,⟨Z3326,Z7129,Z3326,Z3326⟩⟩,⟨⟨Z480,(R (R Z4886 u12 12) u120 120),Z480,Z480⟩,⟨Z1557,(R (R Z5649 u117 117) u127 127),Z1557,Z1557⟩,⟨(R u126 Z2384 126),Z6546,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3635,Z7340,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),(R Z5246 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z5792 u117 117),Z1763,Z1763⟩,⟨(R u116 Z2640 116),Z6768,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3858,Z7643,Z3858,Z3858⟩⟩,⟨⟨(R u23 Z1038 23),(R Z5411 u127 127),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5990,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6895,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4454 u117 117),Z7847,(R Z4454 u117 117),(R Z4454 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4594,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1123,Z5438,Z1123,Z1123⟩,⟨(R u71 Z2007 71),Z6056,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R Z6939 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z292,(R (R Z4812 u12 12) u127 127),Z292,Z292⟩,⟨(R Z1391 u75 75),(R (R Z5578 u93 93) u120 120),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2210,Z6412,Z2210,Z2210⟩,⟨Z3427,(R Z7221 u75 75),Z3427,Z3427⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4983,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1634,(R Z5690 u120 120),Z1634,Z1634⟩,⟨(R Z2448 u127 127),Z6634,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3710,(R (R Z7449 u80 80) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z892 84),(R Z5303 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,(R (R Z5832 u117 117) u120 120),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6818,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨(R (R Z4036 u12 12) u117 117),Z7741,(R (R Z4036 u12 12) u117 117),(R (R Z4036 u12 12) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4684 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z5480 u127 127),Z1182,Z1182⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z6176 u75 75) u80 80),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u126 Z3204 126),Z6996,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4839 u12 12),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u84 Z1428 84),Z5609,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2253,Z6454,Z2253,Z2253⟩,⟨Z3475,(R Z7264 u75 75),Z3475,Z3475⟩⟩,⟨⟨Z653,(R Z5028 u127 127),Z653,Z653⟩,⟨(R u65 Z1698 65),Z5723,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z6716 u80 80),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3753,Z7578,Z3753,Z3753⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5341,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u116 Z1850 116),(R (R Z5859 u117 117) u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u23 Z2834 23),(R Z6852 u108 108),(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨(R Z4238 u117 117),Z7769,(R Z4238 u117 117),(R Z4238 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4738 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1276 121),(R Z5508 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z6252,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7070 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4867 u12 12) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5634 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,Z6512,Z2332,Z2332⟩,⟨Z3581,(R Z7299 u80 80),Z3581,Z3581⟩⟩,⟨⟨(R Z704 u80 80),(R Z5219 u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1746,(R Z5776 u120 120),Z1746,Z1746⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6750 u75 75),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3803,Z7604,Z3803,Z3803⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5380,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1908,(R Z5962 u75 75),Z1908,Z1908⟩,⟨(R u57 Z2946 57),(R Z6880 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4356 u117 117),(R Z7808 u108 108),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4781 u12 12) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1338,(R (R Z5541 u93 93) u127 127),Z1338,Z1338⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6348 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R Z7148 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z485,(R (R Z4891 u12 12) u120 120),Z485,Z485⟩,⟨(R u23 Z1568 23),Z5656,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u126 Z2391 126),Z6560,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,Z7355,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z5264 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5799 u120 120),Z1773,Z1773⟩,⟨(R u116 Z2646 116),Z6773,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3866,Z7668,Z3866,Z3866⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5416 u120 120) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4618 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R Z5442 u127 127),Z1127,Z1127⟩,⟨(R u71 Z2016 71),Z6082,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z6964,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z296,(R (R Z4818 u12 12) u93 93),Z296,Z296⟩,⟨Z1395,(R (R Z5584 u93 93) u120 120),Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6420,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3443,(R Z7239 u75 75),Z3443,Z3443⟩⟩,⟨⟨Z606,(R Z4990 u127 127),Z606,Z606⟩,⟨(R (R Z1655 u80 80) u128 128),Z5696,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2452 u127 127),Z6652,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3716,(R Z7473 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5309 u117 117) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1825,(R Z5840 u120 120),Z1825,Z1825⟩,⟨(R (R Z2740 u54 54) u61 61),Z6831,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4046 u12 12) u127 127),Z7747,(R (R Z4046 u12 12) u127 127),(R (R Z4046 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4712 u117 117) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5493 u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2058,(R Z6192 u75 75),Z2058,Z2058⟩,⟨(R u126 Z3208 126),Z7008,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4846 u12 12) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1432,(R Z5616 u127 127),Z1432,Z1432⟩,⟨(R Z2264 u12 12),Z6472,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3501,(R (R Z7274 u75 75) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5041 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5746 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R Z6727 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z7589,Z3763,Z3763⟩⟩,⟨⟨(R u84 Z997 84),(R Z5349 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,(R (R Z5863 u117 117) u120 120),Z1857,Z1857⟩,⟨(R u23 Z2843 23),Z6858,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨Z4246,Z7777,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4744 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1290,(R Z5513 u93 93),Z1290,Z1290⟩,⟨(R u121 Z2115 121),Z6272,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,(R (R Z7078 u80 80) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4872 u12 12) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5640 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2342,(R Z6520 u108 108),Z2342,Z2342⟩,⟨Z3593,Z7320,Z3593,Z3593⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5226 u93 93),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1753,(R Z5780 u120 120),Z1753,Z1753⟩,⟨(R u116 Z2598 116),(R Z6757 u75 75),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3830,Z7613,Z3830,Z3830⟩⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5394 u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1922 u117 117),Z5974,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2950 121),Z6887,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4370 u93 93),(R Z7823 u108 108),(R Z4370 u93 93),(R Z4370 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4793 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1346,(R Z5552 u93 93),Z1346,Z1346⟩,⟨Z2180,Z6362,Z2180,Z2180⟩,⟨Z3372,Z7155,Z3372,Z3372⟩⟩,⟨⟨Z489,(R Z4896 u12 12),Z489,Z489⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5663,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2402,Z6572,Z2402,Z2402⟩,⟨Z3658,(R Z7366 u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z854 65),Z5278,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5808 u120 120),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2655,(R Z6786 u80 80),Z2655,Z2655⟩,⟨(R Z3974 u12 12),Z7698,(R Z3974 u12 12),(R Z3974 u12 12)⟩⟩,⟨⟨Z1082,(R Z5423 u93 93),Z1082,Z1082⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6918,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4640 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5461 u120 120),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u71 Z2022 71),Z6120,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4823 u12 12) u93 93) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5590,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R (R Z2240 u75 75) u108 108),Z6430,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3451,(R Z7250 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5001 u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1659,(R Z5701 u127 127),Z1659,Z1659⟩,⟨Z2461,Z6672,Z2461,Z2461⟩,⟨Z3729,Z7505,Z3729,Z3729⟩⟩,⟨⟨(R u84 Z906 84),Z5316,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,(R Z5846 u127 127),Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z6840,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4112 u120 120),Z7753,(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4724 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5500 u120 120),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2074,(R Z6216 u75 75),Z2074,Z2074⟩,⟨(R u64 Z3220 64),Z7054,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z387,(R Z4852 u12 12),Z387,Z387⟩,⟨Z1436,Z5625,Z1436,Z1436⟩,⟨(R Z2268 u12 12),Z6490,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3534,(R Z7284 u75 75),Z3534,Z3534⟩⟩,⟨⟨Z686,(R (R Z5051 u117 117) u120 120),Z686,Z686⟩,⟨Z1726,Z5754,Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z6737,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,(R Z7593 u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u84 Z1001 84),Z5356,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1876,(R (R Z5867 u120 120) u127 127),Z1876,Z1876⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6864,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨(R Z4304 u120 120),(R Z7783 u108 108),(R Z4304 u120 120),(R Z4304 u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4749 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5517 u93 93) u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z6298 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R Z7103 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z473,(R Z4876 u12 12),Z473,Z473⟩,⟨(R Z1547 u93 93),Z5645,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2347,Z6534,Z2347,Z2347⟩,⟨Z3613,Z7329,Z3613,Z3613⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z5239,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1759,(R (R Z5785 u117 117) u127 127),Z1759,Z1759⟩,⟨Z2626,(R Z6764 u80 80),Z2626,Z2626⟩,⟨Z3839,Z7624,Z3839,Z3839⟩⟩,⟨⟨(R u23 Z1024 23),(R Z5405 u120 120),(R u23 Z1024 23),(R u23 Z1024 23)⟩,⟨Z1928,Z5982,Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z6891,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4416 u93 93),Z7831,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4798 u12 12) u127 127),Z267,Z267⟩,⟨Z1368,(R Z5559 u93 93),Z1368,Z1368⟩,⟨Z2187,Z6382,Z2187,Z2187⟩,⟨Z3380,(R Z7176 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z509,(R (R (R Z4902 u12 12) u120 120) u127 127),Z509,Z509⟩,⟨Z1606,(R Z5671 u127 127),Z1606,Z1606⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6586 u108 108),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3675,(R Z7379 u108 108),Z3675,Z3675⟩⟩,⟨⟨Z869,(R Z5284 u127 127),Z869,Z869⟩,⟨Z1805,(R Z5814 u120 120),Z1805,Z1805⟩,⟨Z2665,Z6795,Z2665,Z2665⟩,⟨(R Z3990 u12 12),(R Z7708 u108 108),(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5428 u93 93) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,Z6020,Z1968,Z1968⟩,⟨(R u57 Z3019 57),Z6923,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4582,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨Z1974,(R Z6036 u75 75),Z1974,Z1974⟩,⟨(R u57 Z3030 57),(R Z6934 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z287,(R Z4807 u12 12),Z287,Z287⟩,⟨(R Z1388 u75 75),(R (R Z5571 u93 93) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2196,Z6406,Z2196,Z2196⟩,⟨Z3422,(R (R Z7201 u75 75) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z4963 u120 120),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1623,(R Z5679 u127 127),Z1623,Z1623⟩,⟨Z2431,Z6610,Z2431,Z2431⟩,⟨Z3696,(R Z7437 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R Z885 u20 20),(R Z5297 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1816,(R Z5828 u117 117),Z1816,Z1816⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6811,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨(R Z4014 u12 12),(R Z7737 u108 108),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5472 u127 127),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2044,Z6136,Z2044,Z2044⟩,⟨(R u126 Z3197 126),Z6993,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4836 u12 12),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1425 84),Z5598,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2247,Z6446,Z2247,Z2247⟩,⟨Z3470,(R Z7258 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R Z650 u93 93),(R Z5025 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5707 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6713,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3741,Z7530,Z3741,Z3741⟩⟩,⟨⟨Z917,Z5325,Z917,Z917⟩,⟨Z1845,(R Z5854 u120 120),Z1845,Z1845⟩,⟨Z2827,Z6848,Z2827,Z2827⟩,⟨Z4202,Z7762,Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4734 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1265 121),(R (R Z5505 u117 117) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2081 u120 120),Z6244,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7064 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4863 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5631 u127 127),Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),Z6502,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3568,(R Z7293 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R Z701 u80 80),Z5206,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1740,(R Z5771 u120 120),Z1740,Z1740⟩,⟨Z2560,(R Z6744 u108 108),Z2560,Z2560⟩,⟨Z3787,Z7599,Z3787,Z3787⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5372 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1895 u5 5) u39 39),(R (R Z5872 u120 120) u127 127),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u57 Z2940 57),(R Z6874 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4340,(R Z7799 u108 108),Z4340,Z4340⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z4774 u12 12),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1331,(R Z5532 u93 93),Z1331,Z1331⟩,⟨Z2151,(R Z6316 u80 80),Z2151,Z2151⟩,⟨Z3333,Z7132,Z3333,Z3333⟩⟩,⟨⟨Z481,(R Z4887 u12 12),Z481,Z481⟩,⟨(R u23 Z1558 23),(R Z5650 u120 120),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u126 Z2386 126),Z6550,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3641,Z7342,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),(R Z5255 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z5793 u120 120),Z1764,Z1764⟩,⟨(R u116 Z2642 116),Z6769,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3859,(R Z7648 u108 108),Z3859,Z3859⟩⟩,⟨⟨(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R Z5412 u117 117) u120 120),(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R (R Z1071 u87 87) u93 93) u117 117)⟩,⟨Z1951,Z5992,Z1951,Z1951⟩,⟨(R u121 Z2959 121),Z6896,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4458 u120 120),(R Z7850 u108 108),(R Z4458 u120 120),(R Z4458 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,(R Z5439 u117 117),Z1124,Z1124⟩,⟨(R u71 Z2010 71),Z6060,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),Z6951,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z293,(R (R Z4815 u12 12) u93 93),Z293,Z293⟩,⟨(R Z1392 u75 75),(R (R Z5580 u93 93) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2212,Z6414,Z2212,Z2212⟩,⟨Z3428,(R (R Z7223 u75 75) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z4984,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1637,Z5691,Z1637,Z1637⟩,⟨Z2449,(R Z6638 u108 108),Z2449,Z2449⟩,⟨Z3712,(R Z7454 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u84 Z894 84),(R Z5304 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1820,(R Z5835 u120 120),Z1820,Z1820⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6820,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨(R (R Z4038 u12 12) u120 120),Z7742,(R (R Z4038 u12 12) u120 120),(R (R Z4038 u12 12) u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z4688,Z35,Z35⟩,⟨(R u23 Z1184 23),(R Z5487 u127 127),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6184 u75 75),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u126 Z3205 126),(R Z6997 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4840 u12 12),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1429 84),Z5610,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2254,Z6456,Z2254,Z2254⟩,⟨Z3488,(R (R Z7268 u75 75) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z654,(R Z5035 u127 127),Z654,Z654⟩,⟨(R u65 Z1700 65),Z5736,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6720,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3754,Z7581,Z3754,Z3754⟩⟩,⟨⟨(R u84 Z945 84),Z5342,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1851,(R Z5860 u120 120),Z1851,Z1851⟩,⟨Z2836,Z6855,Z2836,Z2836⟩,⟨(R Z4240 u117 117),Z7771,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4739 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1277 121),(R Z5509 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z6256,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7072 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4868 u12 12),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5635 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,Z6514,Z2334,Z2334⟩,⟨Z3585,(R Z7300 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u71 Z745 71),Z5220,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z5777,Z1749,Z1749⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6753 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3805,Z7605,Z3805,Z3805⟩⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5381 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1919,(R Z5964 u75 75),Z1919,Z1919⟩,⟨(R u57 Z2947 57),(R Z6884 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4360 u120 120),Z7809,(R Z4360 u120 120),(R Z4360 u120 120)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4783 u12 12) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1339,(R (R Z5547 u93 93) u117 117),Z1339,Z1339⟩,⟨(R (R Z2162 u46 46) u58 58),Z6352,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3355,Z7152,Z3355,Z3355⟩⟩,⟨⟨Z486,(R Z4892 u12 12),Z486,Z486⟩,⟨(R u23 Z1571 23),(R Z5660 u120 120),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u126 Z2393 126),Z6566,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3647,(R Z7358 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R Z5274 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5800,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u116 Z2647 116),(R Z6775 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3868,Z7672,Z3868,Z3868⟩⟩,⟨⟨Z1076,(R Z5417 u127 127),Z1076,Z1076⟩,⟨Z1955,Z6002,Z1955,Z1955⟩,⟨(R u121 Z2963 121),(R Z6901 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4620 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R Z5451 u120 120),Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R Z6086 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),(R Z6967 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z297,(R (R Z4819 u12 12) u93 93),Z297,Z297⟩,⟨Z1398,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1398,Z1398⟩,⟨(R (R Z2237 u75 75) u108 108),Z6422,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3445,(R Z7241 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z609,Z4992,Z609,Z609⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5697 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2453 u127 127),Z6654,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3725,Z7491,Z3725,Z3725⟩⟩,⟨⟨(R u84 Z903 84),(R Z5310 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,Z5841,Z1827,Z1827⟩,⟨(R (R Z2741 u54 54) u61 61),Z6832,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4048 u12 12) u127 127),Z7749,(R (R Z4048 u12 12) u127 127),(R (R Z4048 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4716 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1219 84),(R Z5496 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2061,(R Z6194 u75 75),Z2061,Z2061⟩,⟨(R u126 Z3209 126),Z7015,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4847 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1433,Z5617,Z1433,Z1433⟩,⟨(R Z2265 u12 12),Z6474,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3503,(R Z7275 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5044 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,(R Z5750 u120 120),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z6731 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3773,Z7590,Z3773,Z3773⟩⟩,⟨⟨(R u84 Z998 84),Z5350,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1860 116),(R Z5864 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6859 u108 108),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4248,(R Z7778 u108 108),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z87,(R Z4745 u12 12),Z87,Z87⟩,⟨Z1296,(R Z5514 u93 93),Z1296,Z1296⟩,⟨(R u121 Z2117 121),Z6276,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7081 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4873 u12 12) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1544 126),Z5641,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2344,Z6524,Z2344,Z2344⟩,⟨Z3594,Z7322,Z3594,Z3594⟩⟩,⟨⟨Z774,(R Z5227 u93 93),Z774,Z774⟩,⟨Z1755,Z5781,Z1755,Z1755⟩,⟨(R u116 Z2602 116),(R Z6759 u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3833,(R Z7614 u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5400 u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1923 u117 117),Z5976,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2951 121),Z6888,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4408 u93 93) u117 117),Z7824,(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4794 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1347,(R (R Z5555 u93 93) u117 117),Z1347,Z1347⟩,⟨(R Z2183 u108 108),Z6364,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3373,(R Z7163 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z490,(R (R Z4897 u12 12) u127 127),Z490,Z490⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5665,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2404,Z6576,Z2404,Z2404⟩,⟨Z3661,Z7370,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z856 65),(R Z5281 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1793,Z5809,Z1793,Z1793⟩,⟨Z2656,(R Z6788 u80 80),Z2656,Z2656⟩,⟨(R Z3976 u12 12),(R Z7701 u108 108),(R Z3976 u12 12),(R Z3976 u12 12)⟩⟩,⟨⟨Z1088,(R Z5425 u93 93),Z1088,Z1088⟩,⟨Z1963,Z6012,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6919,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4502 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5462,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u71 Z2023 71),Z6124,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3090 64),Z6977,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4824 u12 12) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1416 u20 20),Z5591,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R Z2241 u75 75),Z6432,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3454,(R Z7251 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z629,Z5012,Z629,Z629⟩,⟨(R u1 Z1663 1),(R (R Z5702 u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6680,Z2463,Z2463⟩,⟨Z3732,(R Z7508 u108 108),Z3732,Z3732⟩⟩,⟨⟨Z907,Z5317,Z907,Z907⟩,⟨Z1836,(R Z5850 u120 120),Z1836,Z1836⟩,⟨(R u126 Z2818 126),Z6841,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4116,Z7754,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4726 u120 120) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,Z5501,Z1235,Z1235⟩,⟨(R Z2077 u120 120),(R Z6224 u75 75),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3231,Z7056,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4856 u12 12) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1437 84),Z5626,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2295,Z6492,Z2295,Z2295⟩,⟨Z3550,(R Z7286 u75 75),Z3550,Z3550⟩⟩,⟨⟨Z695,(R (R Z5053 u117 117) u127 127),Z695,Z695⟩,⟨Z1729,(R Z5758 u120 120),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z6738,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,Z7594,Z3782,Z3782⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5360 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1879,(R Z5868 u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6865 u108 108),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4308,(R Z7787 u108 108),Z4308,Z4308⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4750 u12 12) u127 127),Z141,Z141⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5518 u93 93) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R Z6300 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,Z7111,Z3322,Z3322⟩⟩,⟨⟨Z476,(R Z4881 u12 12),Z476,Z476⟩,⟨Z1553,(R Z5646 u127 127),Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z6536,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3620,Z7333,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5243 u117 117),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1760,(R Z5786 u120 120),Z1760,Z1760⟩,⟨Z2632,Z6765,Z2632,Z2632⟩,⟨Z3840,(R Z7627 u108 108),Z3840,Z3840⟩⟩,⟨⟨(R u23 Z1025 23),(R Z5407 u127 127),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1931,Z5984,Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z6892,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4430,(R Z7837 u108 108),Z4430,Z4430⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4801 u12 12),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1372,(R (R Z5562 u93 93) u117 117),Z1372,Z1372⟩,⟨(R Z2188 u108 108),(R Z6386 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3412,(R Z7181 u75 75),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4903 u12 12) u127 127),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1611,Z5672,Z1611,Z1611⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6588 u108 108),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3689,Z7382,Z3689,Z3689⟩⟩,⟨⟨Z873,(R Z5288 u117 117),Z873,Z873⟩,⟨Z1808,(R (R Z5815 u120 120) u127 127),Z1808,Z1808⟩,⟨(R u116 Z2694 116),Z6806,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R (R Z3996 u12 12) u93 93),(R Z7714 u108 108),(R (R Z3996 u12 12) u93 93),(R (R Z3996 u12 12) u93 93)⟩⟩,⟨⟨Z1103,(R Z5429 u93 93),Z1103,Z1103⟩,⟨Z1969,Z6026,Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z6924,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4584,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,Z5436,Z1119,Z1119⟩,⟨Z1975,Z6040,Z1975,Z1975⟩,⟨(R u57 Z3031 57),(R Z6936 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z288,(R (R Z4810 u12 12) u120 120),Z288,Z288⟩,⟨Z1389,(R (R Z5576 u93 93) u127 127),Z1389,Z1389⟩,⟨Z2198,Z6408,Z2198,Z2198⟩,⟨Z3424,(R Z7217 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z4965 u127 127),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R u64 Z1626 64),Z5680,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2432,(R Z6614 u108 108),Z2432,Z2432⟩,⟨Z3707,(R (R Z7440 u80 80) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R Z887 u20 20),(R Z5300 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1817,(R Z5829 u120 120),Z1817,Z1817⟩,⟨(R u116 Z2706 116),Z6813,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R Z4022 u12 12),Z7738,(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4670 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5478 u120 120),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2047,Z6168,Z2047,Z2047⟩,⟨(R u126 Z3198 126),Z6994,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4837 u12 12) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1426,Z5606,Z1426,Z1426⟩,⟨Z2248,Z6448,Z2248,Z2248⟩,⟨Z3471,(R Z7259 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R Z651 u93 93),(R Z5026 u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),(R Z5714 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z6714 u75 75),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3750,Z7568,Z3750,Z3750⟩⟩,⟨⟨(R u23 Z928 23),(R Z5326 u127 127),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u116 Z1847 116),(R Z5856 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2830,Z6849,Z2830,Z2830⟩,⟨Z4214,(R Z7763 u108 108),Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4735 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1270 121),(R Z5506 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),Z6248,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7067,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4865 u12 12) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,Z5632,Z1464,Z1464⟩,⟨Z2323,Z6506,Z2323,Z2323⟩,⟨Z3569,(R Z7295 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R Z702 u80 80),(R Z5208 u93 93),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6748 u75 75),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z7601 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u84 Z1008 84),Z5375,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1899,Z5956,Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z6875,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4344,Z7800,Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4775 u12 12),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1336,(R Z5537 u93 93),Z1336,Z1336⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6328 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3351,(R Z7133 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z482,(R (R Z4888 u12 12) u127 127),Z482,Z482⟩,⟨Z1560,(R (R Z5651 u120 120) u127 127),Z1560,Z1560⟩,⟨(R u126 Z2388 126),(R Z6554 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3642,Z7346,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z5794,Z1765,Z1765⟩,⟨(R u116 Z2644 116),Z6770,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3861,(R Z7656 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5414 u117 117) u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1952,Z5994,Z1952,Z1952⟩,⟨(R u121 Z2960 121),(R Z6897 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4608 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R Z5440 u120 120),Z1125,Z1125⟩,⟨(R u71 Z2012 71),Z6068,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R Z6955 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,(R (R Z4816 u12 12) u93 93),Z294,Z294⟩,⟨(R Z1393 u75 75),(R (R (R Z5581 u93 93) u117 117) u120 120),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2226,Z6416,Z2226,Z2226⟩,⟨Z3430,(R Z7229 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4988 u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1643,(R Z5692 u127 127),Z1643,Z1643⟩,⟨(R Z2450 u127 127),Z6644,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3713,(R (R Z7457 u80 80) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z895,Z5305,Z895,Z895⟩,⟨Z1822,(R (R Z5836 u120 120) u127 127),Z1822,Z1822⟩,⟨(R (R u116 Z2713 116) u120 120),Z6828,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,⟨(R Z4042 u12 12),Z7743,(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4692 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1191 23),(R Z5491 u120 120),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6188 u75 75),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u126 Z3206 126),Z7000,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4842 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1430,(R Z5614 u120 120),Z1430,Z1430⟩,⟨Z2256,Z6460,Z2256,Z2256⟩,⟨Z3489,(R Z7271 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z657,(R Z5039 u120 120),Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5740 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6721,Z2507,Z2507⟩,⟨Z3756,(R Z7584 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z952 84),Z5345,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1854 116),(R (R Z5861 u120 120) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u23 Z2838 23),Z6856,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨(R Z4242 u120 120),(R Z7772 u108 108),(R Z4242 u120 120),(R Z4242 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4742 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1282 u93 93),(R Z5511 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2095 57),Z6260,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7074 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z440,(R Z4869 u12 12),Z440,Z440⟩,⟨(R u126 Z1539 126),Z5636,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2336,Z6516,Z2336,Z2336⟩,⟨Z3589,Z7313,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),(R Z5221 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R Z5778 u127 127),Z1750,Z1750⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6754 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3806,Z7607,Z3806,Z3806⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5387 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u117 117),Z5968,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6885,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4364,(R Z7812 u108 108),Z4364,Z4364⟩⟩⟩,⟨⟨⟨Z189,(R Z4787 u12 12),Z189,Z189⟩,⟨Z1340,(R (R Z5550 u93 93) u127 127),Z1340,Z1340⟩,⟨Z2169,Z6356,Z2169,Z2169⟩,⟨Z3357,Z7153,Z3357,Z3357⟩⟩,⟨⟨Z487,(R (R Z4893 u12 12) u127 127),Z487,Z487⟩,⟨Z1585,Z5661,Z1585,Z1585⟩,⟨(R u126 Z2394 126),Z6568,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,Z7359,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z849 65),Z5275,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5801 u127 127),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u116 Z2649 116),(R Z6783 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3875,Z7690,Z3875,Z3875⟩⟩,⟨⟨Z1077,(R Z5419 u93 93),Z1077,Z1077⟩,⟨Z1957,Z6004,Z1957,Z1957⟩,⟨(R u121 Z2964 121),(R Z6904 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4624,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5453 u127 127),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u71 Z2019 71),Z6100,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z6972,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z298,(R (R Z4820 u12 12) u93 93),Z298,Z298⟩,⟨Z1401,(R (R Z5586 u93 93) u127 127),Z1401,Z1401⟩,⟨(R (R Z2238 u75 75) u108 108),Z6424,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3446,(R (R Z7244 u75 75) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z618,(R Z4999 u120 120),Z618,Z618⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5698 u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2454,Z6656,Z2454,Z2454⟩,⟨Z3726,(R Z7497 u108 108),Z3726,Z3726⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5311 u120 120) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1829,(R Z5842 u127 127),Z1829,Z1829⟩,⟨(R (R Z2744 u54 54) u61 61),Z6833,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4064,(R Z7750 u108 108),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4720 u117 117) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1222,Z5497,Z1222,Z1222⟩,⟨Z2067,(R Z6200 u75 75),Z2067,Z2067⟩,⟨(R (R u126 Z3210 126) u128 128),Z7021,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4848 u12 12) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1434 84),(R Z5622 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2266 u12 12),Z6476,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3505,(R Z7277 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z5046 u127 127),Z683,Z683⟩,⟨Z1723,(R (R Z5751 u120 120) u127 127),Z1723,Z1723⟩,⟨Z2530,Z6732,Z2530,Z2530⟩,⟨Z3775,Z7591,Z3775,Z3775⟩⟩,⟨⟨(R u84 Z999 84),(R Z5351 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1863 116),(R (R Z5865 u117 117) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6860,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨(R Z4250 u127 127),Z7779,(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4746 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1302,(R Z5515 u93 93),Z1302,Z1302⟩,⟨(R u121 Z2119 121),Z6284,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7085,Z3319,Z3319⟩⟩,⟨⟨(R Z464 u12 12),(R Z4874 u12 12),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1545 126),(R Z5642 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2345,Z6530,Z2345,Z2345⟩,⟨Z3595,Z7325,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R Z5231 u93 93) u117 117),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1756,(R Z5782 u127 127),Z1756,Z1756⟩,⟨Z2611,(R (R Z6760 u75 75) u108 108),Z2611,Z2611⟩,⟨Z3835,Z7615,Z3835,Z3835⟩⟩,⟨⟨(R u84 Z1017 84),Z5401,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z6889,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4410 u93 93) u120 120),(R Z7827 u108 108),(R (R Z4410 u93 93) u120 120),(R (R Z4410 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4796 u12 12) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1349,(R (R Z5556 u93 93) u120 120),Z1349,Z1349⟩,⟨(R Z2185 u108 108),Z6368,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3375,(R Z7167 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z491,(R (R (R Z4900 u12 12) u117 117) u127 127),Z491,Z491⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5669 u120 120),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2407,Z6580,Z2407,Z2407⟩,⟨Z3663,Z7377,Z3663,Z3663⟩⟩,⟨⟨Z859,(R Z5282 u120 120),Z859,Z859⟩,⟨Z1796,(R Z5810 u127 127),Z1796,Z1796⟩,⟨Z2658,(R (R Z6789 u80 80) u108 108),Z2658,Z2658⟩,⟨(R Z3982 u12 12),Z7704,(R Z3982 u12 12),(R Z3982 u12 12)⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5426 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1965,(R Z6014 u108 108),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6920,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4648 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5463 u127 127),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6978 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4825 u12 12) u93 93) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5595 u120 120),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2243,(R Z6434 u108 108),Z2243,Z2243⟩,⟨Z3456,(R Z7252 u75 75),Z3456,Z3456⟩⟩,⟨⟨(R Z646 u93 93),Z5014,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5704 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2464 64),Z6686,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3733,Z7515,Z3733,Z3733⟩⟩,⟨⟨Z908,Z5322,Z908,Z908⟩,⟨(R Z1839 u52 52),(R (R Z5851 u120 120) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6843,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4120 u127 127),(R Z7755 u108 108),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4728 u120 120) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1239 57),(R Z5502 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,(R Z6232 u75 75),Z2078,Z2078⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7058,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4859 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1438 84),Z5627,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2308,Z6494,Z2308,Z2308⟩,⟨Z3563,(R (R Z7287 u75 75) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z696,(R Z5054 u120 120),Z696,Z696⟩,⟨Z1733,Z5759,Z1733,Z1733⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,Z7596,Z3783,Z3783⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5361,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1888,(R (R Z5869 u117 117) u120 120),Z1888,Z1888⟩,⟨(R u64 Z2886 64),Z6866,(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨Z4322,(R Z7791 u108 108),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z4768 u12 12),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5519 u93 93),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z6304 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z7118,Z3323,Z3323⟩⟩,⟨⟨Z478,(R (R Z4882 u12 12) u127 127),Z478,Z478⟩,⟨Z1554,(R (R Z5647 u117 117) u120 120),Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z6538,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3632,Z7334,Z3632,Z3632⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5244 u120 120),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1761,(R (R Z5787 u120 120) u127 127),Z1761,Z1761⟩,⟨(R Z2634 u52 52),Z6766,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3841,Z7633,Z3841,Z3841⟩⟩,⟨⟨(R u23 Z1027 23),(R Z5409 u120 120),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨Z1937,Z5986,Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z6893,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4434,(R Z7843 u108 108),Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4803 u12 12),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1374,(R (R Z5565 u93 93) u127 127),Z1374,Z1374⟩,⟨Z2189,Z6398,Z2189,Z2189⟩,⟨Z3413,(R (R Z7184 u75 75) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4928,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1612,Z5673,Z1612,Z1612⟩,⟨(R (R Z2426 u15 15) u39 39),Z6592,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3690,(R Z7413 u80 80),Z3690,Z3690⟩⟩,⟨⟨Z881,(R Z5291 u127 127),Z881,Z881⟩,⟨Z1813,(R Z5816 u127 127),Z1813,Z1813⟩,⟨(R u116 Z2695 116),Z6807,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R Z3998 u12 12),(R Z7723 u108 108),(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩,⟨⟨Z1105,(R (R Z5430 u93 93) u127 127),Z1105,Z1105⟩,⟨Z1971,Z6028,Z1971,Z1971⟩,⟨(R u57 Z3021 57),Z6925,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4562⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28346 ok28346)
